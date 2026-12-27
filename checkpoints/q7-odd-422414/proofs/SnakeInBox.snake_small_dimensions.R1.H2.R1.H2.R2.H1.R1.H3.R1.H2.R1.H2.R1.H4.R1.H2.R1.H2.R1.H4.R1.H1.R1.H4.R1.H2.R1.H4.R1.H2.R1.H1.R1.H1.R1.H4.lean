import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2536394 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1572928) (lf 155659) (lf 155659)) (lf 15637749927) (lf 129207314768011) (lf 139104127639725)) (node (node (lf 87420906365067) (lf 136351925076026) (lf 87420906365067) (lf 87420906365067)) (lf 35737416622121) (lf 63227757764691) (lf 1135043461982617780)) (node (lf 100615985488019) (lf 101717107859607) (lf 123709622509781) (lf 3440927)) (node (lf 1288047087694594062) (lf 35738222010417) (lf 15101272273) (lf 3490139))) (node (node (node (lf 10134610055) (lf 117658213859356) (lf 10134610055) (lf 10134610055)) (lf 129205167038635) (lf 15906480331) (lf 1974385)) (node (node (lf 6420178585566483398790) (lf 128656685744206) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751783057) (lf 1089990970954121427) (lf 68727329235005)) (node (lf 50031738724379) (lf 106115288719529) (lf 120960977617098) (lf 3359023)) (node (lf 53330676293663) (lf 1745101) (lf 128108608643271) (lf 3309933))) (node (node (node (lf 9597722763) (lf 126454441230366) (lf 9597722763) (lf 9597722763)) (lf 7315365933) (lf 114912858267791) (lf 1085497268139327664)) (node (node (lf 1543675923) (lf 136354072559706) (lf 1543675923) (lf 1543675923)) (lf 102816485367955) (lf 16443416787) (lf 2072801)) (node (lf 120409073885339) (lf 103916399583387) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 434217) (lf 127008023044231) (lf 132506789404873) (lf 3506553))) (node (node (node (lf 95118293049483) (lf 119858981978166) (lf 95118293049483) (lf 95118293049483)) (lf 3288719375) (lf 62128917192721) (lf 2007157)) (node (node (lf 14161436819) (lf 133057014022256) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 119311441748119) (lf 3350935)) (node (lf 103914386186381) (lf 68723839311901) (lf 9298167940976811344028) (lf 3342663)) (node (lf 127005875364007) (lf 15638143177) (lf 130307900137643) (lf 100065222246416)))) (node (node (node (node (lf 1204363) (lf 1835104) (lf 1204363) (lf 1204363)) (lf 12416524425) (lf 1053962173398212746) (lf 1135039063399170220)) (node (node (lf 96216999387271) (lf 119859653066816) (lf 96216999387271) (lf 96216999387271)) (lf 35737416605713) (lf 12470512451469814947858) (lf 1693419988130267224)) (node (lf 118208171532423) (lf 101167352135830) (lf 136903762043081) (lf 3195173)) (node (lf 88521357615247) (lf 1441187618644951072) (lf 1859683) (lf 3375457))) (node (node (node (lf 13355901063) (lf 128653330300956) (lf 13355901063) (lf 13355901063)) (lf 129205167022219) (lf 15906611405) (lf 7584161873)) (node (node (lf 82209907429036952849072140) (lf 138552290541646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030833297) (lf 1089990970954113170) (lf 1711436585126035516)) (node (lf 50029859659787) (lf 1116994424628740264) (lf 120410617757850) (lf 3309875)) (node (lf 53330676293649) (lf 43435608825863) (lf 127558852821190) (lf 3359091))) (node (node (node (lf 10403045515) (lf 136350046027806) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 114363102478478) (lf 1666395641519816754)) (node (node (lf 5570224147) (lf 131956428636256) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 14564368533) (lf 2040001)) (node (lf 120407194820747) (lf 103366643826842) (lf 139103053766869) (lf 3473729)) (node (lf 1482925) (lf 1646665) (lf 128108608430249) (lf 3375485))) (node (node (node (lf 918828892453707914) (lf 131953610063926) (lf 918828892453707914) (lf 918828892453707914)) (lf 11142049619144025096206) (lf 123709085573321) (lf 68727597867061)) (node (node (lf 117110136348821) (lf 138555109113976) (lf 117110136348821) (lf 117110136348821)) (lf 12685090997) (lf 118761685926038) (lf 3383707)) (node (lf 121506840682637) (lf 139101174472891) (lf 1843297) (lf 3457359)) (node (lf 1035923583082487942) (lf 58829979639883) (lf 1062978719843958954) (lf 119856431841296)))) (node (node (node (node (lf 2617368583) (lf 1982578) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 6241787981) (lf 925743)) (node (node (lf 113811198713999) (lf 131954281152576) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446929) (lf 118211795902611) (lf 16712114393)) (node (lf 963857191810515078) (lf 1515577) (lf 1558296054712647754) (lf 3326245)) (node (lf 87971601760398) (lf 12953526449) (lf 16242229475) (lf 3514795))) (node (node (node (lf 1138699) (lf 138548935098396) (lf 1138699) (lf 1138699)) (lf 1053944578930204810) (lf 5436465223) (lf 16175177961)) (node (node (lf 114910844559497) (lf 128657222615126) (lf 114910844559497) (lf 114910844559497)) (lf 1466419) (lf 7852433491) (lf 16980484317)) (node (lf 87421711769747) (lf 33539064487963) (lf 68725987057755) (lf 3506487)) (node (lf 106113677910161) (lf 127007486189767) (lf 127008761233574) (lf 3539315))) (node (node (node (lf 13624369291) (lf 126455514972206) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 53331750412365) (lf 134706483716275)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 1089971177462849682) (lf 1761367) (lf 1135043461647171776)) (node (lf 6862900449933387776138) (lf 35738222026805) (lf 139103053766813) (lf 3178821)) (node (lf 56628540203047) (lf 7047159881) (lf 1117020816129196200) (lf 3473789))) (node (node (node (lf 25840603766799) (lf 113262180548666) (lf 25840603766799) (lf 25840603766799)) (lf 96218744414351) (lf 123709085573265) (lf 139104933028083)) (node (lf 30238650327059) (lf 16443220149) (lf 1777753) (lf 3277077)) (node (lf 8117288054694580748428) (lf 139100906021037) (lf 1585320401323098192) (lf 3359063)) (node (lf 3825541159) (lf 129206509478091) (lf 68727060930667) (lf 131951059927056)))) (node (node (node (node (lf 4765048839) (lf 100066027552796) (lf 4765048839) (lf 4765048839)) (lf 102816082665643) (lf 6241755149) (lf 843855)) (node (node (lf 96217938911367) (lf 117661569302606) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849709) (lf 133605361377491) (lf 16711884985)) (node (lf 1269787) (lf 66524816023605) (lf 1558295504352788506) (lf 3244331)) (node (lf 35736342749213) (lf 630857) (lf 57731273482279) (lf 3342691))) (node (node (node (lf 5033287691) (lf 113260301500446) (lf 5033287691) (lf 5033287691)) (lf 3020251149) (lf 5302181903) (lf 16175145169)) (node (node (lf 7674638247921714299016) (lf 123159932829786) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11289920815357093109778) (lf 7852499029) (lf 139104127525053)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 68725718605853) (lf 3440955)) (node (lf 1008911880453079196) (lf 127007083520135) (lf 66527500754985) (lf 3375481))) (node (node (node (lf 24740957921293) (lf 102266795671606) (lf 24740957921293) (lf 24740957921293)) (lf 26941189349415) (lf 62127843434513) (lf 134156727894194)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 1540279456911474710) (lf 3260675)) (node (lf 85837127663781805736280084) (lf 68723570860061) (lf 139103053717661) (lf 3293509)) (node (lf 127005338443943) (lf 13490512009) (lf 7315742763) (lf 1179664))) (node (node (node (lf 25840603750407) (lf 126456320278586) (lf 25840603750407) (lf 25840603750407)) (lf 96768768655502) (lf 8855446076609906966728) (lf 139104664576181)) (node (lf 47830836371463) (lf 1396146674501828630) (lf 66526963769431) (lf 3490077)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 15101305049) (lf 3539287)) (node (lf 7046897705) (lf 129206375243915) (lf 139104396091627) (lf 1294366))))) (node (node (node (node (node (lf 141838208024582) (lf 1687630) (lf 141838208024582) (lf 141838208024582)) (lf 12416589993) (lf 981897982156300426) (lf 130307900154029)) (node (node (lf 96216999387275) (lf 138550948364346) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622097) (lf 63228026216531) (lf 2039929)) (node (lf 118208171532435) (lf 100617327796375) (lf 136903762043093) (lf 3490079)) (node (lf 1288047087694561294) (lf 1441187618913452080) (lf 15101272225) (lf 3539291))) (node (node (node (lf 11208351879) (lf 119857237147676) (lf 11208351879) (lf 11208351879)) (lf 102816082649227) (lf 13758980237) (lf 7584194665)) (node (node (lf 7600770206283894702214) (lf 131955220676686) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132504104607919) (lf 981902380739747986) (lf 1711436585663037532)) (node (lf 32437673615379) (lf 136901614297257) (lf 990912328639266970) (lf 3211569)) (node (lf 35736342732817) (lf 14228750536) (lf 128108608643239) (lf 3285391))) (node (node (node (lf 10403029131) (lf 128653464518686) (lf 10403029131) (lf 10403029131)) (lf 7315234829) (lf 113813078204559) (lf 1990771)) (node (node (lf 5570207763) (lf 138553095848026) (lf 5570207763) (lf 5570207763)) (lf 133603213615283) (lf 14295916693) (lf 2072769)) (node (lf 102815008776339) (lf 102816351084699) (lf 123709890978005) (lf 3375425)) (node (lf 160532187676712) (lf 963883583378350214) (lf 132506789404841) (lf 3539321))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 3154468903) (lf 123709085573325) (lf 68727597867123)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058227) (lf 119311441649815) (lf 3449251)) (node (lf 121506572230797) (lf 106115557187765) (lf 9298167940976811278492) (lf 3162443)) (node (lf 127005338427527) (lf 15638012041) (lf 129207851638955) (lf 102264245534736)))) (node (node (node (node (lf 9799024774) (lf 1884262) (lf 9799024774) (lf 9799024774)) (lf 15637881001) (lf 5436448843) (lf 925803)) (node (node (lf 113809185431687) (lf 123158187999296) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446957) (lf 12470512453668838203410) (lf 1693419988130267192)) (node (lf 118209782210711) (lf 828762948696850582) (lf 1008925627905638600) (lf 3227941)) (node (lf 87421577519247) (lf 12953559225) (lf 194620672491619) (lf 3408225))) (node (node (node (lf 13356032135) (lf 131951865233436) (lf 13356032135) (lf 13356032135)) (lf 837765199746654346) (lf 8707854109071898132620) (lf 7584161841)) (node (node (lf 114908697059465) (lf 119861129461846) (lf 114908697059465) (lf 114908697059465)) (lf 106114751733905) (lf 1744981) (lf 16980549869)) (node (lf 50031738740763) (lf 1116998273120780456) (lf 1810525) (lf 3359031)) (node (lf 88521357631633) (lf 56630687948871) (lf 127558852821158) (lf 3391859))) (node (node (node (lf 11476787339) (lf 138549069316126) (lf 11476787339) (lf 11476787339)) (lf 11611234445) (lf 114363102445710) (lf 1666395641519685682)) (node (node (lf 3422773267) (lf 136354475212896) (lf 3422773267) (lf 3422773267)) (lf 133602945163411) (lf 16443482325) (lf 1974497)) (node (lf 120409073901723) (lf 103366643761306) (lf 121510733455517) (lf 3506497)) (node (lf 12081004712) (lf 5436416071) (lf 1117024664621465800) (lf 3391869))) (node (node (node (lf 1171471) (lf 136351656640566) (lf 1171471) (lf 1171471)) (lf 97318524510375) (lf 132505178595529) (lf 13724918087124272185396)) (node (lf 116560313360530) (lf 12416622741) (lf 972895731106496662) (lf 3178765)) (node (lf 121508719763613) (lf 103916399665309) (lf 53332555800657) (lf 3162451)) (node (lf 1035927981128999046) (lf 58829979607051) (lf 129758144315562) (lf 123154966773776)))) (node (node (node (node (lf 4764852231) (lf 2031736) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 7315529805) (lf 876647)) (node (node (lf 96217938911371) (lf 133053792796736) (lf 96217938911371) (lf 96217938911371)) (lf 91882494582086001678942224) (lf 133605361361107) (lf 16712114361)) (node (lf 963870386419851410) (lf 35737953558581) (lf 12765561280206010400794) (lf 3162407)) (node (lf 87421510402190) (lf 12953526433) (lf 16242262243) (lf 3539297))) (node (node (node (lf 1006739467) (lf 100066161770526) (lf 1006739467) (lf 1006739467)) (lf 1417261) (lf 5436465167) (lf 16175177937)) (node (node (lf 114910844690577) (lf 131955757547606) (lf 114910844690577) (lf 114910844690577)) (lf 63225878470707) (lf 6241853525) (lf 16980484285)) (node (lf 87421711769739) (lf 32439015923739) (lf 53332555816989) (lf 3522871)) (node (lf 123705863954577) (lf 113812943986823) (lf 1908841) (lf 3309941))) (node (node (node (lf 13624500363) (lf 128654538260526) (lf 13624500363) (lf 13624500363)) (lf 12684992653) (lf 53331750412361) (lf 134706483585203)) (node (node (lf 12013707411) (lf 133056342933606) (lf 12013707411) (lf 12013707411)) (lf 1089973376486105234) (lf 48934106587159) (lf 3162371)) (node (lf 8043492070650799079562) (lf 35738222026797) (lf 123709890928797) (lf 3195205)) (node (lf 10847144907794660253702) (lf 14027399367) (lf 1117024664621220008) (lf 3506557))) (node (node (node (lf 43432789811215) (lf 117660227125306) (lf 43432789811215) (lf 43432789811215)) (lf 792729753094504590) (lf 132505178595473) (lf 136905641320661)) (node (lf 47830836371475) (lf 9002857885867424759956) (lf 53332287348821) (lf 3277079)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 1585320401323098144) (lf 3408215)) (node (lf 7046766631) (lf 113813212455051) (lf 68726792478765) (lf 136349106503696)))) (node (node (node (node (lf 10134560903) (lf 102265050841116) (lf 10134560903) (lf 10134560903)) (lf 96218878664843) (lf 7315496973) (lf 843823)) (node (node (lf 113810124955783) (lf 119860592590926) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783081) (lf 120410953375891) (lf 136904835801273)) (node (lf 17044376608779) (lf 66524816023593) (lf 121510733439179) (lf 3309867)) (node (lf 53328528793629) (lf 178126521466952) (lf 7047274567) (lf 3211625))) (node (node (node (lf 2885902347) (lf 117658348077086) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 12322785372643846045710) (lf 16175145137)) (node (node (lf 7674638256168252850316) (lf 126458467762266) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 102816619602099) (lf 7852433429) (lf 1139544861982818492)) (node (lf 120407060603027) (lf 1414162721943142426) (lf 68725987057749) (lf 3473723)) (node (lf 1008911880453079184) (lf 127008023109831) (lf 66528037642313) (lf 3408249))) (node (node (node (lf 42333143965709) (lf 105565330604086) (lf 42333143965709) (lf 42333143965709)) (lf 3288719403) (lf 62128917192781) (lf 134156727763122)) (node (node (lf 14161207443) (lf 133056611369066) (lf 14161207443) (lf 14161207443)) (lf 3825639445) (lf 1540279456911376406) (lf 3285391)) (node (lf 85837127663781805736280076) (lf 68723839311925) (lf 139103053652125) (lf 3342661)) (node (lf 100616656707719) (lf 14564335817) (lf 59930565173323) (lf 85771570872336))) (node (node (node (lf 43432789794823) (lf 128655343566906) (lf 43432789794823) (lf 43432789794823)) (lf 96218677297294) (lf 8265082710607389065360) (lf 134706483601589)) (node (lf 47832447049751) (lf 1396146674501730326) (lf 66526426882121) (lf 3522845)) (node (lf 1302559) (lf 9298023808194401697964) (lf 123709890961569) (lf 3359067)) (node (lf 11879653543) (lf 129207314800843) (lf 132507057873101) (lf 1425454))))) (node (node (node (node (node (lf 1138823) (lf 1753174) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 1053955576194228362) (lf 132507057627309)) (node (node (lf 113809185431691) (lf 113262583201856) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446959) (lf 63227757748243) (lf 66528306077785)) (node (lf 118209782145171) (lf 828762948696850582) (lf 123709622509769) (lf 3522847)) (node (lf 1288046537603203086) (lf 1441187618913452064) (lf 15101206689) (lf 3244381))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (lf 129205167055019) (lf 14832771277) (lf 7584194641)) (node (node (lf 1187857) (lf 133054732320846) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 1089988771796639890) (lf 1711436585663037500)) (node (lf 50029859659795) (lf 864792845495992488) (lf 120960977617050) (lf 3162419)) (node (lf 53328528777233) (lf 1630279) (lf 128108608413863) (lf 3309935))) (node (node (node (lf 11476770955) (lf 131951999451166) (lf 11476770955) (lf 11476770955)) (lf 90673421238059478307651596) (lf 114363102478534) (lf 64329148424243)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 133602810945683) (lf 14832836821) (lf 2040049)) (node (lf 120407194820755) (lf 846779546229620890) (lf 123709890977997) (lf 3408193)) (node (lf 1417385) (lf 1035941177416278150) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 774704907479523466) (lf 126456051843126) (lf 774704907479523466) (lf 774704907479523466)) (lf 3154468879) (lf 132505178595533) (lf 66528306159669)) (node (node (lf 1243039680132456466) (lf 138554572243056) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 12148170901) (lf 118211661586583) (lf 3514795)) (node (lf 121508719730843) (lf 106115557187757) (lf 9298154428528259072156) (lf 3342667)) (node (lf 127005875298439) (lf 8560262142083443769480) (lf 129758144512202) (lf 105562780467216)))) (node (node (node (node (lf 1105927) (lf 1917034) (lf 1105927) (lf 1105927)) (lf 15637749897) (lf 6241755211) (lf 925799)) (node (node (lf 96217938927759) (lf 126456722931776) (lf 96217938927759) (lf 96217938927759)) (lf 35737416572945) (lf 120410953392339) (lf 1693419988130136120)) (node (lf 118209782145159) (lf 101167352037526) (lf 1117015867454554312) (lf 3260709)) (node (lf 87971601793174) (lf 12953559217) (lf 133606435250403) (lf 3440993))) (node (node (node (lf 7305658333200028598407) (lf 133051376877596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430763) (lf 1695823) (lf 7583965233)) (node (node (lf 114910844559501) (lf 123159664394326) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607889) (lf 5973385299) (lf 16980549853)) (node (lf 50031738707987) (lf 1116998273120764072) (lf 53332555817045) (lf 3408183)) (node (lf 106113677910173) (lf 12027736546106405347334) (lf 1044962122311188646) (lf 3424627))) (node (node (node (lf 13624270987) (lf 105564793733166) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 113813011087502) (lf 1666395090623021106)) (node (node (lf 5570256915) (lf 138553498501216) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 14832803989) (lf 1974465)) (node (lf 120409073868947) (lf 102816283967642) (lf 139103053766861) (lf 3522881)) (node (lf 1368103) (lf 5973352521) (lf 1117024664621465768) (lf 3416479))) (node (node (node (lf 17043571204107) (lf 138550679928886) (lf 17043571204107) (lf 17043571204107)) (lf 97318524510351) (lf 114912858284177) (lf 13724936101522781667380)) (node (lf 116560313417877) (lf 16443187381) (lf 118761685827734) (lf 3244303)) (node (lf 121508719730829) (lf 139100906021045) (lf 53332555800609) (lf 3277139)) (node (lf 1384489) (lf 12175328513094859710474) (lf 129207784521898) (lf 126453501706256)))) (node (node (node (node (lf 2617434119) (lf 2064508) (lf 2617434119) (lf 2617434119)) (lf 58827831894059) (lf 5436448781) (lf 876623)) (node (node (lf 113810124955787) (lf 136352327729216) (lf 113810124955787) (lf 113810124955787)) (lf 106114751783085) (lf 120410819158163) (lf 16712016089)) (node (lf 963870385950048390) (lf 35737953558569) (lf 1558296054712647706) (lf 3309863)) (node (lf 1318945) (lf 12953460897) (lf 1892455) (lf 3162467))) (node (node (node (lf 2885787659) (lf 102265185058846) (lf 2885787659) (lf 2885787659)) (lf 3288703019) (lf 5302214727) (lf 16175177905)) (node (node (lf 6493974569610265067656) (lf 133055269191766) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11289668611578937106450) (lf 7852466261) (lf 16980353213)) (node (lf 102815008792731) (lf 1414163272303001642) (lf 68725718605909) (lf 3359035)) (node (lf 123708011454623) (lf 127008023060679) (lf 66528037642343) (lf 3342709))) (node (node (node (lf 7453250302387237781643) (lf 131953073193006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906349229) (lf 62128917192783) (lf 133605898215603)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 1540279456911474758) (lf 3187075)) (node (lf 8043618171440365453450) (lf 35738222026781) (lf 123709890863261) (lf 3227973)) (node (lf 100617059377319) (lf 14564270279) (lf 1925227) (lf 3539325))) (node (node (node (lf 43433863553039) (lf 119859250413626) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688294) (lf 132505178579089) (lf 136905641320629)) (node (lf 47832446984211) (lf 1499191) (lf 66526426882133) (lf 3375389)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 1585320401323032608) (lf 3424599)) (node (lf 3825606697) (lf 129207314784459) (lf 68726792233005) (lf 138548129792016)))) (node (node (node (node (lf 11208302727) (lf 105563585773596) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 14027432139) (lf 647215)) (node (node (lf 113811198697607) (lf 123159127523406) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 133605092909203) (lf 1121530463204868280)) (node (lf 32437673631771) (lf 106115288719541) (lf 121510733439131) (lf 3326251)) (node (lf 35736342749201) (lf 1679561) (lf 7047274535) (lf 3309929))) (node (node (node (lf 5033385995) (lf 119857371365406) (lf 5033385995) (lf 5033385995)) (lf 3288702989) (lf 114912858300615) (lf 132506789224625)) (node (node (lf 7674638256168252833928) (lf 128657491050586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 100617462112403) (lf 14564368595) (lf 2072825)) (node (lf 102814874558603) (lf 103916399648939) (lf 68725987057741) (lf 3506491)) (node (lf 1008911880453062800) (lf 118211393151111) (lf 13282160193960348811304) (lf 3424633))) (node (node (node (lf 9887797121271134789642) (lf 113261912113206) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 26941189316623) (lf 53331750395921) (lf 1099011914909499570)) (node (node (lf 12013756563) (lf 136355146301546) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 1540278906820018198) (lf 3293443)) (node (lf 103914654638235) (lf 35738221912093) (lf 9298167940976811344076) (lf 3162439)) (node (lf 127005875314855) (lf 15638077641) (lf 7181459531) (lf 86871082516496))) (node (node (node (lf 43433863667727) (lf 131953878499386) (lf 43433863667727) (lf 43433863667727)) (lf 1450033) (lf 8855446076609772716176) (lf 1117027414004367540)) (node (lf 47832446984199) (lf 1396146124410372118) (lf 66526963769429) (lf 3359007)) (node (lf 17044242358287) (lf 9298023808193998979228) (lf 15101305041) (lf 3391835)) (node (lf 12416524455) (lf 120410416439435) (lf 132507057873069) (lf 1490998))))) (node (node (node (node (node (lf 1204359) (lf 1785946) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 1053962173263995018) (lf 1135037413930401964)) (node (node (lf 87420906365063) (lf 117660629778496) (lf 87420906365063) (lf 87420906365063)) (lf 62125695688721) (lf 12470404365078758055954) (lf 66528305946681)) (node (lf 100615985488007) (lf 101167352135846) (lf 136904298930391) (lf 3178789)) (node (lf 88521357615255) (lf 1441187618913386528) (lf 1013430876934635680) (lf 3318163))) (node (node (node (lf 11208417415) (lf 126454307012636) (lf 11208417415) (lf 11208417415)) (lf 129204361715851) (lf 15906513101) (lf 7584194609)) (node (node (lf 44533509398543) (lf 136353267253326) (lf 44533509398543) (lf 44533509398543)) (lf 106114751766673) (lf 1089990970819895442) (lf 1711436585662906428)) (node (lf 32437673615371) (lf 1116998273120780468) (lf 120960977551514) (lf 3277107)) (node (lf 53330676293661) (lf 47834058006599) (lf 127008828350631) (lf 3482023))) (node (node (node (lf 13624254603) (lf 133051511095326) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 936862535504150670) (lf 1666395641519816786)) (node (node (lf 3422740499) (lf 128657893703776) (lf 3422740499) (lf 3422740499)) (lf 102816619585683) (lf 16443449557) (lf 2040033)) (node (lf 102815008776331) (lf 103366643826858) (lf 123709890977949) (lf 3440961)) (node (lf 1482921) (lf 1035945575462789254) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 918828891648401546) (lf 128655075131446) (lf 918828891648401546) (lf 918828891648401546)) (lf 3154436111) (lf 114912858316945) (lf 68727597867093)) (node (node (lf 99516339626131) (lf 138554706460786) (lf 99516339626131) (lf 99516339626131)) (lf 16443154611) (lf 118761685926086) (lf 3547567)) (node (lf 103914654638229) (lf 106115557187741) (lf 9298167940976408625308) (lf 3359055)) (node (lf 819750800968704134) (lf 1663051) (lf 129758144512170) (lf 113259361976336)))) (node (node (node (node (lf 1543626759) (lf 1966192) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 7315497035) (lf 925775)) (node (node (lf 113810124972175) (lf 128655746220096) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446953) (lf 133605092925651) (lf 1693419987324829752)) (node (lf 819742003734659206) (lf 100617260679318) (lf 1794139) (lf 3309861)) (node (lf 87971601793166) (lf 12953559201) (lf 15705358563) (lf 3490145))) (node (node (node (lf 109962438189190) (lf 136349911810076) (lf 109962438189190) (lf 109962438189190)) (lf 1053937981860438154) (lf 5436465227) (lf 62129722695729)) (node (node (lf 97317584773257) (lf 126458199326806) (lf 97317584773257) (lf 97317584773257)) (lf 8855301943827363070096) (lf 6241820755) (lf 16980549821)) (node (lf 50031738707979) (lf 1531963) (lf 53332555817037) (lf 3424567)) (node (lf 123705863954589) (lf 118211393167559) (lf 127558852591782) (lf 3506547))) (node (node (node (lf 11476885643) (lf 123156980039726) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 1712209) (lf 134706483716307)) (node (node (lf 5570453523) (lf 128658296356966) (lf 5570453523) (lf 5570453523)) (lf 837769598330101906) (lf 16443416725) (lf 1843393)) (node (lf 120409073868939) (lf 1548349) (lf 121510733389981) (lf 3547567)) (node (lf 30239724199943) (lf 7047094345) (lf 1080992019110232232) (lf 3441021))) (node (node (node (lf 17043571204103) (lf 105565599039546) (lf 17043571204103) (lf 17043571204103)) (lf 97318524477583) (lf 132506252353743) (lf 13724936103172250435636)) (node (lf 1237015) (lf 12685058197) (lf 118211594469526) (lf 3457297)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 53332287299617) (lf 3342675)) (node (lf 3288670247) (lf 120410416455883) (lf 1941613) (lf 128652524994576)))) (node (node (node (node (lf 4764917767) (lf 86871887822876) (lf 4764917767) (lf 4764917767)) (lf 10994736874783114616842) (lf 7315628109) (lf 876591)) (node (node (lf 113811198697611) (lf 138551351017536) (lf 113811198697611) (lf 113811198697611)) (lf 97318524526737) (lf 133604958691475) (lf 16712016057)) (node (lf 963870386419851398) (lf 66524816023607) (lf 1558296054712582170) (lf 3326247)) (node (lf 18144022470673) (lf 869298094524989600) (lf 7047274595) (lf 3309923))) (node (node (node (lf 2885804043) (lf 105563719991326) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 5302214671) (lf 132507057660081)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11289920813158069854226) (lf 5973385237) (lf 139104664395965)) (node (lf 120407194837147) (lf 1414163272303001626) (lf 68725718605901) (lf 3391803)) (node (lf 106113677893777) (lf 118210990497927) (lf 66527500755017) (lf 3252619))) (node (node (node (lf 15944059559947) (lf 138550143057966) (lf 15944059559947) (lf 15944059559947)) (lf 1433647) (lf 53331750412305) (lf 134156727894226)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 3825639475) (lf 12617969311018801217558) (lf 3227907)) (node (lf 8043618172539877081226) (lf 68723839311931) (lf 139103322218653) (lf 3260741)) (node (lf 96218610196615) (lf 15638012103) (lf 7315742819) (lf 3383707))) (node (node (node (lf 43432789794827) (lf 123157785346106) (lf 43432789794827) (lf 43432789794827)) (lf 96768768688270) (lf 132505178546321) (lf 139104664576213)) (node (lf 30238650327047) (lf 1396146674501828646) (lf 53332287348809) (lf 3391773)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 1585320401054597152) (lf 3490135)) (node (lf 7046832169) (lf 120410282221707) (lf 13429734148749316948012) (lf 1277980)))) (node (node (node (node (lf 13355786375) (lf 113260167282716) (lf 13355786375) (lf 13355786375)) (lf 102815948431499) (lf 14832738507) (lf 13503521123394619293742)) (node (node (lf 113811198828687) (lf 126457662455886) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 133605361344659) (lf 2072701)) (node (lf 50029859676187) (lf 136901614297269) (lf 120410684874907) (lf 3457325)) (node (lf 53328528793617) (lf 1745097) (lf 6913024071) (lf 3244397))) (node (node (node (lf 5033517067) (lf 123155906297886) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 114912858300559) (lf 16174948529)) (node (node (lf 1204243) (lf 131956025983066) (lf 1204243) (lf 1204243)) (lf 133602945179827) (lf 14832804051) (lf 2072817)) (node (lf 120407060603019) (lf 103916399648923) (lf 68725987057693) (lf 3522875)) (node (lf 368681) (lf 127007486173319) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 95117487743115) (lf 117659958689846) (lf 95117487743115) (lf 95117487743115)) (lf 3288719399) (lf 53331750363153) (lf 133605831098546)) (node (node (lf 14161240211) (lf 138554169589866) (lf 14161240211) (lf 14161240211)) (lf 7852236853) (lf 119311441748167) (lf 3326211)) (node (lf 121506840682651) (lf 68723839311917) (lf 8265136760400524181660) (lf 3211591)) (node (lf 100617059360903) (lf 14027399305) (lf 130307900334251) (lf 95667175669776))) (node (node (node (lf 81605370723237347941498886) (lf 133053390143546) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 35737416622125) (lf 1728595) (lf 1135041812513849524)) (node (lf 10256777044238822162438) (lf 101717107957911) (lf 66526963769417) (lf 3408159)) (node (lf 1288047087694594070) (lf 1581121) (lf 15101304993) (lf 3440987)) (node (lf 11342766217) (lf 129206509461643) (lf 139104127639757) (lf 1523770))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa1e14382911099 0xa1c3ef82850fc9 0x1834307889e850f 0x214404887ec8fbf) (w 0xe8a475c60d0c22 0x112c1f888ed87b6 0xf4c22448ef889a 0x184442848f1889a)) (q (w 0x186c42a485191a2 0x1bf2428c8510c1a 0x23d63a188f38fae 0x4ac0bf48f7870e) (w 0x23ee06b834891f3 0x23f604884670891 0x1d2a3a6c6e70e99 0x23fe38183890dca))) (q (q (w 0x203c480c60d1015 0x241635f83bb1207 0x1d1c483c7bf0f79 0x9c2d889009213) (w 0x17941ff800b101e 0x139c276849d0c9e 0x1aac35f84f1120a 0x243609588769217)) (q (w 0x193c27383db0a19 0x1b0435e85e5088a 0x16a2487c6770d56 0x127400549118b1a) (w 0x112c27384ed0042 0x2022489c3dd07c2 0x1f5c39049158d82 0x23bc04e88508e43)))) (q (q (q (w 0x24663df878c922f 0x24762bb891b8f7a 0xc5c0d0891f8d1a 0x24864718869108a) (w 0x2102491c1a10aed 0x24963c689230c1a 0x21e22dac5b50d11 0xd242da88bb0256)) (q (w 0x1ba437e817f0232 0x1fe40d089230f12 0x204c49286e30f7a 0x4241f2844f1242) (w 0x13b4077801b021a 0x1274329800b122e 0x1abc35f86bd0cc2 0x16a41fd89151216))) (q (q (w 0x19dc1f883a31226 0x2a1f2c90f07fe 0x245e06c89138042 0x139c277865f11de) (w 0x243c1ff867707ca 0x2486479878887cb 0x238c43483170d19 0x1bf437487b90c1a)) (q (w 0x24963fc81a10306 0x202a493c7d70f71 0x2c0818105124a 0x23bc077806b0042) (w 0x163432784e709de 0x243c48a83ff07ca 0x19dc35f86bd0cc2 0x16d440543e59216))))) (q (q (q (q (w 0x23be3eb87888b6b 0x1e2439ac7d70e69 0x234423087ec9217 0x211423087dc921f) (w 0x249635f8902922b 0x24a6464860d1189 0x2a1f2c90507c9 0x87401181e70596)) (q (w 0x8041ee81cb0896 0x24161d885b10b52 0x2012493c9270e55 0xfec29043e587ca) (w 0x24b618883089257 0x174a497c3dd0ba5 0xf9440649318402 0x24ce010844a87cb))) (q (q (w 0x23b249ac04d0015 0x24e62258937883a 0x24ee233846d0745 0xc3a49ec42b0745) (w 0x24fe165865f0b4e 0xf1a4a0c3f30745 0x16344a1c44d11e2 0xffc2f585e50096)) (q (w 0xc5c48f4945800a 0x1fb443289478352 0x21a44a387f09293 0x204c27c89490c1a) (w 0x113c233830f1252 0xfc42f284490ca2 0xac01480250746 0x1af433083bf0766)))) (q (q (q (w 0x2c33b86c10d7e 0x251e35584d1128a 0x9ea382c6e70e09 0x252e0ef8949844a) (w 0x238c4a6c60d11a9 0x25461648308929f 0x1afc4a9c60d101d 0x148432785e492ab)) (q (w 0x255e35686ab07f6 0x174a4acc2c9068d 0x179c32f8201120a 0x24942c685a90b62) (w 0x1afc35e89470946 0x25144ab86790cee 0x1aac1f284d1101a 0x256e1428388928f))) (q (q (w 0x257645f85331055 0x8740f3832d0611 0x197c10080db0396 0xec448285a90b62) (w 0x16342f283f10746 0x19e433b86c30d7a 0x1c35584d1128a 0x209c098818e920b)) (q (w 0x6540d081a71082 0xe243168576928b 0x6a4475894492bf 0x1b8c3a3878d12be) (w 0x202a4a2c68d0f7a 0x23e2482c955120a 0x257e0d0895581f6 0x63a4b0c3551055)))))) (q (q (q (q (q (w 0x21f24b1c19101ae 0x7aa4b2c8790c1a 0x259e13b827b03f6 0x1d1c1c44969813e) (w 0x258c13e86e3032a 0x1a3404f82770f7a 0xc240fe831103d2 0x1ef60038101061e)) (q (w 0x13e43de896910a1 0x1c330890111c6 0x1b0435f86bd1252 0x25a607783088f7b) (w 0x25140bf88650622 0x21040d0812b12be 0x1ee437486fd1176 0x253430684f90b6a))) (q (q (w 0x1afc35e8929101e 0xd1c3de89650d82 0x24142f3858d0ca2 0x1abc35f8661128e) (w 0x20344ab86ab07ca 0x23421f2c6c31002 0x14922dac60b0c26 0x4ac0c046fd828a)) (q (w 0x1132482c1a10f7b 0x12429349399272 0xc1a4a2c3fd089a 0x251e0ee85af0416) (w 0x255e0d0819d0fd5 0x6542bb84f91009 0x25ae0f185ae92bf 0x112a4b6c2cd0015)))) (q (q (q (w 0x1f14392496f88e2 0x1c960e182b70e0e 0xbda4b8c10b0325 0xd5c1c14973862e) (w 0x25de176868092eb 0x13b24bcc01d005d 0xb3a4bdc3d307b6 0x1cd43a1497d85c2)) (q (w 0xd5c1c2833512ff 0x6d40c849818342 0x1b6c38681c2836b 0x12f449b46f18de2) (w 0x1e143db87548e1b 0x16aa2a0c5410736 0x23d40c1475583c2 0x1d5c1cd4785870e))) (q (q (w 0x88c00546db8db6 0xd241a582c70eaf 0x1f2c3e6878a926f 0x261604f818e9307) (w 0x215e42b80930015 0x1e3a4c3c6e90f91 0x26263a5878f8f22 0x1e9c3b4498b8aea)) (q (w 0x1b8e371872e8ed3 0x24842ba472f85f6 0x1f2c3e68744931b 0x2a4c8c387131f) (w 0x2a4c9c13b027e 0x1dea4cac139027a 0x26663c489978fae 0x1cda4cdc6e50e79))))) (q (q (q (q (w 0x267637f87378f9a 0x21d24cdc99b0f01 0x1f224cfc9951326 0x154446649a1932e) (w 0x26964c583869347 0x1d6a072c6f101c9 0x1c441cd86f18dc2 0x26a623483a2934f)) (q (w 0x26a24d5c3bb0889 0x126c00549a98a8a 0x15341f78526935b 0x26c624c84e6935f) (w 0x26ce44e809f109d 0x2a4dac4630745 0x1caa4dbc1450292 0x242434649b98fae))) (q (q (w 0x26f64dc87429377 0x1cc24dfc2b1066d 0x1c0c17d89c18dca 0x27163df87749387) (w 0x272626d89c78e02 0x1ee43b8c7d70ee1 0x273637187009397 0x273e38189c105f9)) (q (w 0xe8a4e8c1e1061d 0x13e4435454d8a9a 0x1e2242fc86310be 0x1f343e549d38ee2) (w 0x1b9637287028f97 0x232a381c2010395 0x2756431888b062e 0x51c4ebc095031d)))) (q (q (q (w 0x276e14a81ca93b3 0xe6a4eec09f04ed 0x183c41c49df8ea2 0x183c44249e1908a) (w 0x1b8438849e39122 0xb6c3ad86e18386 0x25c13d47118736 0x279e1fe852693cb)) (q (w 0x276a4f4c093031d 0x1c240e149db8536 0xd2402783468e13 0x27b64c4838693d7) (w 0x13a24f7c14b0325 0x50c00549f18936 0x9d24fac14713e7 0x24c0c949f7844a))) (q (q (w 0x17aa4fdc14713f3 0x27c0c949fd844a 0x280630b87fa93ff 0xb244084a03901a) (w 0x281e39b872c940b 0x2a504c2fd066e 0x1b0c40a4a0b87fa 0x19c63388658941b)) (q (w 0x179a507c2c70015 0x27c4014a118b1a 0x5140c64a138ff6 0x285e0a2800a942b) (w 0x1d9a505c0db1415 0x1f343be47678fae 0x197a50dc7731433 0x170c2d74a1d8b1a))))))) (q (q (q (q (q (q (w 0x1340504a1f83b2 0x1482510c44b088a 0x182c4214a2387fa 0x7842d74a25908a) (w 0x28a60f0827a944f 0x112c22483c700a6 0x186441c4a2b812e 0x18544214a2d9082)) (q (w 0xd544184a2f9072 0xd544134a3186ae 0xd8446f4a3390f2 0x18744424a359052) (w 0x23fc0c1484d909a 0x226430c88ae946f 0x209408f88b89473 0x25c11182769477))) (q (q (w 0x87430185e8947b 0x18143204a3f87e2 0x183446c460588ca 0x107423e4a418c26) (w 0x290e225844d07b6 0x291646c861710a9 0x2914308860b10a5 0x1442f5859290a7)) (q (w 0x291e30b88c6948b 0x14e445c484f909e 0x17aa524c825119a 0x1822525c24904aa) (w 0xe8423e4a4d884e 0xefc2254a4f873e 0xcac0e3832694a3 0x7140e48328864f)))) (q (q (q (w 0x294e14183888657 0xd1c1a580dd05a1 0x1eb63df87ac94ab 0x107420347bf8e72) (w 0x1f5e3eb87a894af 0x107c2024a598e86 0x27c52dc5250a52 0x297e163834894bb)) (q (w 0xe12530c3bd0059 0xe8a531c6a7131e 0x1f343964a65891a 0x261c3d44a678f56) (w 0x40c00547a98d4e 0x112a534c109130f 0xba41a44a6b889e 0x1f2c3dd4a6d85c2))) (q (q (w 0x29be12381ca8f77 0x29c61c2897f066d 0x864539c2030395 0x8ba53ac27904f6) (w 0x29de1a4834d0492 0x1c1c53cc7c50da5 0x212253dc1c30006 0x1f343d54a7d8cc6)) (q (w 0x29fe04f87fa8f57 0x1a32540c7d70f71 0x27c3fc4a83924e 0x237418b888e950b) (w 0x29f653e884a950f 0x1b4e36a86d30005 0x1b5608381010015 0x192a544c0290895))))) (q (q (q (q (w 0x91c1184a8b8cc6 0x159a546c27b04f2 0xc5c4094a8f897e 0x2a4e4bf83389523) (w 0xe8a54ac2e305a1 0x35c0054a9788d6 0x1b9e373873e9533 0x1f2239fc6630d4d)) (q (w 0x26c0c84a9b8e6a 0x13c02885ec953b 0x2a861fd844c953f 0x17b2551c3891115) (w 0xe22552c04b009a 0x17e42f34aa7862e 0x281e50382f69553 0x2a555c317106d))) (q (q (w 0x15242a64aad8132 0x14a2557c5210a9b 0x632558c14d0936 0xdc40e54ab381b6) (w 0x149255bc36d156b 0x93c13b4ab9829a 0x7ec13b4abb8492 0x2afe1598336957b)) (q (w 0x1daa560c46b0895 0x2b0e3a8876b8f8a 0x22a23b1c7c50ec5 0x285c4604ac58cc6) (w 0x26a62a189a8942f 0x1fc2563c5b30b59 0xa1442ac8550506 0xa1c42a4ac984ae)))) (q (q (q (w 0x2b2e2f886a890ab 0x112a566c6810cb1 0x9c0c94acf8b0a 0xf541e24ad18136) (w 0x2b5627784e915a7 0xcb256bc0df0015 0x12642944ad985da 0x15ee2bd84e895b7)) (q (w 0x113256ec2d30611 0xebc1d14adf8776 0x2b8e2a283a295c3 0x63a572c3591039) (w 0x13ba573c277009e 0xe8a574c0270056 0x25ec2748aeb898a 0x27c2244aed884a))) (q (q (w 0x2bc61d7844495df 0xaba2bdc57b0a49 0x1c342764af38392 0x140428283a28e1b) (w 0x2bde1de84ee95eb 0xcb257cc5830319 0x12fc1d14afb838a 0x2bfe2a18ae295fb)) (q (w 0x192a580c57f031d 0x14422447a98f52 0x89c13d4b039602 0x2c1e1ff8a68960b) (w 0x11324dac4691369 0x11bc2224b09813e 0x2c360fe81e89617 0x2c461878b0f8612)))))) (q (q (q (q (q (w 0x1ba637487c90d51 0xe6c0018a790ea1 0x29e617886808ea3 0x2040c74b138d6e) (w 0x2c5e164830e962b 0x70a58cc2c90699 0x36c08a49a7934e 0x2c761ea83c29637)) (q (w 0x158a4f6c9ed0ae5 0x15da2b0c5610742 0x7f40e5456388c2 0x2c8624c84e8963f) (w 0x1494591c4cb0cad 0x8c0054b258926 0x1112594c049164f 0xf542744b2b87f6))) (q (q (w 0x4340054b2d89de 0x9dc42a4b2f820a 0x90c4d3485584fa 0xc6418d84bb0836) (w 0x5640ad86a70d52 0x1d0c37a87c9070a 0x106e49085728487 0x1bd6294841f0a49)) (q (w 0x1642598c2c90cbd 0x1f3437f4b338b4e 0xcdc4ce8180966b 0x90a59bc357033a) (w 0x90e0cc8361023e 0x2ce61ee83d30b5d 0x149429080510809 0xbe44e681829677)))) (q (q (q (w 0xba412a81ca967b 0x2d061b08384967f 0x194e17386530cf9 0xd2233ec9bb0709) (w 0x1ba43bd4b438296 0xf6401746e98a22 0x274c2bb401f803e 0x1df23bdc4db07b3)) (q (w 0x145c47c877d966a 0x47c28b4b358256 0xbc41a34b4587d2 0x24842bb4b4785ce) (w 0x115c5a5c1811693 0x4740bf4b4d80e6 0x247648e868e969f 0x1fda5a8c1ab12c5))) (q (q (w 0x13ba5a9c7d9032e 0x14c428b4b558776 0x2d661f2865a96af 0xdf255ecabd04f5) (w 0x11225adc6cf0d82 0x15ca5aec0510092 0x2d8628a8b5f9332 0xfb436f87410ec9)) (q (w 0x17fc2f24b638006 0x2d9e164865896cb 0x1dda5b4c137031d 0xd3c1a549c19382) (w 0x2db64e682f896d7 0x1dd63ba89190ae5 0x5fa48ccb4902fd 0x2d2607d89c99392))))) (q (q (q (q (w 0x16aa5b7c2291631 0x15da5b8c1dd0b86 0x9341154b7388a6 0x1d6e3ad839a96eb) (w 0x1aa2395c8ef0e55 0x9342f648ef931e 0x1e443bb4b778c12 0x2de6114896c8eef)) (q (w 0x2dee16780090455 0x2d025bec3ff0015 0x2dfe3c98b418e9a 0x13a2399c74f0e65) (w 0x11125c0c4e70052 0x942224b83889e 0xd6419b4b858892 0x2e260e48608970f))) (q (q (w 0x2e2e5c083c509cd 0x2e362228b85078d 0x2e3e2ba89210301 0x72a5c8c0fb02fd) (w 0x1e1c3d94b938646 0x2e561cd866d0eb2 0x13625cbc2030619 0xc225ccc78d138a)) (q (w 0xa41874b9b81b6 0x2e7e17081ca973b 0x171c5d0c1dd0b55 0x19d415f86589747) (w 0x16ac01583c2974b 0x2ea61df85b0974f 0x24c62d489310b61 0x2e325d5c0230895)))) (q (q (q (w 0x2eb61d189b507e2 0x2ebe1fa85450a41 0x145a5d8c2010b9d 0x274c2b84bb38256) (w 0x14342734bb589b6 0x2ee628684e8976f 0x1a023acc7590735 0x2eee32b865f05ce)) (q (w 0x1bc61cd86f10e2d 0x19aa38bc91b0d11 0x2b0c1cd466b8f66 0x1e063c887808f67) (w 0x2e7a561c14f0a51 0x3ec17c4b9f848e 0x2dfe5bf8572977b 0x179c2f280530805))) (q (q (w 0x2f062a1892a977f 0x2f0e09a83670691 0x15da5e2c0d90015 0xeec2734bc7889e) (w 0x2f2e5e284e89793 0x6025e6ca9b0d4d 0xac1874bcf80e6 0x25e60ff897897a3)) (q (w 0x2c4a475c8eb0fbd 0x24c5824b138996 0x21561bf8854960b 0xa581c0951605) (w 0x1b7c00146dd8dba 0x1b5e36b80028dbf 0x70a001c6d90005 0x1c2c0e146d98e0e)))))))) (q (q (q (q (q (q (q (w 0x70e38781c28e0f 0xe6a122c71f0489 0x1e9430f439b8ea6 0x1bde3e686f68c3f) (w 0x912377c7a70ddd 0x1e4437c42458f4e 0x1bee3a786fa8df3 0x1d72385c7c50f29)) (q (w 0x1f14389470f8f8a 0x1c263e387088e27 0x1b5a1cdc7c70735 0x1edc38346d78f6e) (w 0xe3d180028e0f 0x1d6236ec7870db9 0x1d0438e471f8f0e 0x1b7e3a086de8e3b))) (q (q (w 0x28aa329c4c10ca5 0x13c5224741800a 0x1d4e0cf8b4c8e9f 0x13d627d84f50e3d) (w 0x72a3acc3a50889 0xac005475d8cea 0x1e460908b868f0f 0xc3a3cac2ff12f9)) (q (w 0xd541c247a38046 0x16dc2dc89a68f4b 0x1c06d8b108b6f 0x1ca636e87288f4f) (w 0x2c8a3dbc3ef1719 0x130432f47c5897e 0x13420347c78cb2 0x25f622584450f9b)))) (q (q (q (w 0x60c07c80f30dbd 0x28ae1af86e0934f 0x128a522c1470015 0x82c2e94b2381c2) (w 0x2e1e36f8798969b 0x2f4e1c489090d1d 0x5525eac47f0cb5 0x4041844bd7800e)) (q (w 0xac44964bd98596 0x2f761e084ee97b7 0x14525efc74d0709 0xfa437449a19342) (w 0x26843534be18be2 0x1a8a4d0c3590242 0x1f2c28886470bb6 0x1e4432285148bb7))) (q (q (w 0x26443534be38d4e 0x2646331853906c2 0x17925f2c24d0c11 0xac44b44be796ee) (w 0x17dc38f87a092d3 0x16f2120c2410f43 0x2fa6384879b8f36 0x191a5c3cb870b15)) (q (w 0x21c0c84beb8b3e 0x2d745c2800a810f 0x14e44d04bed8a3e 0x1b7c3b083ac9343) (w 0x2fc608c852697df 0x2e425f3c3fb17cd 0x11fc2744bf38232 0x14e40908be297eb))))) (q (q (q (q (w 0x47c29c851497c7 0x1e9e07087a697ef 0x27b25fcc02509dd 0x7e42de4bfb834e) (w 0x15642ad83a283f3 0x156e1d0850c8ab3 0x13b427380db094d 0x17de3cf85f697fb)) (q (w 0x1e7e1da85c10b51 0x1e7a5ffc3b50b51 0x16345dd4c018b1a 0x30162c685e49807) (w 0x301e33b848f0cad 0x1962604c3b50b5d 0x3242454c0b8cf2 0x1a32064c4d509b6))) (q (q (w 0x2a0fcc68903f2 0x33c2434c0d81b6 0x1792067c6490c8e 0x2da607c5fb07ea) (w 0x4345ee4c118846 0x30561ea850c9827 0x41432d84ef098e 0x30664c18572982f)) (q (w 0x3bc26c4c1b8d4e 0x307e2008526983b 0x74a610c2e70395 0xee42d84c238e2a) (w 0xf5c2d543b983ca 0xda41a54c258b62 0x309e36e8c2286d3 0x2fea5cccb990ae5)))) (q (q (q (w 0x107c5df4bfb86aa 0x13b2614c58d180a 0x2a541a54c2b8782 0x156a616c34d152b) (w 0x26340bf455b873a 0x30c609e834a985f 0x37c2524c338452 0x3741844c358a4e)) (q (w 0x196c08c89be986f 0x14e41214c398a4a 0xe7c1e98bfc8487 0xe7c1da8bfc9877) (w 0x10162028526987b 0xc1a61fc2e9163d 0x846064c418592 0x311618883849887))) (q (q (w 0x153e2a7854b0745 0x17942f6842917c9 0x1c6638c821697cb 0x312611a8c478e0e) (w 0x13b2625c1091855 0x260c35443b7876e 0xd64627c575189b 0xac0f34c518a7e)) (q (w 0xb4a629c5ab0b52 0x3156187830d05c2 0x179262bc10703ca 0x140c1d14c598bf6) (w 0x17142d44c5b8a12 0x2ffe2e28bfe98bb 0x23b6262842511d9 0xe1261acc350a41)))))) (q (q (q (q (q (w 0x4ec2924c5f86ae 0x318e1ab838698c3 0x2a5b2c3f516c9 0x297c0054c65829a) (w 0x319e163830e94bf 0x2a634c2f10cfd 0x1bcc07f4c6b8092 0xd5c4f640ff8006)) (q (w 0x31b615d81ca8de7 0x2f7a637c49f0cbd 0x10842904bdf869e 0xe842854c718852) (w 0x10941d1450b873a 0x31d6075817698e7 0xd225f8c52b17e1 0xb0c32d4c778592))) (q (q (w 0x2c8c32c4c798cea 0x16345ff4b238cae 0x31ee002810e97ff 0x2f8a3acc3e70eb1) (w 0x6ac0c74be386b2 0x1d642884c7d811e 0x1d663b8899709aa 0x2f9c5f283a11869)) (q (w 0x32061dd85a898ff 0xe8a641c4bd1255 0xe641d64c8587e2 0x31436f8b630ec2) (w 0x144428a8017007a 0x1c8a01ec4d909aa 0x13b2149c2930e12 0x2a1ccc3bd1266)))) (q (q (q (w 0x1c8e0458709810a 0x277c3b1c76307d9 0x321e031816e9267 0x130626584c11255) (w 0x31fa644c9350895 0xbc41a44c7f87f6 0x32362a785269917 0x136426a80170759)) (q (w 0x1a2431186a2802f 0x120c01e4c8f8cc6 0xe7c1d78bfc807b 0x324e02584489923) (w 0x320a64ac3ff0bda 0xec42224c83898a 0x1f2c4838c8e992f 0x323e2b8878b0f1a))) (q (q (w 0x3266347862b0711 0x326e32482b10611 0x2fb262cc3f118b1 0xfec495852701be) (w 0x327648d857297db 0x1b823afc39b0ebd 0x1a2264fc28b051e 0x189431486a30f76)) (q (w 0x60a647c663191e 0x120c3ac4ca181f6 0x328e16b87248eb3 0x32960a6814f0015) (w 0x79a653c3e70891 0x1c7c3354ca98046 0x32ae20f8aea8cd7 0x13a2656c3ff0891))))) (q (q (q (q (w 0x195a657c49d020a 0x5342944cb18ce6 0xfc42224cb3893e 0x2a5e2328a96996b) (w 0x13a265bc46b15e1 0x1f342254cb9893a 0x63a3e6c3bb1356 0x32f62268cbb80a2)) (q (w 0xd3265fc3e70899 0x25dc1844cc1859a 0x2bf620f8afc9987 0x1e243b889970079) (w 0x1c9c15a403d8ae6 0x1c6636b8718856b 0x29aa662c4f90aed 0xefc2264a6b874a))) (q (q (w 0x332624a8524998f 0x3182665c1e51751 0xefc2d74c61893e 0x129a667c1e5199b) (w 0x36c5e44cd1897a 0x2d52669c3bb09da 0x24c266ac0df01ae 0x15da66bc5a907c2)) (q (w 0x1ddc3d747178e2e 0x31761d88c5c99b3 0xe8a66dc1fb03cd 0xecc2254cdd884e) (w 0x338624184d899bf 0x19f2671c48309a9 0x25b41a44ce58cc6 0x33a6080818c99cf)))) (q (q (q (w 0x33ae24c83af09cd 0x192676c73305f5 0xd8c0e54cef8082 0x33ce29f8c1a99e3) (w 0x19a67acc190d45 0x7b40e544238846 0x33e6090851499ef 0x1a0267dc58d1261)) (q (w 0x3032355c6ab1712 0x78c2c74b89804e 0x13b267ec22504f2 0x18d413b4cff877a) (w 0x185442e4d018bd6 0x14c43794d0390ce 0x341611385ea8de7 0x12dc16d80c301c9))) (q (q (w 0x56428a81f5047a 0x265c1c2838702b6 0x1e4c3c4874d0df6 0x12dc38840c386aa) (w 0x5640fa823d082a 0x14fc5bf40e582b6 0xd8429f89ec847b 0x12de112834c85b7)) (q (w 0x1bee298898b18c5 0x9e2388c58d0bd9 0x119c2034b7f8542 0xd643544d07889a) (w 0x13b425e89389a13 0x318a685caf7077a 0x8a41a648ef91de 0x343e04b84489a1b))))))) (q (q (q (q (q (q (w 0xdbc688c36b0395 0x48c09386de9a27 0xc641ad83849a2b 0xe1416e86a69a2f) (w 0xa0436c42dd86b6 0x2a4c6314d1984fe 0x178c13d4d1b86ae 0x144a68ec1e30b62)) (q (w 0xe8a68fc5751332 0x70a690c5550aa6 0x23f2691c27f0502 0xb8c1a648fd87e2) (w 0x336a693c34b1a4b 0x2d8266dc02304de 0x12f432b4d298a66 0x22413c4d2b898e))) (q (q (w 0x34be1ab873e9a5b 0x34c61ba83770395 0x9da699c2250695 0x16346954d358c6e) (w 0x34e633186889a6f 0x2a69dc29904ed 0x113269ec097013a 0x14c42b84d3f812e)) (q (w 0x350e01c8b629a83 0x2cca6a2c02b04f5 0x13145714d478c86 0x149c06f852095c7) (w 0x352e0ec85aa9a93 0x112a6a6c1af031d 0x26642884d4f813e 0x13526a9c5731aa3)))) (q (q (q (w 0xd1a6aac5191436 0x10842014d578586 0x356e2f68d598bce 0x7a6aec2cd0691) (w 0x81605b80bb040a 0x2dda6afc20103d5 0x19625bbcc050b1a 0x1a8a33ac2c30cea)) (q (w 0x9427646858d0a 0x76413a4d618322 0x33c61b28cf09ac7 0x35961a580dd068d) (w 0x5c40b9825300cd 0x94e08f818082e7 0x26bc6b3c3b10745 0x31ae06b8c6a9ad3))) (q (q (w 0x205a6b5c1cd04f5 0x22c2254d6d834a 0x15342924d6f877a 0x35ce1b088169ae3) (w 0x113447680490a45 0x11126bac3fd088a 0x2e242764d7788d6 0x2a043234d7989ce)) (q (w 0xe8c26285249503 0x40c0a281929af7 0x35fe54983869afb 0x93c6c0c2e306f9) (w 0x361666884ec9b07 0x14a429384bf18e5 0x361e15181bc98e7 0xb3a6c4c3571001))))) (q (q (q (q (w 0x362e32f865705ce 0x2c2452bca570895 0x363e12681ca9b1b 0x112a6c8c04f1519) (w 0x2bdc584870d8e1a 0xeec5214d93877a 0x28560818a149b2b 0x197a6cbc4990cbd)) (q (w 0xb9e24c865705ce 0x126417382cf0cbd 0x366e1118c2c9b33 0xc326bdc6f51af5) (w 0xf4c6394d9d83c2 0x27c0848d9287a7 0xeec02989669b27 0x32f26cfc44b0892))) (q (q (w 0x8040f34cbd812a 0xe1a6d0c5a90b62 0x13b26d1c3550346 0x36961de8af7097a) (w 0xa0c46484730fd5 0x281c19b4da7850a 0x36a62148608940f 0x2dd62f68b750bc9)) (q (w 0x16c26d5c1030319 0xf4c2244dad8776 0x5240c743d3889a 0x36c61da83a29b5f) (w 0x2b726d9c3bb1b41 0x31540f481c703fa 0x36d6159864a95bb 0x36de1f385ef0bd5)))) (q (q (q (w 0x192a6dcc42508f9 0xacc17b4dbb8f56 0x2b7c3868b549b7b 0x137c49c470d8776) (w 0xeec2d744df897a 0x5a60b480549b7f 0x37061f083d709d9 0x2b4a35bc6b718d1)) (q (w 0x2b4e27784e9004a 0x18226e1c3851001 0x942d84dc584aa 0xed46bd4dc78046) (w 0x13b26bdc4ef09d2 0x26bc1d14dc9876a 0x124426284e89b97 0x373e1418c629b9b))) (q (q (w 0x374600280090229 0x2b0c25284bf0a4d 0x329e2278ca69ba7 0xc3418381071789) (w 0x1eee3dd86a49bab 0x23126ebc4bf0949 0x36c32d41d183a2 0x2b061d98ac09bb3)) (q (w 0x29426edc5bf0b55 0x198c4614ddd8136 0x37861ea83c69bbf 0x29ea6f1c6610cf9) (w 0x17b202bc05700b2 0x1f7202cc5e70842 0x1f9a03ac07500fa 0x1d603a883900e2)))))) (q (q (q (q (q (w 0x136203ec1d110c5 0xd8441241d181f6 0x20dc0cf87e494f7 0x14c440a4de59116) (w 0x207a6f4c8071bcf 0x37ae4388839023a 0x179a6f6c53f0ae5 0x11843ec4def8bfa)) (q (w 0x37ce07d8b3c9be3 0x1642f38dc50695 0xf6c1ee869c9b8b 0x37de0a5834c9beb) (w 0x9d26fcc0990321 0xd2a594c2771652 0x35945944dfb828e 0x72c10c8dfd8696))) (q (q (w 0x147425f84a69bff 0x1eee3dd868a9c03 0x25da701c2190395 0x2ab2702c6590f8e) (w 0x198c4d04e078126 0x86c55649a18906 0x382614c827504f2 0x7a264ecc9d0d19)) (q (w 0x382e0c88a9d013e 0xf0a706c0e10a51 0x16342d84e0f984a 0x384e2c685aa9c23) (w 0x9d270ac2e9068d 0x9ea70bc20303fa 0xdc452a4d919b22 0x386e25f84a29c33)))) (q (q (q (w 0x2a3270ec0dd061d 0x179a70fc27b043a 0x388e10e8e218c02 0x389610c8abb0695) (w 0x228a70ac2e11c29 0x20c2713c45708c2 0x21da714c5310a66 0xc740e54e2b93ea)) (q (w 0x38be170830e9c5b 0x36aa718ce1f0395 0x127456a4e338262 0x36ae0a18daa9c6b) (w 0x38de187834304f5 0x64a71cc36f0395 0x35f271dc1090132 0x38ec005849b14ba))) (q (q (w 0x297611282230296 0x6f26bec6631939 0x77c1874e3d96b6 0x39060ef827a9c7f) (w 0xd2a721c53116c1 0x5dc0de41898312 0x38b61908e2c9c8b 0x38a4411853f1185)) (q (w 0x2b1656288a49c53 0x51c0c7804b0695 0x39266958bba9c8f 0x245e0c789170691) (w 0x3382725c20314dd 0x391c48b47758eea 0x391e0268ada922f 0x356a58fca6d163d))))) (q (q (q (q (w 0x8942f64d5b844a 0x2f563308bd49c9b 0x296a727ce170395 0x2922559c0091566) (w 0x37c32d4a499c52 0x2e040874e519aba 0x78c13c4e5389d2 0x9ca72bcdc71cab)) (q (w 0xa740eb82738112 0x8401382789cb3 0x397614c81ca9cb7 0x7844204e5f853e) (w 0x398630b86130ff6 0x149a731c21d1bdd 0x1792732c401027e 0x11ea733c5e700a6))) (q (q (w 0x11542ba447b8742 0x9e402582309cd3 0x7f40e28e171cd7 0x1440a84e6d8406) (w 0xfa61f485169cdf 0x149223bc4770745 0xf842e94e718282 0x1a6e34d820b1ce7)) (q (w 0x244273ac5311079 0x16aa73bc3e107aa 0x174c6294e798b8e 0x39f60e2821d1cf7) (w 0x39fe1e180070945 0xc32740c4010015 0xe842014e838d2e 0x17ec2e083a29d0b)))) (q (q (q (w 0x3a2654b8a509d0f 0x1122745c05102ad 0x2442244e8d87f6 0x13e44044e8f88e2) (w 0x33a2749c8131d23 0x201270ec1011c3a 0x4140054e959d26 0x139c1eb8b8a9d2f)) (q (w 0x3a6e02582749d33 0xc3418380d905a5 0x367e04b8d9e9d3b 0x193274dce9b04f1) (w 0x33662418ce119b2 0x3a7e103820104f1 0x2d74027863f04ed 0xe7420388f09d43))) (q (q (w 0x40416383089d47 0xd2c1118bc49d4b 0x14945244ea78692 0x1c743b24ea98a56) (w 0x1f740d4883e8e3b 0x1324286476592ae 0xd540d389a492af 0x14162828ae29d57)) (q (w 0x380235bc4cb0d6d 0x11c2114ae381be 0x1d963b28de48847 0x34ea2bec57d1605) (w 0x43471f4b03843a 0x30ee1ed8c3a9bcb 0x367a62bc00718ad 0x69c16d4d9f800a))))))))) (q (q (q (q (q (q (q (q (w 0x2ace0a28ab285b7 0x45a3dbc39d0f6d 0x3242089c113000e 0xb3472841178a12) (w 0x32460048d9a8a13 0x30a6c6c09f1b19 0x1bb403f40c38242 0x1f1c566407f8dae)) (q (w 0x1bb60108bf88daf 0x3a3a566c1df18a9 0xd845314bf987f6 0x380601381909b37) (w 0x2e9a71fc52b0a49 0x72a5d3c9110b1a 0x145eb4e519d3e 0x3ab61fd83d297af))) (q (q (w 0x3abe01585a51abd 0x3ac645484570fe9 0x3ace3ed8457103d 0xeae45483ab11ad) (w 0x13b275ac2e30611 0xc7c5c94eb7878a 0x3ae60988ce89727 0x3aee08082cb061d)) (q (w 0x3634751cea3078d 0x3afe02989429d7b 0x11241d283e71aa9 0x3b0e0278b289d83) (w 0x3b162d58c250ba5 0x2b9a763c133031d 0x19542c84ae78126 0x3b2e2278bec9d93)))) (q (q (q (w 0x2a766c09b1581 0x2272767cdd503be 0x2a22cc7eb08b2 0x2745444ed1812e) (w 0x3b561ac873e9da7 0x3b5e2f380590c11 0x30da707ce0f0b61 0xffc4a14c378202)) (q (w 0x30dc4ff4ed9800a 0xf4a61bcecf0daa 0x33844564edb87fa 0x19744084edd9172) (w 0x3b7e09981bc8cbb 0x28a770c0d702a5 0x3b8e13c8e9b0042 0x9d2772c0d7021d))) (q (q (w 0x10843034ee7843a 0x3bae74d800a9dd3 0x2e2776c3e3005d 0x1240514eef8122) (w 0x3bce09c800a9de3 0x2bd277ac2c91c09 0xa40884ef78aaa 0x239433188e09df3)) (q (w 0x3bee331886a91c3 0x35941a5805102a5 0x3bfe6e3800a9dfb 0x38360a68e0d0691) (w 0x37f2663c09d198d 0x126432b4f01844a 0x3c1624c8b809e07 0x9da783c3ff0bd9))))) (q (q (q (q (w 0xdbc6364f09854a 0xd12785c34d0696 0x9ea1a2c36b0576 0xa41864f0d8112) (w 0x310401383089e1f 0x31b41844f118592 0x31aa789c02703b6 0xf545754c6b8042)) (q (w 0x3a5a575c4e909de 0xe945634e979bca 0x8c010830c958f 0x111e1d984469e2b) (w 0x3c5e16482bb0cfd 0x3c661a680491575 0xd1a1a2c13d0689 0x9442f34f199e32))) (q (q (w 0x4141844f1b9dae 0x3c7e0f083069e3b 0x1a9a790c47f1c7d 0x1cfa5eac51517aa) (w 0xa6c6b14f239306 0x3c9e0a68b289e4b 0x3672794c2251e49 0xacc17c4f2b8216)) (q (w 0x393e70a8e4e9e5b 0x2d9a797c36d0691 0x14c56d4c8b9916 0x334c0054f31809e) (w 0x3cce365880e99a7 0x284a79ac6c11029 0x3592509c6110c1e 0xaf41834f378432)))) (q (q (q (w 0x186c30b88ce9e73 0x3cf608e88229e77 0x3cf279fc0fb0ff9 0x3ec4024f3d8256) (w 0x6960d287d89e83 0x3d0e090812b102d 0x1ff27a2c11f1035 0x185c4064f419e82)) (q (w 0x1bd457585249e8f 0xf844d84f498932 0xff474c4f4b87ae 0x196c2d080d90016) (w 0x132c3e28f051362 0x2b6c7a583a31956 0x126429286f51e92 0x3d2e07d82fa9d33))) (q (q (w 0x8a42f68ec90699 0x302a764cac3029e 0x8847104f4d8586 0xd342f18b309c43) (w 0x3d3e0a68cb3093e 0x3d4677a869316cd 0x25da7a9c22112b1 0x2ba44a44f55898e)) (q (w 0x6327abc4990dda 0x3d6e0c78f598042 0x3c6a7aec285070d 0xc327afc5e70c6a) (w 0xec10b4f619e26 0xc227b1c335066e 0x37627b2c2cb1bb2 0x120c6da4dd9978a)))))) (q (q (q (q (q (w 0x2b2414388909b6b 0x187430b88a0850f 0x3d9e164865a9593 0x3847b4c0d909d1) (w 0x2bee0e48afa9ed7 0x1fea7b6c52b02e9 0x75c13c4f6f957a 0x3dce29d871e9ee3)) (q (w 0xcb2515c35b1455 0x245c0c64f759c2a 0xa5c14e81ca922f 0x14f429d875a9eef) (w 0x3dee20085ec9ef3 0x1b5c5c48229168d 0xb2459889511882 0x2dca4a8cef516ce))) (q (q (w 0x14f47b94b7389fe 0x3df63218e9c9ee7 0x3baa5d4c1e31751 0x3bae6ce81e11cb6) (w 0xd227bfc5c31a95 0xc1a7c0c1390582 0x3bae7758d9d01b2 0x78476282070416)) (q (w 0x540e94f838eaa 0x16ac74f8ec49f0b 0x1a1634285709f0f 0xb3a78cc2231e31) (w 0x89c4f24f89838e 0x3e2e24f8ab893cb 0x63a7c6c08b14a1 0x2240054f8f811a)))) (q (q (q (w 0x3e4e11382769f23 0x2bec1184f95954a 0x321e64381ca9f2f 0x9da7ccc5310ae9) (w 0x3e761138f9b812e 0x383a7cfcd1d0899 0x1b7c7bc4fa19b8e 0xd244f58a989f47)) (q (w 0x3b262008ec893d7 0x9e27d2c09d1519 0x3ea604e8fa783be 0x2c527d3cf151f4d) (w 0xff45c44fab8266 0x3ebe1fd8b849f5b 0x2147d8c3fd0891 0xe3c1ca8dfc9f67))) (q (q (w 0x3ede2f185289f6b 0x39e27dcc1270da5 0x3eee2c68e7983b2 0x17aa2fbc7070bed) (w 0x3ef62fd870787e2 0x17aa243c4870c99 0x72a7dfc5fb07ea 0x1f1c2514fc1853e)) (q (w 0x28645ea4fc38cbe 0x1ac13c4bd58f96 0x3f1e23187b69f8b 0x25ca7ccc4611f31) (w 0x3dc3694fc9839a 0x3c1e687509f97 0x105401984bb0182 0x5fc2b985750d4e))))) (q (q (q (q (w 0x1f240ad81590302 0x1cd437c86e50f1e 0x47429f83370e7a 0x14c4617403386b2) (w 0x8c6af40c18256 0x1056258866e82b3 0x22ba25dc7130db1 0x1e642c5466f8c26)) (q (w 0x1d0c39a8abe8df3 0x23c46dc84488e27 0x36e639b8abe9abf 0x1b647dcc1231f71) (w 0x3f2e0788fca9f9b 0x162a7e7c5310d4d 0x10543264fd18e16 0x1c2c3da858b0c92))) (q (q (w 0x192220ac6d90dc2 0x1e5c0e1858b0cca 0x14c40958bd49fa7 0x3f5e70283089fab) (w 0xf4a7ecc58d1c1d 0x3f6e2f68aa5009e 0x3f5609589bf1fa9 0x17aa7eec21d0bd5)) (q (w 0x11da7efc24704a2 0x32c651447588ea 0x1e7223bc339066a 0x3bc47c4fe19ee6) (w 0x18e03180ba9fc7 0xcda775c1e11dd5 0x23cc39a88f912d2 0x25a609583870e86)))) (q (q (q (w 0x302a5d0c20b1741 0x12d43364fe5857e 0xc1a336c68b0d1e 0x17da7f3c2e305d2) (w 0x75474e45f7847e 0x3fae077830c9fd3 0x20b641686631061 0x29062da8a41119d)) (q (w 0xae27f6c4831515 0x14c446042b98e52 0x1a84346472991d2 0x2a9a350c7b9070a) (w 0x88c6184aa78506 0x13e422b88a69863 0xdf27f7c5730aea 0x3fc61a4834d0492))) (q (q (w 0x348c38f84130d51 0x27413c4d238626 0x3fd613c87fa9fe7 0x9f403581cd04ba) (w 0x32e06582b884bb 0xe2215cc09d1ca9 0x2db45c84e55851a 0x25c55e4b6d81f6)) (q (w 0x3fe603887849fef 0x207a301c6030bd5 0x1dc40e84ffb86c2 0x3c361128f0c9ffb) (w 0x1dea20dc41b1941 0xe9e1d384f708a6 0x9ea7ffc2bb06f9 0xa0c7fc5001813a))))))) (q (q (q (q (q (q (w 0x400e30e889c9ff3 0x1fca802c60b117d 0x3fbe7f7857309f2 0x401e30a860b1145) (w 0x3ace4178eb31989 0x14fc4748eb11989 0x1fc2759cfef1d66 0x115671387e708aa)) (q (w 0x389e30e861b113d 0x9da7f7c5c70b5d 0x402e10c9009852e 0x2002806ca910ff9) (w 0x3d043fc500f9522 0x404e30a880ca023 0x75413c50159006 0x17fc3835017853a))) (q (q (w 0x21142fc88428e0f 0x228a80cc6110c2e 0x1f8280dc61d0c22 0xa0c80ec7f3062e) (w 0x17aa80fc387070a 0x14c43f450218802 0x39d442550238fea 0x20ac1b088e49ceb)) (q (w 0x409e0248152a04b 0x40a6734898912b5 0x1ff2815c70504a5 0xe1a20dc4f10836) (w 0x1cdc3a1833904b6 0x3a72816c6ff11e6 0x99468d4e9d83ba 0x4ac81687bd04c2)))) (q (q (q (w 0x3ec4304d1b86ae 0x104c120502f9156 0x3d2a120c6a30d4e 0xaa40315031937a) (w 0x684818838880c7 0x1c0412f872e8553 0x1400381528e5f 0xe144ad9024a067)) (q (w 0x72c6368f2e92b7 0x40d65158f78a04b 0x55e002800702ad 0x40de428858d10a5) (w 0x3de281cc12b10b1 0x169c2c7503b9a2a 0xc5c27c868ea07b 0x41061618348a07f))) (q (q (w 0x229445384f91a71 0x217418b88a69a73 0xacc241864ca087 0x237c29888bca08b) (w 0x4b409786dca08f 0x41260cd881c825b 0x14625a2c5331689 0x1e0a1f5c12907d6)) (q (w 0x2d165a2819b2056 0x412e299898d04a5 0x41360cd819f0fb5 0x413e44187bd1095) (w 0x35b68268d6d0fb9 0x2092826c19b169d 0x6844005051832e 0x41560d087f8a0a7))))) (q (q (q (q (w 0x415e3fc819b0fed 0x1f6282cc611101d 0x416e2ba880308ae 0x1fda82ec61d1005) (w 0x93460241a5834a 0x14fc417505f8e22 0x207c29f88a8a0c3 0x15cc2988eb0a0c7)) (q (w 0x101c22350658aee 0x416e6f3905a888f 0x1fe2830d06111d1 0x203a833c7d9033e) (w 0x41ae40190698c1e 0x3aa836c1350695 0x13360b78175099a 0x6de0db82a7072d))) (q (q (w 0xa9e67089c711f1 0x2542837caa51db1 0x8458b49518b1a 0x234c298803ca0e3) (w 0x2f92839c8bb11ae 0x41d629385290caa 0x1a0283bc4c112ed 0x416c40344c18982)) (q (w 0x413e82788c2a0f3 0x230a0dbc377036d 0x13b21bbc8830256 0x4fc291507b99ae) (w 0x41ee1dd907aa0fb 0x26aa83fc92f0895 0x24bc5e48c3d1f5a 0xeec6408cd71262)))) (q (q (q (w 0x71c74e49319d8a 0x3a7652685ea987b 0x17b27d6c3bb09d9 0x305427750818452) (w 0xeec49c4c1589d2 0xa42718b1ca107 0x421e3669058a10b 0x238a844c2410ae9)) (q (w 0x95c429508b8c22 0x423e366880ea11b 0x7a2848c61b1015 0x182c84750938056) (w 0x23e44115095901a 0x81c2d55097969e 0x2a5c224509983ba 0x186c30e9072a137))) (q (q (w 0x2b2e56588bea13b 0x427e227844b08a9 0x21424ebc13313ad 0x25465650a184ae) (w 0x33e2852c00b2147 0x36ba853c7911336 0x7946ea4daf8102 0x20465d4dd58016)) (q (w 0x42a608380869977 0x1c32855c60f1005 0x126437650ad812a 0x2c0a28ce8a15f) (w 0x2ec1ef802ea163 0x1e2483c402f816a 0xf7e04a81928177 0xa1a106c20d1dd9)))))) (q (q (q (q (q (w 0xdac7c0428784ae 0x3e060d58faa9ddb 0x322a47dc0d911f5 0xb347a74c8b8576) (w 0x37660038dd89e9f 0x3fe275ac2e91d69 0x66c0194fab833a 0x3fe62c686568067)) (q (w 0x3a82859c1ad16d1 0x69c11e4ea1812e 0x412e0cd904a847b 0x11ea69ccd391151) (w 0xe84202447b873e 0x101652d84a5097e 0x129637680251b09 0x36163f485330fb5))) (q (q (w 0x176a694c1211a51 0x20522edca190f56 0xb2c73750b58cc6 0x42de32f85250a42) (w 0x1fe285cc1071539 0x1b3c4044b5396a6 0x42f612a8ed6a177 0x42fe41381211175)) (q (w 0x27da860c29b0ff5 0x78476249f783aa 0x21cc27c8876a187 0x43164d0882490e7) (w 0x1f7c46886191145 0xad600182b48fbf 0x1fea863d0c30ff5 0x184c46b50c99dd6)))) (q (q (q (w 0x398442150cb91be 0x236c30988d29cc3 0x19be33788b091b7 0x22c646286191139) (w 0x20b2866c6191151 0x433e35486a50a7e 0x200c868c6191015 0x1cc30c87eca1a7)) (q (w 0x435e30c8802a1ab 0x35b43f59051107d 0x414604b8ed89adb 0x22da86cc9db0ff5) (w 0x203245bc8cd09f2 0x437640790db8c16 0x437e43d861310f1 0x438641386131051))) (q (q (w 0x438e45d86131179 0x22ea872c0710fdd 0x71c7f450e78a62 0x43a62988c8e9fd3) (w 0x36b483d82011261 0x126429049319902 0x43ae08e8336a0f7 0xa6c77550ed86b2)) (q (w 0x13c45fa50ef8642 0x3b5629c8ed497eb 0x126485b87c51775 0x43c630a889ea16f) (w 0x9d2866d0cd11ad 0x405c0e54e6b9cd6 0x43d6295892aa1e7 0x13e446450f788fe))))) (q (q (q (q (w 0x2202459c8e31166 0x3cf441e487390e6 0xb1c78e50f99e86 0x43f684387faa1f7) (w 0x3ed287fc19f0ac5 0xe541c98fa70eae 0xe4418e8dfea203 0xd1a6ffc38b0642)) (q (w 0xa6c636830704d6 0x27ac184429b852a 0xe5c7d39101058e 0x2f14186429b8536) (w 0x3e9c0ea8e9b060e 0x37fc14d838d19e2 0x3a74656429ba1fa 0x3e743ef438d87fe))) (q (q (w 0x14c13b49eb9482 0x3a7636689029bff 0x3c727d3c1d51d35 0x2ca472351018596) (w 0x3e4a723cf3104ee 0x182c46e4f938106 0x209c306882aa207 0x2c4f2906aa20b)) (q (w 0x3644ed82bf0b26 0x3e0c1838eeb1b3a 0x3a7436690fd03c2 0x1c5c30788e0a20f) (w 0x442e30788e2a213 0x1e344838d392212 0x15dc2d9892f0892 0x20145138d1d213e)))) (q (q (q (w 0x43401490671d2a 0x1b0c8838c571e2a 0xa84877829b0d9e 0x36744ed82bf0b26) (w 0x7847c183071dd6 0xa6e74e86cd21fa 0x2c78a80291f3d 0x2324307889d13ca)) (q (w 0x276c15f85930536 0xc1c7c18eeb01b2 0x1b3474e81e11b3a 0x305a14dd0fd0d9e) (w 0x305e24e8caf0596 0x32724f8c10513e1 0x5bc33090571d52 0x36c06b80d11bb2))) (q (q (w 0x305c70e830f1d2a 0xc4436786c30596 0x92c74d838b0726 0x9d4716821d0b26) (w 0x3a74861839103c2 0x1b3414d832121fa 0x304c74a891c8497 0x115451386550b66)) (q (w 0x274012830f20ce 0x2c72d80890132 0x3a6c18886cf0496 0x38b410e859304f2) (w 0x430c1c881e104ea 0xa6c19090fd1d3a 0x24a2125c8130d9a 0xe2e367824b0d9a)))))))) (q (q (q (q (q (q (q (w 0x8741c9c60b118d 0x72c1c581e104ea 0xe44190824b1192 0x1b3c87e829b063a) (w 0x415441b424b8d9a 0x322c36b429ba0a6 0xb245b7858f063b 0xb245878b168643)) (q (w 0xc2c0e381e88717 0x6921c8d0770982 0x130675c8191011a 0x247616381051621) (w 0x17ac22482511499 0x89c1ff809704ee 0x34e61fd8d48961f 0x30662988c191f9d))) (q (q (w 0x38761fd8be51a91 0x38b618780e118a9 0x323274ec0851db1 0xdc48125077827e) (w 0x14cc3ba509f8696 0x441e1258800a1df 0x4092884c08d0379 0x372a812d09f043e)) (q (w 0x4d448b4dcb875e 0x51c09e8816922f 0x11fc2958b98a13f 0x32b25ccc5290a4e) (w 0xfec5ba510d810a 0x13e42748804a21f 0x412441b511189e2 0x2a6456b9110a093)))) (q (q (q (w 0x1454258893295af 0x3c1c3ef44b18a2e 0x23e440349339482 0x3c1e07787f90ffe) (w 0x196a889c2271ef5 0xb1c1a65115891e 0x2f1a88cc225222f 0xe944cb844b0f12)) (q (w 0x250c1f38d550a32 0x1d344838c98978f 0x2f4a64cc7930f1a 0x32642bb862d0c52) (w 0x69c0d088168c53 0x68441c4bd3a092 0x6844204c99910a 0xdcc52f4d55911a))) (q (q (w 0x4cc0d387f6a093 0x447614d911b9002 0x65400580d70981 0x3bcc5e944c1a23a) (w 0x447e08089fea23b 0xcb2637c2cb18dd 0xc3c07181d505d6 0x414165849d2202)) (q (w 0x4486309888e85d7 0x3ada891cf3b0ff5 0x3ade253839f097a 0xd341a58def1ffd) (w 0x22327ffc2291552 0x389c3fd5121a242 0x40944c888dea24b 0x228451e8ff704fa))))) (q (q (q (q (w 0x202c11186130c32 0x448c46d90e12242 0x1644481824b1ffe 0x324e0298c929fff) (w 0x3972893c0831e11 0x22847fbca3d1fee 0x44a611186130c32 0x233c30a8ff7113d)) (q (w 0x448c11183452252 0x44921a2cfff1206 0x17b41ff8f5f04ee 0xd141148aa9154a) (w 0xc821a2c9030b22 0x201c48183450d7e 0x3fde48e800a868b 0xf48248533104d))) (q (q (w 0x22bc46984f920e6 0x3fdc30d861d0c2e 0x64a7ffc3450ff6 0x2a824c18d2212) (w 0x167c4675073a232 0x1f5c2ed8ce30c8e 0x15cc3c4878b0ee2 0x236c29886630906)) (q (w 0x19ba884c66f2196 0x442635f910909f2 0x3ffc1a2890320e6 0x35f62988d7ca253) (w 0x297a895d0cb11b6 0x4222896c385069e 0x236c29886630bb6 0x1d2c3e5878f2196)))) (q (q (q (w 0x11fc890912d0e8a 0x13c427e84ff09d2 0xc4408286212256 0x44a400586bf21f6) (w 0x240c1258fff20e6 0x1afc18e45db868a 0xb241a682250b1e 0x13e460c8814863b)) (q (w 0x2c6ec88050cc2 0xc741c58ff70d7e 0x176c1648349069e 0xc7640383451206) (w 0x227a1a2c10b1e0d 0x164430d861d20de 0x3adc56a438b8ff6 0x42c68d88408bb7))) (q (q (w 0x1fec35f8add11ae 0x2b5630d888d10f2 0x92c3fd91230716 0xe2e481831d0012) (w 0x3ade40686131015 0x17a272ac31b1ca9 0xffc04b84491a6a 0x43540c145e9844e)) (q (w 0x28b43c988030e0a 0x17a48694d35a0ca 0x240c2c8838b1d6e 0x3c1e35f88148717) (w 0x1fec7ffc61b10f1 0x96c1408476a0cb 0xd5c631838504fe 0x1e4c446874d0dce)))))) (q (q (q (q (q (w 0x9fe29885730c36 0x346c420809512e1 0x186c30e888d113e 0xbd413f84f9100a) (w 0x419412587fb0c86 0x1afc40a831d0716 0x18dc2f542819206 0x89c1ff8f9d1a1e)) (q (w 0x11de14f8fa68717 0x3e561138f5f1f29 0x3adc140838b21a5 0x13e484e42819206) (w 0x3e9e1ab8c189f3b 0x234c832c8d70cc6 0x1fec30d888d10f2 0x4143d39110a0df))) (q (q (w 0x3e74402906f0016 0xc743fd82810d7e 0x240c89185d50496 0x21e413f88d6a0df) (w 0x13e43fd82f50c36 0x92c40286430d7e 0x305c837831d1206 0xa042b4906f0016)) (q (w 0x305e884890284ff 0x241c671859b0d11 0x15cc3c4878d0ee2 0x21fc44186630a62) (w 0x2212837c4f910f2 0x3e9e4548ac51f4e 0x4ac3eb8a7d0c8d 0x42762b98b610f12)))) (q (q (q (w 0x14642bb83e71705 0x1bfc4798a190f12 0x4ac5e3806b0f7a 0xe942cf909d1cea) (w 0x1ac5e3459f8906 0x14c473a904f0256 0x1dc438287890ae6 0x447c2cf8ce30ef2)) (q (w 0x13e400586191f4e 0x120c140827f20de 0x167e18e824b100a 0x13e42cf90651119) (w 0xc74125880520de 0x1aa42078d428b3f 0x23e407c87bd1766 0x211c38289970f96))) (q (q (w 0x447c3c987890f16 0x14c41ab88a50ae6 0x224c46988e70c32 0x2c05f906f0b3e) (w 0x201460b85d509f2 0x92c18e828104fe 0x326a2cfc9030d7e 0x1a2434685970622)) (q (w 0x1e243c687d7120e 0x14c433185730b2f 0x21e443f8883114b 0x3c01c80fe9707) (w 0x29f48278bb311f2 0x3e9c88f85970cc6 0x2fc26882f50c32 0x265c3c98705020a))))) (q (q (q (q (w 0x235a07fc5730f12 0x1f2c07f888d1a5e 0x4145c185730f16 0x1afc408824b1bce) (w 0x9fc2cf89030016 0x298a07fc31d0502 0x2054298866306ae 0x204412583111002)) (q (w 0x38478e87ff0d7e 0x2c08280ff2222 0x240c140831d0b3e 0x1ac1f3894281ff) (w 0x1c144cb87bd1766 0x447c3c98789106e 0x186429888850ae6 0x3d922cbc88d112e))) (q (q (w 0x1e4c330874d188a 0x14c41ab85731832 0x1ffc0058597102a 0x3fc35f831d0502) (w 0xc76125827f1206 0xc72175c2eb0015 0x3fc175880509f2 0x3fe125828104fe)) (q (w 0x9fe14f81d504e9 0x374a07fc0ff100d 0x374a140c0530012 0x4464839831d8802) (w 0x3b248398ff68b2f 0x2f1e0b581bc8b3f 0x11dc7128c6d0699 0x374c60bc04d00a6)))) (q (q (q (w 0x24b46724c458012 0x2c46d82c701b6 0x24dc1a791070a4a 0x198c46d492d81fe) (w 0xd3c496852b1836 0x448c62290cb126e 0xd2a496c0ff1206 0xc72140ca5f0502)) (q (w 0x1e9c292431d8012 0x31163318c1b0a56 0x2c622861b11a5 0x186c46b4c458ff6) (w 0xd3c18e8c451937 0x24b42cb87fb0502 0x38940e5428181fe 0x165e3318c1a863b))) (q (q (w 0x2a496c8db2196 0x1494293849b182e 0x24dc1a7892d0a56 0xa0407f89032246) (w 0xa0607f82810b3e 0x14ac46d86630f51 0x134294852708fe 0xd3415882bb063a)) (q (w 0x2c86584770446 0x24dc1a7866f13e2 0x13c407f89032246 0x22ba2cfc28109f2) (w 0x3fda3d4c4f90c36 0x167c3fd87a91d92 0x3dea140c0ff0502 0x167c1409073044a))))))) (q (q (q (q (q (q (w 0x240c35f80ff0b22 0x167e84887fa8503 0x20144f88e810a51 0x33d23d4c4f109f2) (w 0x179429385ef0a56 0x21e430c8870925b 0x162c54081f8982f 0xf247b987970f3a)) (q (w 0x435c00584950746 0x165c331862108fe 0x165c71f8c1706ae 0x10041fd8c1706ae) (w 0x303c2ea8663125a 0x200475b85911022 0x9c406d8e2c83f3 0xf4c29485ed0016))) (q (q (w 0x186445483fb0bd2 0x164475b81f911ae 0x11242468a9683f3 0x3845cd479d9286) (w 0x228404b879c925b 0x167a3cec6130c32 0x240c07f828103f2 0x444c75b41f98496)) (q (w 0x13e440289f10016 0x3fc2cf81f909e2 0x1e9c56e41f98b22 0x240c35f81f88503) (w 0xc86190800a83f3 0x1e9e3fd8e811e75 0xafc3b88c1d1fad 0xa6463181cb0e86)))) (q (q (q (w 0x163c89090cb04fa 0xff42008277182e 0x201423b804d00a6 0x201427c87a70016) (w 0x11fc24f84990642 0x240c12585250a4e 0x3d9a3d3c0ff03f2 0xc841a4849f1626)) (q (w 0xa0c3f64a818592 0x2c27c8e9d13da 0x14a456d849f100a 0x235c44f835707f6) (w 0x187479d888d10f2 0x14ac12587fb0c36 0x3fc0fc87a71502 0x196c26589769737))) (q (q (w 0x318a60ec2cb17b2 0x305c89090cb04fa 0x14c1fe840104ee 0x10e444f4c45809a) (w 0x136c51c4cf58b36 0x3bc0c18cf505d6 0x25dc1fd83090ff2 0x1984265858f0d12)) (q (w 0xb2c60e865b0cbe 0x1dc44838c450016 0x1e243c6874d0e0a 0x14ac54085730f26) (w 0xbae07f85290496 0x3fc17587a91d6d 0x1ea687888ce85d7 0x3624354479d8f3a))))) (q (q (q (q (w 0x1e7411385eb0bde 0xe9469f8c170756 0x1e2c3b887cb09aa 0x201427c85730f12) (w 0x127c24c851b0016 0x2a045cd82eb08fe 0x240c12587a70a56 0x240c35f80ff03f2)) (q (w 0x7e654b844481ff 0xbae865836121c1 0x176c1a288f30175 0x225c29f881c8177) (w 0xeae2278b5c868b 0x432c89082db21c1 0x3cec3fd8b2904fa 0x1e76004804f027e))) (q (q (w 0x17b4277844304ed 0x356c06b80df1ebe 0x2a7c7fb800b044a 0x234c01e88ae8f4f) (w 0x233e30d861d1176 0xd3c28b90cf1185 0x179c6b283e70bde 0x233c3fd82250bda)) (q (w 0x1e243c589970f96 0x2c09c8e290ae6 0x164454f85d50232 0x23cc0358252919f) (w 0x9f4121822504ee 0x186c4c8883b0ff6 0x22bc45a88210286 0x22ac0058995110e)))) (q (q (q (w 0x233c45b84f909fe 0x2a7c2b4824b0f4e 0x319407f85911d6e 0x3adc2c880ff153e) (w 0x223437988d68487 0x9f48378fa70c32 0x3b647ce87fb04ee 0x1242ea8805100e)) (q (w 0x90c07f8eb7009e 0x2b543fd47a78496 0x90c4818009100e 0x201a410c7a70496) (w 0x176c077810b1a6a 0x1e9c41091270bd2 0x3adc481804f0012 0x2ea2edc0ff0b22))) (q (q (w 0x20142cf91270bd2 0x2402785db09f2 0x240c75b859101fe 0x8d439240bb8486) (w 0xe1419b83390636 0x19a43c9874d0dce 0x14c460c85730b2e 0x225a2edc6f306ae)) (q (w 0x17a64468893114a 0x205417a85db1705 0x35c05f81190bd2 0x92c12180bb0016) (w 0x2ec56b880701fe 0xd642cb40bb81fe 0x225c40e83450bb7 0x33ca2f4c86f1126)))))) (q (q (q (q (q (w 0x43d460d47a786c2 0x206c30c8a31103e 0xce23d3c7a7104e 0xcc3738725046a) (w 0x211c43f87930636 0xd846f682db047a 0x1e9c41686690cc6 0x15cc48583388f4f)) (q (w 0x24ac2f6852b0422 0x186451888a907f6 0x17a43d388d71106 0x2fc06f81450276) (w 0x164454f81190016 0x20144f8800a8bd3 0x2a7c2f484f109f2 0xbd475b82430176))) (q (q (w 0x2ee2c880ff0496 0x1ea430986191141 0x210430988428487 0x14402489428bd3) (w 0x240c35f80ba8f4f 0x2d1c35f86d68177 0x2d9c06f800b009e 0x3fc48182c91662)) (q (w 0x1bea3d4c58f0176 0x437c89082430756 0x9dc13e881521c6 0x3fc0058049009e) (w 0x1ea448191230d7e 0x37c32f43ab8496 0x3fc1d587a981ba 0x2a1d5c58f0176)))) (q (q (q (w 0x201435f84f90f3a 0x240c12580ff0756 0x4fc35f90b68f3b 0x12644db8b310016) (w 0xeac3d489030f3a 0xeae07f80bb0b1e 0x144024804f1a01 0x17ac21f84028f3b)) (q (w 0x17f410e82770c82 0xe840e585d10532 0xbb44bb81d5073e 0x37c184830f0cb6) (w 0x1e7400580dd01ae 0x240c07f859f0d7e 0x389a410c0bb0756 0x18cc746482d9db2))) (q (q (w 0x159c1cf84c51716 0x17ec41684990a42 0x13c09f85eb0bf2 0x1fec00580510092) (w 0xeac48180ff0ad2 0x389a2fcc8210176 0x196c35f87fb0722 0x17e406e80d701be)) (q (w 0x2ec1d580ff1206 0x113c32043919042 0xa642fe891f0bf3 0x7541cf81cb0ba2) (w 0x198418882ed12ee 0x196c184830f2222 0x2c06e80d701be 0xeac1c886bf0f3a))))) (q (q (q (q (w 0x2ee48180ff0176 0x2c5407fc1a90fb1 0x33a400581951002 0x2ec125829b032a) (w 0x2c06e8b108723 0x2ec125911b0daa 0x4f488e43ab8722 0xeac14d482197a6)) (q (w 0x44321d5c0bb0496 0x1f142ae482d88e6 0x211e0488f089077 0x92c1c884c10535) (w 0x204c05dc3ab0176 0xeae2398fb28723 0x130639b83571fa9 0x1cf41c28bdb066d))) (q (q (w 0x6bc0c8487f8e96 0xfec6398b2a9127 0x22ae1748304914b 0x2a845ba83bf0b21) (w 0x3c4245ac00507f6 0x77c7d248cf9dea 0x36942538af691a7 0x1c252490b800e)) (q (w 0x16bc34d830a894b 0xf7a185cdad0caa 0x88c1a64a398292 0x2b5613d87fa9503) (w 0x112a33bc6772229 0x53c6e94ad7809a 0xfdc2904af78012 0x2c5613b87fa87ef)))) (q (q (q (w 0x279a5c1cd6b0ff5 0x108461a4b9b8292 0x2d7429344218742 0x126c55c4bdb87fa) (w 0xfde1fb8b3a986b 0x30f259dc48d1369 0x29643234ba19742 0x311611287fa987b)) (q (w 0x2bd2674c119157d 0xc5c3fe4cf387de 0x2bde1fe8af699eb 0x1efe55f87bf0c99) (w 0x2f72680c3f115e9 0xefc0054bdd81de 0x34d60778b549a5f 0x1f145dd8afd17c9))) (q (q (w 0x350e0d187d895fb 0x3d6a043c109010d 0x2a6c4c00b02aa 0x40c65c4da59b56) (w 0x350e6a187f69973 0x1bf26e9cddd0015 0x198c5314de7893e 0x52460f4e3f86c2)) (q (w 0x3a066a787fa983f 0x1ffa4d8cdb11361 0x88c4b34db19462 0x2c0848d609d3b) (w 0x2e2c2c68d8a9ac3 0x35606a80ea9ef7 0x4247cec09b0325 0x3ece21385e49f4f)))))))))) (q (q (q (q (q (q (q (w 0x216a7fbca290ff5 0xfa4461504fa01e 0x23621f4c8df1152 0xe12832d0070c1e) (w 0x41be19c87350e86 0xfa428a8acb1179 0x13b21f4c7cb1432 0x1f6a565c0250042)) (q (w 0x145284ec19d0332 0x1cc3fa50b78256 0x23e43be90b6a19f 0x419e8338808a1ab) (w 0x223a64ccc991139 0x222286bc8c70342 0xa6c40450f18342 0x43c6878883ca1eb))) (q (q (w 0x1fea883d0d71085 0x1f142b251098532 0x1596614858d0852 0x44561ce839f0ab9) (w 0x1fea6b0cf811ac1 0x3fc404511b9592 0x3dee65c8f7a81ff 0x17941e286551bc9)) (q (w 0x1574214841f1852 0x42c27484ed097e 0x416c458511da22a 0x1d2c214878f1852) (w 0x403425f8c5f0aba 0xcbc403911d1ef6 0x19545e8505ba22a 0x107c61485e5078a)))) (q (q (q (w 0x13b425f855d0852 0xf1688a810b09d2 0x10a4614905b2249 0xf147bd84bf0aba) (w 0x35821e2c32f222a 0x158436283c50356 0xf1680a8cb90d96 0xf140ca8d6101fd)) (q (w 0x200465c86cb0ac2 0x223a1e2c8150d9a 0x226a5e8c8850c2a 0x317a6b0c8bd0c2a) (w 0x410c2608f7b8e8a 0x1bfc5e7505b913a 0x185446387ef0982 0x43c445c4bcf8256))) (q (q (w 0x130418b8f7aa1e3 0x1854463886711ba 0x8448374f7ba0b6 0x3bac0f0831104ea) (w 0x2b243fd82431ef6 0x20ea7bdc12b06ae 0x20ee614858d0852 0x132c37389bf0cb5)) (q (w 0x1aa42ae87d5097e 0x26fe29585ef0852 0x221482dc6191119 0x226c30c88baa0df) (w 0x42dc4cd8338a23b 0x130444e51298256 0xa946318bcf0e8a 0x2b243fd8f7b04fa))))) (q (q (q (q (w 0x2f3e30a90d68983 0x1fe45e884c11932 0x84420f85ea8983 0xd5c894855d137e) (w 0x2e2c837847f097e 0x1fe409584c11076 0x1b2c1e291150a56 0x20ec45d43c58d8a)) (q (w 0x226c30a8619117a 0x205436686cb078a 0x13060ce87d8878b 0x26fe80390651141) (w 0xf9c3744f7b878a 0x1f145dd8be508fe 0x1f7c614858d0bde 0x22141ab90d78a56))) (q (q (w 0x183c1ab8890a253 0xf147bd912921ae 0x44a63c58e68a1af 0x435a895c83b0fbd) (w 0xf147bd912b0d9e 0x348441d50d7900e 0x435c7bd8bff0aca 0x1e521e2c3c50fbe)) (q (w 0x1cdc7ea479581b2 0x20527bdc6ff17ff 0x37943fd43c5878a 0x435e0cc87f69fab) (w 0x14322bcc5790789 0x15e41e284c5222a 0x15e61588334878b 0x44ae40186c520d1)))) (q (q (q (w 0x2d7c5d943c5878a 0x1afc1e24b5f8342 0x66441f512d937e 0x2f4e5e9888b104a) (w 0x13a46c580d90cbd 0x227430a88c6a25f 0x44ce1528278a263 0x30a24e1c9c302fd)) (q (w 0x1afc3ef51358d62 0x10a4603855ea26f 0x44da2afcc290b1a 0xf161e2912d226a) (w 0x1fea1dbc10d076d 0x3fc400512d844e 0x13b40138da0a26b 0x44e62c683b5184a))) (q (q (w 0xe224b0c9611121 0x435c3fc513ba01a 0x158289fc801227b 0x35cc42551418d96) (w 0x3fee7fd88a89ae7 0x1ffa8a0d141137d 0x1b2c3ef43c5878a 0x15848a085652287)) (q (w 0x207c5fb88388acb 0x450630e87fa97ef 0x394a701c2c31c05 0x396c6154e539ed2) (w 0x339e6188ce69ed3 0x380e1a58e030691 0x4516454861511bd 0x2c5a696c1e31a59)))))) (q (q (q (q (q (w 0x3bca8a3c1e5021a 0x45264ac8c77009e 0x21c48a5c61510f5 0x32645e78a2ea29b) (w 0x30c47798ce6979f 0x339e30588c89933 0xf044b54ef3918e 0x3fbe0ec8feea29f)) (q (w 0x45461e081e30b61 0x454e43d860b10f9 0x38ea8a3d1472291 0x25b41a65155826a) (w 0x5943ab834ca2af 0x45261648de52292 0x4d48aa89e922ad 0x9f41a78dfca2af))) (q (q (w 0x19546ad5159870a 0x326461883471702 0x19547294c31844a 0x3714660834d2292) (w 0x15fc8ab8c3102ca 0x15942aa86cb15ea 0x27f20b2d015044a 0x2e2a2aac429083e)) (q (w 0x15742bfc4bf098a 0x59488a883b0aaa 0x44e20b2c3c5202a 0x1f7c2c68afd1dee) (w 0x5942b290150d96 0xedc4ca832095fb 0x254477b8d21195e 0xf1480a856515fa)))) (q (q (q (w 0x20ec0b291248643 0x59636390150642 0x15741e285552249 0x445480a883b0afe) (w 0x89c597416582ca 0xede35f81648643 0x1dc03d80f10dbd 0xede1db89be8aab)) (q (w 0x157e0b286c10abd 0x68e40b81a30fb9 0x5922b2d1590711 0xede1db855f226e) (w 0x23622afc6111191 0x15fe18b90290c2a 0xdcc0ca891721e9 0x2dc157483b878a))) (q (q (w 0x9ec123815f02c6 0xf8c5658f691c06 0x453c59c83e10b92 0x238a05bcc9903c6) (w 0x200c807857f2052 0x156405b87fb0abe 0x30a42ab83730a56 0x1ff40b286bf0d62)) (q (w 0x1afc3ef83b7078a 0xedc2ab883b02ca 0x594361880102ca 0x256205bc1650d7a) (w 0x3d4a0afcc77009e 0x451c3ef416386e2 0xf1435f83b706e6 0x68a05bc165016e))))) (q (q (q (q (w 0x2b144534165a13a 0x229c30a88dc8347 0x3b5454d8790848f 0xcdc54d873e876f) (w 0x10dc2178b8e878b 0x604219857487c7 0x1e0c4cb87050f12 0xc3a1f1c3e30a2e)) (q (w 0xac453844379d2e 0x7846ce830f0622 0x2c010827a8aaf 0x39022bfc2c70606) (w 0xa8c3fd45c98042 0x1e460158f0e8d63 0x13723aec75d1645 0x37cc41c483b938e))) (q (q (w 0x21e246cc89910ba 0x7aa48bc82706b2 0x286428a49518046 0x56413b4a718dfe) (w 0x120c5fb415984ea 0x226644c88a91136 0x2b160bf88f91e89 0x17b257ec0730305)) (q (w 0x60a5c5c2251dfa 0xfbc4d54b8f80e2 0x129601084a497ef 0x317a5efcbdf0f25) (w 0x318a614c7bd11ea 0x9f48644c318e86 0xe1c7ae83850622 0x383c10e85929c83)))) (q (q (q (w 0x394e14b8d2d04ea 0x4746d188f50301 0x3a5e042844a9b47 0x15d267fc10d19fd) (w 0x60276ac4510a5e 0x5047854ef7823a 0x3d161018fe89e1f 0x3d4e00280090221)) (q (w 0x33625780cd0ea1 0x34ea257c49b16a9 0x51c68647518126 0x40a621385ea9a1b) (w 0x3d2a761c0091d85 0x2caa84ec7010dc6 0x145a88ac3db07aa 0x1e8c58849999332))) (q (q (w 0x2c463b884d88f47 0x3b42892cce11111 0x35c1a64ed1a002 0x17240885139858e) (w 0x452652b844ca28f 0x455e0a680db14b5 0x72a8acc6930cb5 0x456e1118e25157a)) (q (w 0x16c28aec3230611 0x92461f515f83c2 0x2c5c58c8c770612 0x2cc23e4c3f8592) (w 0x179c2fe8dc4a2c3 0x458e08e8b6c9b8b 0x14628b2c9c109b5 0xa7c3fd51678906))))))) (q (q (q (q (w 0x45ae3be8518a2d3 0x72a20fc41f0805 0x25c75f4b039606 0x8b61168231000a) (w 0x2952118c2750ff5 0x26745c84ebf9c2a 0x45be59487faa2db 0x413a8b8c9c709b1)) (q (w 0x1d543fd504fa01a 0x45d64a487faa2e7 0x1ef28bbce5f0ff5 0x40928bcc12b22d6) (w 0x120c28a517b828e 0x45fe4ce8338a2fb 0x21d27d8c0951f61 0x231a562d097158a))) (q (q (w 0x3fc44551818c26 0x8942b25183834a 0x461e8218884a30b 0x85e1f6871d042d) (w 0x146411b803f081a 0x1e0419d8337216e 0x19343d887af0dce 0x16343ef403f8256)) (q (w 0x14e45ea4237937e 0x103610e900887db 0x294c38ed1850ff5 0x46261fd8528a013) (w 0x5fa8c5c5310ae5 0xa546fe518d91ea 0x9d21b2c21906ca 0x28da4a8c27712a2)))) (w 0xfbc6b3518fa022 0x464649d84490896 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(11,846849518089030855946956030024),(15,13356040329),(23,53198934889708114599313542),(25,4612122900030191558685),(30,19109802627395240610011181250073182240),(31,19109802617489906538005272892369387551),(43,15717511525130361974661126),(44,129207784546474),(49,72845455256526777952116878),(58,927828394320977935),(62,8486511180284925698087),(63,23575750664013640577925126),(67,968361891486376071),(91,1094496220117393614),(93,9150620989088540336225),(96,309514329630138465305336471574),(97,874013476387037888069861900317),(100,846853145309220565352855535686),(101,34456525915544701768908806),(102,28110587807869520008265734),(103,916177787583101432530488442964),(106,116562393989269),(114,386576056749472643801173466243810168381466),(127,123154966519841),(137,117659959279767),(139,9187568539678377894089),(150,1824007880823758854),(171,981886983952621703),(172,8597218666330316988586),(175,1094478076094898315),(177,9335147005211651268781),(178,711654512695713825),(180,547230554390646771201988477067),(185,544755278406032920444406988938),(196,6936818038314403881103),(209,9298276038911934242894),(210,85771571437601),(218,1013416029701980302),(219,869295894763380881),(225,222104838832168),(232,12617969311018801094687),(252,1085484072322023622),(258,7674741838959682371724),(262,15637487750),(267,262466865186225998015146319882),(278,70730646913613845308473515),(280,96768433111086),(283,133606770761934),(286,4612122915974116999197),(288,7707625169460437423097580949741640),(289,15705358542),(290,128452353101016640017219596),(291,136355147006072),(293,16644579511),(297,10551947455322220896270),(302,3288653839),(313,6494042137350181625991),(319,1085468127255675049),(320,599232500034115663481835536518),(323,1080969473349263407),(329,33851841631294956146851856),(333,105563720261665),(339,284753715345052498618726211606),(340,240186664156269352916145717279),(346,17531416866987303042629638),(348,1040445325188653191),(365,4612122915974116933661),(366,114859759342597481028821024),(371,1094498968963571893),(373,9298212981916725420093),(389,330794342172799683370721218246018749218966),(398,6899893027718841974926),(400,8670938089180433309847),(403,136352328261814),(405,136351858475181),(418,9298023790046486437952),(434,106115422871725),(436,1139516821147566234),(443,9298140900131283918875),(453,1085496716705521803),(454,623994324019910590635405590667),(456,1117019163707097185),(457,128657893761120),(460,972895730972352647),(461,216059672625224),(467,3579060206902842753046),(469,1085487920612253835),(475,37783396492986988307562525),(476,1040455772226904199),(482,309521584070553912365539541018),(489,986402131404865678),(492,1544788004408262688),(495,932332544376094859),(497,29319845736435318991872026),(498,1139545412208287850),(500,69291121041790809157195973726378098714),(501,12765628834200420605963),(502,1032515441575152628214060523546),(507,8634067138824709456011),(514,599233709255209296722970951818),(518,1058442131310518414),(522,61479310120983581885907971940762877992),(525,537320986753730234229943689230),(527,995415378242396298),(528,8929291605748087439565),(529,111611974123661),(539,7932924208295196278922),(547,4746623651983399795855580090941575),(554,1080977169931051089),(556,8265069165717538734161),(570,132505379938449),(571,1085468127255666827),(573,1008923428546789520),(579,7505328435577908255056601729613842),(594,1089990971020664967),(599,8523382168583599734931),(600,57491484122092335728539755907505143818),(603,1058448728716075162),(605,162181455118376),(608,79169199546399),(614,56826155070416369027793036),(623,977399330801049742),(634,1824024375511933004),(642,1013431426891849943),(644,1099011912359174291),(645,123159866687693),(672,29017651170518961222123548),(678,139103053766856),(679,121510733349021),(682,15089792466903625818127),(683,4685689757393953241241532473016346),(684,139103053611165),(685,136354476007629),(687,131956428505135),(688,1135030266232520860),(689,12987016787981636993041),(690,96720965439677298989531168),(700,1414228693312036906),(701,68010157995616555272192150),(702,1013431426086068363),(703,56524034381555443589898378),(715,309521584070576447957808676896),(719,1884334),(730,16108011627),(731,36573880323514957748928556),(740,824254950485975175),(749,2535600816706162261670368614023197),(756,128658296782878),(763,33853944816841031007215656),(764,1085497268139065425),(769,1058458625931321514),(770,8892375592454766067885),(783,14905473672996545216558),(788,36574175444400737622622240),(809,136355885244595),(814,1099002567986659442),(821,36272091640008665385730100),(822,931043344219167655751412285492),(823,128658297241686),(824,1139547611231699122),(826,1121529913046163637),(827,1139544310817661106),(830,36574286084320138514333728),(834,7708187196958688130282974519984208),(845,131957033476281),(848,8357145076113027251948350610014240),(853,9150688574425945243852),(856,132504104607790),(859,134706416558269),(873,213856219643910),(874,100615985488010),(875,9298276039463032750258),(876,213308745809960),(877,220457719136328),(878,222652312666118),(879,224851335921670),(880,224853617901608),(881,3449143),(882,3514655),(883,3547451),(884,37782916774058281973399612),(886,118211594018951),(887,3481873),(888,162183602864200),(889,309514329630174497402702397472),(890,120410617782426),(891,3416349),(892,224307486441571),(893,309514329630138468605683433504),(894,990912328638914707),(897,128105185640615),(898,3547423),(899,1139539912234213546),(900,932325396946477190),(901,3187043),(902,1040449725315334286),(903,3187015),(904,1094503917571096746),(905,11843327642267988451354),(907,36574286156395326617550880),(908,32038231518424478720802822),(910,96722736381093845670412320),(911,222656742391880),(912,3383599),(913,113809252556943),(914,34456378341592113233592338),(916,9298276025712023183453),(917,2892087),(919,10588683330128273858582),(921,3547447),(922,3383611),(923,3416379),(927,14020088512500852293692),(928,64685206127272410331078795),(934,3547457),(935,1090000867430719627),(936,8892118868581959327883),(937,3579064710499651502097),(938,1044962122311065775),(939,842269349062525062),(940,1022601344229814078840305811543),(941,224306009833544),(942,616567590146571189319584022696),(943,179775788908616),(945,14352044313792586801162),(946,1008911880251637793),(947,3383631),(948,3481935),(949,3187027),(952,3383639),(954,284755528881373903497283764246),(955,3514711),(957,29319698144468883111936022),(958,2842911),(960,3514715),(962,19647258394216945615552526),(963,109412615340170),(967,3514721),(968,109413756493959),(970,102266997989527),(973,14462751814677760114728),(974,1085496714557874315),(975,1085494518957662409),(976,33853944816845430664527916),(977,8486326530506415587471),(978,11806208973589243494429),(979,8486466158036507517062),(980,133605830647955),(981,3416435),(982,3449203),(985,186372858675272),(987,8486488679886492393677),(989,37783396497499936803749944),(990,10551947470165694996494),(991,284755830743754298146871984154),(994,133605831188693),(995,133605831123122),(997,3416445),(998,70730683825120790760251596),(1003,3383667),(1007,16108011726),(1040,58035339135439730027274273),(1046,1085496716705276043),(1053,1292580927314640918),(1059,1085481321395208337),(1062,113262583988288),(1063,128657894260832),(1064,16108011694),(1065,16108044462),(1066,8855202846491604951089),(1067,76168193357941247314985006),(1071,9150593984536427307062),(1081,9150593984536695742522),(1087,1059731987518848873676346228762),(1097,1013397337870090382),(1100,7018337710537631101633530939990094),(1106,8670956116774760267930),(1109,6973693518111768363158),(1112,126458871267424),(1113,9150666047630171045977),(1114,599234011486632664189098901639),(1115,9298167937122211668057),(1127,76171477315281164759916679),(1129,70729798237272470224715911),(1132,4340945741489597362302450498011150),(1133,133056612319346),(1136,9298249016208954138736),(1141,126453434687504),(1142,14832836817),(1143,309517654212968340240143351840),(1144,113813011112078),(1145,3383583),(1146,2629919),(1147,1292568831210160160),(1148,10551947470165694996502),(1149,103366643605651),(1150,1058459725644292241),(1151,1292568830941724704),(1152,1884273),(1153,1966310),(1154,86441775180659589822799886),(1155,3449209),(1156,3088705),(1157,8929206034605582499975),(1158,8264979067335235330075),(1159,8855473062466563088465),(1160,1094503917638443206),(1161,83022926962826),(1162,8855148803293056737310),(1163,8486340029207381065789),(1164,29319698112917294823981078),(1165,3088737),(1166,69521167570066619963170950),(1167,36574286124865180886564896),(1168,2892063),(1169,12986944725439260139551),(1170,2072806),(1171,3088695),(1172,131956832206944),(1173,1058466873409683663),(1174,116010826260627),(1175,1117024664621293736),(1176,74962330121229603585056975),(1177,1080990369574109323),(1178,111610229284998),(1179,6936818045462168944774),(1180,977397681265098894),(1181,116562259992721),(1182,71334740879533037279838348),(1183,73450766883216111613165715),(1184,954876934080757899),(1185,8486466158039661658246),(1186,990912328437907595),(1187,1040440377856114857),(1188,1058448728514674830),(1189,8670811988390866698375),(1190,136354877866097),(1191,136355549855864),(1192,8486322025807343861928),(1193,1966183),(1194,86441553801713007995387935),(1195,1117015867454455957),(1196,1094478076094898346),(1197,792357796324418850233786949664),(1198,8855419025868775497821),(1199,12987471686730588627024),(1200,8855301932278463569979),(1201,87971601735822),(1202,131956831895610),(1203,8486322025257252274310),(1204,3732416480631746550397719739105311),(1205,1044962120431952007),(1206,1094477525801844870),(1207,1013423728900579470),(1208,968374535870169230),(1209,11437526296992653131814),(1210,11806479192865622130736),(1211,1135043461982617785),(1212,13423141001),(1213,118211527385238),(1214,8634058125577939419334),(1215,2629947),(1216,309514328670813196232205615135),(1217,3121505),(1218,932341340871843994),(1219,968361341193633926),(1220,2892097),(1221,1445708812874547232),(1222,1292586425543950368),(1223,3121473),(1224,309521584070549411513952895005),(1225,120407060603014),(1226,102814874558598),(1227,3383643),(1228,1589821252104175642),(1229,2842939),(1230,2580767),(1231,707150362641645626),(1232,37783396492986990186684445),(1233,8265136760946588352608),(1234,29319845686888028388589600),(1235,123623216985036756824997898),(1236,1013431426891784399),(1237,1040449725382910154),(1238,986406530055225478),(1239,1139531116141191322),(1240,73450766923757856256327884),(1241,8264857495984155508782),(1242,123709286916303),(1243,120407194820742),(1244,3383607),(1245,1445722008624758840),(1246,2629943),(1247,16108044494),(1248,2810167),(1249,16926990787607296603275286),(1250,3449175),(1251,2810143),(1252,26599578080260235488083990),(1253,3088727),(1254,2547999),(1255,1292563332980850710),(1256,1040432131183337622),(1257,2892119),(1258,9150593972441799458873),(1259,932333094467510411),(1260,932347937941610635),(1261,106114953126063),(1262,932341891634380959),(1263,213310893555784),(1264,131955221053470),(1265,131955221332032),(1266,1058459723630952587),(1267,990912328437547147),(1268,788217906391629963),(1269,1080990366218707083),(1270,29319845722916825407553568),(1271,986391133402873998),(1272,986407080079843475),(1273,842260551895695494),(1274,102815008776326),(1275,8670811988390934077609),(1276,788217356300238987),(1277,842269348257251467),(1278,1062978718233223343),(1279,932341340804694166),(1280,1425515),(1281,1917102),(1282,102816619585650),(1283,18136064262251954405949466),(1284,18136064257745605194104854),(1285,8080624277619236593798),(1286,1581180),(1287,842273747645841542),(1288,1094504467595583658),(1289,10671480945),(1290,986406526632845459),(1291,74959267578856266007511130),(1292,3416411),(1293,2842967),(1294,1094503917571162290),(1295,1085494517078286505),(1296,62871780463815627174445190),(1297,990912328639307915),(1298,131957100101662),(1299,1044962120432017583),(1300,1040432130981970062),(1301,1842040971433844776),(1302,126457662914590),(1303,128656686170142),(1304,1134992872366907451),(1305,8486340029205837258813),(1306,9298212941231439749181),(1307,19647110820264355939139598),(1308,986402128519151755),(1309,8265123215508995563547),(1310,932347939015483531),(1311,8670987641972487217325),(1312,16108044518),(1313,72543814295617704243101838),(1314,842260551895761030),(1315,128657893621807),(1316,1135030266030686301),(1317,129206173802669),(1318,1135039063399211180),(1319,1080987070167130256),(1320,1040445877024571527),(1321,11806208971939372072977),(1322,8929070911221921120426),(1323,70730204160228680669446282),(1324,3039553),(1325,8634062630277010899082),(1326,8080642281020750913695),(1327,6936818045460759527558),(1328,64987400504012844940984455),(1329,37783211921949166198521888),(1330,986406530055766216),(1331,3039543),(1332,118208171532426),(1333,113808983597127),(1334,102816753819802),(1335,98967926169768),(1336,1292583676697788442),(1337,101716906614956),(1338,6899915548466227757198),(1339,8633918497494601515146),(1340,1135043461982617789),(1341,8264843975289668640829),(1342,9298275992726473170974),(1343,113810124955694),(1344,842270998598467723),(1345,1400686012351053880),(1346,113811198697502),(1347,9150639008432972570679),(1348,936862532081139847),(1349,13651153631026661179442),(1350,8633913992245169733770),(1351,9298167940976341516444),(1352,136343804387383),(1353,1445688469694529562),(1354,73146911988722182323912850),(1355,132505379938511),(1356,85222285721734),(1357,3121467),(1358,932333094467453063),(1359,129207784136843),(1360,1058466322848465038),(1361,96722330575259264627376160),(1362,129207784038539),(1363,96718529974000387191210001),(1364,1139543212648317098),(1365,7084261359569871495198),(1366,788217355763310730),(1367,1139531116342493384),(1368,986406529451647123),(1369,8634062628074900676755),(1370,1139514622124392616),(1371,139100906021032),(1372,990912328639144083),(1373,103915594293390),(1374,96218677321870),(1375,11585073225236054728730),(1376,1085481323139809415),(1377,986403780672577675),(1378,86446239720617418101612566),(1379,1040455769877454919),(1380,15705161775),(1381,118761685377159),(1382,73146875099735434166681735),(1383,1013423728900710542),(1384,932336942758183047),(1385,8486470663288824971407),(1386,93469629595694),(1387,936862535571259531),(1388,1117027410648703144),(1389,1094495120404332698),(1390,599232499111764944048062873734),(1391,1040449725315760270),(1392,968390482010407111),(1393,133055739748507),(1394,7084252354570109820987),(1395,792729752423358603),(1396,118211594215559),(1397,995413729243398294),(1398,995413729243439254),(1399,936862535503962271),(1400,968388282987135177),(1401,8855301946026721869968),(1402,123709622509772),(1403,8929210537655454359691),(1404,1013429223841546390),(1405,136352328261805),(1406,10551893412126692392977),(1407,123709890977992),(1408,1013431422864801934),(1409,8892389088408227872910),(1410,1058442130840871051),(1411,8670938102376451793047),(1412,932356186829086879),(1413,1085491219147604166),(1414,1035929630799093894),(1415,9298240006266692165771),(1416,1860035030454779926),(1417,136355885326525),(1418,96768432914478),(1419,1094477526070509718),(1420,1094477526070542490),(1421,963886330949066886),(1422,977398780709625990),(1423,842274846687944858),(1424,1094495120471548054),(1425,9003105606939157643476),(1426,1094498968963555482),(1427,91819019985034),(1428,792729753094414482),(1429,1058466322915647686),(1430,118211594494102),(1431,118209782145162),(1432,1094498968359362743),(1433,133056142303399),(1434,27808651491856696322809878),(1435,309504657042854804172140847118),(1436,127007620407462),(1437,8302021239699354034383),(1438,16926990841650492131688462),(1439,130304812982440),(1440,15975443353523779272733),(1441,986391685037965471),(1442,32342344752912628957028366),(1443,134702725243050),(1444,26599578080272879938953242),(1445,29319698112917294823981070),(1446,1117024664621220025),(1447,10551803340134145040406),(1448,716158662280880270),(1449,86871888756769),(1450,1040449725517127830),(1451,12765709902292852490266),(1452,9335146991469098057834),(1453,1013413832088191132),(1454,114363102093451),(1455,240188176272918688670088126495),(1456,29319845736440270149648410),(1457,32039412254177976394006534),(1458,1139539913509396685),(1459,1099011914909311159),(1460,986376289995956366),(1461,102815746965565),(1462,26296202859679909463449626),(1463,8966176068551893532811),(1464,1085494518957400233),(1465,12987052816778052313120),(1466,8670987639222433071242),(1467,76171292834334579537576138),(1468,8966176068551625236614),(1469,56221766037669437796352171),(1470,1058459725509836934),(1471,869290946491195534),(1472,118761685926023),(1473,93468018196519),(1474,114363102478471),(1475,3911169165215450349574),(1476,116009685147786),(1477,581900130816564151434351984796),(1478,8486466158589753508040),(1479,10551749296938616537105),(1480,10551929453568162258970),(1481,136901614297260),(1482,37481017459623294560436276),(1483,824256049930616982),(1484,542278793642921171429886263318),(1485,990912328437588107),(1486,896316943107408007),(1487,833264349233897640),(1488,8929264587446643253417),(1489,1121523315976364201),(1490,1121529913046130869),(1491,73450914556265487358607560),(1492,1040455772629491847),(1493,936862535235461255),(1494,71032878418060948539039944),(1495,1058469622188753101),(1496,1080992019110232231),(1497,12765561280205473407007),(1498,29319845722928921377816598),(1499,74961665925842512922607814),(1500,74961665925842512922607766),(1501,9298276039463033012434),(1502,11437373169657520209951),(1503,8707921672962785788108),(1504,8670983144970466771151),(1505,869297544366383261),(1506,98416425255046),(1507,8265136746105329164432),(1508,1040450275608510671),(1509,7969961829223145488518),(1510,1418702609883824188),(1511,8634085146075185004577),(1512,128656686448704),(1513,1008911880251736097),(1514,1032515441575152628765896966170),(1515,981886983818403975),(1516,1094475876803010707),(1517,990912328505090187),(1518,1040449725516537879),(1519,1589874576673144864),(1520,309519165923766794971811274812),(1521,940939013525403965817992208413),(1522,9298240006267967611082),(1523,76171182131347190535807180),(1524,33853797224871843798024232),(1525,13651113095330674655303),(1526,1058466873409667279),(1527,30830486416546749686562822),(1528,120410079993883),(1529,10552235715936553009183),(1530,118207567044691),(1531,8523382168583667310797),(1532,8670983144970063831185),(1533,29319845722916825340444701),(1534,8929206035155875692742),(1535,1032515439619671655611281924127),(1536,8966203116541158547657),(1537,76171477315286115515269330),(1538,1094504467595583690),(1539,1139544311555875029),(1540,1044962121573015718),(1541,1139544311555596466),(1542,116008611299462),(1543,1085496717980950733),(1544,62871706699349633019265160),(1545,1040449725516931207),(1546,9150593985088197378198),(1547,126457663143994),(1548,37783211944481459865616416),(1549,37783211944482009621430304),(1550,623996742166760796359484498067),(1551,1058466873409265803),(1552,134702188298408),(1553,14905428604010761609222),(1554,127008761258150),(1555,30829305680793252013359110),(1556,309512515282083774287235506190),(1557,1040450275608019079),(1558,8929066404872709161106),(1559,29319845686869884500394006),(1560,15200680102428179562528),(1561,1058449279075721355),(1562,990912328974688403),(1563,7637780809464249835658),(1564,777500098112323837167787278395),(1565,1089990971021205705),(1566,1445719259778662482),(1567,1094477526070411414),(1568,1094477526137757862),(1569,116008611340426),(1570,129205167022126),(1571,32038452888361113923944458),(1572,32038452901873012317683722),(1573,1040450275608092807),(1574,1589839395187032124),(1575,37782916796576829731733536),(1576,37782916796570231252451357),(1577,8560329705972183711912),(1578,8929061901822569136274),(1579,8929264565456209174663),(1580,1085496717980852429),(1581,136903762043084),(1582,1121523315976560841),(1583,11806479192865622130720),(1584,1094495670428213395),(1585,11806479192865622065184),(1586,986391133134340230),(1587,842273746773524627),(1588,1135041812513849533),(1589,10403111055),(1590,842273747646120104),(1591,1094498968963309715),(1592,130306826453197),(1593,986403230916870298),(1594,544757697290793402271590924428),(1595,1094478076094898330),(1596,1121529911972421813),(1597,819742003734659211),(1598,932332544577454225),(1599,623994928667413969166757707983),(1600,1044962122311327951),(1601,1058466323519676623),(1602,1058462474557808840),(1603,465519862632012312703719866513),(1604,7674777891399758135430),(1605,8966135536155247419546),(1606,986399382491603098),(1607,37783396492999085485949016),(1608,8929066404873044705419),(1609,114363102224523),(1610,1058470171206344843),(1611,1040445877025063113),(1612,8965964399368870273158),(1613,138553901154351),(1614,36574286124867380446691360),(1615,1842034374364004401),(1616,10551929453568162258958),(1617,34456489031063754745643026),(1618,120409073868934),(1619,113808983597131),(1620,819750800968704143),(1621,121510599155912),(1622,1058460275534053515),(1623,1094493471136735379),(1624,1121529913046376658),(1625,1094495119531794579),(1626,1058460275534569670),(1627,1085485721589465289),(1628,1094493471136538771),(1629,914318695957930123),(1630,932353985255563403),(1631,113812742193227),(1632,1094477525197996179),(1633,76171477324280667164786838),(1634,12987052816778589241376),(1635,1040445326933483655),(1636,990912328840200339),(1637,1040455772629557383),(1638,1044962121035858055),(1639,1044962121035997319),(1640,1089990971155439762),(1641,8523368657784717525126),(1642,1040449725315375251),(1643,9150666051479267909830),(1644,34760233285634986286137366),(1645,100067437764751),(1646,130306356682952),(1647,936862535436583047),(1648,12618090910408166268950),(1649,12618090910408166268998),(1650,309521584070535900715876286496),(1651,131956428595296),(1652,11585253399457786454071),(1653,8966104026902922125513),(1654,1950089428668301334),(1655,774704907479539853),(1656,106115557187752),(1657,8302021240799134081227),(1658,100063678832697),(1659,12081004585),(1660,12765561280206010277917),(1661,74962367014719950362837190),(1662,68613440138143526198296711),(1663,972895730905047175),(1664,8670983143871089336523),(1665,128656686366774),(1666,1062978718233125003),(1667,579421832554398342737652990090),(1668,14020088505352482938909),(1669,968387729405624455),(1670,1058448728715944075),(1671,936862535503962251),(1672,851283145454321821),(1673,103916399558813),(1674,1842004685268148230),(1675,11806479223652350337056),(1676,1747432393037717551),(1677,37782289463144991374442527),(1678,71032915212461105579409543),(1679,240188176272891670371462545434),(1680,123709890822301),(1681,4237311744192104740624806865147942091033550895),(1682,851283146058317978),(1683,102816485294234),(1684,29319808829438023770046493),(1685,133605831155925),(1686,1040428282691068039),(1687,1040445326731919498),(1688,106115557032093),(1689,1058449279075868826),(1690,1040449725517127703),(1691,1094503917571219669),(1692,1058466873409659027),(1693,1085463729074946190),(1694,113811198722191),(1695,932356186829086859),(1696,12987070831177367224400),(1697,85771571175457),(1698,896312544523829383),(1699,124807925784691),(1700,120960977551507),(1701,1044962122311000233),(1702,1013397337870123150),(1703,936862535235526815),(1704,1589821252104241226),(1705,29319845736440270149992480),(1706,8486367051903113371681),(1707,1094478076094881962),(1708,71032730812578762820239498),(1709,71032730812578761746538634),(1710,1094478076094660755),(1711,72543814313632103021019278),(1712,128657491869786),(1713,1040428282691272873),(1714,103366643761299),(1715,1040448076048335047),(1716,76473081472792229632860314),(1717,96218677100583),(1718,1008893188419747873),(1719,968388282986668167),(1720,1139531116342476954),(1721,9297870667657008095262),(1722,8080651300866537078923),(1723,1085481323207401670),(1724,972895730300936330),(1725,8523382168583801094294),(1726,309521584070576447408052830240),(1727,19647258443765338347929626),(1728,9298023808193931870364),(1729,9298023808193931911324),(1730,8043483056850581823504),(1731,72846045570359781772984464),(1732,65893320078456071998554250),(1733,8966135548799832473746),(1734,70730204160225930347012234),(1735,130304208887976),(1736,8633913992245169840270),(1737,968387731083485319),(1738,594281042588184021138830131342),(1739,1094498968963571890),(1740,73450582456316567458594962),(1741,37783211921949165929889821),(1742,1040432681274695830),(1743,7933036814229268979851),(1744,8523413684433464967302),(1745,160950038533970314825782403086),(1746,7932942212797027139718),(1747,67707557569739948162424879),(1748,1135039063399309484),(1749,968376734960574611),(1750,1040455773166624934),(1751,986376289995858059),(1752,1135009371148263485),(1753,69823804979453883109982342),(1754,111829918476942290041921591),(1755,129204025663563),(1756,15385102504420222361626),(1757,1878064824006098994),(1758,11437499272096421175334),(1759,1044962121573064870),(1760,128107534688406),(1761,1441257437901815840),(1762,76170997623352613229904026),(1763,127008760782983),(1764,1040450275608436886),(1765,76472638732920062094139546),(1766,995413729444282515),(1767,96718677547955175890878481),(1768,117659959222411),(1769,8523332624586430890122),(1770,8523224525001234464906),(1771,1089992620221554834),(1772,1099011909875818634),(1773,1121528813870399654),(1774,1040445877024710791),(1775,9298140864396686942298),(1776,1035947225669755014),(1777,74051170959814380025741344),(1778,968374537145409671),(1779,1094495670428229779),(1780,138553095626845),(1781,7600896314770914394139),(1782,12987070831177165439005),(1783,1085496717980573866),(1784,79172421296209),(1785,26296202859679909463449614),(1786,1121530461661241528),(1787,986391134678106271),(1788,788217906391597191),(1789,846779545692659851),(1790,846779546095444138),(1791,914327493124669579),(1792,752189109372567687),(1793,8965964399368870363290),(1794,9298276039463032791218),(1795,96217938935951),(1796,8892118868581690892434),(1797,69520872336584250657857686),(1798,986399381686542483),(1799,8523413693231168536710),(1800,1094503917571063974),(1801,1094503917638443174),(1802,102816753819818),(1803,101716571013289),(1804,76473487157030168680571050),(1805,995415378779332754),(1806,76171182131347190535807123),(1807,6862977020473640075402),(1808,1139539913509134509),(1809,1139539913509036205),(1810,842269349196808334),(1811,15436726319),(1812,1135026963334570077),(1813,8264857502583775559738),(1814,8929174493463661822102),(1815,833266548525547670),(1816,56221692228169096970223754),(1817,968361891486474387),(1818,73450730012249808406995078),(1819,56524034363536096271450254),(1820,851283145991192733),(1821,968370137823658119),(1822,58035413021504564328890512),(1823,309521584070553915114117136413),(1824,96722588789153246367678496),(1825,37782510941183411468107802),(1826,4543804502870635784723267415310476),(1827,73450324183863695800156299),(1828,9298276039463033053394),(1829,101716906614955),(1830,1058470170803527855),(1831,842274846889312426),(1832,1049437680969285774),(1833,599232802376341099175820443793),(1834,11806461178465904492561),(1835,1040455770549117063),(1836,788223404620783751),(1837,96768768532615),(1838,1085466478122492072),(1839,132503232192687),(1840,1053942929327112222),(1841,1085496717980590253),(1842,1058466873409249419),(1843,129758144512139),(1844,12987016787981905813536),(1845,8633913992795529773222),(1846,1053944579802652841),(1847,7490215850328657715346),(1848,990912328639144093),(1849,1117024664621359272),(1850,9298140884736309698590),(1851,1094503917571219657),(1852,1121523315976298665),(1853,614090803558139179633424580776),(1854,5030631863957386563715866889134251),(1855,65894353330339971014918343),(1856,936862535235395630),(1857,1121524412602171542),(1858,981901830581215370),(1859,8892398125847945208020),(1860,8892371091604051705991),(1861,8043694749126906568850),(1862,1058466322915647630),(1863,1013423729169260689),(1864,123153423212631),(1865,136354474958935),(1866,136354475982937),(1867,936862535235281035),(1868,1094502817254269082),(1869,96768768655499),(1870,69520134529876093897367686),(1871,128104850071694),(1872,1085481321395085451),(1873,4746653365566915461945481910894726),(1874,842274297670262931),(1875,6936818041062713122950),(1876,9298167934925336166493),(1877,29319845686888028321480733),(1878,1058466322848104590),(1879,128106460790951),(1880,9298086833846011830353),(1881,7140032177226189398194071995605024),(1882,103916131229846),(1883,1917158),(1884,824246703410618515),(1885,1094475325906346131),(1886,38884584370724171464149310769110007942),(1887,8929070911222122463402),(1888,4219253764885110406635521900691482),(1889,96768768565387),(1890,9150666051479267508390),(1891,720663362090942603),(1892,1058472370967634059),(1893,1058466873409658961),(1894,1085481323139948679),(1895,6789226074074862731402),(1896,7637740269920173834383),(1897,936862533691826311),(1898,12986944727088460570656),(1899,9298240006267967209642),(1900,8671005660219421343883),(1901,986402128183541899),(1902,846818694760842776950768074774),(1903,67706930173310499835478155),(1904,8043492070650799120522),(1905,62266173752288553118916752),(1906,819742004003135622),(1907,1058442681200779430),(1908,1135037413930393772),(1909,1040432681274704047),(1910,102816485187731),(1911,62871780364736984255660168),(1912,7600770212331275804806),(1913,131957100642400),(1914,76171477315281164759933111),(1915,10551803340134145040398),(1916,963879732268687506),(1917,9150404784419448447030),(1918,65893947393870761792094364),(1919,1040455768535589002),(1920,1058449279075877039),(1921,1099011914909573335),(1922,1094495120471548039),(1923,1974396),(1924,1085463728873414798),(1925,6899906535768945041562),(1926,8670811983992216232071),(1927,8080516178031825715357),(1928,1094477526137757831),(1929,6899911046515666509959),(1930,101167351849095),(1931,9298262511619103187123),(1932,842270998598623371),(1933,9298240006267967250602),(1934,968375087236792467),(1935,1040432681274720431),(1936,120406858768467),(1937,13023964332520536506428),(1938,1040437628540108969),(1939,8080516174183870578843),(1940,8671010152272834715817),(1941,8523364137141049614495),(1942,11437499272096421175318),(1943,1139513522210095258),(1944,1094495120404078731),(1945,1843312),(1946,1843324),(1947,846779546028318867),(1948,828762948898177171),(1949,15705358383),(1950,981870484633411611),(1951,100061396852759),(1952,117659958239255),(1953,711654509138894875),(1954,8929061901823307538601),(1955,1916975),(1956,1094495120403939478),(1957,11437373169657520111647),(1958,1139544311555645621),(1959,8966176086144348250259),(1960,9298253512116429856951),(1961,117658348609675),(1962,1135043461982658745),(1963,73450914497709894297575559),(1964,720663361889624199),(1965,87971601793159),(1966,11806425149670160719904),(1967,1135036313881682090),(1968,6899911046515666370695),(1969,777516413555760094553181634604),(1970,1099011912090706067),(1971,1099011913835569335),(1972,8523368657782637453447),(1973,118761685672083),(1974,6936696433977169379421),(1975,93469830922286),(1976,792729753027199111),(1977,1824026575072108616),(1978,9150449854505146466472),(1979,98967926202513),(1980,1837537373954220104),(1981,710651029405472784137509625887),(1982,6863017558368784269427),(1983,1085494518957334697),(1984,87421711687819),(1985,9150666051479267631279),(1986,10847144907794660253719),(1987,74962256293718159898493070),(1988,837769598262911122),(1989,1094495670428459155),(1990,1040445877024596103),(1991,788217906391629969),(1992,788210208870621322),(1993,1058442681200550027),(1994,1135036313881665675),(1995,74962034757126900354998410),(1996,106390084321065885076029457),(1997,932341891634380939),(1998,932332544376094855),(1999,71032915230475504088891527),(2000,8523413693231168536719),(2001,37782510950181810334679046),(2002,70729798237268071574225031),(2003,968387730009702535),(2004,932345739992227975),(2005,2398346971400487747601),(2006,1040450275608486038),(2007,1058466322915647623),(2008,986402681496264843),(2009,1058470171273437386),(2010,869297544165146785),(2011,8670992152169519866010),(2012,1751932692720738310),(2013,9187573052624927580329),(2014,1085496716705767594),(2015,1085496717511073962),(2016,1085466478122492076),(2017,8966135553199758000274),(2018,96768768655375),(2019,8486515704233438339277),(2020,11437733493362508881970),(2021,1751930493697449994),(2022,17833574498879822037737478),(2023,14020088509750865256508),(2024,213862125977699),(2025,8195009592078595304595239553302568),(2026,968374537145081902),(2027,76171477315281164491440278),(2028,73450914551752541345202310),(2029,8670987648569691422859),(2030,1062978718233125037),(2031,129206173704365),(2032,1625868191467806792),(2033,10552217703737335218207),(2034,1139544311555612853),(2035,103916131229862),(2036,8929061902373466005673),(2037,101167352037399),(2038,111830250545370408986271794),(2039,1121523314097250473),(2040,76169411027718040785748122),(2041,932341891634348167),(2042,96768164479022),(2043,1040432130646196270),(2044,1099011915513651410),(2045,9298086840439994327101),(2046,15237406969485557424159),(2047,126456319918127),(2048,932341341542989959),(2049,123159127523375),(2050,131956025942106),(2051,16107815019),(2052,96722736381093845670297617),(2053,842269349196734606),(2054,136351656190009),(2055,136352327213111),(2056,117659959279639),(2057,1917007),(2058,1917134),(2059,824254950418817166),(2060,1139541008456212510),(2061,16107814959),(2062,9150404794861318774800),(2063,792356585258722879859044245536),(2064,1062978719373934731),(2065,9298140877039728304144),(2066,9334894775043940892811),(2067,8043492070650799079567),(2068,1058460825156141226),(2069,15975290212992829071374),(2070,86742825904327641916506138),(2071,8043744286519219970071),(2072,11843201539279130247199),(2073,981871590655615111),(2074,37782510950181813489213480),(2075,133606770761902),(2076,6863008500583537827867),(2077,309514329703889412803088572422),(2078,128658095792295),(2079,113643491624268673533354039),(2080,1094478076094881946),(2081,9150512902143969075257),(2082,111829881506892948957519927),(2083,9298212975316300472413),(2084,67706930236360894685855894),(2085,3579078221848289452046),(2086,10551974491763392094230),(2087,136352328237113),(2088,8671005660219421614219),(2089,105559626096671),(2090,86867928686625),(2091,86871888371745),(2092,1966127),(2093,126456722743360),(2094,1687599),(2095,1094503917571096749),(2096,9298275991627162722397),(2097,9298086840441269624910),(2098,131957100494927),(2099,123155906691105),(2100,1966159),(2101,1966286),(2102,846779545692659869),(2103,126457663193152),(2104,8965959893569615552647),(2105,71031291808897980798419078),(2106,623995230898868868974619549850),(2107,986399382491603083),(2108,106394770266998495117058080),(2109,1094495670428688586),(2110,8117553796212875042955),(2111,74962256302714915336290446),(2112,1058470170803527819),(2113,8523373161384681005198),(2114,119310837670039),(2115,1581103),(2116,517287686287229437162144277877113368412192),(2117,136355548954671),(2118,16108044335),(2119,1581168),(2120,1884207),(2121,1035937327380496551),(2122,1917121),(2123,86446239585456102966550550),(2124,1040455771018895529),(2125,1085484072322023566),(2126,10588822942266880737311),(2127,842258351797813276),(2128,16108011567),(2129,1058460275534192779),(2130,8670906577176107303046),(2131,37782326473739374294351901),(2132,824246703410520199),(2133,1687665),(2134,8523364149783822516363),(2135,1094495120403849351),(2136,8080498150988194070662),(2137,986394431937814670),(2138,138546586230899),(2139,12765561280206010277919),(2140,932345738918355079),(2141,1581152),(2142,76171182140359338062487722),(2143,8486484144393913065499),(2144,106114751733806),(2145,74962256293718160435437736),(2146,4543646026293627706599692049244219),(2147,74962256293718160435380270),(2148,1040432681274703918),(2149,138554170458236),(2150,138553901826172),(2151,9297807599670978142223),(2152,1884239),(2153,1884366),(2154,27808651527885493341773846),(2155,85766269313055),(2156,106114953125934),(2157,1917041),(2158,1966314),(2159,128658297012282),(2160,128658296766492),(2161,128658297274458),(2162,8633724803119682150415),(2163,8486484127351483146333),(2164,37783396492999085485940824),(2165,11584825526706189361181),(2166,11585118260681968443421),(2167,284755528844466903997535723542),(2168,8265123235304366096417),(2169,6752319075129433923726),(2170,123158188507169),(2171,1058466322847604819),(2172,981871590654828571),(2173,968376736571383955),(2174,1581230),(2175,12987016787981636984849),(2176,1094492919300546707),(2177,136355146301553),(2178,131956831649820),(2179,8634085138376321482785),(2180,132503030833198),(2181,136355548954703),(2182,1058460275534078091),(2183,71032730817082911062605962),(2184,945838393240854617),(2185,1058470171944280203),(2186,1058466323519627465),(2187,842273747041992851),(2188,8670811988390866796691),(2189,15705161902),(2190,126458468614234),(2191,7637776301465502171283),(2192,128658297061440),(2193,15705358510),(2194,846816880412436791966988501014),(2195,1085463728873414795),(2196,15348200029416728420384),(2197,2040014),(2198,129204093018158),(2199,73450582442805770187129014),(2200,128657894522976),(2201,1085463728604979342),(2202,123158188392481),(2203,16980426958),(2204,842273747041968275),(2205,11807033199941621514272),(2206,86871888109601),(2207,105563720744993),(2208,1425487),(2209,15436882126),(2210,138554170261628),(2211,64684283645937042425307282),(2212,8634058125027579117706),(2213,128655343345722),(2214,128656686399546),(2215,1044962121572802695),(2216,1040455773166362759),(2217,131957100331066),(2218,7932942221043364503687),(2219,70730241049204429214081162),(2220,1121529911972405426),(2221,6899893027717902352523),(2222,1121496924475957398),(2223,1040455772025577647),(2224,72543814259587258091184289),(2225,215419400557778545337688121373),(2226,1400667868462891030),(2227,12765664862997775466522),(2228,132503030800430),(2229,1292583126337929242),(2230,11621840609843316252698),(2231,792727003308638254),(2232,1292581477406097430),(2233,1044962122311065646),(2234,1058448727910498350),(2235,132503232192558),(2236,27506087995559712257204238),(2237,9334894775043940933771),(2238,12765664863547799822362),(2239,1292566082363932698),(2240,128657893679200),(2241,1008911880117420065),(2242,96722736381154319414001696),(2243,9150512907648506642489),(2244,1058466323049865370),(2245,12987070831177367224352),(2246,1445673074652561430),(2247,4340886313110725552880179258581006),(2248,8523382166934332252302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536394,get4 s2536394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d28c9c0e105a1 0x78c800519588c2 0x3b46768827aa32f 0x2fa2554c2251551) (w 0x336c2254be983ee 0x4666047844a99b7 0x74479686871b69 0x27143c1873301f6)) (q (w 0x466e241877f0f5a 0x14a459c849f164d 0x132c49d4b2798e6 0x51406e80a10cb6) (w 0x1134593851d0016 0x18e423e451d888a 0x8c4d48b390b5e 0x1094226851d0116))) (q (q (w 0x11ac81b451d888a 0x140248da118e6 0x147622684450a3a 0x2c9e27984f70eb5) (w 0x252425b80271789 0x463e827918ea33b 0x112422583d51955 0x1484737852487ab)) (q (w 0x467e0cc87a49cdf 0x3a6c13d8083055d 0x1242bf51a18446 0x2cc22bfc30304f6) (w 0x31040f08b890b1e 0x20a28d1c223044a 0x20f28d2c8df0a72 0x469e67184db205e)))) (q (q (q (w 0x46a6440831710dd 0x46ae45f812b10f9 0x37fa125c6c90495 0x367c6408adf0c7a) (w 0x2a526ffc0930216 0x43b254acd0d0452 0xa7c6b151ad933a 0x136c4e08f2ca35f)) (q (w 0x3cb44de8c5e9383 0x1d0c2bb8aa2a363 0x2a8e39889b90f1e 0x122a8d9c3db08f9) (w 0x122e26d84dd095a 0x17b2256c43909b5 0x3a528dac3ff044e 0xfec7ed51b78d8a))) (q (q (w 0x304620e8c109fb7 0x25228dcc3fb11e1 0x46ee112827703f6 0x41b28dec6e1164d) (w 0x16446ad506d86e6 0xa7404880831ac6 0x409a041d1bb044a 0x8a46fd502781ba)) (q (w 0x46fe2ba88b89bf7 0x3fd25c7c19d171d 0x32828e0c27d050a 0x14a28e1c0fb1076) (w 0x1f7a547c527151e 0x471604b822304fe 0x17ac78b83a10c11 0x171c2c990850d3a))))) (q (q (q (q (w 0x9fc8e28e791fde 0x88c17f82c9038a 0x468278bc097009a 0xc0c49b8e9b049e) (w 0x397672e8274926f 0xc0c15d8f17126e 0x92c02482230042 0xaec13f8e5c926f)) (q (w 0xe1c4c78fce9cbb 0x406c5508852931f 0xa417f8f150d8a 0x290278bca0f04ae) (w 0x25242c986c50b62 0xc0c1648f170ff6 0x283c01482ff1e2a 0x25248a489be9e2f))) (q (q (w 0x471682c87faa343 0x3c5418186c52342 0x283c78b802905fe 0x221e892888685ff) (w 0x9ea78bc41d2051 0x2902814c0950446 0x1b240de51258d8a 0xd2a030c06100be)) (q (w 0x63c0de80b91b06 0x46860a38005041a 0x471e10f81471e15 0x10f48e3824b2341) (w 0x87c363806100aa 0x16ac5d1917b0396 0x2540c791250b62 0xbfc0a383030576)))) (q (q (q (w 0x1b144df82c90b26 0x18630887fa80ab 0xc0c02a8b052389 0x11e202ac2ff0d8a) (w 0x39d441f421f9e2e 0x88c49b827a88f3 0x24de35e82ff0606 0x232253dca7b1115)) (q (w 0x1fea22ac45508b2 0x1b1449b8459a036 0x39d611488529747 0x3c5e49b86c505fe) (w 0x45ee0a7813d1491 0x72c02482550695 0x16442d085c7089a 0x214c1ff85eb2102))) (q (q (w 0xbfc15d82c91e2e 0x3c5e49b8ba30d8a 0x16442d783bb0221 0xb1c16483ff2102) (w 0x2e8c17f80050606 0x24dc4298f1700aa 0xffc2c940558d8a 0x1fb217fcdad15be)) (q (w 0x24de44688411f56 0xbe002805f005d 0x212a02fc2250bcd 0x2e8e44188311dee) (w 0x3c5e241853121a9 0x1d7286ac2970ff5 0x36c496897722ba 0x2d9c5988fc30f8e)))))) (q (q (q (q (q (w 0x8947da4b678592 0x261406b81909f6b 0x337c5d6515d813e 0x7746334bad936a) (w 0x471e1a1830ea343 0x1b5482882271451 0x1e9a8e4c09f0216 0x3b0c4c251cb800a)) (q (w 0x1e9a8e6c1b10542 0x2d723d3c04f1452 0x1fea8e7cec30166 0x75473551d183c2) (w 0x10742254e6b8396 0x46b45a7441d889a 0x7a48498baaa35b 0x42dc3228fce83d3))) (q (q (w 0x28643e583371757 0x1ef409586ff0e6e 0x16945d850938a62 0x474e02a830c9763) (w 0x47561d2847f09a9 0x123c54b8ad703f1 0x2c1c883bb1792 0x1b142788e95195e)) (q (w 0x200407f877aa3af 0x169c4028b1701de 0x113456f87c7074a 0x14c2278473152e) (w 0x47661648c930096 0x169c58b80ef1769 0x11343e38805074a 0x1242278a9715be)))) (q (q (q (w 0xd345ae917b00a2 0x2ed635f82c923b2 0xc247b381dd15b1 0xb2406b80df061e) (w 0x41546f14ad98016 0x31046ec83111002 0xb240f089d1223e 0x2d9a6f1cc77069e)) (q (w 0x378c53b8f4f0b1a 0x31dc12482c909a2 0x4142774b679632 0x204a6f1c3bb093a) (w 0x2b646f1880516ce 0x1b1435f8bb50016 0x2b66362839123ae 0x2d9e6498b5d0699))) (q (q (w 0xc3a56ccad91011 0xb246ec8f65163e 0x37c63b8b190492 0x18e45284bb59ece) (w 0xefc58b85af0042 0x1b5454e4f4f83ca 0x447e0ca80050eca 0x65488f90a90535)) (q (w 0xac0148b168537 0x15dc5ef8958a153 0x113422785e317bf 0x4340108e950896) (w 0x475e8548f110622 0x20142f184f917bd 0x7a4685844d089e 0xc3c0ed81df0046))))) (q (q (q (q (w 0x204c14d880123ae 0x163c78883110592 0x1afc36288cf1e9e 0x200c4048ad92152) (w 0x174a14dc24b0d96 0x251c2d78b390d2e 0x147c3578c76919f 0x163c59886591ea2)) (q (w 0x3c4400282c9080e 0xdbc5c986d095b3 0x25641a68ee106e6 0x2b645508fc30bc6) (w 0x112c20e844d119e 0x9c08681070042 0x3c4400380050592 0x144c8df4b93a152))) (q (q (w 0x1d0c3a589970f1e 0x3d9c0ca895b08fe 0x29243498a9d1002 0x58c1b786d12066) (w 0xd3470a81190396 0x3c4418885e312b2 0xf9c0ef87fb03b6 0xb2418780231542)) (q (w 0xf947a84163a152 0x113c2ea81630cb2 0x7a420e844d15b2 0x76c0ef802303ca) (w 0x3c441648b93061e 0x38e48194163a152 0xb241878a9d03b6 0x41c8a3885083d3)))) (q (q (q (w 0x25641a68e1503d2 0xb24550858d0bc6 0x7a678890a9000e 0x7a456c81e5119d) (w 0x11342c2858119fe 0x42a4164844b083a 0x3c440b186c11ea2 0x7a6011907082c7)) (q (w 0x92c0f481631005 0x92447d41638536 0x23ec0054513a272 0x233e1118e748b03) (w 0x1b044458533185d 0x5fc37f83ed112e 0x256e41b8889103a 0xd34024827b00c1))) (q (q (w 0x46344224ad98592 0x44fc4ad8ad9070a 0x46409e8147029e 0x310418888cf069a) (w 0x2d9c227815f069e 0x15d2467c0ef0592 0x1fec6d38f5d12ba 0x9f442a8ec308e2)) (q (w 0x124027844f070e 0x15d242ac7890e86 0x212c360883f0a66 0x1d143a583ed0f1e) (w 0x9f476187fa92bb 0x20f44ae83871eba 0x23cc0bf8845213e 0xd3c164913f10aa))))))) (q (q (q (q (q (q (w 0x4f408c844f02be 0x1f9242ac14f028e 0x256c0cb8bd308e2 0x53c42a8837103a) (w 0xd3c08c813d028e 0xb245b3844f02be 0x1394598485581de 0x256e22689430b1e)) (q (w 0x7742d38c8b0395 0x12c029844d12b6 0x215458c8b6f0492 0x2c7a42ac15f119e) (w 0x3d42124cb190492 0x233e16486590d5e 0x169c0e58f191619 0x144024844d119e))) (q (q (w 0xc240fe82e90492 0xb240af8855061e 0xbb4349832c82bf 0x57c0058bb50493) (w 0xb24187830903fa 0x233c5c48c4090ab 0x414c40448cf9662 0x44e48d1903692b7)) (q (w 0x21542c088cf0016 0x11c4050495d82be 0x16342f18943171a 0x1d0c6e140a1845e) (w 0x60c3fc4ad991e6 0x1ac0b9819515b2 0xe840508a750122 0x2c4c34086d1073e)))) (q (q (q (w 0x257418883010d26 0x144c17886af1fe2 0x44e406b810101a2 0x233c597800b176a) (w 0x21540778581069e 0x92c0b1880302be 0x3c9a050c29b0592 0x72470c40d18682)) (q (w 0x58e27c857282bf 0x35c214dd1d3060d 0x64a180c39f091a 0x144e0a58099020e) (w 0x16060ed83230535 0x1d0a349c8fb0325 0x3a5c51048559622 0x257623f8ffc919f))) (q (q (w 0x207441b81970fc9 0x10b48324a2182ca 0x2c360048dd895b3 0x2472588c2211bdd) (w 0x27ac428491d800e 0x1d4610d875093d7 0xfda210c4290841 0x248ab43f79446)) (q (w 0xbe0e2802e9447 0x15fa5b3c1991b45 0x1243d3457f8686 0x233e00288ce8f4f) (w 0x456a5b7c09f1d79 0x13448d34b8d828e 0x2a560048a949727 0x348a185c30b16a9))))) (q (q (q (q (w 0x89413b4bb58702 0x2ee34180ba97bf 0x391a3d3c0050f4d 0x24c5c64c8b8012) (w 0xc2e1dd830a971b 0x602691c2251b89 0x23de038828311ee 0x181a6d1cb911009)) (q (w 0x2747b84dc384aa 0x37664ee87fa9b8b 0x2a0270cc4f91939 0x27483f4a81829e) (w 0xefc4b582b9040e 0x2aae55588329c73 0xe14723c98902c5 0x74a73ac837107e))) (q (q (w 0x287c3fd46f18de2 0x3a5e4de8972943f 0x3f1275ec25d1e95 0x3a7c6a54f4f84fa) (w 0x23b44d54f518396 0x3dc649d8d6e91db 0xeec00290831af1 0x3f166d98dad1b8e)) (q (w 0x33764788cdd0891 0x20927fec1190671 0x120c67c50538242 0x20f47f6884899f3) (w 0x144408c8f6c9fdb 0x7543fd4f6d8a32 0xf5e1eb8bb0a0cb 0x31425d8d0cf1095)))) (q (q (q (w 0x267c40d45f18be2 0x143c295853f0a4e 0xbe024802e933f 0x41c6024804d18e5) (w 0x15d283fc24b1001 0x415c4044de99bd2 0x433e08f83e2a13f 0x1df628a877d0301)) (q (w 0x24161ab8f7b1209 0x358a7bdcf1b04ed 0x1fea89ccd4b040e 0x1bec41b500ba016) (w 0x451e41e88351096 0x20e444d812b10e1 0x456e10e8950a2af 0x197a8c6c5810395))) (q (q (w 0x2e5a8d1c49d059a 0x1342044b9783f6 0x1c00480a2a34f 0x474e5558848a37f) (w 0x238a8d4d1a910b1 0x475e4348891062e 0x1f728ecc31718bd 0x476e41b88450522)) (q (w 0x80c6205147a28e 0x22a20eac1d513ee 0x306440349f78a62 0x27de4fb889aa3bb) (w 0x477e453861911a9 0x14a28f0c2830fd1 0x23ba6ebc5271bae 0x363c2f648ef86ae)))))) (q (q (q (q (q (w 0xff483b4d8f8bca 0x478e2378c92a0ef 0xacc28c899b0675 0xac44e851e58906) (w 0x2244306888ca3cf 0x25240a18786a3d3 0x239430688d68f0f 0xd5c15988e6a3d7)) (q (w 0x83a473c3390676 0x21028f6c1d9053e 0x13528f7c86501f6 0x2a6429251f193a6) (w 0x12645c0840109d2 0x271c5624a99a0f6 0x114c7bc49c789b2 0x1b628f9c5730aee))) (q (q (w 0x7d435482dd047e 0x31228fac387070a 0x47de19b83350076 0x63928001188d) (w 0x32da072c3cd01c9 0x2b5e1d78a9715ae 0x13c427c8f051009 0x150620b85409e0b)) (q (w 0x12746f1858f0cbd 0xacc1db51f98596 0x2e2e5c587fa876f 0x45228fdc24b0ff9) (w 0x185441451fd800a 0xd2c8138346a3ff 0x47c7a1881aa04f 0x5fa79ecf3d10ea)))) (q (q (q (w 0xd544424a7194e2 0x358c3fd4f43903e 0x480651387fa9ac7 0x1fea81cd03910c1) (w 0x3c043fd52039d3e 0x481e85483c2a40b 0x774620820b0b5d 0x482e8dd87faa413)) (q (w 0x26ac225804d19a5 0x442c453520d8732 0x136c2188922a41f 0x23cc3c48701138a) (w 0x15d407285729247 0x1d0c3c48387070a 0xd5437f88f30dee 0x38d60038e3481cb))) (q (q (w 0x2742908c6cb0ec9 0x1ea2909c2cb01ae 0x2a4c8cf52158b1a 0x35e46124a9386aa) (w 0x467e2c683b51cee 0x123c3e38d2b1795 0x20240d388009797 0x2db441f41a78fee)) (q (w 0xac8fe521790c6 0x47f604f827b12ce 0x486664191150745 0xce2136c26d0ff5) (w 0x2743fd4bcd979a 0x48764b684b6a437 0x355a820c3632081 0x13044004d5786c6))))) (q (q (q (q (w 0x120c8cd90b6a43f 0x48861ff8d3ea16f 0x36d2911ccd30776 0x1a5466b4db58cc6) (w 0x39dc1d152258b52 0x25ac3fd4e779a6e 0x1e4c373833492d7 0x48a636590f4a44f)) (q (w 0x2da609b8f5916d1 0x92c0ca90b921e9 0x48ae0838f9c9eb3 0x3ada4a5c09d1295) (w 0x2844a585931996 0x52c915522d885a 0x164c6658f3aa457 0x10b491687fb0142))) (q (q (w 0x3c547418b4ca45f 0x2ce455086390042 0x2e140f283bf199e 0xd8446b4b4d87f6) (w 0x1fb441386bf11ee 0x4643fd861b10a2 0xfec6eb814102ca 0x3a0e30d884082cb)) (q (w 0x1fec9178b4d02ca 0x10b4050907f245a 0x471c2f64165a456 0x375c2c8802b0052) (w 0x2841fd8b4d1542 0x29025a6c08b085a 0x2d342c98ccb08e6 0x29028e3c42d0142)))) (q (q (q (w 0x10b405085931996 0xac8999122a457 0x332c045922b0896 0x10b40508b4d0b26) (w 0x209a0b2c165238e 0x5925a6c8d706c2 0x1a5c14d4165800e 0x48ae31c9058a38f)) (q (w 0x193432484831bbd 0x178c1058f749bbf 0x48ac5288b851e2a 0x164c4a587fb238e) (w 0x92c0f28ccf1996 0x31b25c2c42d0142 0x843d1897d1622 0xe7456083b3013a))) (q (q (w 0x1a5c2e685d10c72 0x82c21680a10b22 0x111a1d9cb8502ca 0x111e002839d07ba) (w 0x18e42e585810b9d 0x3c543c8844b07ba 0x21421d9cb850766 0x59420e84071296)) (q (w 0x1478a8791089a 0x83c6364581970a 0x3d84789801b060e 0x101c2c0863f1622) (w 0x1e4420e844b089a 0x16440b280051e2a 0xecc21680a1170a 0x236c3a690088037)))))))) (q (q (q (q (q (q (q (w 0x38640b186630f26 0x452415d8b9c841f 0x2740ef894b14ea 0x83c46a42bb800a) (w 0x83e298861b0fda 0x22ea1d9c24b223d 0x202464d820f0c36 0x1b1415d87fb0766)) (q (w 0x10b405086cb0d7e 0xaec428420f8622 0x41fc402801b041e 0x1fe200dcb8502ca) (w 0x82c636420fa43e 0x416215dc30d061e 0x294400d87fb08e6 0xece00d808b0b3e))) (q (q (w 0x2902223c4470ba5 0x405c8998447199e 0x22c1d981df1e1a 0x3dda0b2c1650036) (w 0x77c13c829b063e 0x6c04581650766 0x77c0028e310037 0x333c481408b813a)) (q (w 0x9e40458207053e 0x5ba045c09d03be 0x3b4c056c0b3015a 0x27413c824b055e) (w 0xb941868fe7038e 0x1b140ef831f060e 0x1e4455081571c3e 0x3b3c04e81df151a)))) (q (q (q (w 0x14003808b063e 0x46b43fc41658036 0x59440a87f70ffe 0x3bc0038ecf1eb2) (w 0xc7c18382b1061a 0x140ef801b0116 0xfc45ba408b8d7a 0x5be2df8cce82cb)) (q (w 0x2847088fa5206d 0xefc0f28005085a 0x4712172c16f1996 0xefc550816f013a) (w 0xb9666582e50b26 0x2cbc615830b1215 0x4712185c1e5000a 0x5bc172830b0116))) (q (q (w 0x23d447c416f8d8e 0x1c56642e598be 0xece03887f48617 0x22ea223c0211511) (w 0x342a2c0c8411a36 0x2c4225459f821a 0x4341de8a43005a 0x77c13c808b19fe)) (q (w 0x214436286c7013a 0x2242045c16f0d8a 0x5be44587e50ac6 0x1fea2e5c00511a5) (w 0x36c61f45cd9f52 0xb245988fc301be 0x2c0a691168593 0x1a5e8d085908b9f))))) (q (q (q (q (w 0x17aa3c8c3ff1a09 0x4622469c3ff1926 0x3a7246dc0db01ae 0x19024a5c005012e) (w 0x9d24bec4250852 0x290e0ef82190532 0x32ba53ad0d7102d 0x34ca34cd1010d32)) (q (w 0x2c52544c4b71b02 0x2bca142c27d050a 0x185440f4acd838e 0xd3c1a58db095e7) (w 0xe9403591c2970b 0x30fe31d85aa973b 0x326e0f18dc704f2 0x195c29286ad1775))) (q (q (w 0x1ab63d4849f164a 0x32be0ca818d17a5 0x3e1a5c0ce491701 0x3b12682cdc703c6) (w 0x3282718c5ab0416 0x1c1439983891d7a 0x35245244e498e9a 0x2ebc57a4e9d8a56)) (q (w 0x127449f84ee975f 0x1dc43a686a0927f 0x1f5c54546a18ef2 0x3af68d8874309a6) (w 0x18be1c1862f0d49 0x2640ef8e370325 0x3d8685e85e69c6f 0x313a50dca1b0a29)))) (q (q (q (w 0x1c32627c6270c5a 0x13946c54f75811e 0x262462f4fa59b42 0x3a7c6ff892ea013) (w 0x4246408db31b3e 0x2e341118d249b3f 0x1a447fc4d259d4e 0x1fbc148888e9d3f)) (q (w 0x36b431e8cdaa17b 0x342a66dc3bb1902 0x36b46d98ca9004e 0x435e20e83a29953) (w 0x10ae8d38cef0855 0x435a677cf950015 0x2f2424790d78776 0xa471b8c56a22f))) (q (q (w 0x447e0f0915f1c1e 0xa411189871c1d 0x25228d0c5b104f6 0x2ab688c8b05155a) (w 0x3b3c1878b97173d 0x469e0d78eb8973f 0x3f0a90fc7810a21 0x9ac5cf522b857e)) (q (w 0x485454f8154973f 0x6b45eb41558b1a 0x48b608481910326 0x276c7bd8d570b21) (w 0x276e1128bdf0546 0x60c0bf806f1f71 0x48be1b989589ef7 0x21c7c08e330015)))))) (q (q (q (q (q (w 0x3d8478d8f00a463 0x13e46f64f01844a 0x48b604d922c9bdb 0x2a82887cfdb221d) (w 0x4cc4f452338052 0x9e48998d86a46b 0x9c01089489b0f 0x43b44ce8ef6a46f)) (q (w 0xd402d8216a1db 0x56c19c85170472 0xd637b87371432 0x274202dc225168d) (w 0x14c8a4415b85c2 0x7846334217889a 0x77c0f080ba8def 0x9e4757844aa473))) (q (q (w 0x48ee46d800a9d5f 0xfec1de809d0899 0x2c2459985eca47b 0x35de1d88d769667) (w 0x1e2426d8a6b0aed 0x29ae38088f3138a 0x7ee10381fb0b5d 0x48fe57a84631969)) (q (w 0x393a786c1e31e19 0x9d478f8347049e 0x120c01f524183c2 0x3e5e1258f96a487) (w 0x3c7c77582bf1cbd 0x926124865aa48b 0x2a923c26f0ff5 0x182c79952498b96)))) (q (q (q (w 0x1b2c4a94f33901a 0xfc44d5924b9016 0x2bd440189b51e66 0x13043fc4f338a02) (w 0x493636590688983 0x2a343fd4f339e66 0x49461cf8ad6a49f 0x494e26584bf0cb5)) (q (w 0x11bc92ac3bb2419 0x49661588f1ea4af 0x424692c1471a49 0x49763659058a4b7) (w 0x200a508ca111021 0x203440587fb2446 0x182c30686110c1e 0x203c79980052447))) (q (q (w 0x284c407525f8d96 0x497c53481930d96 0x2c62589029427 0x497c53484e901be) (w 0x284e3658a131e66 0x202c3fd8e391005 0x1834308860f2446 0x1b2c4078f330d8e)) (q (w 0x497e91b87fa9897 0x3e34005813118f9 0x200c4068473105a 0x187430b880f1016) (w 0x20b63fd86110c36 0x18344018f9f1015 0xa94546880f0c1e 0x2c72d80270052))))) (q (q (q (q (w 0x2340c880d7026a 0x20b641692351f1e 0x277a708ce111021 0x1fea7cfc52d0a5e) (w 0xebc8cc4e599cb2 0x69a930c93b0746 0x202482a837f105a 0xcd207fc19501fe)) (q (w 0x9661598dbd04b2 0x2a62416cd971021 0xa840304d979cee 0xfec56f5055872e) (w 0x203440588030122 0x182c306860f0ff6 0x2004366880f0c22 0x4504401526381fe))) (q (q (w 0x2c04a89e924cb 0x2da450a90b3026e 0x3fc400926320ce 0x28540054b69832a) (w 0x415c0d28daf010e 0x2856404819516d2 0x2d415082ad2389 0x1b3410f420d841a)) (q (w 0x16bc1da82052026 0xd6450642059006 0x2b7c10281cd1412 0x92c3fe88110566) (w 0x1fec2f68f46840b 0x164430c8803239a 0x46465d82051016 0x1ffc0c880ef009e)))) (q (q (q (w 0x63c021820d028e 0x1fea021c0870102 0x202c30d820592ce 0x2c0c7804f0496) (w 0x2b7c3889014841b 0x13c65d8043041a 0x21c0058081031e 0x23404792648087)) (q (w 0x415c02181030322 0x3fc40081950fee 0x2ffc40840439012 0x21e67088068103) (w 0x8363f0807310b9 0x87e3f98073114d 0x21243f9819f1195 0x28262418dba855b))) (q (q (w 0x158e2b18d850ae5 0x3bda506cc4b1009 0x1c408e819722fe 0x2da62378448832f) (w 0x283232fc65f1021 0x3ec5064bff96da 0x32ee0a489e8941b 0xd2a6d7c4c714f1)) (q (w 0xc7255acd27156a 0xc761128d272376 0x2042660ccc11021 0x1abc53c4dbb9c6a) (w 0x42ce88885729c6b 0x223c8e6c60b1121 0x1dc42568ca0a4c7 0x3ec3c987890e0a))))))) (q (q (q (q (q (q (w 0x499e25b87fa895b 0x22a444d8d1b10e1 0x3fc40052698c3a 0x1fea935c56901ff) (w 0xd5c19b526da2be 0x19ec7fc526f8256 0xc4c8fb52719806 0x3b9a939c1f50566)) (q (w 0x263457e4ee78532 0x153c83e4afd88ae 0x2cec290507d87fa 0x233a59dc3fd17b6) (w 0x26a42be83af1a1e 0x15f61fe8b3b15fe 0x2cee0d189f71939 0xb4a24cc4991021))) (q (q (w 0xafc40842d38c86 0xb0e1618810857f 0x2042162c2c51021 0x19e4408467b8cf6) (w 0x196632c88108cf3 0x204232bc6571021 0x1634408465b8cb6 0x19fe321867e8b1b)) (q (w 0x164a4b6c96d1021 0x194440845938c86 0x195632a88108ca3 0xb42327c64f1021) (w 0x190c25342d18c86 0xf961f28810894f 0x2042247c48f1021 0x125c40844938926)))) (q (q (q (w 0x128632184a0892f 0x2042254c6430951 0x1274408449f893e 0x19ce3398810893b) (w 0x2042166c2cd1021 0x190c3a742cb8596 0x2b6e56d88108e9f 0x20422c8c6430b21)) (q (w 0x2c944084b319662 0x2eee5dd8810964b 0x20425bccb791021 0x2d644084b17962e) (w 0x2f6e601881096b3 0x20425fec64317f9 0x30044084c03980e 0x244648888109803))) (q (q (w 0x20425eccbd91021 0x1f1c40847c58f8a 0x301660288108f8f 0x2042603c64318ad) (w 0x190c61d4c399872 0x2c8e59188109877 0x204262bccb31021 0x34ac4084cb399f6)) (q (w 0x33ae675881099f7 0x204208bc643022d 0x190c63f4d0f9a6e 0x3186630881098ff) (w 0x2b72695cd991021 0xb9c4084add8c86 0x31563218c5485cf 0x20425bbcb771021))))) (q (q (q (q (w 0x190c64846758cea 0x31a63218c689923 0x2b8a35bc6430d6d 0x35744084ae38c86) (w 0x142628488109a6f 0x20426aece051021 0x3bd440846718ce2 0x1b5e36b88109b33)) (q (w 0x20425d3cba71021 0x190c4704e059e06 0x3bd6788881091c3 0x20424acc9591021) (w 0x302c4084c419882 0x3c0e7b388109817 0x2042788cf651021 0x362c4084c7998f2))) (q (q (w 0x3cc679888109b17 0x20427abcf571021 0x3d244084e999d32 0x3d367a688109e93) (w 0x2042586cb0d1021 0x2e944084f659fca 0x3d9e7e18810974b 0x20425eacbd51021)) (q (w 0x3f5c40847118e22 0x3e2e7c588109f87 0x20427ddcfbb1021 0x417c4084fd7a06e) (w 0x24c632189309fcb 0x20427fccff91021 0x190c7f45037a0ea 0x307660e88109fd3)))) (q (q (q (w 0x2042637cc6f1021 0x190c14046778cee 0x108632184208503 0x129282fd1011021) (w 0x190c71644a58c86 0x242e321890a9c5b 0x204245ac6431169 0x190c5d04c8b9916)) (q (w 0x2bde3218af69743 0x20423d4c7a91021 0x326440840b7816e 0x41d689788109933) (w 0x204283dd07b1021 0x26c44084e039c06 0x32e665c88109363 0x20420d1c6430345))) (q (q (w 0x2c644084de79bce 0x3d163218f449633 0x3afa202c6430809 0x190c52a4ebf8c86) (w 0x44068ac881094ab 0x394a3aec75d1021 0x190c0414e538c86 0x287650e88108107)) (q (w 0x2042709ce131021 0x31dc408451d8a3a 0x2a563218a9498ef 0x2042050c0a11021) (w 0x190c61643ed87da 0x33463218cd0985b 0x204217fc64305fd 0x378c40841e983d2)))))) (q (q (q (q (q (w 0x42a685488109bc7 0x20420afc64302bd 0x190c6eb4cb19962 0x44be90488109baf) (w 0x239a54cca991021 0x3c1440848e78c86 0x45668fc88109e0b 0x20428d1d1a31021)) (q (w 0x75440851f9a40e 0x2416482881083ab 0x2042903d22f1021 0x4104408519fa33e) (w 0x355e6ab8810a083 0x2042904d22b1021 0x24fc4085215a42a 0x39de73b8810927f))) (q (q (w 0x20420aac1551021 0x190c1854fa59f4a 0x447e321911e8617 0x204234bc6430d2d) (w 0x48744085117a22e 0x2f2e5e58810a43b 0x2042590cb211021 0x190c8c95213a426)) (q (w 0x1a6634c8810a327 0x20425c0cb811021 0x1ab440842c98592 0x3a7e74f88108d5b) (w 0x204275dcebb1021 0x190c59950afa15e 0x48ae92288109667 0x20427eccfd91021)))) (q (q (q (w 0x494c40842498492 0x365e6cb8810a45f 0x204211bc2371021 0x190c59d4811a4e2) (w 0x2cee80e87e48c87 0x1c3280ec96110f9 0x364c4585245813e 0x49c60848e36a4a7)) (q (w 0xabc0578a61137d 0x2bc14e81bc815f 0x9ec13c89490432 0x455436281090322) (w 0x1f7a057c0990d8e 0x1962530c0b31a9e 0x2f7c594858f0686 0x1a4466881bd14c2))) (q (q (w 0x78c0158d7915d2 0x1436286c7015e 0x38ec0a59155000e 0x2be04c81090322) (w 0x163c10c8f4d0395 0xd1a348cbdf1652 0xc5c8c24a61956e 0x222446090e30e9a)) (q (w 0x494c2b98b610f26 0x1ff405781950232 0x160c27881e324e2 0x11fc04c81090322) (w 0x35e471d814b15d2 0x1aea594c0050056 0xb0c32981cb04a2 0x1a441358a61067e))))) (q (q (q (q (w 0x3344594852b1492 0x75c6bc8ae90b06 0x1c00281e30056 0x64471d814b22aa) (w 0x2be05780990212 0xcfe00283bd1b19 0x26fc121863b229d 0x2bc13c8949067e)) (q (w 0x2be04c8e3b0296 0x26fc12181e31b0d 0x52c19f819122aa 0x42405781b51c76) (w 0x6440578fb50132 0x4872057c0990212 0x72c5c68f290b22 0x8944fa8d2706ca))) (q (q (w 0x6d43668f00836b 0x2bc11289f506d2 0x34dc3ab834a867f 0x194e057838f06d3) (w 0x1a46366833f1481 0x164c3488931137d 0xcfe366833f0ca6 0x2bc19f89e91b49)) (q (w 0x2bc522433f8d92 0xcfe19f86538286 0x296a348c0af0015 0x1ad42b34a458932) (w 0x5ac37a857b1b9a 0x1e3c2bb457b986a 0xe1c22a88c90e96 0x2be413a827d1cbe)))) (q (q (q (w 0x13bc2748d4709e2 0x183c400857b1ab6 0x36ac0ca89ff067e 0x35941a78193011a) (w 0x349c17a834d2326 0x1ad634881030ca6 0x27dc299906d0fed 0x9d44d9827d13da)) (q (w 0x13a42d3858309e2 0x356c44d859109de 0x95c35a88850af6 0x6544ff8193067e) (w 0x464c6b2834f1b56 0x194c69382f5069a 0x15ee40686910206 0x72c4df8f7f0485))) (q (q (w 0x1a4408189ff0582 0x8942c982190ca6 0x59c71e45838af6 0xd2435ac0e305de) (w 0x8640468dab0b06 0x194c34881030326 0x10aa2c1c33f0af6 0x18c431c8d130ac2)) (q (w 0x1b2c2d58f7f0746 0x26fc121879f0d7e 0x160c24880e10692 0x89452e82710b26) (w 0x2344ff857b0432 0x194c34881030326 0x127410c86b48857 0x10ac66082cd1a6e))))))))) (q (q (q (q (q (q (q (q (w 0x64c0468dab067e 0x10ae32986910206 0x13240b382ef01d9 0x38fa076c4e901c6) (w 0x16fc1214167862e 0x68c34544c9937e 0x1a722b0c8852086 0x16ac121457b89e2)) (q (w 0x3842c9834d04e2 0xd222c1c5d5093a 0x344c0de40ed81da 0x16ac6a582711aca) (w 0x2be407682cd0b26 0xcfc2c18ad309d2 0x17540468dab13fe 0x1a4408181930856))) (q (q (w 0x241c2b045838ca6 0x26fc30a87470d7e 0xbd43418317070a 0x132440946b58baa) (w 0x20041a4834f0d6a 0x27fc19f849d01c2 0x40c2ea8dab032a 0x190a264c5b30ca6)) (q (w 0x26fc30a91310d7e 0x2be434a8813062e 0x17544ff84e909e2 0xcfe19f86531002) (w 0x296c19f82cd01d9 0x10ac2ea85830992 0x40c6d589ff032a 0x90a076c6530d22)))) (q (q (q (w 0x27fc3fe86f72232 0x2bc076800b0206 0x496c4fd40af8ca6 0x126c6bd40af815e) (w 0x198435340ed828a 0x10040b48526867f 0x24c113896682d3 0x4cc4fc442b800a)) (q (w 0x69e50981a68993 0x6540d3923514d1 0x6547198e06834f 0x160c50991828b07) (w 0x6540d38191011a 0x160e05787fe834f 0x281c1aa91ff1e85 0x14c4ee46438566))) (q (q (w 0x194e04f8adf0016 0x3a6c2d5863b137d 0x317c3ff4691960a 0x9f413b8227228a) (w 0xbec4dc87430712 0x1a460498691039a 0x30ec0598a1308f9 0x10743298dff07fa)) (q (w 0x1a441dd8adf1a9e 0x2bc4f489f901de 0x69c0498009000a 0x26e46de85828d23) (w 0x9ec1c281cd0e86 0x1a44099804f1b62 0x4ce04980af034e 0x14402785ed2295))))) (q (q (q (q (w 0x36f407788710326 0xe243a189b905f6 0x89c80a41a78126 0x2bc0d3827d04ee) (w 0x190a0d3c1cd0126 0x14402787ff0bda 0x6540c792350232 0x73404980af034e)) (q (w 0x2cc360847c834f 0x37fc65e83fd1876 0x42b46a7841d0ca6 0x2400283bb15be) (w 0x26e479645838126 0xe248a686438e86 0x27a44fc819501de 0x3a6c13d827d009e))) (q (q (w 0x4cc2c181a7160a 0x203a099c093015e 0x138c82786c52446 0x449c0de41a785ea) (w 0x1324509804f20d6 0x32040d381930322 0x24c00281330b52 0x182c62441a786fe)) (q (w 0x1cdc3a18335070e 0x41aa271c72d1372 0x138c17e81cd1b5a 0x203c35e881506ae) (w 0x69c07f82b30b7e 0x2c62587ff0062 0x95c1898315209e 0xdfc08180ef22a2)))) (q (q (q (w 0x2a0d3c0af0216 0x40c8a881a70266 0x13e4460413386fe 0x2a6c35241a79172) (w 0x39c0bb437f866a 0x3a6074817689c7 0x14cc69480c30ae9 0x22044658895105e)) (q (w 0x160e4e98ce28187 0x21a2348d0051179 0x61235ac8670c16 0x183c4384185939e) (w 0x150435249b390fa 0x1b822a0c6630e7e 0x9e2503c6a5047e 0x284e0ec829d011a))) (q (q (w 0xdea52ec0dd0cb5 0x3eb48084a61849e 0x123c4da4a9b81de 0x23ba57cc4e7241a) (w 0x1f2c3524b298bde 0xf9c5bb4c3b8e8a 0x352e7808c529893 0x19026c3c58d1e01)) (q (w 0x11cc2248eaf1dd2 0x46a470c4da58122 0x1a2a6d5c88110ee 0x1ddc0434dcd8cc2) (w 0x91a043cf2d0e62 0x3e6a6ffc7c30d1e 0x8644a84e338436 0x414c45c4951838a)))))) (q (q (q (q (q (w 0x38fe09088c09c7b 0xc5c34589090709 0x38fe71f882e9213 0x3abe17c8f8505ed) (w 0x427a774c6cd21e9 0x3e1689f8f438d9e 0x3e6e36186c101fd 0x286e2418a1b19c1)) (q (w 0x3d227dad1710305 0x34ac41687a901b2 0x128625e84a09a57 0x15c2802c60f10f9) (w 0x27143c48ce30862 0x35022b8c77f132e 0x144421784350b06 0x4112217c4830ae2))) (q (q (w 0x21a221acdbd14ce 0x8942c945718c1e 0x10be298842e8b07 0x38223bfc1471921) (w 0x350600381cb03c6 0x20aa704c9490b25 0x91a821c87d1a52 0x9ea829d13109f2)) (q (w 0x2a88cc09903c6 0x3414005514b9e1a 0x45c67ae880ea2ab 0x3b3a8ffc7291195) (w 0x2ab45828e4f0286 0x1af47c18593044a 0x2a556c6bf03c2 0x488e112920da232)))) (q (q (q (w 0x4556911859322a9 0x488e7c3809f1c1d 0x12dc8368bc52091 0x50c9118593044a) (w 0x1dfc3619155000e 0x1af436086bf155a 0x50c55a50498ff6 0x9c455b8692956b)) (q (w 0x78c0058143156a 0x2ab43bf904903b2 0x9c43494aad8ff6 0x72a55ac1431aca) (w 0x412600581431a4e 0xe127e0cfc1137d 0x4556400906d862e 0x9e42d5863b21b9))) (q (q (w 0x6f2929c593013e 0x1a421e826b0172 0x37dc5a18b0102d6 0x2437e86f50a52) (w 0x36c0ec801f22ba 0x7e04f81430326 0x1a4430590ef118d 0xbc434e84f1101e)) (q (w 0x1b1c7f887f714da 0x1b1455a81951a26 0x2f1400f814303b2 0x50c8ae819301de) (w 0x164c5d4809f0012 0x37444fd401f8b4a 0x7c580c00b0173 0x494c2c98ba91026))))) (q (q (q (q (w 0x237c62788c6803f 0x18e486e4ff18c16 0x164c00f85a91a9e 0x1dfc88c9048803f) (w 0x27c00f82252376 0x1b5437b8756803f 0x78400d8a292052 0x30fc7c34d4f813e)) (q (w 0x3e1e2c9809f04f2 0xd3c4dc874322a9 0x7343fe869305f6 0x654341904f1f0e) (w 0x248ce80ef22ba 0x7c04f81430326 0x2ea200fcd4f100a 0x2c042c1d1970b06))) (q (q (w 0x1a4a00fcd4f003e 0x1ad21c7c143071e 0x1a4e26d877919da 0x160c005838f22b9) (w 0x27c00f8d4f0172 0x27d40f191a0803f 0xe3e0c781910b26 0x6441c7923713e9)) (q (w 0x2ad4906438f831e 0x7c1ca838e8b07 0x2f7c4df438f955a 0x2ab41c786cd003e) (w 0x7642c99222871f 0x72c04c86c91e52 0x2c061c783630d9a 0xe5a0dac1b50b25)))) (q (q (q (w 0x9bc0c4824b1d7e 0x2640da8e0f04e2 0x2ab400f838f1602 0x8942c98e0e8313) (w 0xe7c33f869c836b 0x6bc58e83c30da2 0x397c0c6820703f6 0x349c5448bc50396)) (q (w 0x2c0a18e4f096e 0x26400f8e0f0b26 0x62455682750126 0x198c2d9868a84df) (w 0x7c0da826e871f 0x2bca0dac099155a 0x9be8a291a50a72 0x9c40e589f51a4d))) (q (q (w 0x6d604c81b503b2 0x4514365905319c9 0x91c1a78bd1137e 0xd040c78195209e) (w 0x27ca579cbdf04ee 0x8946868a892232 0xd0490649f397a2 0x1012580c143028e)) (q (w 0x9bc6b08a811446 0xe1c3a287cb0e7e 0x27cc25b8247228a 0xdac1718af304fa) (w 0x63c0ca8193069e 0x12de00f88051602 0x46ec0ec8fc104f1 0x7c25b81cb13e7))))))) (q (q (q (q (q (q (w 0x72c00f89f2896f 0x120c5a18d6093e7 0x288e32486470562 0x158434683d117d1) (w 0x1f5c3a687b90706 0x17cc2eb8a230f62 0x198c4df862117a2 0x18548c38247228a)) (q (w 0x1a3436590528707 0xe0c35287cf120e 0x198c4df8615230e 0x16544068247228a) (w 0x37ec2c1438385aa 0x27ca2b0c2251292 0x1584402801f0706 0x2ad40054383896e))) (q (q (w 0x1a2a05cc0b903c6 0x1dc448384dd158e 0x160e1c487430e8e 0x11fc2418a5b1ac1) (w 0x164c0ca81870b06 0x28d430a8ffa8b07 0x413c07785828baf 0x175c09a8193031e)) (q (w 0x91c8a28bd10cc6 0x9ec13c822304fa 0xe0c2b088050172 0x6240da801f096e) (w 0x7c89540b9955a 0x447a0c4caad0172 0x6d40c481e11c12 0x7e3fd8aad003e)))) (q (q (q (w 0x6266d88ae5112d 0x41b20dac53922f9 0x26e46de43839c8e 0x15862a38e70896f) (w 0x2ea2c1c9890711 0x13e431449f38b96 0x4341854a23862e 0x2ab6086890a946b)) (q (w 0x1d92489c0951225 0x2bdc25447098e12 0x1a3a55ac42d0142 0x15d24e5c4d91396) (w 0x25040fc4ae59aa2 0x1c8c2264941a4a2 0x25c597472381b6 0x2bcc0fc91c495e7))) (q (q (w 0x2c0635f8b8495e7 0x22f4414904b109d 0x2c043c24b1d9402 0x1afc52485751116) (w 0x92c0dd847d02e2 0x113c0c188f30f12 0x2c0607784451896 0x2224445904b1039)) (q (w 0x1fe43918b009687 0x12341d0839f00d6 0x12457984bf0986 0x2882580c0410096) (w 0x15d25c2c19502e2 0x2d0c6d382831b0a 0x11140dd844f02e2 0x23cc14387891616))))) (q (q (q (q (w 0x1fec5c281831602 0x3bc69f80490082 0x1ac3fc87230496 0x2bcc25f84c3091a) (w 0x138467f80db0016 0x4ac8b54723889a 0x2c065be8f3a95e7 0xffc12b8a01111d)) (q (w 0x36c1258b0119a6 0x2c2e39184e119fe 0xbfe17f8b39222d 0x22f40dd8f6d1639) (w 0x2864429846f1402 0x1c47d586ff069e 0x1f6412b844f171e 0xff41ff80471616))) (q (q (w 0xf9c23f8b0119a6 0x33fc391844b0496 0x3bc06d87f909c2 0x2bce57988f89617) (w 0xe4458ed1811189 0x290423786c51687 0x2c1ff80531452 0x1c8c2258b0b0ff6)) (q (w 0x24d406d84e119fe 0x1c8c2708cff01b6 0x29045148852926b 0x24d4042844b08e6) (w 0x2c391805307fe 0x1c8e06d84e119fe 0x8455085cb2245 0x1c8c06d81110036)))) (q (q (q (w 0x21e42c08f06926b 0x2c2e3fd861b10a2 0x6ec74a8171138d 0x44cc3658067138f) (w 0x20125bece1f100a 0x35fc4b249c7938e 0x1b040b88db11e7a 0x5c603389c7159e)) (q (w 0x3a3c1c48e9510a9 0x482418385e30622 0x5c480b81cb057e 0x387c13e821116fa) (w 0x2c2c13c85cb0b92 0x6c0108157100a 0x11fc07781110116 0x41fc5c487f90496))) (q (q (w 0x128c26183a11c36 0x1c8c49a80db0952 0x5c6203844c82af 0x128c25483a11c22) (w 0x2ce424983a290ab 0x2a84223841d0b26 0x215449ac0210b62 0x36c0ab800b0042)) (q (w 0x25ba0abcb890e46 0x44487a84c10042 0x92c83f815701b6 0x4463918f530e46) (w 0x55e3fd8a0121c9 0x3be2391c1a11121 0x44606d811109ca 0x21ba42ac8b711d1)))))) (q (q (q (q (q (w 0x5ca0c4c1891b62 0x22ea0b9c3a1097e 0x2bcc4e3c8bf0c1a 0x1fac811857495e7) (w 0x113c1f38ae49617 0x840148447089a 0x44e088811295cb 0x44406d8f71021d)) (q (w 0x2b925bec113091e 0x38444284ae58a62 0x139454b8027170b 0x4440878399091e) (w 0x2e3e08984e101b6 0x48dc3fc8af312c9 0x113454b83e7171e 0x9c01083991c22))) (q (q (w 0x123c5be810f20ce 0x44406d847f01de 0x2bce08984e509c2 0x201c40a8ae51011) (w 0x419c1cc8a4f0d7e 0x36c088847f021e 0x13842728af317fa 0x2b9440343998226)) (q (w 0x2bce68e87fa95cb 0x113430686111016 0x35bc2398021101e 0x139406d8111021e) (w 0x40621ccc3990226 0x15d43c987050306 0x29342a88d6d0abe 0x2ce429581e7038a)))) (q (q (q (w 0x16443fd85270bd6 0x4884024804b20e2 0x2a8403583fb1fb6 0x24ec0058b2b089e) (w 0xfec595802103f2 0xe6424c848d1542 0x139408880db01de 0x310c22643998226)) (q (w 0x214a5bec11309ca 0x13940fc8b7d1a7e 0x2df61cc8113091a 0xff45c48dad1481) (w 0x12641cc859316fa 0x111c0054b8f8226 0x123406d8b8f152e 0x2df60898b7d07fa))) (q (q (w 0x2e3e08880db18f5 0x4522621ca97088d 0x139406d800b0042 0x44c5c7839916fa) (w 0xe6462581128733 0x2c2c28cbc8227 0x44c06d810909ca 0x147c014844c8733)) (q (w 0x16145cd89850016 0x12fc06d83990952 0xe66089809f136a 0x178c11282cf0dad) (w 0x9ec5849149159a 0x2c5c480291fe6 0x2df6089809f01b6 0x9ec16785a70dad))))) (q (q (q (q (w 0x2b9c02791cb159a 0x26145be8147197a 0x1b3c36086c70b0a 0x27c237847101b6) (w 0xe64249848f0226 0x2e142034399936a 0x36240b9818b089a 0x11bc23880db197a)) (q (w 0xe6408984c308c6 0x2e220b9c9b50926 0x44c2c28173197a 0xf1c5bb885282e7) (w 0x1b040b98029087a 0xe64231846f08d2 0x201a0b9c9b5091e 0x32cc428418b8a32))) (q (q (w 0x214c4ec800b0052 0x36c0b985850d8e 0xe64089846f08d2 0x4240a584a882e7) (w 0x276400580db1eb6 0x16140b9811301b6 0x2df62728cbc93b3 0x161406d800b022a)) (q (w 0x22d42544b858226 0x214c5c2809b0212 0x11bc1cc817313b2 0x4520b9c11301b6) (w 0x303404a844b09ca 0x5cc08980db088e 0xe7c3a0885282e7 0x42940058fb10946)))) (q (q (q (w 0x42c08380db0d96 0x214a1ccc11302e6 0x63c2548b770f4e 0x2545cd843d078e) (w 0x1b042c2800b197a 0x12fc231846f08d2 0x42c40243c7936a 0x78411644638226)) (q (w 0xe62116c2791c66 0x5cc083810b078e 0x27720b9c11301b6 0x128a116c09f045a) (w 0x45843a043999db6 0x8b41cc839f0742 0x472455a87a7031e 0x5cc06d809f0016))) (q (q (w 0xf1e089810b020e 0x224443785f1112d 0x3bca234c88b111e 0xf1c42945f182e6) (w 0x15dc1aa887693b3 0x1dc43a6878922e2 0x3a4c83f84d70ef2 0x11345bb83a50d7a)) (q (w 0xffc76c84a90fee 0x11fc07789d91d5a 0x113c1e387fb08c6 0x119c06d810b156a) (w 0x92c0b98f8101fe 0xf642f844678226 0x3bc35e8e9309ae 0x3fc227846308fe)))))))) (q (q (q (q (q (q (q (w 0x22222f8c24b02e6 0x1d344cb91710a2a 0x276607f87930f12 0x231c6d382151afd) (w 0x27646f4888b1c56 0xe942f881891492 0x13c65e84a90e22 0x61c0a491cb00a2)) (q (w 0x3e0407f84670232 0x41c125817308fe 0x2ad422783c70ff6 0x61e06d81130216) (w 0x293c25181490731 0x42c0b980db030e 0x1b5408941878226 0x119c04a818688cf))) (q (q (w 0x274c26b41878226 0x428c42945f18aee 0x1b541e38113030e 0x46dc2bb41878226) (w 0x135a1e3c1a9089e 0xf1c22583a5236e 0x1d0c3a587710f1e 0x39124ecc09508fe)) (q (w 0x386c0c780470986 0x3ec45ae84490946 0x3a4c26c4b85812a 0x1e243b8847f0d8a) (w 0xe1c1a78b85078e 0x2940d4828313b2 0x11cc3ec43c78496 0x292463e902293b3)))) (q (q (q (w 0x135c3b887890ae6 0x1afc0ca86c51d26 0x2d74225818f074a 0x11fc07789d91f62) (w 0x2540c3846302e6 0x2e9226bc11308ce 0xff42c783910952 0x17c2254c44d144e)) (q (w 0x18f425483a5236e 0xe641cf8741089e 0x1e9c3a8822d0396 0xf1c3fd91c908ee) (w 0x5cc23f80ef0352 0x2540c38463020e 0x44c0858467156a 0x92c40084d701b6))) (q (q (w 0x386a0c3c1731012 0x5cc404422d8a36 0x4240998db28733 0xf621e3c1870226) (w 0x3a5422384d9089e 0x11fc0778805022a 0xf660c3817301b6 0x201c29981770fed)) (q (w 0x1e241c28575069e 0x2c045c144638e86 0x14c23189b905f6 0x12342038051008e) (w 0x119421f84c3097e 0xf1c644844f152e 0x42406d80ef0b26 0xf1e08983d909ca))))) (q (q (q (q (w 0xf1c24789410015 0x36c1ec810909ca 0x1ff41cc86c50226 0x1b1482743c7830e) (w 0xf1e4008187078e 0x29a41cc86c507b1 0xf1e08983c707fe 0x118e08981091819)) (q (w 0xf74329916113d1 0x15d2233cc811b66 0x403c29582fb0e56 0x35455d8df502ee) (w 0xabc0de87fd064a 0x194c55e89e9159a 0x3f5c247844f012a 0x193c247911724c2))) (q (q (w 0xbfc0e684670b26 0x36c0778a4124aa 0x1384084818702e6 0x14c0898463012a) (w 0xffc02883f3008e 0x3561e3839908c6 0x9c20e8935080d 0x374401481130136)) (q (w 0x35406d8187022a 0x205217fc3c71482 0xfec1ec86bd15ca 0xe6406a811505fe) (w 0x3560c380db08fe 0x5cc36483d91011 0x424505411581aa 0x27747eb42ff8226)))) (q (q (q (w 0x290492a8467072a 0x1441f98053031e 0x36c3668463012a 0x2ff4084818702e6) (w 0x45417f84e109ca 0x2a06ac11301aa 0x16fc2334325997a 0x36c92a8c811b3e)) (q (w 0x1384084818702e6 0x1fea1cac113012a 0x14c1ca89671602 0x101c2c9809500a2) (w 0xbfc06a83a1091e 0x44c084818701b6 0x44c08a8b07022a 0x456489844c81ab))) (q (q (w 0x61c01484e51635 0xbfc06d811485ff 0x3fa06ac11301aa 0x3540b98e950d92) (w 0x62a08ac1130212 0x1dcc50c818f0232 0x11fc077811509b2 0x354402809b032a)) (q (w 0x4561f381130212 0x113408a851f031d 0x44c606809b0052 0x374208ac0d5032a) (w 0x3540ca818716fa 0x215206ac113022a 0x44e345868f0cc6 0xe1a08ac2e11ab9)))))) (q (q (q (q (q (w 0xa6a0b9c83723b6 0x62e0e4831f1e26 0xbfe5e480d51f59 0xe5692281030ca5) (w 0x29421cccc5b05fd 0xae604e82b90c7e 0x2ef21e3cb130cb5 0x316473b43318662)) (q (w 0x320c0fc43d98b1a 0xe8c2658d96880f 0x16346008c0f1c0a 0xbfc1dd840688c7) (w 0x32dc2a7440787f6 0x119e24c83fb1256 0x12a657680ef185d 0x443a261c5b31b99))) (q (q (w 0x141c17f44cb8b1a 0xbfc67d8fc489af 0x445467544e18b1a 0x141e24c83fb155e) (w 0x3c022dfc09d1a15 0x44e40e546538d7a 0x361c1128f4d1c42 0x198458647738b1a)) (q (w 0x3545e28a1c9227 0x16345d491b513fe 0x14ac22784a8926b 0x274e4e981628953) (w 0x72a4ecc5fd1fb9 0x9e24ecc9d904fe 0xd5487549dd853e 0x5fc08c91889417)))) (q (q (q (w 0xbfa0c3c0ef030e 0x30cc52f48ed91da 0xe247a78182943b 0x24e2534c74d0e0a) (w 0x14061dd82ff0a02 0x479a49ccd011355 0x31948394ab581de 0x463255ec1df2226)) (q (w 0x128c5ed418b8316 0x48946598d79073e 0x38442c686cb0d8e 0x2b963608007000a) (w 0x1b049128f951af1 0x16346d08e110d96 0x9c42254aed95ca 0x2c8c20186ab0bce))) (q (q (w 0x24bc1ce839f16ee 0x1b1c3608f950ba6 0x384448882010d96 0x2bb4572858d1b42) (w 0x32cc1cf8bda925f 0x30846f786010d8e 0x8042c686570cbe 0x195e5088e111222)) (q (w 0x72c3638def1965 0x16341cf848f2412 0x195c70889110402 0x1aac32c4aed925e) (w 0x3a1c27685c50606 0x195c57684a30746 0x163450880591cee 0x2449789111c22))))) (q (q (q (q (w 0x174c1ce8b768b8b 0x2e947b287c71d0e 0x14c6028d8f057e 0x2444100858d0b8a) (w 0x1b5a2e2c92f1c22 0x8ac16581c90d82 0x335c6bc82c90016 0x24bc0f08ae50b1a)) (q (w 0x1b1c36585c51c22 0x2bb6165800a8caf 0x1aac5914b018f8e 0x100c73b8e8715f2) (w 0x195c508871100b2 0x24bc2e28b010d8e 0x17162c6891115ca 0x128c36086c717b5))) (q (q (w 0xec41da84030012 0x163402c87110746 0xffc5d343b58b8a 0x3b142e9802b0016) (w 0x128e2c68609038a 0x284424b848f0d96 0xe7c2e280590e22 0x195e363858d076a)) (q (w 0x174c1818d4b1b15 0x128c0e284e91d8a 0x1c4450886cb0c12 0xe7c2e280591cee) (w 0x1b1c2c683b50f8e 0x71473d44a38cae 0x1b2c3048f1b04ee 0x2416584030886)))) (q (q (q (w 0x1643888a110946 0xed43e3839f0b8a 0xed636086c70b1a 0xb3a251c3b11909) (w 0x12740054657861a 0x2f6c73f83c10d57 0x128c5df839d0d8e 0x14c36085c50b1a)) (q (w 0x2dea251c3b5180a 0xb2c1628e7d1ea2 0xefc5bc800b0d8e 0x1f1c5df86cb0886) (w 0x14c251839f0742 0xed42e2858d180a 0x24be3658b768947 0x128c2f086c10742))) (q (q (w 0xafc6294ae5876a 0xb3a57cc58d038e 0x384c57c8d8f03ba 0x71c32b4af98b1a) (w 0x2be41eb85d31c62 0x71c73d43d78b1a 0x8a41eb86d71f86 0xf0424e800b1f2a)) (q (w 0x1b1c5ed8e7f09ca 0x17142c683a30bf6 0xed425185e10d82 0xe7449743d795ca) (w 0xed425185e10d82 0x71c36386808caf 0x9c40b282c903ce 0x109c64a83bf0d82))))))) (q (q (q (q (q (w 0x16341dd8b230746 0x171432b83d719ba 0x2b941da84a30bc2 0x71c2e3868082cb) (w 0x79c3ae8ec483cf 0xeec0b28b230b56 0x195c1d183d718b2 0x1b04251824d15ca)) (q (w 0x5962c685c5076a 0x79e03b81290301 0x462a126c1d913b9 0x344470143b59242) (w 0x128e0d5923087af 0x2d4077861b126d 0x8243fd858d162e 0x393c6cc81db0406))) (q (q (w 0x7a477a918d0396 0x2d64ac834f0496 0x76e0bf88f50709 0x1fec2c78ccf1591) (w 0x2d47278d990416 0x265477a918d0396 0x5740b0836b06de 0x2d609a8959240e)) (q (w 0x6020aec29704e5 0x15fc5b5416191fe 0x1d0c183830d070e 0x6040b088f30622) (w 0x252413a806b04fa 0x8260f0907f044a 0x9ce0e588ab068d 0x1a3c346866517d1)))) (q (q (q (w 0x17862a385868b8b 0x2f9c1fd8fb31f5d 0x149c6a481508caf 0x146e28d8aea8ccb) (w 0x1fec4a491bb03d5 0x177c60183a29157 0xfec56d48ff8bfe 0x157425f8aea9243)) (q (w 0x24de5328aea925f 0x201a4eec9cd1941 0x7148ad4a658256 0x43e48bf8ac495cb) (w 0x45fc0bf4ac5865e 0x2c067dd87fa95f3 0xd3c4668c9914f5 0x2c1e48a914694f7))) (q (q (w 0x2be214ec29d0ff5 0x37c44074b138256 0x462c4c186a29637 0x1f2c35149838a62) (w 0x14bc2968b9496d7 0xbfc1f08c8096f3 0x2dee08284ae87c3 0x2a6236bc58d0dad)) (q (w 0x196254cc499175e 0x2d9473b44c38986 0x37225b2c58d1642 0x1aaa5bec3a31cee) (w 0x156c355c4e91856 0x27dc6a9889a9707 0x1d925c2d0030c3a 0x2e140ca8c110322))))) (q (q (q (q (w 0x17ec60283e70d9a 0x1afc3fd81651966 0x11fc24c86951966 0x244470884ef003a) (w 0x13c46878e772106 0xf046e39151233e 0x762c680051856 0x30141fc86bd1705)) (q (w 0x2d945be81650bfe 0x2f6a2ffc58d1806 0x1634004849d1796 0x2df424784e896cb) (w 0x17ec80d4b7d9cee 0x109c64a8b838ff6 0x2c0298227180a 0x2df402c801d16ca))) (q (q (w 0x2e0c2f24b658b1a 0x2a941fc82270e1a 0xfe62c68b7d00b2 0x2c355849d1d3d) (w 0x17fc00e8b6507f2 0x222c721888887f3 0x1aae077870c8bff 0x3d2c17d8b65900a)) (q (w 0x9841c487431372 0x32825bec06b04ce 0x3ec5be8a370e5e 0x2e0e05787fa96fb) (w 0x19e640886791ff1 0x3e7a2edc53f0bb5 0x1afc30348119f96 0xa7e0e2829f0c82)))) (w 0x3df2303cc6f0015 0x46418e4b859e72 0x2e3e6508b9100d6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312457154427036184838297629319208),(1,220453289410566),(11,846849518089030855946956030024),(13,963884132261617799),(14,8671010164364979265650),(15,69823362131476081516896302),(23,6494033124652630548619),(25,4612122900030191558685),(26,4649849668905177246855952763819621033412083729),(30,19109802627395240610011181250073182240),(31,19109802617489906538005272892369387551),(33,1008924524501147681),(42,1121499123834839191),(43,15717511525130361974661126),(44,129207784546474),(45,1103511113872875695),(47,1062978719843836079),(48,1425521),(49,72845455256526777952116878),(58,927828394320977935),(62,8486511180284925698087),(63,23575750664013640577925126),(64,1032479775902164654429017956383),(65,71032435525044950306791539),(67,539776616992758523024604848150),(69,136903090692231),(80,102816619053134),(86,63173310847859545213141137),(87,118210050777247),(90,6899906535768206827634),(91,995415378846400626),(92,41210753635845696407498759588218298414),(93,1035928528602734689),(96,309514329630138465305336471574),(97,41210611604508805926315721856813498400),(100,846853145309220565352855535686),(101,34456525915544701768908806),(102,28110587807869520008265734),(103,916177787583101432530488442964),(104,8080525187430506422427),(106,14161666199),(114,710606902395427608525661249562),(116,66498779238556251163148428),(118,8523382168580378509459),(127,15033958433),(136,950373333110866071),(137,7626810007714493832351594782195768),(138,9298276030114432458866),(139,9187460451637516640371),(150,1824007880823758854),(153,4685796232327512740683547532599351),(170,71032915280008501645238386),(171,1053937979980242959),(172,8597218666330316988586),(173,8523229028602338467990),(174,6457139642003507781767),(175,9334894774494520754291),(176,19647110820264355939172366),(177,12987052816778924843040),(178,1058472921126355058),(179,309521584070553915114050027549),(180,581898013425370781073156456587),(183,871582331471090706600543387680),(184,70730204160229230425260170),(185,792354167776081625900378226718),(194,16624574865262352122691598),(195,708172734943746126729409986591),(196,1135012671697158205),(197,1121499123834781831),(203,18136064221712409658892305),(209,9298276019114752237646),(210,85771571437601),(211,9150593986729276547159),(218,104576695600647841765367834),(219,869295894763380881),(225,222104838832168),(232,12617969311018801094687),(234,8670811988390866919538),(237,19647258430245742634549270),(243,10551947481160811274251),(244,842273745229897842),(252,1085484072322023622),(253,127006882013353),(258,8486322022506594091054),(260,581901640830118012546023940122),(262,7600878292668978028559),(263,105563720646689),(267,8634058125027579355278),(271,9150512881256066441231),(278,995413179554685074),(280,96768433111086),(283,131956630732914),(286,4612122915974116999197),(288,7707625169460437423097580949741640),(289,15705358542),(290,128452353101016640017219596),(291,136355147006072),(292,7748497303803239137394),(293,1581239),(294,1085494515534733454),(297,10551947455322220896270),(300,6369444173129812637842476311650351),(302,3288653839),(310,97318255845422),(311,9298212968722586116187),(313,463044889616795194943287378070),(319,1085468127255675049),(320,569516195771272647961903939699),(322,765690009562390577),(323,1080969473349263407),(329,33851841631294956146851856),(333,1121499123901980838),(334,97318121644078),(335,72846414752957380297089193),(339,284753715345052498618726211606),(340,240186664156269352916145717279),(342,9150593953747551846433),(346,17531416866987303042629638),(348,1085494517682266247),(349,8597025012095827361942),(351,100617462112370),(353,102816485367922),(354,99517816004722),(356,8338910223695779127410),(357,100617327632498),(358,102816350888050),(360,819754100241612915),(361,837768498751094899),(365,4612122915974116933661),(366,114859759342597481028821024),(370,309512515282083774287235506198),(371,1017933926738862194),(373,9298212981916725420093),(383,127008090284239),(384,1139531116678127770),(389,6863013050369096867955),(398,1058448728514576526),(400,8670938089180433309847),(402,7637843847213575454854),(403,136352328261814),(405,136351858475181),(408,767549120744280908782603853851),(415,1711502556964552764),(418,9298023790046486437952),(434,106115422871725),(436,6936818041062712983666),(443,9298140900131283918875),(447,37783211994004011390222378),(449,299610809352780439751368302624),(453,1085496716705521803),(454,623994324019910590635405590667),(455,13873000950870357991480),(456,1117019163707097185),(457,128657893761120),(458,69823399115038421580767366),(460,1121523315238363340),(461,216059672625224),(467,3579060206902842753046),(469,1085487920612253835),(473,9297807599668830658575),(474,10588994101595125514272),(475,37783396492986988307603485),(476,1040455772226904199),(482,309521584070553912365539541018),(483,9150580471538992431218),(489,986402131404865678),(490,995414828620832910),(491,56523739202121217682391154),(492,8892389116448593272946),(495,932332544376094859),(496,1040455773166624969),(497,29319845736435318991872026),(498,1139545409791606890),(500,69291121041790809157195973726378098714),(501,12765628834200420605963),(502,1032495794575179479080858001434),(507,1053963273782313099),(508,1058472920454709362),(514,579422134970316159343226077299),(515,8892389116448727556303),(518,1058442131310518414),(522,61479310120983581885907971940762877992),(525,537320986753730234229943689230),(526,113813212414094),(527,995415378242396298),(528,1067473522573025395),(529,111611974123661),(533,8671005642625087955083),(535,37783175050993312446734415),(538,284755831075917288663650066470),(539,7932924208295196278922),(547,114363102060679),(554,1080987069696835665),(556,16107815086),(561,8892389116448727556210),(563,72846451587902581052252274),(564,41875550224953371713215495445632253981),(570,132505379938449),(571,1085468127255666827),(572,9298167939323516395550),(573,1008923428546789520),(579,7505328435577908255056601729613842),(581,846853145309220564801958363154),(583,118211795902578),(585,120410819158130),(587,117112149532786),(588,120410953375858),(590,118211661160562),(591,120410684416114),(592,981904030141407347),(593,118208171581585),(594,981902925864427635),(595,981901281160478835),(596,547234484875516184432147161114),(598,106690950599804599530684447),(599,8523382168583599734931),(600,57491484122092335728539755907505143818),(603,15237528551280588808230),(605,162181455118376),(608,86871082803233),(609,113647624244424871515144248),(612,788217356501565579),(613,71032915284523648158122098),(614,56826155070416369027793036),(619,1121523315909517519),(623,977399330801049742),(624,71032915266509249380204658),(625,66497856869814173953056908),(634,1824024375511933004),(640,1040455223410811022),(642,1013431426891849943),(643,9335110967620418527346),(644,1098981675721973874),(645,123159866687693),(649,8080516178032161185927),(653,8154447287109207810198),(654,4685783854137226491796772124737650),(672,63140865400600210088290008187105935388),(678,139103053766856),(679,121510733349021),(682,15089792466903625818127),(683,4685689757393953241241532473016346),(684,139103053611165),(685,136354476007629),(687,131956428505135),(688,1013430326775996573),(689,871575679870109442291643645984),(690,96720965439677298989531168),(696,131953609793590),(700,1414228693312036906),(701,1121530463204606041),(702,1013430327111704715),(703,6899906540717217112215),(704,4665493998454194643506903682244640),(705,1589806406348177440),(710,129208120270962),(712,15436898419),(713,15705333875),(715,309521584070576447957808676896),(719,968387731620216967),(730,16108011627),(731,36573880323514957748928556),(735,968387731083411591),(738,62476170258213150600719049684406378540),(740,824254950485975175),(741,8634008573885799587975),(742,932345739991900206),(743,8080516178031825469574),(747,9298212968722585886781),(749,309521584070576445756839034909),(752,8302021240248908120221),(756,128658296782878),(760,240186967199498103152342990870),(763,33853944816841031007215656),(764,1085497268139065425),(767,4543799551108154024646519560601626),(769,1058458625931321514),(770,8892375592454766067885),(771,8338914710249687531634),(783,14905473672996545216558),(788,36574175444400737622622240),(791,7708107968795989421022639869624376),(801,11843327641718031310870),(807,134705409843314),(808,134705409581170),(809,9187559541825710022831),(810,124808731189362),(811,76171182131347190535807111),(812,134155586650226),(813,134154512908402),(814,1099002567986659442),(815,124258908258418),(818,66499000662538279307149450),(821,36272091640008665385730100),(822,931043344219167655751412285492),(823,128658297241686),(824,1139547610090455154),(825,136905641074802),(826,1121520564580032626),(827,1139528917520367730),(828,9150643533480057020530),(829,134704470073458),(830,36574286084320138514333728),(831,1135041810500321395),(834,7708187196958688130282974519984208),(840,131957100593242),(841,4868357715824158270990247675609110),(843,68613440169665423645761651),(844,1121514516997365874),(845,131957033476281),(848,849264650346164774728439889952),(853,1040449725315268631),(854,1117016967099867250),(856,132504104607790),(858,131957100298294),(859,134705007009907),(873,213856219643910),(874,100615985488010),(875,76171477279255116050219122),(876,213308745809960),(877,220457719136328),(878,222652312666118),(879,224851335921670),(880,224853617901608),(881,3449143),(882,3514655),(883,3547451),(884,37782916774058281973399612),(886,118211594018951),(887,3481873),(888,252565158260658866960564805638),(889,309514329630174497402702397472),(890,120410617782426),(891,8523238035801190350995),(892,224307486441571),(893,309514329630138468605683433504),(894,990912328638914707),(897,128105185640615),(898,3547423),(899,1139539912234213546),(900,554659706595276793534137548833),(901,3187043),(902,1040449725315334286),(903,3187015),(904,1058472919582457970),(905,11843327642267988451354),(907,36574286156395326617550880),(908,32038231518424478720802822),(910,96722736381093845670412320),(911,222656742391880),(912,3383599),(913,8855301908088200896543),(914,34456378341592113233592338),(916,9298276025712023183453),(917,2892087),(919,10588683330128273858582),(921,3547447),(922,3383611),(923,3416379),(927,14020088512500852293692),(928,64685206127272410331078795),(934,3547457),(935,1062974317032202355),(936,1085463729074856075),(937,3579064710499651502097),(938,1044962122311065775),(939,842269349062525062),(940,1022601344229814078840305811543),(941,224306009833544),(942,616562451916671906465533198450),(943,179775788908616),(945,14352044313792586801162),(946,1008911880251637793),(947,3383631),(948,3481935),(949,3187027),(952,3383639),(953,8855495628299160641650),(954,284755528881373903497283764246),(955,3514711),(957,29319698144468883111936022),(958,27808651527870649867649038),(959,6899902034917492613235),(960,3514715),(962,19647258394216945615552526),(963,581891969423525057927769604234),(967,3514721),(968,1062978718568669323),(970,102266997989527),(973,14462751814677760114728),(974,1085496714557874315),(975,1085494518957662409),(976,33853944816845430664527916),(977,8486326530506415587471),(978,11806208973589243494429),(979,7896138809287613046923),(980,124255217016946),(981,3416435),(982,3449203),(985,186372858675272),(987,8486488679886492393677),(989,37783396497499936803749944),(990,10551947470165694996494),(991,284755830743754298146871984154),(994,124259646742642),(995,124259109585010),(997,3416445),(998,70730683825120790760251596),(1003,3383667),(1007,16108011726),(1032,240188478504301524285701414922),(1040,58035339135439730027274273),(1046,1017933926738837618),(1053,1292580927314640918),(1059,1085481321395208337),(1062,113262583988288),(1063,128657894260832),(1064,16108011694),(1065,16108044462),(1066,9298276029016866521177),(1067,76168193357941247314985006),(1071,9150593984536427307062),(1081,9150593984536695742522),(1087,1059731987518848873676346228762),(1091,846816881224440323224990384150),(1097,1013397337870090382),(1100,7018337710537631101633530939990094),(1106,8670956116774760267930),(1109,71032878246906565814698030),(1112,126458871267424),(1113,9150666047630171045977),(1114,581898014790542441863391010931),(1115,9298167937122211668057),(1127,7674777888649368551563),(1129,1062978718636040331),(1132,4340945741489597362302450498011150),(1133,1058466322848080019),(1136,9298239943588489093232),(1139,777502511240898437642916806682),(1141,126453434687504),(1142,1040453024387555530),(1143,37782916774043986778521632),(1144,113813011112078),(1145,3383583),(1146,2629919),(1147,19647258389713345988214801),(1148,10551947470165694996502),(1149,103366643605651),(1150,1058459725644292241),(1151,76473302905780356982857842),(1152,1884273),(1153,1966310),(1154,309519467786282299260091490318),(1155,3449209),(1156,36574286156377732552253472),(1157,8043748803866770071667),(1158,8264979067335235330075),(1159,8855473062466563088465),(1160,1058473471284658290),(1161,83022993858674),(1162,8855148803293056737310),(1163,8486340029207381065789),(1164,29319698112917294823981078),(1165,3088737),(1166,8486470650642897944723),(1167,36574286124865180886564896),(1168,8670956121173276180594),(1169,710606902247952746125117874198),(1170,2072806),(1171,3088695),(1172,131956832206944),(1173,1058466873409683663),(1174,116010826260627),(1175,76170591772482038731997334),(1176,74962256293718162583183475),(1177,1080990369574109323),(1178,71032915230462858631528562),(1179,8154447287109207785622),(1180,71032915311550745426919631),(1181,116562259992721),(1182,71334740879533037279838348),(1183,8523364136589078978674),(1184,8892299034010014236811),(1185,8486466158039661658246),(1186,990912328437907595),(1187,1040440377856114857),(1188,1058448728514674830),(1189,8486434621845811880075),(1190,136354877866097),(1191,136355549855864),(1192,8486344547104082747565),(1193,1966183),(1194,86441553801713007995387935),(1195,1117015867454455957),(1196,846779546565165170),(1197,123158187483167),(1198,15237960912789815353375),(1199,12987471686730588627024),(1200,8855301932278463569979),(1201,87971601735822),(1202,131956831895610),(1203,8486322025257252274310),(1204,3732416480631746550397719739105311),(1205,1044962120431624238),(1206,842271545871089778),(1207,1013423728900579470),(1208,968374535870169230),(1209,11437526296992653131814),(1210,11806479192865622130736),(1211,1135043461982617785),(1212,13423141001),(1213,118211527385238),(1214,1085495068377850032),(1215,2629947),(1216,309514328670813196232205615135),(1217,37783211994024354503131168),(1218,932341340871843994),(1219,968361341193633926),(1220,2892097),(1221,1445708812874547232),(1222,1292586425543950368),(1223,309520072249192106574746091552),(1224,309521584070549411513952895005),(1225,120407060603014),(1226,102814874558598),(1227,3383643),(1228,1589821252104175642),(1229,2842939),(1230,2580767),(1231,542278794823679445675146977338),(1232,37783396492986990186684445),(1233,8265136760946588352608),(1234,29319845686888028388589600),(1235,123623216985036756824997898),(1236,1013431426891784399),(1237,1040449725382910154),(1238,986406530055225478),(1239,1139531116141191322),(1240,69823546729544850863652978),(1241,131955221282874),(1242,123709286916303),(1243,120407194820742),(1244,3383607),(1245,1445722008624758840),(1246,2629943),(1247,16108044494),(1248,284752808613717738307371589654),(1249,16926990787607296603275286),(1250,3449175),(1251,131956832157786),(1252,26599578080260235488083990),(1253,36573843362474465589395478),(1254,2547999),(1255,1292563332980850710),(1256,1040432131183337622),(1257,12655011423452152913952),(1258,9150593972441799458873),(1259,932333094467510411),(1260,72846451511323793389117610),(1261,76170997641370311213834382),(1262,11474266657253639839758),(1263,213310893555784),(1264,131955221053470),(1265,131955221332032),(1266,1058459723630952587),(1267,990912328437547147),(1268,788217906391629963),(1269,131956831813771),(1270,29319845722916825407553568),(1271,986391133402873998),(1272,986407080079843475),(1273,579425459257975626493840007265),(1274,102815008776326),(1275,9298140911124588765262),(1276,788217356300238987),(1277,842269348257251467),(1278,1062978718233223343),(1279,932341340804694166),(1280,1425515),(1281,1917102),(1282,102816619585650),(1283,1012749804700512923612082479144),(1284,15385107038258567241778),(1285,11584848044704326213661),(1286,123698749366295),(1287,842273747645841542),(1288,1062978720179241074),(1289,1040427732532715665),(1290,123160000913441),(1291,74959267578856266007511130),(1292,3416411),(1293,34760011924706101771321366),(1294,71031328720404924974973062),(1295,1085494517078237230),(1296,864778000343892001),(1297,36574175444400187866800160),(1298,131957100101662),(1299,1044962120432017583),(1300,1040432130981970062),(1301,1842040971433844776),(1302,126457662914590),(1303,128656686170142),(1304,1134992872366907451),(1305,8486340029205837258813),(1306,7932937721842857205875),(1307,19647110820264355939139598),(1308,986402128519151755),(1309,8265123215508995563547),(1310,932347939015483531),(1311,8670987641972487217325),(1312,16108044518),(1313,8892172917275381571719),(1314,70730241089747271422132338),(1315,128657893621807),(1316,1135030266030686301),(1317,129206173802669),(1318,1135039063399211180),(1319,1080987070167130256),(1320,1040445877024571527),(1321,11806208971939372072977),(1322,6936818044912748806259),(1323,70730204160228680669446282),(1324,3039553),(1325,8634062630277010899082),(1326,1098993768202395762),(1327,6936818045460759527558),(1328,9298023808194401697969),(1329,37783211921949166198521888),(1330,119850727104539),(1331,3039543),(1332,1072108970650359255324858507286),(1333,710640149700285549333606301718),(1334,102816753819802),(1335,98967926169768),(1336,27808651527870649867649046),(1337,101716906614956),(1338,711654507393851420),(1339,8633918497494601515146),(1340,1135043461982617789),(1341,5111721875293160009187239610023997),(1342,9298275992726473170974),(1343,113810124955694),(1344,986391134678147211),(1345,1400686012351053880),(1346,113811198697502),(1347,9150639008432972570679),(1348,623992811276126011666770133146),(1349,13651153631026661179442),(1350,8633913992245169733770),(1351,76170591763467142023053466),(1352,136343804387383),(1353,19647221536763092773609498),(1354,71031291804385585078034547),(1355,132505379938511),(1356,8670983145520625279090),(1357,8523368653384993456151),(1358,932333094467453063),(1359,129207784136843),(1360,1058466322848465038),(1361,770066411365351035276938838048),(1362,129207784038539),(1363,96718529974000387191210001),(1364,9335137998015013806255),(1365,7084369466306188484638),(1366,8043748803868984664179),(1367,1139531116342493384),(1368,986406529451647123),(1369,8634062628074900676755),(1370,1040432130980995095),(1371,139100906021032),(1372,990912328639144083),(1373,103915594293390),(1374,71032730817071915745009831),(1375,11585073225236054728730),(1376,1085481323139809415),(1377,986403780672577675),(1378,4421956529798799172582221770121238),(1379,1040455769877454919),(1380,15705161775),(1381,118761685377159),(1382,1080969475833340048),(1383,1013423728900710542),(1384,932336942758183047),(1385,8486470663288824971407),(1386,93469629595694),(1387,8892299034010014261387),(1388,16108044367),(1389,986406529451376754),(1390,569508639874179046496250413171),(1391,1040449725315760270),(1392,968390482010407111),(1393,121510196109427),(1394,8671005642625155195053),(1395,792729752423358603),(1396,118211594215559),(1397,995413729243398294),(1398,824257147361607794),(1399,936862535503962271),(1400,968388282987135177),(1401,71032915212461103364759598),(1402,123709622509772),(1403,8080637788417044865139),(1404,18136064199188913963876374),(1405,136352328261805),(1406,29319845682366284872990737),(1407,123709890977992),(1408,9187537021624724111406),(1409,8892389088408227872910),(1410,1058442130840871051),(1411,41875550185329618828039415127968317470),(1412,932356186829086879),(1413,871585958248666644077842006032),(1414,134150553231474),(1415,9298240006266692165771),(1416,1085496717980688557),(1417,27505276271257128777539606),(1418,96768432914478),(1419,842273746773524594),(1420,842273747041992818),(1421,131951059804241),(1422,128658297323616),(1423,842274846687944858),(1424,986407080079573106),(1425,9003029041347177382002),(1426,1017933926604423282),(1427,1837521980254511180),(1428,71633466912552109795049504),(1429,1058466322915647686),(1430,118211594494102),(1431,118209782145162),(1432,1017928977057505394),(1433,581894387828566615445524963443),(1434,27808651491856696322809878),(1435,309504657042854804172140847118),(1436,127007620407462),(1437,9150449851753615007760),(1438,16926990841650492131688462),(1439,130304812982440),(1440,15975443353523779272733),(1441,9150639029331613376646),(1442,32342344752912628957028366),(1443,134702725243050),(1444,26599578080272879938953242),(1445,29319698112917294823981070),(1446,9298194926832661831741),(1447,10551803340134145040406),(1448,716158662280880270),(1449,86871888756769),(1450,1040449725517127830),(1451,12765709902292852490266),(1452,9334998371030180708458),(1453,1013413832088191132),(1454,114363102093451),(1455,240188176272918688670088126495),(1456,29319845736440270149648410),(1457,32039412254177976394006534),(1458,1040445322906222615),(1459,19647221500728248306376718),(1460,1085491219147604110),(1461,1878069771875745884),(1462,26296202859679909463449626),(1463,4746653365566915461932288912212102),(1464,1085494518957400233),(1465,12987052816778052313120),(1466,8670987639222433071242),(1467,76171182131349938308202610),(1468,307044495029292585181373857844),(1469,8523382168583600005267),(1470,4685749151916334920945208932958239),(1471,869290946491195534),(1472,76171477238713925323776114),(1473,118210050646062),(1474,6863017558367844589683),(1475,3911169165215450349574),(1476,116009685147786),(1477,581900130816564151433211117614),(1478,842272098110136459),(1479,708172733763010338040922243103),(1480,10551929453568162258970),(1481,846816880043695580120248672326),(1483,100617193595030),(1484,542278793642921171429886263318),(1486,60149335686491133622616095),(1487,453139555803097756709925568650),(1488,8523413677836462268531),(1489,708177871660773688811612012558),(1490,1121520564311597170),(1492,1040455772629491847),(1493,517286689366230118061172669833153459150879),(1494,581901340000755290431814746247),(1496,9297870661063897899023),(1497,12765561280205473407007),(1498,517249968773450285720801619279105248075823),(1499,74961665925842512922607814),(1500,74961665925842512922607766),(1501,9298276030116244635762),(1502,11437373169657520209951),(1504,8670983144970466771151),(1505,869297544366383261),(1506,98416425255046),(1507,8265136746105329164432),(1510,37783211921946417352228890),(1511,8634085146075185004577),(1512,128656686448704),(1513,1008911880251736097),(1514,1032495794575179479632694444058),(1515,981886983818403975),(1516,828762947421626482),(1517,76171477279255118197964914),(1518,1040449725516537879),(1519,1058448728581857422),(1520,309519165923766794971811274812),(1521,940939013525403965817992208413),(1522,9298240006267967611082),(1523,76171182131347190535807180),(1524,33853797224871843798065196),(1525,13651113095330674655303),(1526,1058466873409667279),(1527,30830486416546749686562822),(1528,120410079993883),(1529,10552235715936553009183),(1530,118207567044691),(1531,8523382168583667310797),(1532,8670983144970063831185),(1533,29319845722916825340444701),(1535,68004143636384615990812698),(1539,8523233532200489115763),(1540,1044962121573015718),(1541,1139534962686836850),(1543,1085496717980950733),(1545,1040449725516931207),(1546,9150593985088197378198),(1547,126457663143994),(1548,37783211944481459865616416),(1549,37783211944482009621430304),(1550,623996741355054502675345465458),(1551,1058466873409265803),(1553,14905428604010761609222),(1554,127008761258150),(1555,30829305680793252013359110),(1556,309512515282083774287235506190),(1557,1040450275608019079),(1558,6899902032168378056819),(1559,29319845686869884500394006),(1560,15200680102428179562528),(1562,990912328974688403),(1563,7637780809464249835658),(1564,777500097263769101223275757627),(1565,1445724207648178236),(1566,1445719259778662482),(1567,1085494518957351078),(1568,842274297670320242),(1569,1085484072321605767),(1570,129205167022126),(1571,32038452888361113923944458),(1572,76171182131349938307481675),(1573,1843415),(1574,1589839395187032124),(1575,37783101264017565484982304),(1576,37782916796570231252451357),(1577,8560329705972183711912),(1578,6863013045421294633075),(1579,986399381619105906),(1580,1085496717980852429),(1582,1121523315976560841),(1583,11806479192865622130720),(1584,990912325082046578),(1585,11806479192865622065184),(1587,842273746773524627),(1588,1135041810500395123),(1589,10403111055),(1590,842273747646120104),(1592,130306826453197),(1593,986403230916870298),(1594,544757697290793402271590924428),(1595,846779546565034098),(1596,1121511768487010418),(1598,932332544577454225),(1599,623994324019996184869802205299),(1600,1044962122311327951),(1603,465519862632012312703719866513),(1605,8080642274973436698738),(1606,986399382491603098),(1607,37783396492999085485949016),(1608,6899902034917157068915),(1609,114363102224523),(1611,1040445877025063113),(1612,6936818041062914310258),(1613,1085494518957334663),(1614,36574286124867380446691360),(1615,1842034374364004401),(1616,10551929453568162258958),(1617,34456489031063754745643026),(1618,120409073868934),(1619,113808983597131),(1620,69823804979453883109982376),(1621,121510599155912),(1622,1058460275534053515),(1623,8265006121922577219617),(1624,1121520566325100658),(1626,1058460275534569670),(1627,1085485721589465289),(1628,972895727683526770),(1629,986384536400289931),(1630,932353985255563403),(1631,113812742193227),(1632,842266599142613106),(1633,76171477324280667164786838),(1634,12987052816778589241376),(1635,1040445326933483655),(1636,990912328840200339),(1637,1040455772629557383),(1638,1044962121035858055),(1639,1044962121035997319),(1640,981904029939548275),(1642,1040449725315375251),(1643,9150666051479267909830),(1644,34760233285634986286137366),(1645,72846304045475188767637681),(1646,1067469673812541582),(1647,936862535436583047),(1648,12618090910408166268950),(1649,12618090910408166268998),(1650,309521584070535900715876286496),(1651,131956428595296),(1652,11585253399457786454071),(1655,9298217483318605267078),(1656,106115557187752),(1657,8302021240799134081227),(1658,100063678832697),(1659,12081004585),(1660,104576326562183576145059869),(1662,68613440138143526198296711),(1663,972895730905047175),(1665,128656686366774),(1666,9150666051479267565703),(1667,579421832554398342737652990090),(1668,14020088505352482938909),(1669,968387729405624455),(1673,103916399558813),(1674,1842004685268148230),(1675,11806479223652350337056),(1676,1747432393037717551),(1677,37782289463144991374442527),(1679,240188176272891670371462545434),(1680,123709890822301),(1681,76170997623352613364146330),(1682,6899870500923471126662),(1683,102816485294234),(1684,29319808829438023770046493),(1685,8338914727845095194738),(1686,1040428282691068039),(1687,1040445326731919498),(1688,106115557032093),(1689,1058449279075868826),(1690,1040449725517127703),(1691,846779544618819698),(1692,1058466873409659027),(1693,1085463729074946190),(1694,113811198722191),(1695,932356186829086859),(1696,72846303838287613058605191),(1697,85771571175457),(1698,896312544523829383),(1699,124807925784691),(1700,120960977551507),(1702,1013397337870123150),(1706,8486367051903113371681),(1707,869297544567799922),(1708,71032730812578762820239498),(1709,71032730812578761746538634),(1710,9298276030114432434290),(1711,72543814313632103021019278),(1712,128657491869786),(1713,1040428282355720238),(1714,103366643761299),(1715,1040448076048335047),(1716,76473081472792229632860314),(1717,96218677100583),(1718,1008893188419747873),(1720,1139531116342476954),(1721,9297870667657008095262),(1722,8080651300866537078923),(1723,1085494517682487497),(1725,8523382168583801094294),(1726,309521584070576447408052830240),(1728,9298023808193931870364),(1729,9298023808193931911324),(1733,8338874179505261527154),(1734,70730204160225930347012234),(1736,8633913992245169840270),(1737,968387731083485319),(1738,594281042588184021138830131342),(1741,37783211921949165929889821),(1742,1040432681274695830),(1744,8523413684433464967302),(1745,10552501410720838311962),(1746,5111763977948954719381432126767249),(1748,1135039063399309484),(1749,41210611604508806885528399841291878432),(1750,1040455773166624934),(1751,1135043461982658749),(1752,1135009371148263485),(1753,69823804979453883109982342),(1754,916113412467674390415538610231),(1755,129204025663563),(1756,15385102504420222361626),(1757,8486470661086043594866),(1758,11437499272096421175334),(1759,1044962121573064870),(1760,128107534688406),(1761,1135037413930401981),(1762,932341891634372743),(1763,127008760782983),(1765,76472638732920062094139546),(1767,96718677547955175890878481),(1768,117659959222411),(1769,8523332624586430890122),(1770,8523224525001234464906),(1771,8080637785666051260531),(1772,932341891298746414),(1773,1121528813870399654),(1774,1040445877024710791),(1775,916151799441142539984130727986),(1776,1035947225669755014),(1777,8523364149785433104498),(1778,968374537145409671),(1779,990912325216264306),(1780,12987642854850899345440),(1781,7600896314770914394139),(1782,106390084357094681826557981),(1785,26296202859679909463449614),(1787,986391134678106271),(1788,788217906391597191),(1790,846779546095444138),(1791,130573139157396080288268344),(1792,752189109372567687),(1793,6936818041063652671602),(1794,1099002568590942322),(1795,96217938935951),(1797,69520872336584250657857686),(1798,986399381686542483),(1799,8523413693231168536710),(1800,1058472919313989746),(1801,1058473471284396146),(1802,102816753819818),(1803,101716571013289),(1804,36574286124867380379582496),(1806,76171182131347190535807123),(1807,6862977020473640075402),(1809,1139539913509036205),(1810,842269349196808334),(1811,15436726319),(1812,1135026963334570077),(1813,8264857502583775559738),(1814,7785363769252576936051),(1815,833266548525547670),(1816,9150666051479267647654),(1817,932341891634405515),(1818,136355885252797),(1819,6899906538517120073863),(1820,9150666051477992497287),(1821,968370137823658119),(1822,8265123215508995792923),(1823,9150566931048664883227),(1824,96722588789153246367678496),(1828,130869429999517199419834399),(1829,101716906614955),(1830,1058470170803527855),(1831,842274846889312426),(1832,1049437680969285774),(1833,571992983282041853086264336499),(1834,11806461178465904492561),(1835,1040455770549117063),(1836,765704855117422638),(1837,96768768532615),(1838,72844680538322124993282214),(1840,1053942929327112222),(1841,1085496717980590253),(1842,1058466873409249419),(1843,129758144512139),(1844,12987016787981905813536),(1845,70729023460508926341406892),(1846,1053944579802652841),(1847,66499000698567076326113426),(1849,1117024664621359272),(1850,37222278495847171376844260680000602142),(1851,1058472920589369458),(1852,1121523315976298665),(1856,936862535235395630),(1857,126454440779806),(1858,981901830581215370),(1860,8892371091604051705991),(1861,8043694749126906568850),(1862,1058466322915647630),(1863,1013423729169260689),(1864,123153423212631),(1865,136354474958935),(1866,136354475982937),(1867,11843354666614263267366),(1868,1049459124130234482),(1869,96768768655499),(1870,9298167930527289598045),(1872,1085481321395085451),(1873,4746653365566915461945481910894726),(1874,842274297670262931),(1875,6936818041062713122950),(1876,9298167934925336166493),(1877,29319845686888028321480733),(1878,1058466322848104590),(1879,767611684168065468537604784168),(1880,9298086833846011830353),(1881,7140032177226189398194071995605024),(1882,103916131229846),(1883,1917158),(1884,824246703410618515),(1885,824250001945419890),(1886,3579439765654531617179110517549393493321203744),(1888,4219253764885110406635521900691482),(1889,96768768565387),(1891,720663362090942603),(1892,1058472370967634059),(1893,1058466873409658961),(1894,1085481323139948679),(1895,6789226074074862731402),(1896,932341341542989970),(1897,936862533691826311),(1898,12986944727088460570656),(1899,9298240006267967209642),(1900,8671005660219421343883),(1901,986402128183541899),(1902,846818694760842776950768074774),(1903,67706930173310499835478155),(1904,8043492070650799120522),(1905,62266173752288553118916752),(1906,819742004003135622),(1907,1085496714558021798),(1908,132506184826913),(1909,1040432681274704047),(1910,102816485187731),(1911,62871780364736984255660168),(1912,7600770212331275804806),(1913,131957100642400),(1915,10551803340134145040398),(1917,9150404784419448447030),(1918,65893947393870761792094364),(1919,1040455768535589002),(1920,9298240006267967332527),(1921,1098993770350174322),(1922,8080281956762583310425),(1923,1974396),(1924,1085463728873414798),(1925,6899906535768945041562),(1926,8671010148973494280327),(1927,8080516178031825715357),(1928,1098979476430282866),(1930,101167351849095),(1931,2535585955985303265378411156332566),(1932,842270998598623371),(1934,968375087236792467),(1935,1040432681274720431),(1936,120406858768467),(1937,13023964332520536506428),(1938,1040437628540108969),(1939,8080516174183870578843),(1941,8523364137141049614495),(1942,11437499272096421175318),(1943,1139513522210095258),(1944,986406527370879090),(1945,15101272279),(1946,1843324),(1947,846779546028318867),(1949,15705358383),(1951,100061396852759),(1952,117659958239255),(1953,106113476558881),(1954,6863013051470286495859),(1955,1916975),(1956,986406526230118514),(1957,11437373169657520111647),(1961,117658348609675),(1962,1135043461982658745),(1963,71032472544640484764606578),(1964,1008920128266493985),(1965,87971601793159),(1966,11806425149670160719904),(1967,1135036313881682090),(1968,9298240006267967348906),(1969,777516413555760094553181634604),(1971,8338910223695174844530),(1972,8523368657782637453447),(1973,118761685672083),(1975,93469830922286),(1977,1824026575072108616),(1978,8523364149783822516369),(1979,98967926202513),(1980,1837537373954220104),(1981,117578587760862821385158673),(1982,6863017558368784269427),(1983,1085494518957334697),(1985,9150666051479267631279),(1986,10604478497),(1988,837769598262911122),(1989,990912327095312498),(1990,1040445877024596103),(1991,788217906391629969),(1992,788210208870621322),(1993,1058442681200550027),(1994,1135036313881665675),(1995,74962034730104752700743818),(1996,106390084321065885076029457),(1997,2072609),(1998,932332544376094855),(1999,1747449987975569480),(2000,8523413693231168536719),(2001,37782510950181810334679046),(2002,38386042735230309766337391595998986354),(2003,968387730009702535),(2004,932345739992227975),(2005,2398346971400487747601),(2007,1058466322915647623),(2010,26599578134303431016497166),(2011,8670992152169519866010),(2012,1751932692720738310),(2014,1085496716705767594),(2015,1085496717511073962),(2019,8486515704233438339277),(2020,11437733493362508881970),(2021,1751930493697449994),(2022,17833574498879822037737478),(2023,14020088509750865256508),(2024,213862125977699),(2025,8195009592078595304595239553302568),(2026,968374537145081902),(2027,131956630470770),(2028,71032915262005098922950770),(2029,1058470171944542347),(2031,129206173704365),(2032,1625868191467806792),(2033,10552217703737335218207),(2034,1058472919582482546),(2035,103916131229862),(2036,6863017558368448749683),(2037,101167352037399),(2038,7505105637502890508614596360028190),(2039,1121523314097250473),(2040,623992510224929416717212721184),(2041,932341891634348167),(2042,96768164479022),(2043,1040432130646196270),(2044,1099007517198532722),(2046,1414215499172503594),(2047,126456319918127),(2048,932341341542989959),(2049,123159127523375),(2050,131953878229050),(2051,16107815019),(2052,13023964301730452537376),(2053,842268247806033966),(2054,136351656190009),(2056,117659959279639),(2057,1917007),(2058,1917134),(2059,824254950418817166),(2061,16107814959),(2062,8855301948774091194429),(2063,792356585258722879859044245536),(2064,1062978719373934731),(2065,9298140877039728304144),(2066,9334894775043940892811),(2067,65893393987035604224016527),(2069,15975290212992829071374),(2070,86742825904327641916506138),(2071,8043744286519219970071),(2072,11843201539279130247199),(2073,981871590655615111),(2074,37782510950181813489213480),(2075,623994324019964650324212531314),(2076,8043618185727237677083),(2077,309514329703889412803088572422),(2078,128658095792295),(2079,113643491624268673533354039),(2080,869297544567668850),(2081,4868238865723254535751849076211744),(2082,111829881506892948957519927),(2083,9298212975316300472413),(2086,10551974491763392094230),(2087,136352328237113),(2088,8671005660219421614219),(2089,9150639026031869763671),(2090,7121289990347640938609),(2091,86871888371745),(2092,1966127),(2093,126456722743360),(2094,1687599),(2095,968375087236538482),(2096,9298275991627162722397),(2097,9298086840441269624910),(2098,100616656707630),(2099,123155906691105),(2100,1966159),(2101,1966286),(2102,11806461178467179749408),(2103,126457663193152),(2105,71031291808897980798419078),(2106,68312278770055771986509938),(2107,986402131270672523),(2108,106394770266998495117058080),(2109,990912328974811250),(2110,8080619774019407945867),(2111,1499200),(2112,1058470170803527819),(2113,8523373161384681005198),(2114,119310837670039),(2115,1581103),(2116,517287686287229437162144277877113368412192),(2117,136355548954671),(2118,16108044335),(2119,1581168),(2120,1884207),(2121,2535585955985303143781221217329166),(2122,1917121),(2123,86446239585456102966550550),(2124,1040455771018895529),(2125,1085484072322023566),(2126,10588822942266880737311),(2127,123155906789409),(2128,16108011567),(2129,1058460275534192779),(2131,37782326473739374294351901),(2132,896319142465953906),(2133,1687665),(2134,8523364149783822516363),(2135,986406525491798130),(2136,8080498150988194070662),(2137,106393220434204796455190560),(2138,138546586230899),(2139,299616249518986732075724759071),(2140,932345738918355079),(2141,1581152),(2142,8633940996796946661425),(2143,8486484144393913065499),(2144,106114751733806),(2145,74962256293718160435437736),(2146,4543646026293627706599692049244219),(2147,74962256293718160435380270),(2148,1040432681274703918),(2149,138554170458236),(2150,138553901826172),(2151,29319845736435318991872029),(2152,1884239),(2153,1884366),(2154,97318390079534),(2155,8523364152535823220878),(2156,106114953125934),(2157,1917041),(2158,1966314),(2159,128658297012282),(2160,128658296766492),(2161,128658297274458),(2163,8486484127351483146333),(2164,37783396492999085485940824),(2166,37781108803955435071840270),(2168,8265123235304366096417),(2169,6752319075129433923726),(2170,123158188507169),(2171,1058466322847604819),(2173,968376736571383955),(2174,1581230),(2175,12987016787981636984849),(2176,1121511768352768114),(2177,136355146301553),(2178,131956831649820),(2179,8634085138376321482785),(2180,132503030833198),(2181,136355548954703),(2182,1058460275534078091),(2183,8670987648569691291822),(2184,945838393240854617),(2186,1058466323519627465),(2188,1040427732599824519),(2189,15705161902),(2190,126458468614234),(2191,571996610354788219239751999603),(2192,128658297061440),(2193,15705358510),(2194,16712024294),(2195,1085463728873414795),(2196,15348200029416728420384),(2198,129204093018158),(2199,8523287577596651708530),(2200,128657894522976),(2201,1085463728604979342),(2202,123158188392481),(2203,16980426958),(2204,1040455770481967273),(2205,11807033199941621514272),(2206,86871888109601),(2207,105563720744993),(2208,1425487),(2209,15436882126),(2210,138554170261628),(2212,8634058125027579117706),(2213,71032915140390865211629706),(2214,128656686399546),(2215,1044962121572802695),(2216,1040455773166362759),(2217,131957100331066),(2219,8043708259925788049435),(2220,8634044614227690414194),(2222,932341340871843987),(2223,1040455772025577647),(2225,215419400557778545337688121373),(2226,1400667868462891030),(2227,12765664862997775466522),(2228,132503030800430),(2230,11621840609843316252698),(2231,792727003308638254),(2233,1044962122311065646),(2234,1058448727910498350),(2235,132503232192558),(2236,27506087995559712257204238),(2237,9298167922280885215325),(2238,12765664863547799822362),(2241,1008911880117420065),(2242,96722736381154319414001696),(2243,9150512907648506642489),(2244,1058466323049865370),(2245,12987070831177367224352),(2247,41210408780411560557331122427602919438),(2248,8523382166934332252302),(2249,950359589014364275),(2250,12987016787981905428497),(2251,1040445325121503367),(2252,936862535235395729),(2253,859166961513258265664530341919),(2257,1017931725836279922),(2259,1013410532143898771),(2260,9150449853955188408377),(2261,8855419042361449373723),(2262,37781108803955435071840278),(2263,1085494515534741673),(2264,309519768837001462063827255318),(2265,8855446081008154804368),(2266,1058470171138973835),(2268,1058466322848489614),(2269,1058448728514699406),(2270,29319735037954830299922472),(2271,927828394523099279),(2272,747675611052908593),(2273,26297162157928485549760526),(2274,1966254),(2275,1121524412870746278),(2276,8670902060383414247575),(2277,1035945575932190859),(2278,131954281111616),(2279,7637740264971633303691),(2280,127005875298350),(2281,9150449851754554531870),(2282,1540347084392824919),(2283,9150666030035837517881),(2284,96718677800160054364004384),(2285,8855301933380122583070),(2286,65891069377486606404386848),(2287,136354878570616),(2288,8043428983966091583535),(2289,1085491219147350155),(2290,284753715308100463677694885914),(2292,131956831944768),(2293,138554573111420),(2294,72846340961464289745772680),(2295,8486322015906839584791),(2296,1589819052812550214),(2297,123323420671523352985853984),(2298,960756330244797690802749276192),(2299,6368939076971017257972522568499240),(2300,64685132308770368613965938),(2301,1581110),(2302,579425459663898571157869510815),(2303,9298276029017134923869),(2304,1044962120432017454),(2305,128104447197230),(2306,1058449279075876910),(2308,68312352552513623454531698),(2309,1058448728111824942),(2311,136355549659256),(2312,1085473073916936225),(2313,8523220017003292156018),(2314,1058472916428152946),(2315,4543710409148386094868209466605594),(2316,1058466323519627468),(2317,113809051148334),(2318,71031291772857637833588850),(2319,1932094823784398922),(2320,1058459725174530187),(2321,5030631862748276222603560121262214),(2323,1589803657770450986),(2324,132504037343265),(2325,8892371076209278574706),(2326,65894390201300223350005895),(2327,121510330515570),(2328,968361891486474385),(2329,8670956116771471474823),(2330,788217906391654539),(2332,824254950284402785),(2333,8670956116771471442054),(2334,8670956121173276352647),(2335,8670983143871089336518),(2336,8523238035801391882410),(2337,19109802617489906722472713629464903711),(2338,8523364149784896331926),(2339,97317987409966),(2340,70729798237272470224781450),(2341,1884385),(2342,1843279),(2343,8633913987295756763182),(2347,8892371098751481864399),(2348,1040432681274695731),(2350,1843247),(2351,1058448726903808046),(2353,131957100380224),(2354,1687726),(2355,1058448728715903022),(2356,623987673857896919475488555039),(2357,12885696545),(2358,1040455772025577518),(2359,94905288935630121780789279),(2361,52174531574125303540517569615538561070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273617c89cd02fd 0x44325cacdc11811 0xf047084b9b9276 0x21457a91b2974f) (w 0x2bd6226844509ce 0x7600e8027174d 0x335a52bca5715bd 0x88452a4ba78776)) (q (w 0x20c8df4baf86de 0x27443fd4083a376 0x24ac2128e8c977f 0x2c846dd858f2432) (w 0x37c06e80d7105a 0x1f2c19f865a9643 0x2d3c8d686ff0562 0x1fea19fc35901f6))) (q (q (w 0x2a0c5de43599932 0x1bc620886f09507 0x457c0f084431519 0x238647088e29793) (w 0x2caa5e5c0e51ded 0x3ee25cecead173a 0x26745054bfd81f2 0x190c3d24a0ba09a)) (q (w 0x300624190a68c87 0xfe2601c1e11d75 0x262c62f4c058206 0x2d647aa498b8a62) (w 0x456432d85d50d32 0x127465c8bd90596 0x41b447a8ca096b3 0x1f7c0b289be9813)))) (q (q (q (w 0x304615989cc981b 0x30864df8ba71481 0x21a48eb80fb03b5 0xb645bc4c339122) (w 0x1e2434685732316 0x1c0447983cb120e 0x2e445a4891916da 0x475c0d08b4981f6)) (q (w 0x316e47188691122 0x462c16c83cf16f1 0x1e24346868f0ae6 0x273438088f3120e) (w 0x179216cc17f1232 0x2c62632c8531fae 0x2408740b5816a 0x31ee15882f898df))) (q (q (w 0x320e3ef8773137d 0x24fa642c1431a6d 0x41c71b493f820a 0x2bf60cf8afc9913) (w 0x2eba64ac19b219d 0x388c6914baf8392 0x1e1e3c3831c9933 0x2e2659c0051a49)) (q (w 0x33445aa40af815e 0x79462a40b985fe 0x21448288a4083cb 0x169c0248aa099a7) (w 0x784429910f1bae 0x14a2669ccd307fa 0xff40a48a3901aa 0x1fc45cd88529473))))) (q (q (q (q (w 0x2244422901d11ee 0x1e9c3fd81190496 0x4fc125913f0c22 0x10b40508a390926) (w 0x426c24c87a70ff6 0x2e6e24983fd0092 0x20a43f7828316cd 0x1fec3fc8a0110f6)) (q (w 0x207410a819699af 0x1f94447883710de 0xec483b818919ae 0x28412587111ad2) (w 0x324c1d58a39085a 0x14a424981f9152e 0xf4c04b87fb00d6 0x186c446419787fa))) (q (q (w 0x1f968168ef6842b 0x209a66bc11d06aa 0x335c7ff4ceb8c36 0x44fc10a87f919d6) (w 0x2ec3f942158ff6 0x1414186c50fd6 0x235c59485ea99af 0x335c7ff861b1e76)) (q (w 0x1fec649842d0142 0x15443848801152e 0x25c0cb82150a8e 0x141d583d300d6) (w 0x10b4050824b0012 0x14ac29484931472 0x1e8a0cbc3fd0a4e 0x25c4298b77206e)))) (q (q (q (w 0x65c08885511db6 0x28e41fe85270a52 0x1c444294111873a 0x1ac0258097042a) (w 0x3b6c21680a10496 0x28e41fe81970222 0x1d042148c648223 0x2b6c0888c730746)) (q (w 0x149c2948493032e 0xec4467411187fa 0x1241fe88f0832f 0x10945ae42158222) (w 0x2e6c51c80091cde 0x44409f842d0142 0x357c7ef802e8e13 0x17ac0dc8633071a))) (q (q (w 0xe8c3e2858f1d1a 0x124027824b0e12 0x85457f83fd155e 0x2e6c004813f1cde) (w 0x28e421680a10222 0x13c5148fd6805f 0x112421283a30f8a 0x8541fe8049005e)) (q (w 0x284004813f1cde 0x4445cd8a39085a 0x1fbc47b888e8373 0x6e41d586171086) (w 0xbc3888a290ff6 0x44fc10a8aaf0312 0x13c09f80491736 0x28451c81110232)))))) (q (q (q (q (q (w 0xbe12583fd085a 0x1d5474d863d0891 0xff450081e1012e 0x4460178593101a) (w 0xbfc4a084bd1ae9 0x472c6eb41b98776 0xbc1fe800909a2 0x44404b9122842b)) (q (w 0x398408e84a889a3 0x3b0c74d89710a46 0x2c7429f8eab04fa 0x3cec86590e10ff6) (w 0x41f48c190df2242 0x11242278a97091a 0x32dc1d5824b16d2 0xff40888215100a))) (q (q (w 0x1744302421589a2 0x36046c181c509a3 0x12c49b834b069a 0x32dc1e980d50a9e) (w 0x53c56186c50a4e 0xff4088821515ee 0x20fa088c02f0496 0x85644587eb11ee)) (q (w 0x225c3fa88f71095 0x1f8c62887da8a47 0x21bc628881c8ba3 0x20d462888168c0b) (w 0x148c2e8860511ee 0x113c3fd85ef042a 0x1d3c0c48a2116d2 0x4fc0248b5d0f4e)))) (q (q (q (w 0x6e457b8dd70232 0x4447ed8a390b22 0x92c1fe80090756 0x18444224111805e) (w 0x28a45878a408373 0x148e024804f0222 0x17463fd811120b1 0x2d9c3f845238a46)) (q (w 0x1844448887d1056 0x25c3fd82870372 0x4440358085012a 0x3d1415741b98496) (w 0x6e476d46058496 0x35456e41b98a46 0x1c2604b83d28a47 0x1e8e0dc813f07fa))) (q (q (w 0x41f41ce83af15e9 0x25ec22247a787fa 0x1e9c06a82808fb7 0x246eb802f000a) (w 0xa0609f802f07fa 0xbc1fe80091bad 0xb4a3f8c1b9027e 0x6ec184817505c6)) (q (w 0x3542c98c810d36 0x25425e8e65136a 0x26ac3d380850082 0x1fc456f82ff11da) (w 0x6e409f87a30502 0xbc12583fd0012 0x1c242e840418222 0x1061fe8041029e))))) (q (q (q (q (w 0x23b451e8ad710a1 0x149c06a8b970746 0x2b0c81289af0602 0xbc1fe8af7029e) (w 0x372c3ed41118082 0x149c18080d50a9a 0xff40048dd70a52 0x139a0bac041005e)) (q (w 0x15341d7844b07b6 0x148c29041b995c6 0x240028adf0372 0x444020802f07fa) (w 0x38b20dcc1750092 0x35400486bf19a6 0x4440dc80410a42 0x1532088c3fd005e))) (q (q (w 0x5d4024811111e2 0x24ca088c04107fa 0x13c51485910d7e 0x104088809707a6) (w 0x259a017c3fd005e 0xff456f8005009e 0xff41e9802f012e 0x3a4c2f84041812e)) (q (w 0x201436488092022 0x40440bf87f88223 0x11a41c3874311e6 0x35b43fb81758312) (w 0x3d0474989c88373 0x4440dc86bd144a 0x10946b6852108fe 0xe9447883a31276)))) (q (q (q (w 0x4644028449089e 0xbc0a4814f027e 0x3f6c761827d1d42 0x34fc027827b0b4e) (w 0x1404b80411286 0x413c349411187fa 0x6e640290111d26 0x2f4c0dc86bd02e9)) (q (w 0xe940888a4f0542 0x53c08c8449089e 0x1fdc750802f0292 0x734761827d027e) (w 0x13c13d85a71fb6 0x25c02089431a7e 0x76a088c3fd000a 0x28949318f41209e))) (q (q (w 0x1b0436781891442 0x3f6c0888e8f0d8e 0x34fc13d8ea10b4e 0x4641fe80971286) (w 0x5240a7813f009e 0x106020802f000a 0x44607d883b1721 0x5d68e98e751091)) (q (w 0x6e651280fb0d69 0xf4a0ddc60b1051 0x1061fe80970082 0x223c43d91d911b9) (w 0x1fea140c8df10ce 0x55c87642d38abe 0x21ec42188290566 0x55e50088df10ce))))))) (q (q (q (q (q (q (w 0x37845a985e120cd 0x140ca80850882 0x419a171cedb012a 0xc0676d8095010a) (w 0xc0417185471289 0x3b6c04a808516a6 0x2bfc4d4819685c7 0xff429381978082)) (q (w 0xb8c8338edb012a 0xb8e76d8095010a 0xb8e171857d0601 0xe948e1918f10b5) (w 0x233c741828708fe 0x1b2c36386cf0a52 0x1fec01783fd100a 0xb8c042806b0082))) (q (q (w 0x2544f381971352 0x2bfc4d48af11db6 0x3cea042c3fd13ce 0x149c47685911fb6) (w 0x1043fd83fd15b6 0xa1e0209122832f 0xe948e1861710cd 0x1043fd82870a3a)) (q (w 0x20141718edb00d6 0x65c0048dd7005e 0xff4294852708fe 0xa1e76d80950ff2) (w 0x21ac42f91f102c5 0x7e45ce83a50d8a 0xa1c3fc8805152e 0x11fc293852b097e)))) (q (q (q (w 0xb8c04281970a52 0xff40178edb012a 0x3284227898c8603 0xc0442843db973a) (w 0x375c143804b0e22 0x10476d81970012 0x2a5c5ce430187fa 0x1fe4180886305a6)) (q (w 0x149c23f84bf050e 0x2140cb88050a52 0xff476d809505c6 0x612042c041005e) (w 0x12a43f5807d00e2 0x29341d58d6d0ff2 0xac416780ef0392 0x2f042a4922f15d6))) (q (q (w 0x109c3fe907b0932 0x3a3476c859119ba 0xff40048fdb0bd6 0x46402087fb005e) (w 0x53c024813f009e 0x1fec79d80850292 0x4fc84f40718082 0x2d4a03ec0850292)) (q (w 0x52409f807d08e2 0xff404280490892 0x2140a487f880fb 0x337454b8c64812b) (w 0x1241fe84490082 0xcfc4144185810a 0x65e30b886711be 0x14ac0cb861710f5))))) (q (q (q (q (w 0x6142498aaf07ee 0x53c09f80410ff6 0x12456f880511e2 0x1c4404a807d005e) (w 0x1c4042804f07fa 0x4445008866830b 0x4640208aaf08fe 0x1f422683a511e2)) (q (w 0x1c456f8805012a 0x214017804907fa 0x214c1d58156832f 0x53c09f8041032e) (w 0x2140c2807d0292 0xacc8d64157805e 0x30bc4128877119a 0x2abc4958bc10a56))) (q (q (w 0x46407d811108fe 0xe94478814f027e 0x1f4224844f089a 0x2b7c4028185012a) (w 0x55c02785eb19ba 0x1c4042804907fa 0x256308886880e3 0x2520c2c7fb16d2)) (q (w 0x218c628886d0d7e 0x1c440c8859030a 0x1f40ab85eb0bde 0x1240a78449089e) (w 0x1fec042804f027e 0xbe1fe802f0082 0x1063fd910f1e75 0x1c60178d390015)))) (q (q (q (w 0x34aa03ec4990a49 0x11fc8bc4085a346 0x7147ef84d0812b 0x26ac469822b0d8a) (w 0xe7423285fb1f7a 0x191417c413f87e2 0x23920abc3170d1a 0x4e450e41858c1e)) (q (w 0xd4c1ae88831062 0x65e1a7824b112e 0x3ac40d485830aed 0x8d465141a9814a) (w 0x244899428783ea 0x3bc3c242e383c2 0xc06044913285f3 0x3f7c2e9839d0805))) (q (q (w 0x1b2c5cb82bb0d8e 0x7a413a85910b5e 0x77c0028d5b044a 0xcfe04e8021004a) (w 0x450c00381e502c9 0x79604e8021067e 0x77c19fce112285 0x31521aec09d004a)) (q (w 0xd74003802103be 0x9fc72e827286bb 0x2782139c1df1486 0xd2c2c881190412) (w 0x1b041278a211e02 0x26470b81cb1e1e 0x9cc56681e9013a 0x224125802103ca)))))) (q (q (q (q (q (w 0x77c1ae822504ea 0x29cc18640219e2a 0x387c71781e584f2 0x252418681df000a) (w 0x202a104c1df0042 0x200c2f186190b62 0x46440381871bae 0x1fe407788f902fe)) (q (w 0x1c1c4874311e6 0x9e413e87ff0052 0x9ec1048107021a 0x8960ef80211292) (w 0x201c78f818721a5 0x23cc39a83350562 0xd5c6318b130e86 0x205418880ef0422))) (q (q (w 0x9ec3ff82250ff2 0x9e413e8209020e 0x41fc0ef80211292 0x44cc4b7906a844b) (w 0x41c1258225041e 0x77c01082090052 0xdec26642258d82 0x2b3c7458acd00ce)) (q (w 0x1134550896f083a 0x1f7c3608007000a 0x1470f82790496 0x1b2c0108949020e) (w 0x77c01482251c22 0xa419f42738412 0xcfe112820903be 0x2a843fc8ac512c9)))) (q (q (q (w 0x9cc89f8189067e 0x89470886cb0d82 0x82407781070052 0x844a4827b0422) (w 0xcda010c24b03be 0xe1a01dc3350076 0x1b47e542098e26 0x13647908572844b)) (q (w 0x1d0c3a587710f1e 0xcfe307908e84e7 0x3e421aec56901fe 0xeae70390671f26) (w 0x89c00581e31201 0x203c1d5827904ee 0x35721d5c0ff0d9a 0x188c34243fd8b1a))) (q (q (w 0x1a34345856f0ada 0x26e43c787cb0f72 0x198c6de87310e5a 0xe5c18882e107fa) (w 0x7340f587ff06ea 0x258c13c8bdf213e 0x71c12587fd1012 0x1b0c40a86cd101e)) (q (w 0xeac00380ff032a 0x24483341eb9026 0x7ae40181eb013e 0x202a1d5ce010015) (w 0x203c364860d1c72 0x6440058e5b0546 0x275c87e809f22ba 0xcfc40142a3832a))))) (q (q (q (q (w 0x15a483382a307fb 0x15a407f82a3834a 0x10962c68d8a8807 0x20d2234c7231089) (w 0x225a254c86f0342 0x321a25fc84b0342 0x45f2266c2c501ba 0xbf2268c3391336)) (q (w 0x89c81044e781de 0x3b608180ec8a3b 0x14860d1860f11c1 0x1922291d1ed0ff5) (w 0xf8c40145498b32 0x226c30788be8abf 0x239430788a88adb 0x433430c90e68adf))) (q (q (w 0x6144fb457d93ee 0x36720c2c56d0a62 0x25fc836415b82b6 0x2dcc4084583957e) (w 0x79e372878f03ce 0x277c2198fcb0305 0x1b943c78ed50aea 0xe245f4868a8b33)) (q (w 0x16662cc874b0f82 0x46222d7c40d0ff5 0x36fa2e8c49b0276 0x6da2f0c2fb039a) (w 0x202a0dbc24b0656 0x280430d880d09c2 0x764405432b8ff6 0x24440782790c1a)))) (q (q (q (w 0xcfc401832b0d9a 0x203a2fdc24b0556 0x72c1ba86cd20aa 0x1b240db81950bf6) (w 0xdd62b4905720ce 0x92c19f832b1005 0xbb4170865a8657 0x196481e82168bf7)) (q (w 0xca417682e103d6 0x24413b827903fa 0x92c216832b0542 0x1b242b49067142a) (w 0xf12170c3fd06ea 0x205409582b30a62 0xd3c1b383790ffe 0x1b346df890285db))) (q (q (w 0x72c0fe820b07fa 0x419c82b86c9036e 0x72c15583970ad2 0xbb483381b7032a) (w 0x1fe4364881305c2 0x15a450a880720ae 0x20320dbc24b0ffa 0xa8419f860b03d6)) (q (w 0x1b2483386110ff6 0x6de8478569036e 0x6920f5ce390ff5 0xa8a021c5690086) (w 0x6540db80432462 0x6de62588088087 0x38420fec4a50039 0x10c0db420b89ca)))))))) (q (q (q (q (q (q (q (w 0x1fd40cf884a8087 0x127452e419f919a 0x13b466884ee8557 0x10c62580fe85c3) (w 0xbb66aa88c48087 0x9ea194c4a910ed 0x2332195c2791c96 0x13c417f433f897e)) (q (w 0x1fe40ce87ee86eb 0xde642387fa833b 0x1fea1e2c0910ff5 0x3ddc3fd44a5a24e) (w 0x12fe15287fa8953 0x13ba311c62f0d15 0x341a26fc4ed09be 0x18be0028f8d077e))) (q (q (w 0x642322d15d0ff5 0x2daa342c09f01aa 0x255406086ff0c4a 0xe944e0469381f6) (w 0x15ae227856b0896 0x2c9c26d83cb0aed 0xbf234dc53d1ef2 0x23cc4dc8ca10022)) (q (w 0x198c70c470981f6 0x1c8e63d865a8e27 0x38643c986610e66 0xacc17e47a38ae6) (w 0x230c16d88b88f4f 0x1fea3edc8231112 0x8643fd436586ca 0x1fbe71287fa8433)))) (q (q (q (w 0x20323f8cfef0ff5 0x3384460481182ca 0x210e1ab8ce49077 0x1fea423d0092315) (w 0x4ac16c489b9a0a 0x23865c787fa91a7 0x1fe22b2c5650ff5 0xc743fd490198b6)) (q (w 0xf5c1b78e02863b 0xf45f58ce287af 0x1dc429884830cc6 0x24ce8c587890fae) (w 0x12b40c184330aed 0x55c26c44ad9246 0x55e48386e3138a 0x203a3b9c7730ff5))) (q (q (w 0x49a442649379446 0x73417d484d8ff6 0x1ece3d980c89277 0xa56125829515c9) (w 0x22e24a0ce4d0ff5 0xe04939490d921a 0x2d2a4a2cf2d0703 0x10e43bd49498232)) (q (w 0x248e49181830866 0x21cc43884ad10dd 0x23d48c244ad81f6 0x1d0c3848d1492f7) (w 0xacc64f8c630412 0x55c41d497f86ae 0x2714443883b938a 0x22cc27c9102910f))))) (q (q (q (q (w 0x26be5d090c2931b 0x120c0958f9f14e1 0x217c0d384f701f6 0x288c45f49c1900a) (w 0x25ee4bd8b8e93cf 0x1ccc373894518c5 0x249c6de49458e9a 0x1e9a493c5b30d1e)) (q (w 0x10bc44147a781f6 0x201443a887110e6 0x285627c8932885f 0x253627c894d1165) (w 0x21248e986291089 0x3ec1534a21906e 0x235430988dc9473 0x297630988669487))) (q (q (w 0x29ce2f491ef01f6 0x161a4a8c29912a1 0x1c140c14ac39a42 0x21a43068864958b) (w 0x6ee0dd882a959f 0x1e2256bc32b1b39 0x2d223d1c7a312ba 0x64066495d862e)) (q (w 0x74417d85770796 0x49c4dc878f09b6 0x1d0c3a586a10a7a 0xd5c8ec838303b6) (w 0x182c46f4add862e 0xa5c5724ae391ca 0x2b9630c8864852f 0x22044248b370fe5)))) (q (q (q (w 0x453407d8adc95e3 0x414c5e882471a06 0x31340b14af58ff2 0x2b7627c8adc95ef) (w 0x328225dc4bb1d5d 0x56c56b4b13a13a 0xd542c14ad783c2 0xfe43ca8d5c9653)) (q (w 0x326c1e147958b1a 0x48ac8af8c250f2a 0x2afa59bc58d03c2 0x225443588e906ae) (w 0x2d4e07785569693 0x2da656b91bf18a9 0x5ec3f18afd01de 0x327257ec1e1085a))) (q (q (w 0xc4421b8f6b09e2 0x34b47c98eeb0016 0x198c2988afd054a 0x21ec35f842f1106) (w 0x78421688771102 0x3bc7169110885f 0x232c8ff83e295fb 0x10b483c88cc96d7)) (q (w 0x49bc188925896ef 0x23e437f873705ca 0x171421b88b6971f 0xe2419d83530562) (w 0x9d41888211070a 0x2dcc1528f931dd6 0x1e245c788cd16ee 0x23cc39b89070e86)))))) (q (q (q (q (q (w 0x165447c86ff0e02 0x2dac0f0907f0c42 0x1fec217812b0d7e 0xa4a19dc6150c3a) (w 0x46fc0f68161014a 0xd440e5806b0622 0x2b5c6ce8c5506a6 0xcec077855702b6)) (q (w 0x10b4310817b1dce 0x10bc09581e120fe 0x7b630a861d0ff6 0xcee898904707c5) (w 0x10bc09586bf03da 0x18743fd8615085a 0x13fc27e859883db 0x32741ad835f0252))) (q (q (w 0x198c2988a6307c6 0x21648d486bf1106 0x165443b886f1102 0x7bc25d442f8c42) (w 0x1d2c39883891b7a 0x27341a9835103ce 0x21b415983170b06 0x4ac30e83e30a62)) (q (w 0x7be1ab858283cf 0x4ac0f388cd10c6 0xf8e29883e283cf 0x79c25dc88b112e) (w 0x10bc09586bf16d6 0x5ec87a859503da 0xd5c5a98b8e83cf 0x1b2c0f341ed8256)))) (q (q (q (w 0x1ff41598bfe83cf 0x45340f69144885f 0x1fec83f86bf166e 0x21dc25688048b33) (w 0x218c1f1886c895b 0xfe4105907487c7 0x270c27888b7039a 0x82e466858d05b2)) (q (w 0x3bc07d83f91009 0xb64172820a85b3 0xcea105c3170256 0x12ea19dc615085a) (w 0x2dac1f1833b0416 0x16643ff812b0d7e 0x82e216861d03ce 0x82a19dca0d05c9))) (q (q (w 0x79e0f386151022 0x3a6c13a8b371f2d 0xa940f0922b0d7e 0x5ec91481e68417) (w 0x24e492b41e7900e 0xdd440243e388de 0x21748ec88a886eb 0x12ee4428871114e)) (q (w 0xe1a2ccc1e71005 0x22de3d888118e9a 0x13e41598317242d 0x3b04225493990be) (w 0x2dae27c8a3896a7 0xd5c0f6858310b9 0x455c45388a9109a 0x21360bd888510e2))))) (q (q (q (q (w 0x221668d81ed0ff5 0x113c23983b31695 0x2cbe5978b548767 0x20521d9c3b30ff5) (w 0x237a5bbc801110a 0x1ffa5c7c88f110a 0x2d925bbc6bf16ee 0x23e44aa8b6580d6)) (q (w 0x2d2439e86e50f7a 0x20025cdc12b10d6 0x2e6c3fe881503de 0x21345bb87ff0256) (w 0x72a0f3c1e70d7e 0x241ff92091fca 0x1704488484d8b1a 0xb2c3e383a30762))) (q (q (w 0x39dc17f884d0016 0x16345b88ccb18b2 0x25c10b8a28909b 0x2bb25bbc5cb0016) (w 0x3bc13e89d11d36 0x7843a68a690712 0x21dc439918a95db 0x1ac04a8bb69737)) (q (w 0x112c1ce83a107ce 0x2561dd87cd1356 0x2d540778919148d 0x2542278a97091e) (w 0x1b2c17f84f10256 0xeec6f18b770ff6 0x1ffc0f38599109a 0xe6c0e0879a812b)))) (q (q (q (w 0x14b4297845f16f2 0x1a343478573198a 0x1b2c4748855119a 0x2bb43fa87930f86) (w 0x48ac83f831103da 0x18842ca82e30b96 0x28045c741c1900a 0x21343ff80950382)) (q (w 0x2560f386bf0b32 0x70617f855b0f99 0x3bc48c82e51199 0x2a5c247904f16aa) (w 0xf6427881c1089e 0x7b6365812b05fe 0x11fc2278d35185d 0x222c2ff81c10a62))) (q (q (w 0x225c09582ff09e2 0xf643ff81ed1896 0x166435f81e705fe 0x257443641c1812a) (w 0x79e4748855119a 0xb920f6c0fb05c9 0x20543fe80fb201a 0x25440286bf1002)) (q (w 0x25640381c10ffe 0x7061dd8de316ed 0x320427881cd124d 0x48a21cdc2ff1b5a) (w 0x369204ac09502f6 0x11cc04882a500c6 0x2b5c1908a2880c7 0xf6604a906a8643))))))) (q (q (q (q (q (q (w 0x183c296c095101d 0x227430788c88a5f 0x17fe47a8e408b33 0x1e6e27882ff10e5) (w 0x1f367758acd1ef9 0x2442c985e31451 0xc8247ace8f135e 0x3f8c56b43218122)) (q (w 0x5843a1806b11e6 0x1fca493c12b0712 0x249c14891c10122 0x27940058b850622) (w 0x1fec46e81e11c72 0x257647186110c16 0x20124f2ca6b11f1 0x2bb627884f905fe))) (q (q (w 0x249c14887eb0c52 0x2de418887cc96f3 0x3a4415347cd83c2 0xc8456b880501de) (w 0x26bc2c987cd0122 0x257440786110ff6 0x1f363ff83d9012a 0xc4451b8afd0c51)) (q (w 0x27404b800b170a 0x874302495d80d6 0xa444ae8a2904f2 0x25760f088bf0fd2) (w 0x2c07381190159 0x425c2248e391fce 0x178c0e58a6b02fe 0x10340d380ef044e)))) (q (q (q (w 0x2b5c514901704f2 0x25741908091100a 0x1a443fd81e1135e 0x230445f88b90c22) (w 0x1ffc1ec80950f9a 0x1ffc4428f34815b 0x21da056c807015a 0x1e6c44091a90c52)) (q (w 0x1ef411288f881cf 0x1b6420a87b10e0a 0x2d940b042258566 0x89418a8b6d139a) (w 0xa44104835306a2 0x896159812b0b2a 0x28e401f8fd11381 0xacc46588050906))) (q (q (w 0xdd4314422790d6 0x1f843f58a230643 0x3ec87f886286eb 0x3bc38688051272) (w 0x1ac479878f11f2 0xe240b087430e96 0x5ec67a83750522 0x30421bac0e70256)) (q (w 0x105638687fd01de 0x24e451c862910c5 0x2448068415100a 0x39c095881306ea) (w 0x5ec29686110ff6 0xc821bac0ad07b2 0x22e44308a23062e 0x2541ba88c1117e))))) (q (q (q (q (w 0x2ffa190c0ad07b2 0x21ac09582b3209e 0xeec91f43759102 0x13ec5f7441585fe) (w 0x4a409284dd0032 0x2e4407d8f4b03a2 0x1dc420a88050906 0x454c3a188f31372)) (q (w 0x10b42ca82910712 0x13747248778824b 0xe94402848301f6 0x11c4048844b0a02) (w 0x18443fd81250fc6 0xdd404a88592352 0xf6405683210a5a 0x10bc67a8374824b))) (q (q (w 0xc8405681250256 0x4964ad80ad900e 0x112c27883b11585 0x83c238809116a6) (w 0x1ffc09586110ff6 0x5ec241880f14ea 0x6644028195012a 0x4941ec80ad0086)) (q (w 0x3e0a056c801100e 0x3e0a092c7fb046e 0xc863fd81298b1a 0x3842092c6110249) (w 0x41d44e184e5039a 0x26fc11b82d907f2 0x288c314880509e2 0x229c44e885d230e)))) (q (q (q (w 0x4940bd852f22ae 0x303404a80ad0a5a 0xbfa092c0ad012a 0x3d4c5464375974e) (w 0x4a403043d995ae 0x2ddc1d289c8885f 0xc446ce8f1101de 0x231c1f2898d0c52)) (q (w 0x7043058ae3100a 0x4ac442910310a6 0x254407842f22a6 0x2b8a217c125015a) (w 0x5943ff88850d82 0x201c0568095085e 0x1c346378a56885f 0x21f2238c0910c5e))) (q (q (w 0x49404a80e781ce 0x13960568165085e 0xe8a297c42f2019 0x30943e387f311fa) (w 0xe240e682b10522 0x1fec29789c3139a 0x23e447986110e86 0x1634092886b05b2)) (q (w 0x139409580ad085e 0x24459d462f8a5a 0x23e448c8a6b08c2 0x217c31447cd8256) (w 0x241c261488590c6 0x73438082b11c26 0xb644e1895516da 0x2014095858d110a)))))) (q (q (q (q (q (w 0x14b431783750a5e 0x2540b2858d09ca 0x130e2178125015a 0x1396261809522a5) (w 0x13c480686290725 0xc5c35a452f85fe 0xe4e51183928c5f 0x14bc402862f110a)) (q (w 0x49404a852d2206 0x42f2297c4c3085e 0x5843fd860b08e2 0x1404806806b0c22) (w 0x11c6095817b0776 0x182c17286c111bd 0x201467a87fd01f6 0x14bc296910308e2))) (q (q (w 0x10bc09284c309ca 0xdd4511880488e3 0x22fc0b2858d1172 0x11c443086911182) (w 0x2b404a8125085e 0x10be04a89e3024b 0x234a238c12520fd 0x184427c87fb0f9a)) (q (w 0xb644458375100a 0x222405681650b1a 0x254448889510de 0x494238885b085e) (w 0xb64305888e85b3 0x49604a81251122 0x43d216cc1e107b1 0x494056817b02ca)))) (q (q (q (w 0x49604882d8815b 0x25604a80ad21b9 0x15d2056c1e116d1 0x33da16cc4510a7a) (w 0xd44077829302b6 0xe241c28a69032e 0x3b9c188800b18be 0x1afc77583011f26)) (q (w 0x188412b82a503c2 0x40ea0cbc74d014a 0x1e3c2ba817f16e6 0x1d2c219807b11e6) (w 0xd5c63187850e86 0x35c06d8fb687b3 0x1ac014800b1452 0x1e143aa8a270a3a))) (q (q (w 0x3b8c13e863b0c6a 0x2b4077881506ae 0x2b60bd81e10d7e 0x9a43cb80150db9) (w 0x192c32383330b16 0x14ac06dc52508fe 0x1c843eb87cb0e7e 0x1d1408c81270246)) (q (w 0x373c47b8fab0e86 0x1afc0d188a906ae 0x1d445387e70506 0x5ec05687fb0c3a) (w 0x1ffc04a85d50b2a 0x14a42f18ba080eb 0x4640ad8e2d0396 0x78451b816101de))))) (q (q (q (q (w 0x44c27889f0815b 0xd4c1a88be90b8a 0x60c55a833484d3 0xe143a188f30e6a) (w 0x2dcc13480ac8667 0xccc1ab88a9119a 0x1ac18882111026 0x3bac7c982750016)) (q (w 0x3b9c89987930f86 0x1afc0cb82a50602 0x188404a859503c2 0x36a03ac0750ffe) (w 0x1e1408c81270246 0x1c8447985d50302 0x2b61c387430fae 0x1a6c067c58b019d))) (q (q (w 0x5f468a87990ede 0x2b403c82650672 0x1e3c353852b0a76 0x1cd43b887d70f96) (w 0xe1c3a187450e96 0x1e61ab85d50a1e 0x267a03ac07524c9 0xe942ba843b07ce)) (q (w 0x30ac27687670f1e 0xe2407787430e96 0x246c34540ad946e 0xd6c81a8be90aea) (w 0x16f206dc91f09fe 0x36c4848a631fc2 0x13fc0568289051a 0x198c48f84ad09e2)))) (q (q (q (w 0x220404a85951106 0x115c03991a910b2 0x1f8c35f887710e2 0x1b72056c0750c42) (w 0x8e402e40db81ee 0xcd405482d90dd6 0x1cd4377878f1f96 0x1d0c3a4874b024e)) (q (w 0xd5c6318af10f0a 0x23a4159845716ce 0x5ec43587f3043e 0x2a420c857480bb) (w 0x3454377878f0eb6 0x1d243a584ff09fa 0x28dc1c481a901ee 0x1fd4758831702c2))) (q (q (w 0x1e5c06740a990da 0x1d6c38f876d134e 0x2dcc093853b0db6 0x1e3c0c0873f05b2) (w 0x1d2c47987d70f96 0x198c63187430e8a 0xf62054c0a906ae 0x8345d881ef02fa)) (q (w 0x1760bd805d0152 0xec054c12301b5 0x46c41ab861f0e6a 0x22a43a182b303de) (w 0x229c25d885d230e 0x254287859500ba 0x1b947e58f7a80bb 0xe04189873d0db2))))))))) (q (q (q (q (q (q (q (q (w 0x1c62067c28d0512 0x46c44c080db81ee 0x2bc40938123019e 0x87c47482b30512) (w 0x33e0bd886b0fe6 0x1c547e98a671d5d 0x30ac4d684e8832f 0xc4093875309e2)) (q (w 0x3c407b81970dba 0x37cc59e880501de 0xacc18b8289051a 0xc62ca886d0fea) (w 0x65a0d4c0750ff9 0x7dc1e882351ee6 0x24244c08ce514c6 0x198c0d482b3062e))) (q (q (w 0x2542ca803106ae 0x1afc310805d019e 0xc62ea8075015a 0xc5c0f7817d2361) (w 0x5ec018820d1762 0x1afc310805d019e 0xc62ea8075015a 0x46c430f81270151)) (q (w 0x21748c388a903de 0x165402e80cf0062 0x2b403a86210baa 0x1f2c2a040318d7e) (w 0x1763a284b307a2 0x43b46728a631212 0xd5c33182b323b2 0x233443189d500e6)))) (q (q (q (w 0x1ce465889d0fd6 0x68c454828300f1 0x1cc018861d0fce 0x143c2ca80ad0d7e) (w 0x15d2018c075012a 0xea421d40739ef2 0x1b747b9807b08a6 0xf9c326858b0f2e)) (q (w 0x14ac292852708fe 0x114c3d040798baa 0x23bc2ba84b50476 0xb6403c89ed0d4e) (w 0x1f5c3e5878f066a 0x49c09187350ece 0x1d0c3a2874b0232 0xacc2ea8c630412))) (q (q (w 0x1e435440a986ae 0x1da43d687c9047e 0x1cec39c87350526 0x17540fa83810626) (w 0x49c08c83570566 0x8d406d40798246 0x48c03c89812362 0x2a415985d5024e)) (q (w 0x14ec2c5848680f3 0x1b7c2ba87990ede 0x1dc03d843301e2 0x1eb40c0817f1722) (w 0x1cf439c86e50f1e 0x175428780791692 0x187443582b311d2 0x34540394077914e))))) (q (q (q (q (w 0x3e8a039c07b0866 0x49c09180f709fe 0x7bc8d88ce514c6 0x20541ab866300f3) (w 0x1afc03b87fd062e 0x1d401880a50ffe 0xc62ca80950c42 0x2424531811d00b9)) (q (w 0x198c0f791d919ca 0x233443189d506ae 0x1ffc35f80311196 0x203c04a850f00ea) (w 0x1fea018c8030c1e 0x2cdc8a0405d935e 0x1d4256885880eb 0xc404a84630d7e))) (q (q (w 0x1afc03a4077a00a 0x1cc5c840758062 0x1d0c3a588f30f1e 0xd5c1d38c630f0a) (w 0x2c9c3358a06814b 0xe1416c81f50626 0x23cc3e587430f12 0x122a054c4f30dfe)) (q (w 0x34543c4876f0ee2 0x1ec21c812300e6 0x248c05481831722 0x21ac4748357014a) (w 0x13e4491407b874e 0x1d479f807b014b 0x143c35f8463100a 0x1d603b8031012a)))) (q (q (q (w 0x1d4018812908b1 0x1ee630800a80ef 0x201479f80a52215 0x25403a80771a56) (w 0xc640480310b1a 0xf3c208875f002d 0x1a3c662816308fe 0x1dc4483878f1ff2)) (q (w 0x1d1c3a586610cce 0x165462f867d0e86 0x1fea03ac4f906ae 0xc44014077966e) (w 0x315406e91888063 0x2960f089d11c5a 0x113c66785b30e2d 0x165a054cbed00e2))) (q (q (w 0x2a4295854f0312 0xc2c1d940a98cc6 0x2fb4038811901aa 0xfec2a78c8d1256) (w 0x9843fd40ad8d7e 0x3940c38181014a 0x199408e852b17f6 0x2a444180ad1062)) (q (w 0x101c35f880509f2 0xfec6bb802f02f6 0x29415c923a8153 0x9943f240ad805e) (w 0x199408e852b179a 0x21dc1ab817b104a 0x11cc10a40cf8cc6 0x153c6468bed0232)))))) (q (q (q (q (q (w 0xd5c05687fb019e 0x1afc05488cd10ee 0xfec0bd88131aee 0x2a60188095005e) (w 0xbc0528e392475 0x1ac2278948815b 0x36e308887c819f 0x4712067c0cf1169)) (q (w 0x25401880a9015a 0x1afc8b68b488153 0x282c4178c8d0232 0x101c159880501f6) (w 0x2a4440886b1196 0xc404a83fb1aee 0x2e643808bf281e3 0x101c40280fb02ae))) (q (q (w 0x4a61fd879b10b2 0xacc18b811916d9 0xd5c0c4886d191a 0x165c1c1886c82fb) (w 0x5f60be819789f2 0x331c038852b0a9a 0xfec6bb8407100a 0x1c406785268347)) (q (w 0x5f427c852b17da 0x68c20386bf100a 0xfec6bb80a90252 0x33e0788031012a) (w 0x3c646680fb2361 0x275420386bf100a 0xc4067887710c6 0xf6a067c0a9012a)))) (q (q (q (w 0x46e4294806b08fe 0x282c417854f0276 0x14ac476880501f6 0x184663800b00e2) (w 0x21ac46588e30566 0x18601783fb1102 0x46e2094c0fb02ad 0x206477b854d00d6)) (q (w 0x21a4647886d0aa2 0x1e34382812910b2 0x201427c81630f26 0x5f61fd852b11da) (w 0x1c40d1ccc72389 0x5f61fd817d0353 0x458c8d889a31049 0x1c4476880501f6))) (q (q (w 0xacc30887fb198e 0x21dc464886313aa 0x2a4067806102fa 0x18604a803107f6) (w 0x2c24f92152311 0x1842c6910f1752 0x200404a8031005e 0x200c83486cb0063)) (q (w 0x2a68d8881480c3 0x2f6a067c57110b9 0x16342a18be5045a 0x124c90a842482fb) (w 0x325a0fac58d164a 0x68a0fbcaff1352 0x7dc5f6807108de 0x254018806107f6))))) (q (q (q (q (w 0xec423684448063 0x5ec87a803080c3 0x856401924d0347 0x1b2c10a83fb0351) (w 0x68c0bd913f0a8e 0x2a32018c0950062 0x2d3a0d1ca2900a6 0x14fc2ab80e501de)) (q (w 0x4052072c357023a 0x13f48f941a98062 0x85616c8b730eb6 0x332c0178b7b0015) (w 0x1ff418b839a843f 0x1d3472a9034845b 0x339470c87c308be 0x198c18886890e2e))) (q (q (w 0x1f8c2d98883170a 0xb8c3aa81e10d7e 0x21ec3cd800b1402 0x332c017888110ee) (w 0x153c6a442398b26 0x23a4072882f0477 0x457c35f8bc90762 0x232c46e800b1402)) (q (w 0x201411c8ccb005e 0x2a072c593043e 0x60a11fc1e1170a 0x3464130818117fa) (w 0xc4411f8a0284cb 0x9a62c98ccb005e 0x1ac382823b1745 0x2c0898a8d0f86)))) (q (q (q (w 0x1afc5e483b10b66 0xbc8af875503c2 0x164c0bd821f1996 0x280435f88de8227) (w 0x8e413488430226 0x164c10f880509f2 0x1764199411381ca 0xd5c331806b0f76)) (q (w 0x16cc4668a8d0622 0x1d540f086bf047e 0x39408988c7109e 0xbc10f88050472) (w 0x214a072c5931996 0x164c0728113935e 0x413c8d888e881cb 0x126c66a80ef1ae2))) (q (q (w 0x1e7c8a8800b095e 0x1e9a11cc86b005e 0x26e438486dd1846 0xe1c1048743024e) (w 0x17cc8de423b8566 0x1e4c2ba86a90826 0x36943f942698faa 0x8ce13e82330512)) (q (w 0x1e2434d82690ae5 0x1c044798705138a 0x1b8436c82931ef6 0x3ec46e86210466) (w 0xc4c18a88e906ae 0x48c11d423390d6 0x21ac18a82330412 0x23a48d888e906ae))))))) (q (q (q (q (q (q (w 0x8e440280fb0d7e 0x237443586171402 0x164c2ca88811196 0x25401881a901ca) (w 0x58c2b58cc48467 0x4a46f9878d00d6 0x403211cc2b301f6 0xc40d4809501ca)) (q (w 0x210c11c886c84eb 0x3c4431423989f2 0x201435f82750472 0x164c11987ff045a) (w 0x25401881a901ca 0x237430588e281cb 0xc407290dc81e3 0xe6a072c17b21ea))) (q (q (w 0x8b642d8895209e 0x225c331904f1505 0x8b440284f90d7e 0x164c83f885b0566) (w 0xc444a886f0352 0x223c8e680e51116 0x2cba072c03101ca 0x922116c02f0932)) (q (w 0x2c736849f0596 0x8ce01785cb2456 0x2c0e582991d35 0x78473685fb127e) (w 0xc456487fb2456 0x39404a84991826 0x82e10587fa84eb 0x14ac51391d51871)))) (q (q (q (w 0x1e3c6ff81630b66 0x1d3433087350ee2 0x317c33e87430e96 0x1afc188914506ae) (w 0x13e456487fb2456 0x1ffc0728031012a 0x20244098275100a 0x5ec87a8031137e)) (q (w 0xa36018914c84eb 0x1cc68a80f70305 0x76c2aa818080e7 0xc5c5b9821500e6) (w 0x1e3c3a188f306ae 0x2a4a039d1d90e96 0x37ac8318d090bb2 0xbea07bc17b103e))) (q (q (w 0x3bc798804d1ad6 0x85656d8f49148a 0x4644c98bdd03b5 0x1cc45080f7042a) (w 0x1d0c3a289b90f96 0x1afc8a2835723b2 0x1ce3fe8499062e 0x201435f8af52289)) (q (w 0x2540bd828d00e6 0x9d440980e50062 0xc489880312236 0x5ec5e78031137e) (w 0x1c1413240738062 0x306c4f687930cd2 0x3de1ab84f902c6 0x25401882331405))))) (q (q (q (q (w 0x3c4210ac0e500e6 0x18a400583e50622 0x172c40786d10c16 0xbc01884f910a6) (w 0x394039822d100a 0x3bcc10a8813012a 0x5ec87a8031042a 0x2c2278446842b)) (q (w 0x13c408c8cd51232 0x43a132c0ef05fe 0x14ac5748c9d1226 0x99474c807d1b7e) (w 0xbfc24c84f116aa 0x58a13ac02f02f6 0xa3607d84f90f46 0x29ac0c4809d00f5))) (q (q (w 0x3ec0178b9103b6 0x2c04e8e8880f7 0x464292849f0926 0x13e418b802f00f6) (w 0x2df43fd407b8a56 0x9d4402828d00f6 0x1cc35f87fd062e 0x2540728813042a)) (q (w 0x3bc330872280f7 0x12642788b550d1a 0x13ec347428d85fe 0x122c0e983ad03e6) (w 0x1b743b0876f0e2a 0x4409381231a2a 0x3ec6048b911e96 0x1dc4483828d100a)))) (q (q (q (w 0x1d0c3a388f31372 0x185c466835723b2 0x21dc43189d50d7e 0x143c2ca807b118e) (w 0x854039842d0062 0x1ee04a80e51026 0x7342b9872b05f5 0x3a6403e8dbf0a56)) (q (w 0xc5c5aa80ef04ca 0xbfc3fe849909e2 0xc435a41d3805e 0x201449b821500f6) (w 0x204c10a807303a6 0x3bcc03d809501ca 0x213a03dc03100f6 0x2f4c0ca86bf00c6))) (q (q (w 0x339c0d0817b0eca 0x85403d91070342 0x1ce0bd803100e6 0xc45e8407ba0fe) (w 0x413c13a41a180e6 0x2254445807b0342 0x74e039809501ca 0x2c54b806b14a1)) (q (w 0x11fc24f84931f6a 0x11ac2a741f3805e 0x1ac40e83a50896 0x1dc40c1904d09b6) (w 0x58c3c987890e0a 0xd1210ac4f90a56 0x2742b9800b18c2 0x2e444798a6b0f12)))))) (q (q (q (q (q (w 0x1afc10a85250232 0x201427c80fb03e6 0x2804305889103a6 0x223c44a886f01ca) (w 0x1ec42d888b0062 0x2540d0802f00e6 0x11a435f806281cb 0x2f4c3b28a010c16)) (q (w 0x1ec0d080e5032a 0x5ec039888f1116 0x1ee36580738062 0x26c2072c6c100e5) (w 0x6862a185450a0a 0x1ec01885930225 0x203c2ff8ef68227 0x112c03591530376))) (q (q (w 0x26a457f81890762 0x6a403980310a8e 0x74e072807b012a 0x155c30590bd05f1) (w 0x24408e880f00d6 0x214c0dd81e10346 0x5ec0c4866522a6 0x2540d4802f0062)) (q (w 0x7860e980e500f6 0x784630924910a5 0x6a4017803103a6 0x41fc03d80950226) (w 0x182c092819c80f7 0x1b2c83f880f10a6 0x6a4089822d00f6 0x1cc018809502f6)))) (q (q (q (w 0x44e048919080f7 0x2a20ceccf320f5 0x1ff43ff904f141a 0x2a603d80e500e6) (w 0x440a0e9c07b0ff9 0x6720f0d1d7062e 0x6ea0cec2ff0342 0x6240ed9153023a)) (q (w 0x1d8427d83ac823b 0x11fc68a81d109ba 0x4647a585250022 0x76c60489b90ee2) (w 0x2b8c8ec83570e86 0x4742a3915301e2 0x67440280fb03c2 0x39405486cb03a6))) (q (q (w 0x1cc01880950b2a 0x20040d4842d00f6 0x1d0c3dc86228153 0x26e433183570f96) (w 0x1ffc7968ae30e5a 0x3ec0f0880f2206 0x1ec3fe8043100a 0x1cc05486c10d96)) (q (w 0xc436592630062 0x7ac005407b80e6 0x214c71c800a81cb 0x1b2c63081a9005e) (w 0x1ec0bd913f0a8e 0xc404a80730152 0x1ee2cf80ba80e7 0x2ea04aca5d10c9))))) (q (q (q (q (w 0x1cc48140a9946a 0x85c13d411d8d7e 0x2b9425d41a18ff6 0x13e43a688050152) (w 0x298c2cb87d5062e 0x198c71387fb0e7e 0x305c866835723be 0x74603990d28353)) (q (w 0x318c13e8fa90721 0x1f2c5d5926e83a7 0x1d0c3a28735132e 0x102c25841e186ae) (w 0x15d47e78039079a 0x1e3c3e48bb32316 0x2d2439e87350f02 0x4ac84981e103a6))) (q (q (w 0x10b403988c10e52 0xe644088e906ae 0x1f5418286e70af1 0x14ac4a186a904e2) (w 0x2c03888db13e2 0x318c188827d1f52 0xfec017835718be 0x2fc435441d38422)) (q (w 0x1d1439a87cb0672 0x4646d141f38e86 0x14ac0388527247a 0x1cd437287c90d52) (w 0x74c43583810e7a 0x8440f98c5f18c6 0x48642f285ed0bde 0x1fec01c8c0f07f6)))) (q (q (q (w 0x2204474861b06ae 0x1754039859111aa 0x201443989328073 0xbec077911083a7) (w 0x1444345847f0b3a 0x1e343998997120e 0x15d420787930f12 0x188435182410f42)) (q (w 0x14c464e84ff09fa 0x16dc22e829283e7 0x241c2ba868b0b72 0x7cc3e987cf0f1e) (w 0x327427e861b0c42 0x1e3c84441f38a62 0xe243a2874b0f96 0xd7c27e84ff03e6))) (q (q (w 0x46a45318c9d06b6 0x14c40e980a910b2 0x186c3fd86630c42 0x18dc7d440a990f2) (w 0x2a0f9c0bb1f5e 0x85601785d1247a 0x36ac35090f709b1 0x2164402887301f6)) (q (w 0x59c40d422da352 0x8b491e8215133e 0xfec2f281f310b2 0x186c3fd80a910ea) (w 0x164444188790cc6 0xe421685d500e6 0x2052054c11d03a2 0x28544034215823a)))))))) (q (q (q (q (q (w 0x2ec5568805045b 0x311a120c42d0baa 0xdc11a8d170636 0x263c5e681e114c6) (w 0x198c09585312126 0x167425b427586ae 0xc5c8ec89090e86 0xd5c33188bb10c2)) (q (w 0x9d668d82748533 0x1cc10a82410532 0x4740e880390baa 0x4642c142418152) (w 0x126c2e891890312 0x8e4402923d0016 0x201211cc02f062e 0x14ac6468af7196e))) (q (q (w 0xce408c8527151e 0xd5c35287d50dce 0x84411c886d1df6 0x17942f685ef03e6) (w 0x904607804107f6 0x1cc2c880390152 0xe640481d1023a 0x1cc4a78275138d)) (q (w 0x195c017800a8083 0x1043ef80a99c3a 0x1cc2c8896523d6 0x202401c85d5023a) (w 0x1060398a430073 0x3cec08ec9f30ff5 0xc5c03c41f38486 0x10433181f3012a)))) (q (q (q (w 0xe486f821506ae 0x1cc01c8b1d00e6 0x30ec1c240398d96 0x1cc01c89028083) (w 0x14ec2db40399002 0x85691c830c80f3 0xcaa11cc7b50cd9 0x77c6f2830d057e)) (q (w 0x48e4195410d821a 0xafc1874241842a 0x43ca120d2390482 0x172c3fd4275881a) (w 0xa9636588cc8533 0x14ac76542bf8482 0x216cc163198a 0x3d7416b828b051e))) (q (q (w 0x1cdc3a1926f18c6 0x23e457c86ff11e6 0x6095835705ca 0x317c63180c7050d) (w 0x1cdc3a1926f0672 0x4ac1ab86ff11e6 0x22604487fa818f 0x198454c852b0d4d)) (q (w 0xac4416865b0b1e 0x126439b87cb066e 0x18fc7698240850f 0xb5e05d8fa9013a) (w 0x1e2428a8bf52315 0x14c437f88f31432 0x298c33082aa85c7 0x3bc27c89e48557))))) (q (q (q (w 0x27403d8241100a 0x21444e389290176 0xb9636091370d7e 0xbe618b8ae5230d) (w 0xc2e4b0860d1465 0x137c33b870715c1 0xce403582b10422 0x23cc39a8181066e)) (q (w 0xe140ed874301de 0x327c31582388667 0x1d0c1c4895311a2 0xc5c38088f3120e) (w 0x23fc2ac86ba8473 0x16fc26f8967075e 0x5fc0c080ef00d6 0xd4418583e50472))) (q (q (w 0x21443ef8333069e 0xc5c0958a410b6a 0x288c4804239959e 0x24a411c8805129a) (w 0x2b3c01c881302f6 0x1b043ff812b00e6 0x204c17286bf138e 0x205403980390ffe)) (q (w 0x9ce08c82728473 0x2b3c18881870429 0x1c144078a230c52 0x24a416c84f90f26) (w 0x290428388050d82 0x204c35f87df10a2 0x85601c823900e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,170160127251583922789304180195274053115926),(1,220453289410566),(11,846849518089030855946956030024),(13,963884132261617799),(14,1058472920454586482),(15,69823362131476081516896302),(16,1058469619772547207),(23,14698537099),(24,9150643533478849101855),(25,4612122900030191558685),(26,4649849668905177246855952763819621033412083729),(28,9150449853950691901471),(29,1414163272303001611),(30,19109802627395240610011181250073182240),(31,19109802617489906538005272892369387551),(32,37783211994006760236449824),(33,1761313),(42,1121499123834839191),(43,15717511525130361974661126),(44,129207784546474),(45,1103511113872875695),(46,614090803558139171936909811758),(47,1062978719843836079),(48,1040445326933696657),(49,5111763977948954719380881364197521),(56,1058466873409659014),(57,1117019714067316767),(58,2620652002506025054251688039693875134037688352),(59,41875712501564687461514319126456057902),(60,2535600813684069096083428248813612),(61,69521167660138610362884193),(62,990912328974418034),(63,23575750664013640577925126),(64,1032479775902164654429017956383),(65,4766906060981850556087284066836595),(66,8338914727844826472562),(67,539776616992758523024604848150),(68,79724190687278),(69,136903090692231),(74,128658296979510),(80,102816619053134),(82,4766938251352618809032218267271283),(84,9298240006267967594703),(86,41210936229538910471737491920940032115),(87,5030609566527761580877169369702446),(90,842273747042017394),(91,995415378846400626),(92,69823509831548701609443443),(93,1035928528602734689),(96,309514329630138465305336471574),(97,41210611604508805926315721856813498400),(99,47688589932262147817032478833911259159),(100,846853145309220565352855535686),(101,34456525915544701768908806),(102,28110587807869520008265734),(103,131955221250102),(104,8080525187430506422427),(106,14161666199),(109,131953878057007),(114,74962256293707712591642670),(115,337599989511235781381985995630047201280032),(116,66498779238556251163148428),(118,1040451924875534483),(120,136355549888632),(123,20771641845889528491484427975722795039),(127,15033958433),(134,7932924206643713990770),(136,26297162157928485549760538),(137,8523382166934332498065),(138,9298276030114432458866),(139,9187460451637516640371),(142,579425459257975626490215931950),(146,4746655840237809864089984547668113),(148,1042382087327481035551121268767),(150,1824007880823758854),(153,4685796232327512740683547532599351),(159,72846451569883784362279086),(170,71032915280008501645238386),(171,1042382087327481035551121268758),(172,8597218666330316988586),(173,1040432131384664214),(174,6457139642003507781767),(175,9334894774494520754291),(176,19647110820264355939172366),(177,12987052816778924843040),(178,1058472921126355058),(179,309521584070553915114050027549),(180,581898013425370781073156456587),(183,871582331471090706600543387680),(184,70730204160229230425260170),(185,792354167776081625900378226718),(186,41210611604507597074156980532410581022),(190,343045836792535510081774765780566616981618),(194,9298239996920775581789),(195,708172734943746126729409986591),(196,1135012671697158205),(197,1121499123834781831),(203,41874373565388964303945757211415248928),(206,8523409192380924551282),(207,9298167906337228292129),(208,70730204160225929742893102),(209,579425761341856577561457639566),(210,85771571437601),(211,9150593986729276547159),(212,343045836589639601734513444756127257993248),(218,104576695600647841765367834),(219,1761376),(220,8855491097759551512599),(221,131957100085276),(224,4746655841447030926187035054432370),(225,222104838832168),(232,1117005970171969567),(233,22655773353403843832775107632736926480244796768288),(234,8670811988390866919538),(237,19647258430245742634549270),(240,6510963002542203947807878729392159),(242,55314997863460324112515214),(243,23021416385294900060731287759221440807959687061530),(244,842273745229897842),(245,9150666051477992169518),(246,2535526531840143661294372874616863),(247,309521584070432314625576140826),(249,8634112156677228666977),(250,71032915284526946693070962),(251,8523409193480704614602),(252,1085484072322023622),(253,127006882013353),(254,8671010166018608849031),(258,8486322022506594091054),(260,284745856294081232413839851546),(261,5030634338627616797504768607928366),(262,7600878292668978028559),(263,105563720646689),(266,626472620363605988117030633503),(267,8634058125027579355278),(268,102815948431406),(271,8523413695980551921847),(274,172873631210643075453255772109392545917534736700661777),(275,1520403213154090190200662103460105121498206622403526918175),(278,4421874815180134769403603947470880),(280,96768433111086),(281,40047740028862339638392819209530105970),(283,131956630732914),(284,614084153027105075649229094943),(285,10505680474750054669412210551738910717909617860626),(286,4612122915974116999197),(287,571984519989683841333472575603),(288,55314813283413100638126177),(289,15705358542),(290,128452353101016640017219596),(291,136355147006072),(292,7748497303803239137394),(293,1581239),(294,1085494515534733454),(297,10551947455322220896270),(300,6369444173129812637842476311650351),(302,3288653839),(306,4685768995228058917289347967615007),(308,588028701397273819942153306190846405967904),(310,97318255845422),(311,9298212968722586116187),(313,794823697488902752330318045206),(314,8670793972343089799310),(319,1085468127255675049),(320,6490995069910369124448569723273248),(322,765690009562390577),(323,69290674791636794059016439861548113946),(326,62480003920862672815812206777862651959),(329,33851841631294956146851856),(330,1058472369222705325),(331,8671005642625088069777),(332,8634008573885799260206),(333,1121499123901980838),(334,97318121644078),(335,72846414752957380297089193),(337,106112536551457),(338,138554639351904),(339,284753715345052498618726211606),(340,240186664156269352916145717279),(341,35726146524200334781242300260686430240),(342,9150593953747551846433),(346,17531416866987303042629638),(348,1085494517682266247),(349,8597025012095827361942),(351,5111763962533969783540309541462130),(353,102816485367922),(354,99517816004722),(356,8338910223695779127410),(357,100617327632498),(358,102816350888050),(360,819754100241612915),(361,131956429144160),(363,596756619807957435141875187809),(364,871580820129416288927610495008),(365,4612122915974116933661),(366,114859759342597481028821024),(368,8043748798918967836787),(369,710642567847198789508945674266),(371,1017933926738862194),(373,9298212981916725420093),(374,8486511185786645037089),(380,614087780321099807087980453945),(383,127008090284239),(384,1085463728604979335),(398,1058448727105191982),(400,74962256311735307723489326),(402,7637843847213575454854),(403,136352328261814),(404,8265006138415519318049),(405,833264898855452814),(408,767549120744280908782603853851),(413,4563851673336907929162420318371871),(415,9298167925029865488417),(418,9298023790046486437952),(428,6936818031165765992494),(430,6510207009),(434,106115422855214),(436,6936818041062712983666),(442,9150666051479267893455),(443,9298140900131283918875),(444,1085481321059459118),(447,37783211994004011390222378),(449,299610809352780439751368302624),(453,1085496716705521803),(454,623994324019910590635405590667),(455,13873000950870357991480),(456,1117019163707097185),(457,579423642696077408315296374816),(458,69823399115038421580767366),(460,1121523315238363340),(469,6161933183980342984842),(474,10588994101595125514272),(475,37783396492986988307603485),(476,1040455772226904199),(482,113809185431598),(483,9150580471538992431218),(489,986402131404865678),(490,995414828620832910),(491,6899870505871676227698),(493,2620635682577669083426277507141292302430101518),(495,932332544376094859),(496,1040455773166624969),(497,8892389116449130209487),(500,69291121041790809157195973726378098714),(501,12765628834200420605963),(502,1032495794575179479080858001434),(507,1053963273782313099),(508,1058472920454709362),(510,1687745),(513,9664471073),(514,579422134970316159343226077299),(515,8892389116448727556303),(518,1058442131310518414),(522,1058472921126330575),(525,537320986753730234229943689230),(526,113813212414094),(527,995415378242396298),(528,1067473522573025395),(529,111611974123661),(530,71032915243979706371031154),(533,8671005642625087955083),(538,284755831075917288663650066470),(539,7932924208295196278922),(547,114363102060679),(554,1080987069696835665),(563,72846451587902581052252274),(564,8855301933377975492641),(570,132505379938449),(571,1085468127255666827),(572,9298167939323516395550),(573,1008923428546789520),(583,118211795902578),(585,120410819158130),(587,117112149532786),(588,120410953375858),(590,118211661160562),(591,120410684416114),(592,981904030141407347),(593,118208171581585),(594,1085460978416574510),(595,981901281160478835),(596,98967925956654),(605,6490995069909336106780441988153376),(607,132503030603822),(608,86871082803233),(612,788217356501565579),(613,71032915284523648158122098),(614,3813536238801366294905024746233970),(616,284754017687187867269845041178),(619,1121523315909517519),(623,968387732626915470),(624,71032915266509249380204658),(625,66497856869814173953056908),(627,1396198901304148006),(634,1824024375511933004),(644,1098981675721973874),(645,123159866687693),(649,8080516178032161185927),(653,8154447287109207810198),(654,1062978719373975691),(656,9298276037812422615155),(657,72846340961464289342849070),(676,111829918476949987696984103),(679,121510733349021),(685,136354476007629),(687,62263258792884897795268634),(688,1013430326775996573),(689,871575679870109442291643645984),(690,96720965417101575888158752),(694,131956026753114),(695,138554572914812),(701,1121530463204606041),(702,9298194960924501876829),(703,6899906540717217112215),(704,4665493998454194643506903682244640),(705,299616248522722925113529073690),(710,129208120270962),(712,15436898419),(713,15705333875),(715,309521584070576447957808676896),(716,131956429406304),(719,968387731620216967),(727,1058441029919817774),(730,16108011627),(740,824254950485975175),(742,932345739991900206),(743,8080516178031825469574),(747,9298212968722585886781),(749,309521584070576445756839034909),(752,767592950577837568706499502102),(756,128658296782878),(760,240186967199498103152342990870),(763,33853944816841031007215656),(764,1085497268139065425),(765,115461137539186),(769,1058458625931321514),(770,594267440659900176538755268723),(771,8338914710249687531634),(788,36574175444400737622622240),(801,284745856257174233466464870422),(802,932333094467428398),(807,134705409843314),(808,134705409581170),(809,9187559541825710022831),(810,124808731189362),(812,134155586650226),(813,134154512908402),(814,1099002567986659442),(815,124258908258418),(821,36272091640008665385730100),(823,128658297241686),(824,1139547610090455154),(825,136905641074802),(826,1121520564580032626),(828,9150643533480057020530),(829,134704470073458),(830,36574286084320138514333728),(831,1135041810500321395),(834,950373332574011551),(840,131957100593242),(841,170160459558560586400756081001121018282015),(843,68613440169665423645761651),(844,1121514516997365874),(845,8276094731445308140653526317793302),(848,849264650346164774728439889952),(853,1040449725315268631),(854,1117016967099867250),(856,132504104607790),(858,131957100298294),(859,134705007009907),(873,213856219643910),(874,100615985488010),(875,76171477279255116050219122),(878,222652312666118),(879,224851335921670),(880,224853617901608),(881,3449143),(882,3514655),(883,3547451),(884,37782916774058281973399612),(886,118211594018951),(888,2069036061810208372705369107259398),(889,309514329630174497402702397472),(890,120410617782426),(891,8523238035801190350995),(892,224307486441571),(893,309514329630138468605683433504),(894,990912328638914707),(897,128105185640615),(898,3547423),(901,3187043),(902,1040449725315334286),(903,3187015),(904,1058472919582457970),(905,309521584070576447957741535264),(910,96722736381093845670412320),(911,222656742391880),(914,34456378341592113233592338),(916,9298276025712023183453),(919,10588683330128273858582),(921,3547447),(922,3383611),(923,3416379),(927,14020088512500852293692),(928,64685206127272410331078795),(934,3547457),(935,1062974317032202355),(936,1085463729074856075),(939,842269349062525062),(940,1022601344229814078840305811543),(941,224306009833544),(942,616562451916671906465533198450),(945,14352044313792586801162),(946,1008911880251637793),(949,3187027),(952,3383639),(953,8855495628299160141870),(954,284755528881373903497283764246),(955,3514711),(957,29319698144468883111936022),(958,27808651527870649867649038),(959,6899902034917492613235),(960,3514715),(962,19647258394216945615552526),(963,71031734548770148672716938),(967,3514721),(968,1062978718568669323),(970,623996741871657929925385986162),(973,74961924220789191112073274),(974,1085496714557874315),(978,11806208973589243494429),(979,93695994163116321102151711),(980,124255217016946),(981,3416435),(985,6936866361981906311838118422577222),(987,8486488679886492393677),(990,10551947470165694996494),(991,284755830743754298146871984154),(994,124259646742642),(995,124259109585010),(997,3416445),(1003,3383667),(1005,623989487689375270816709279792),(1007,16108011726),(1015,842268248410013742),(1016,1121523314097201198),(1032,1950094376806252576),(1040,58035339135439730027274273),(1046,1017933926738837618),(1053,8539508527287539113596986302324758),(1057,309521584070535900715809177632),(1059,309514329630174497402702463008),(1062,72846451641947425848352882),(1064,16108011694),(1065,16108044462),(1066,9298276029016866521177),(1067,76168193357941247314985006),(1071,9150593984536427307062),(1087,1059731987518848873676346228762),(1090,41210611658976957437749214670743846944),(1091,69955653855569445169670854628402978838),(1097,1013397337870090382),(1100,7018337710537631101633530939990094),(1101,9150666051479267237934),(1106,8670956116774760267930),(1109,71032878246906565814698030),(1112,126458871267424),(1113,9150666047630171045977),(1114,581898014790542441863391010931),(1115,1670871199909281824),(1127,7674777888649368551563),(1132,4340945741489597362302450498011150),(1133,1058466322848080019),(1136,708172733762614003680923615263),(1139,777502511240898437642916806682),(1141,126453434687504),(1142,1040453024387555530),(1143,37782916774043986778521632),(1144,113813011112078),(1145,3383583),(1146,41210936219633576325908592766976401523),(1147,19647258389713345988214801),(1148,10551947470165694996502),(1149,103366643605651),(1150,1058459725644292241),(1153,1966310),(1154,309519467786282299260091490318),(1155,3449209),(1157,8043748803866770071667),(1158,8265123232001669980187),(1159,8855473062466563088465),(1160,1058473471284658290),(1162,8855148803293056737310),(1163,8486340029207381065789),(1164,29319698112917294823981078),(1166,8486470650642897944723),(1167,36574286124865180886564896),(1168,8670956121173276180594),(1170,2072806),(1171,38385170492553433296406812990801969183),(1172,131956832206944),(1174,116010826260627),(1175,76170591772482038731997334),(1176,74962256293718162583183475),(1178,71032915230462858631528562),(1181,1396207697464320022),(1182,71334740879533037279838348),(1184,1058470170803527726),(1185,8486466158039661658246),(1186,71947000857817276047921273643926290454),(1187,1040440377856114857),(1189,8486434621845811880075),(1191,136355549855864),(1192,8892366574258851537069),(1193,1966183),(1194,86441553801713007995387935),(1195,1117015867454455957),(1196,846779546565165170),(1197,123158187483167),(1199,12987471686730588627024),(1200,8855301932278463569979),(1201,87971601735822),(1202,131956831895610),(1203,8486322025257252274310),(1204,3732416480631746550397719739105311),(1205,1044962120431624238),(1206,842271545871089778),(1207,1013423728900579470),(1208,968374535870169230),(1209,11437526296992653131814),(1210,11806479192865622130736),(1211,1135043461982617785),(1212,13423141001),(1213,4766829299326549916224033975959583),(1214,1085495068377850032),(1215,556722723802846370701950493530135640408095),(1217,37783211994024354503131168),(1218,932341340871843994),(1219,968361341193633926),(1220,2892097),(1221,309514329630138468605683499040),(1222,614090803668810644567303594071),(1223,309520072249192106574746091552),(1224,309521584070549411513952895005),(1225,120407060603014),(1226,102814874558598),(1227,3383643),(1228,1589821252104175642),(1229,2842939),(1230,2580767),(1232,37783396492986990186684445),(1234,29319845686888028388589600),(1237,1040449725382910154),(1241,131955221282874),(1242,123709286916303),(1243,120407194820742),(1244,3383607),(1245,1445722008624758840),(1246,2629943),(1247,16108044494),(1250,3449175),(1251,131956832157786),(1252,26599578080260235488083990),(1253,36573843362474465589395478),(1254,16926990841650492131721238),(1255,1292563332980850710),(1257,12655011423452152913952),(1258,9150593972441799458873),(1259,932333094467510411),(1260,72846451511323793389117610),(1261,76170997641370311213834382),(1262,11474266657253639839758),(1263,213310893555784),(1264,131955221053470),(1265,131955221332032),(1267,4868318083307114444611828096360480),(1268,788217906391629963),(1269,131956831813771),(1271,986391133402873998),(1274,102815008776326),(1275,9298140911124588765262),(1276,788217356300238987),(1277,842269348257251467),(1278,1062978718233223343),(1279,932341340804694166),(1281,1917102),(1282,102816619585650),(1284,15385107038258567241778),(1285,29318849468124207614500886),(1287,842273747645841542),(1288,1062978720179241074),(1289,1040427732532715665),(1290,2535600816706494325583344669671456),(1291,74959267578856266007511130),(1292,3416411),(1293,34760011924706101771321366),(1294,71031328720404924974973062),(1295,1085494517078237230),(1296,5030631850959625915637973905571870),(1297,36574175444400187866800160),(1298,131957100101662),(1301,1842040971433844776),(1302,126457662914590),(1303,128656686170142),(1304,1134992872366907451),(1307,19647110820264355939139598),(1308,284753715345052498620269723679),(1309,8265123215508995563547),(1310,932347939015483531),(1311,8670987641972487217325),(1312,16108044518),(1313,136355147202680),(1314,70730241089747271422132338),(1315,128657893621807),(1316,1135030266030686301),(1317,129206173802669),(1318,1135039063399211180),(1319,1080987070167130256),(1320,1040445877024571527),(1321,11806208971939372072977),(1322,6936818044912748806259),(1324,3039553),(1325,8634062630277010899082),(1327,6936818045460759527558),(1328,9298023808194401697969),(1329,37783211921949166198521888),(1330,119850727104539),(1333,710640149700285549333606301718),(1334,102816753819802),(1335,98967926169768),(1336,27808651527870649867649046),(1337,8634112154476527411223),(1339,8633918497494601515146),(1340,1135043461982617789),(1341,5111721875293160009187239610023997),(1342,9298275992726473170974),(1343,113810124955694),(1344,986391134678147211),(1346,113811198697502),(1347,9150639008432972570679),(1348,623992811276126011666770133146),(1349,13651153631026661179442),(1351,76170591763467142023053466),(1352,136343804387383),(1354,71031291804385585078034547),(1355,132505379938511),(1357,8523368653384993456151),(1358,932333094467453063),(1359,129207784136843),(1360,1058466322848465038),(1361,770066411365351035276938838048),(1362,129207784038539),(1363,96718529974000387191210001),(1364,9335137998015013806255),(1365,7084369466306188484638),(1366,8043748803868984664179),(1367,1139531116342493384),(1368,986406529451647123),(1369,8634062628074900676755),(1371,139100906021032),(1372,990912328639144083),(1373,103915594293390),(1374,71032730817071915745009831),(1375,11585073225236054728730),(1376,1085481323139809415),(1378,1950076232918024206),(1379,1040455769877454919),(1380,15705161775),(1381,118761685377159),(1382,1080969475833340048),(1383,131956831862838),(1384,932336942758183047),(1385,8486470663288824971407),(1386,93469629595694),(1387,1040432130981806222),(1388,16108044367),(1390,20771641845888016522526146648240021526),(1391,1040449725315760270),(1393,138554573144188),(1395,792729752423358603),(1397,995413729243398294),(1398,1040445321497026649),(1399,936862535503962271),(1401,71032915212461103364759598),(1403,309521583812322030925807845408),(1404,18136064199188913963876374),(1405,136352328261805),(1407,123709890977992),(1408,9187537021624724111406),(1409,8892389088408227872910),(1410,1058442130840871051),(1411,41875550185329618828039415127968317470),(1412,932356186829086879),(1413,871585958248666644077842006032),(1414,134150553231474),(1415,9298240006266692165771),(1416,1085496717980688557),(1417,26296202859673312393682958),(1418,96768432914478),(1419,842273746773524594),(1420,842273747041992818),(1421,131951059804241),(1422,128658297323616),(1423,842274846687944858),(1424,69521315270104604231188594),(1425,9003029041347177382002),(1426,1017933926604423282),(1428,299616248522718419313334919194),(1429,1058466322915647686),(1430,118211594494102),(1432,1017928977057505394),(1433,581894387828566615445524963443),(1434,27808651491856696322809878),(1436,127007620407462),(1438,16926990841650492131688462),(1439,130304812982440),(1440,15975443353523779272733),(1441,9150639029331613376646),(1442,32342344752912628957028366),(1443,134702725243050),(1445,29319698112917294823981070),(1446,9298194926832661831741),(1448,716158662280880270),(1450,1040449725517127830),(1451,12765709902292852490266),(1452,7933032297433958342770),(1453,1013413832088191132),(1454,114363102093451),(1455,240188176272918688670088126495),(1456,29319845736440270149648410),(1457,32039412254177976394006534),(1461,2454456317570696583682623694700575),(1463,4746653365566915461932288912212102),(1464,1085494518957400233),(1466,8670987639222433071242),(1471,869290946491195534),(1472,76171477238713925323776114),(1473,118210050646062),(1475,3911169165215450349574),(1476,116009685147786),(1477,581900130816564151433211117614),(1478,842272098110136459),(1480,10551929453568162258970),(1481,846816880043695580120248672326),(1482,1040449724912812182),(1483,100617193595030),(1484,542278793642921171429886263318),(1485,7140022266452615480466820164960288),(1487,453139555803097756709925568650),(1490,1121520564311597170),(1492,1040455772629491847),(1494,581901340000755290431814746247),(1495,8670811987840976789619),(1498,517249968773450285720801619279105248075823),(1500,74961665925842512922607766),(1501,9298276030116244635762),(1502,11437373169657520209951),(1503,1040432131183132718),(1505,869297544366383261),(1506,98416425255046),(1507,8265136746105329164432),(1509,1967621532168661969764119082123278),(1510,37783211921946417352228890),(1512,128656686448704),(1513,1008911880251736097),(1514,1032495794575179479632694444058),(1515,981886983818403975),(1516,828762947421626482),(1517,76171477279255118197964914),(1519,1058448728581857422),(1520,309519165923766794971811274812),(1521,940939013525403965817992208413),(1523,76171182131347190535807180),(1526,1058466873409667279),(1531,8523382168583667310797),(1532,8670983144970063831185),(1536,309519769833269774274917711901),(1537,8523220017003560591474),(1538,8671010164365583343730),(1539,8523233532200489115763),(1540,299607786041985620508739362830),(1541,1139534962686836850),(1543,1085496717980950733),(1545,1040449725516931207),(1546,9150593985088197378198),(1547,126457663143994),(1548,37783211944481459865616416),(1550,623996741355054502675345465458),(1551,1058466873409265803),(1552,9150666053128535351511),(1554,127008761258150),(1555,30829305680793252013359110),(1556,309512515282083774287235506190),(1558,6899902032168378056819),(1559,29319845686869884500394006),(1560,15200680102428179562528),(1561,41210936123061253803760776063729524762),(1562,990912328974688403),(1563,7637780809464249835658),(1564,777500097263769101223275757627),(1566,1445719259778662482),(1567,1085494518957351078),(1568,842274297670320242),(1569,1085484072321605767),(1570,129205167022126),(1572,76171182131349938307481675),(1575,37783101264017565484982304),(1577,8560329705972183711912),(1579,986399381619105906),(1580,1085496717980852429),(1582,1121523315976560841),(1583,11806479192865622130720),(1584,990912325082046578),(1585,11806479192865622065184),(1587,842273746773524627),(1588,1135041810500395123),(1589,10403111055),(1590,842273747646120104),(1592,130306826453197),(1593,986403230916870298),(1594,544757697290793402271590924428),(1595,846779546565034098),(1596,1121511768487010418),(1598,932332544577454225),(1599,623994324019996184869802205299),(1600,1044962122311327951),(1601,1080977172817371250),(1602,846779544954364018),(1604,842273747377578119),(1605,8080642274973436698738),(1606,986399382491603098),(1608,6899902034917157068915),(1609,114363102224523),(1610,3579082731498452017181),(1612,8670987630975357657242),(1613,1085494518957334663),(1614,36574286124867380446691360),(1616,10551929453568162258958),(1618,120409073868934),(1619,113808983597131),(1620,69823804979453883109982376),(1621,121510599155912),(1622,1058460275534053515),(1623,8265006121922577219617),(1624,1121520566325100658),(1625,842269348257259659),(1626,1058460275534569670),(1627,1085485721589465289),(1628,972895727683526770),(1629,986384536400289931),(1630,932353985255563403),(1631,113812742193227),(1632,842266599142613106),(1633,76171477324280667164786838),(1634,12987052816778589241376),(1635,1040445326933483655),(1636,990912328840200339),(1638,1044962121035858055),(1642,1040449725315375251),(1644,34760233285634986286137366),(1645,72846304045475188767637681),(1646,1067469673812541582),(1647,936862535436583047),(1650,309521584070535900715876286496),(1652,11585253399457786454071),(1655,9298217483318605267078),(1656,106115557187752),(1660,104576326562183576145059869),(1662,68613440138143526198296711),(1663,972895730905047175),(1665,128656686366774),(1666,9150666051479267565703),(1669,968387729405624455),(1673,103916399558813),(1674,1842004685268148230),(1676,1747432393037717551),(1679,240188176272891670371462545434),(1683,102816485294234),(1684,29319808829438023770046493),(1685,8338914727845095194738),(1686,1040428282691068039),(1687,1040445326731919498),(1688,106115557032093),(1689,1058449279075868826),(1692,1058466873409659027),(1693,1085463729074946190),(1694,113811198722191),(1696,72846303838287613058605191),(1697,85771571175457),(1698,896312544523829383),(1699,124807925784691),(1702,1013397337870123150),(1707,869297544567799922),(1708,71032730812578762820239498),(1709,71032730812578761746538634),(1710,9298276030114432434290),(1711,72543814313632103021019278),(1712,128657491869786),(1713,1040428282355720238),(1714,103366643761299),(1715,1040448076048335047),(1718,1008893188419747873),(1721,9297870667657008095262),(1723,1085494517682487497),(1725,8523382168583801094294),(1726,309521584070576447408052830240),(1729,9298023808193931911324),(1734,70730204160225930347012234),(1736,8633913992245169840270),(1737,968387731083485319),(1738,594281042588184021138830131342),(1741,37783211921949165929889821),(1744,8523413684433464967302),(1746,5111763977948954719381432126767249),(1748,1135039063399309484),(1750,1040455773166624934),(1751,1135043461982658749),(1752,1135009371148263485),(1753,69823804979453883109982342),(1754,916113412467674390415538610231),(1755,129204025663563),(1756,15385102504420222361626),(1757,8486470661086043594866),(1758,11437499272096421175334),(1759,1044962121573064870),(1761,1135037413930401981),(1762,932341891634372743),(1763,127008760782983),(1768,117659959222411),(1769,8523332624586430890122),(1770,8523224525001234464906),(1771,8080637785666051260531),(1772,932341891298746414),(1773,1121528813870399654),(1774,1040445877024710791),(1775,916151799441142539984130727986),(1779,990912325216264306),(1780,12987642854850899345440),(1782,106390084357094681826557981),(1785,26296202859679909463449614),(1787,986391134678106271),(1788,788217906391597191),(1790,846779546095444138),(1791,130573139157396080288268344),(1793,6936818041063652671602),(1794,1099002568590942322),(1795,96217938935951),(1797,69520872336584250657857686),(1798,986399381686542483),(1799,8523413693231168536710),(1800,1058472919313989746),(1802,102816753819818),(1803,101716571013289),(1804,36574286124867380379582496),(1807,6862977020473640075402),(1809,1139539913509036205),(1811,15436726319),(1812,1135026963334570077),(1813,8264857502583775559738),(1814,7785363769252576936051),(1816,9150666051479267647654),(1817,932341891634405515),(1818,136355885252797),(1820,9150666051477992497287),(1821,968370137823658119),(1822,8265123215508995792923),(1823,9150566931048664883227),(1828,130869429999517199419834399),(1831,842274846889312426),(1832,1049437680969285774),(1833,571992983282041853086264336499),(1835,1040455770549117063),(1836,765704855117422638),(1837,96768768532615),(1838,72844680538322124993282214),(1841,1085496717980590253),(1843,129758144512139),(1844,12987016787981905813536),(1845,70729023460508926341406892),(1846,1053944579802652841),(1849,1117024664621359272),(1852,1121523315976298665),(1856,936862535235395630),(1858,981901830581215370),(1862,1058466322915647630),(1865,136354474958935),(1866,136354475982937),(1867,11843354666614263267366),(1869,96768768655499),(1870,9298167930527289598045),(1872,1085481321395085451),(1873,4746653365566915461945481910894726),(1874,842274297670262931),(1875,6936818041062713122950),(1876,9298167934925336166493),(1878,1058466322848104590),(1879,767611684168065468537604784168),(1881,7140032177226189398194071995605024),(1882,103916131229846),(1883,1917158),(1884,824246703410618515),(1885,824250001945419890),(1886,3579439765654531617179110517549393493321203744),(1891,720663362090942603),(1892,1058472370967634059),(1894,1085481323139948679),(1895,6789226074074862731402),(1896,932341341542989970),(1897,936862533691826311),(1899,9298240006267967209642),(1902,846818694760842776950768074774),(1903,67706930173310499835478155),(1904,8043492070650799120522),(1906,819742004003135622),(1907,1085496714558021798),(1908,132506184826913),(1910,102816485187731),(1911,62871780364736984255660168),(1912,7600770212331275804806),(1915,10551803340134145040398),(1918,65893947393870761792094364),(1919,1040455768535589002),(1920,9298240006267967332527),(1921,1098993770350174322),(1922,8080281956762583310425),(1923,1974396),(1924,1085463728873414798),(1925,6899906535768945041562),(1926,8671010148973494280327),(1927,8080516178031825715357),(1930,101167351849095),(1931,2535585955985303265378411156332566),(1932,842270998598623371),(1934,968375087236792467),(1935,1040432681274720431),(1937,13023964332520536506428),(1938,1040437628540108969),(1939,8080516174183870578843),(1941,8523364137141049614495),(1942,11437499272096421175318),(1943,1139513522210095258),(1945,15101272279),(1947,846779546028318867),(1949,15705358383),(1953,106113476558881),(1955,1916975),(1956,986406526230118514),(1961,117658348609675),(1963,71032472544640484764606578),(1964,1008920128266493985),(1965,87971601793159),(1967,1135036313881682090),(1968,9298240006267967348906),(1969,777516413555760094553181634604),(1971,8338910223695174844530),(1972,8523368657782637453447),(1975,93469830922286),(1978,8523364149783822516369),(1983,1085494518957334697),(1986,10604478497),(1988,837769598262911122),(1989,990912327095312498),(1991,788217906391629969),(1993,1058442681200550027),(1994,1135036313881665675),(1996,106390084321065885076029457),(1997,2072609),(1998,932332544376094855),(1999,1747449987975569480),(2000,8523413693231168536719),(2002,38386042735230309766337391595998986354),(2003,968387730009702535),(2004,932345739992227975),(2007,1058466322915647623),(2010,26599578134303431016497166),(2015,1085496717511073962),(2019,8486515704233438339277),(2020,11437733493362508881970),(2022,17833574498879822037737478),(2023,14020088509750865256508),(2026,968374537145081902),(2028,71032915262005098922950770),(2031,129206173704365),(2035,103916131229862),(2036,6863017558368448749683),(2037,101167352037399),(2038,7505105637502890508614596360028190),(2040,623992510224929416717212721184),(2041,932341891634348167),(2042,96768164479022),(2043,1040432130646196270),(2044,1099007517198532722),(2046,1414215499172503594),(2048,932341341542989959),(2049,123159127523375),(2051,16107815019),(2053,842268247806033966),(2054,136351656190009),(2056,117659959279639),(2057,1917007),(2058,1917134),(2061,16107814959),(2063,792356585258722879859044245536),(2065,9298140877039728304144),(2067,65893393987035604224016527),(2069,15975290212992829071374),(2071,8043744286519219970071),(2072,11843201539279130247199),(2073,981871590655615111),(2076,8043618185727237677083),(2079,113643491624268673533354039),(2080,869297544567668850),(2081,4868238865723254535751849076211744),(2082,111829881506892948957519927),(2087,136352328237113),(2089,9150639026031869763671),(2092,1966127),(2093,126456722743360),(2094,1687599),(2095,968375087236538482),(2096,9298275991627162722397),(2098,100616656707630),(2099,123155906691105),(2101,1966286),(2102,11806461178467179749408),(2103,126457663193152),(2105,71031291808897980798419078),(2108,106394770266998495117058080),(2109,990912328974811250),(2111,1499200),(2112,1058470170803527819),(2113,8523373161384681005198),(2114,119310837670039),(2115,1581103),(2117,136355548954671),(2118,16108044335),(2120,1884207),(2121,2535585955985303143781221217329166),(2122,1917121),(2124,1040455771018895529),(2127,123155906789409),(2128,16108011567),(2129,1058460275534192779),(2132,896319142465953906),(2133,1687665),(2134,8523364149783822516363),(2135,986406525491798130),(2136,8080498150988194070662),(2137,106393220434204796455190560),(2138,138546586230899),(2139,299616249518986732075724759071),(2140,932345738918355079),(2141,1581152),(2143,8486484144393913065499),(2144,106114751733806),(2146,4543646026293627706599692049244219),(2147,74962256293718160435380270),(2148,1040432681274703918),(2149,138554170458236),(2150,138553901826172),(2152,1884239),(2153,1884366),(2154,97318390079534),(2155,8523364152535823220878),(2156,106114953125934),(2157,1917041),(2158,1966314),(2160,128658296766492),(2161,128658297274458),(2164,37783396492999085485940824),(2168,8265123235304366096417),(2170,123158188507169),(2171,1058466322847604819),(2173,968376736571383955),(2175,12987016787981636984849),(2176,1121511768352768114),(2178,131956831649820),(2180,132503030833198),(2183,8670987648569691291822),(2186,1058466323519627465),(2188,1040427732599824519),(2190,126458468614234),(2191,571996610354788219239751999603),(2192,128658297061440),(2194,16712024294),(2196,15348200029416728420384),(2198,129204093018158),(2199,8523287577596651708530),(2200,128657894522976),(2201,1085463728604979342),(2202,123158188392481),(2204,1040455770481967273),(2205,11807033199941621514272),(2206,86871888109601),(2207,105563720744993),(2209,15436882126),(2210,138554170261628),(2212,8634058125027579117706),(2213,71032915140390865211629706),(2214,128656686399546),(2215,1044962121572802695),(2216,1040455773166362759),(2217,131957100331066),(2220,8634044614227690414194),(2222,932341340871843987),(2226,1400667868462891030),(2227,12765664862997775466522),(2228,132503030800430),(2231,792727003308638254),(2233,1044962122311065646),(2234,1058448727910498350),(2235,132503232192558),(2237,9298167922280885215325),(2238,12765664863547799822362),(2241,1008911880117420065),(2243,9150512907648506642489),(2244,1058466323049865370),(2245,12987070831177367224352),(2249,950359589014364275),(2250,12987016787981905428497),(2251,1040445325121503367),(2252,936862535235395729),(2253,859166961513258265664530341919),(2259,1013410532143898771),(2260,9150449853955188408377),(2261,8855419042361449373723),(2263,1085494515534741673),(2264,309519768837001462063827255318),(2265,8855446081008154804368),(2266,1058470171138973835),(2268,1058466322848489614),(2271,927828394523099279),(2273,26297162157928485549760526),(2274,1966254),(2275,1121524412870746278),(2276,8670902060383414247575),(2277,1035945575932190859),(2279,7637740264971633303691),(2280,127005875298350),(2281,9150449851754554531870),(2284,96718677800160054364004384),(2285,8855301933380122583070),(2286,65891069377486606404386848),(2287,136354878570616),(2288,8043428983966091583535),(2289,1085491219147350155),(2290,284753715308100463677694885914),(2292,131956831944768),(2293,138554573111420),(2298,960756330244797690802749276192),(2299,6368939076971017257972522568499240),(2300,64685132308770368613965938),(2301,1581110),(2302,579425459663898571157869510815),(2303,9298276029017134923869),(2304,1044962120432017454),(2305,128104447197230),(2306,1058449279075876910),(2308,68312352552513623454531698),(2309,1058448728111824942),(2311,136355549659256),(2312,1085473073916936225),(2313,8523220017003292156018),(2314,1058472916428152946),(2316,1058466323519627468),(2317,113809051148334),(2318,71031291772857637833588850),(2319,1932094823784398922),(2320,1058459725174530187),(2321,5030631862748276222603560121262214),(2323,1589803657770450986),(2325,8892371076209278574706),(2326,65894390201300223350005895),(2329,8670956116771471474823),(2330,788217906391654539),(2333,8670956116771471442054),(2334,8670956121173276352647),(2336,8523238035801391882410),(2337,19109802617489906722472713629464903711),(2338,8523364149784896331926),(2339,97317987409966),(2341,1884385),(2343,8633913987295756763182),(2350,1843247),(2351,1058448726903808046),(2353,131957100380224),(2355,1058448728715903022),(2357,12885696545),(2358,1040455772025577518),(2359,94905288935630121780789279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c84466806b1795 0x4640a8852b15fe 0x248483d8cb71062 0xfec017817b08ce) (w 0x2ec04e82be85cb 0xcc45c84187830e 0x61c436831720da 0x1e4c3a687050e66)) (q (w 0xb9440282a505b2 0x183430d88e50ff6 0x85446b90cd2196 0xe403988130472) (w 0x15f42af41878ffe 0x447409581870d3e 0x207a10ac7ff00e6 0x1b2c45842398c32))) (q (q (w 0x160210ac073042a 0x27403d42a58c36 0x9f47d4407b8176 0x27682f89690016) (w 0x9fc69d85fb0395 0xce40058211093a 0x1d0c0358735021a 0x2741888c5f1852)) (q (w 0xe2c03d88b9121a 0x8d4149407b86ae 0x15d434380a7179a 0x1d143c58c632316) (w 0x218429889050102 0xc6c18b83192072 0x204403409d86ae 0x188404e8c5f0e8a)))) (q (q (q (w 0x6dc1ab817b054a 0xa943fd881300f6 0x5ec03987ff030e 0x1d1203dc039042a) (w 0x7cc04a91d90102 0x1ec52190e3163a 0x61c1ab803900e6 0xb5c404407b8ffe)) (q (w 0x2d7c20785f6813b 0x218429886f315ee 0xd5c18d83170632 0x40bc56e40a789f2) (w 0x13e4053884710c2 0x218c4ea81ec814f 0x204c04e80a71172 0xa943fd80390baa))) (q (q (w 0x5ec03987ff030e 0x1ec40282150c42 0x7cc1c18094814f 0x290c8718b1d0a62) (w 0x1cc03d8805014e 0x1b2c3ff818706ae 0x61c34f86d080f7 0x1a3a0f6c07b014f)) (q (w 0x1dbc2dd848909a6 0x1b4c36f851913be 0x14dc29a803716c6 0x1cd45ea89070672) (w 0x317c3a187450e8e 0x1ef43c08311001e 0x3bc063887f0612 0x2fc40782cb0002))))) (q (q (q (q (w 0xbd40108b0f0016 0x10b42da83570d3e 0x6520812b0fbe 0x456783170675) (w 0x1ec4e3894f03da 0x1cc0bd82a50ff6 0x60c387ff0072 0x21fc06b85c90015)) (q (w 0x5fc57c86e50422 0x1ac0c0400f8232 0x1ee13981da806f 0x3bc06a800f2311) (w 0x1ac756400f805e 0xc5c29582aa818f 0x48f43fe907b0016 0x7b61fd802f1242))) (q (q (w 0x8560bf81191731 0x8d400181270671 0x3e415b87250e4e 0x318c8fb821501e6) (w 0x1e4c3a687050dce 0xc644ea885f05b2 0x17541ab831b062e 0x464063400387f6)) (q (w 0x218c5c88ca1018f 0x1d2c479878f05b2 0x20140018c5f0e86 0x95c0e8809d03da) (w 0x61c000881306ae 0xe03980390ffe 0x1fb4639811911ed 0x2baa04ec47308d6)))) (q (q (q (w 0x127c46d8805027e 0x3ebc295800b01ee 0xfec462809d17da 0x1fec713861b005e) (w 0x440983570006 0x1cc01c87ff030e 0x13e4539807a8007 0x34ac8ec8317100a)) (q (w 0x163c58e81f3012a 0x1cc0bd88130006 0x43ff818706ae 0x29c001c6cb0072) (w 0x150c661865a80f7 0x2c038849f0596 0x3e0178021001e 0x2764908119050d))) (q (q (w 0x201460480c71721 0x1d0c3a288f3013a 0x1ec0078acf23b2 0x1f7c4288a41129e) (w 0x1a7c1ab80010006 0xe403987ff030e 0x329c59a40019002 0x2001c5310182)) (q (w 0x36dc354400192b6 0x492c000400f8a2e 0xa3c1c4400180e6 0x4146dd4039862a) (w 0x1ee1918fe880e7 0x309a04ecc8b0ff5 0x1ab400540a783e2 0x48c05382fc818f)))))) (q (q (q (q (q (w 0x435a053c2b31e5a 0x2b1207bc2ff0a06 0x15cc841879300d6 0x99403e852b098a) (w 0x3bc17f84f1005e 0x1ad203ec49916aa 0x5a082c24b0d9a 0x46243b083c908fe)) (q (w 0x46468a8819191a 0x60c0c08ef701f2 0x1e4c3c487050ee2 0x165408283fb05b2) (w 0x217c4358805085a 0x21b209fc5690496 0x37c40c8aaf0bb6 0x46e41df899302a2))) (q (q (w 0x4141fd8aa11d5a 0x21ac42f813f00d6 0x15a4017817b0496 0xf2c00c86f0820b) (w 0x136c2bb85730902 0x1b344c640199f6a 0x201440686170032 0x43dc2b9413f8ad2)) (q (w 0x7c409f8e931f6a 0x1b8c4e287890f4e 0x32846f9870111e6 0x201407d85690b2a) (w 0x30ba09fc1050566 0x113c08c80710a56 0x2a847468ead077e 0x3ec09f806b212a)))) (q (q (q (w 0x41685d8805020a 0x16348878ba9018d 0x1ffc0178105212a 0x164c3668c20818f) (w 0xb4a082c0c705fe 0x2c6638407082a 0x113c08c8cd51696 0x2a845958c7300d6)) (q (w 0xbc08283fb222a 0x31c17f84f10776 0x67403e8808820b 0x6203ec0c7020a) (w 0x27143c487a703e2 0x2cf438088f30dc6 0x6615980fb1942 0x1cc4063c78f21fd))) (q (q (w 0x48c09380a700fe 0x4c8b282fc80ff 0x1f41fe40138022 0x218480882a680fb) (w 0x15a40bd824b10be 0x22fc5b588e2814f 0x29ac03f8b90820b 0x10b400c806b0026)) (q (w 0x89a009c2b301f6 0x184400981a709f2 0x201405381050c16 0x4e21685690496) (w 0x19343f480c70f5d 0x2d54048847f007e 0xbfc278842d0e1a 0x46ca00cc6110ff6))))) (q (q (q (q (w 0xbfc56f89ab0122 0x230c33188c080ff 0x1eac47c80a78c92 0xbf4398872d0dca) (w 0x3c947398dbf039a 0x3bc2ad807f0bc6 0x18443fd86c30032 0x164c15985d5101e)) (q (w 0xbfc49887fd0b12 0x1f42ca824b0026 0x43a444140138ad2 0x21d43cd887d0d86) (w 0x15a403e80131102 0x2d5c1d08c488027 0x1e2423f899717b6 0x21b4298918b16c2))) (q (q (w 0x217c43090390d86 0x15a403e824b0d6a 0x3545e2865e8033 0x29ac0488b1a80ff) (w 0x3ec5328b911232 0x1f44028019238a 0xb7c33540c78026 0x1bfc349845b0102)) (q (w 0x21544aa85310182 0x13e427984f71166 0x3ec36180c7034e 0x15a403e88050032) (w 0x163486e40198026 0x1ffc009801906ea 0x6142af40138d9a 0x4c2b6812b0d86)))) (q (q (q (w 0x1b3400989b300fa 0x2d2a009c6cf1012 0x1b24009401994ca 0x43747cd8c7e8027) (w 0x184833407d8086 0x427c030c3fb0a9e 0x164c1fd8cc700e2 0x4714009817b00fa)) (q (w 0x177466c407d8d9e 0x20344c6919b0a32 0x2024078812b0906 0x10c40280fb0d22) (w 0x20612587fd0566 0x8442f283e723c9 0x23f420682770c12 0x10c40282a10122))) (q (q (w 0x306361824b0ffa 0x1ebc27a87771db9 0x67c85b8db50a6e 0x1b0c06082ad0806) (w 0x20409580fb02f6 0x92c3fe8043100a 0x120c01f858b0f2e 0x10c4028595100e)) (q (w 0x1ff41598257085a 0x30604085d50496 0x17542c49243100d 0x1ffc15980810182) (w 0x4c3fe8043100a 0x471412b842d0496 0x41ac36786c900fa 0xbc432c407d8d9a))))))) (q (q (q (q (q (q (w 0x72c08a82c5072e 0xa8413c840d03b2 0x1b242c686c30122 0x3e545d4800b20ce) (w 0x471436190dd0b1a 0x1f4009819502f6 0x357406984cc8103 0x2c0ec8d31072e)) (q (w 0x3e4c72b87f71fb2 0x1fec15086c90d86 0x26fc80d819b0546 0x65404082370b32) (w 0x4e03e80130086 0x16340fa8c0f0745 0x1b3c366801280fb 0x11346a289668027))) (q (q (w 0x1b3400989028103 0x11fc29583da8027 0xfec8c4806b0a4e 0x2e1c82240919d5a) (w 0x4c3fc40c181fa 0x51446d818c818f 0x45741d58d9081a7 0x220a082c985013e)) (q (w 0x412091c8751736 0x13e4c291fd009e 0x2c54e809b2465 0x212a069c02f01a6) (w 0x20f43ee88451f32 0x4fe8ae8cee824f 0x5468ae842b0015 0x34c0bdc1051405)))) (q (q (q (w 0xc92069c02f018e 0x3a0c2c3bb245a 0x245c85f83390422 0x2eea0c3c8bb10f2) (w 0x293c10885e323ca 0x2c245bf827b07ce 0x3b4c0148027100a 0x54408c8191245a)) (q (w 0x25944c28685013e 0x1b241258851138e 0x48820cec6c30d9a 0x2c09f8b051a8e) (w 0x1a148ae8e39084a 0x92c0ce813fa38a 0x1b3436480c701a6 0x3bc3bd419f8d86))) (q (q (w 0xe9422788051166 0x32f45ae81850322 0x182c00489e90126 0x20340bd88531482) (w 0x1b24366819f1012 0x34e8fd80d3018e 0x240a484011bad 0xacc82280a68293)) (q (w 0x229c4fb8162814f 0x1b34069906a830b 0x2f9c2138aee81a7 0x67e1fd910f0bca) (w 0x27c6638d5f00e1 0x67c2c891c507f6 0x34c06381b10d86 0x13c417f880a833f))))) (q (q (q (q (w 0x271c5f188d683a3 0x1e244cb87930dce 0xbfa0f6c78b0f96 0x7442b181ed1b2a) (w 0x33e20f8c60d0fee 0x158c3c48807132e 0x27c0f888051d2a 0x1ffc71486110ff6)) (q (w 0xedc45f41f18fee 0x1ffc0f888e311ca 0x45c07b41f18fee 0x209c0f68574822f) (w 0x201a0f6ce29121e 0x38a43fb88151802 0x85601e882283e7 0x7b408b81f31009))) (q (q (w 0x1fec04f87ff0566 0x7c440786110c1a 0x6b40d8819f0d86 0x27e40480d3018e) (w 0x4372069caef0ff5 0x41aa04fd06b013e 0x34140059215126a 0x163430887fb1f2a)) (q (w 0x4c3fc8903101e 0x437436486c3013e 0x27e11c88268027 0x3a52009c6cd0025) (w 0x1524345419f83a2 0x6b615986631b7a 0x6c60a88bd71309 0x6420e8c2a10ff5)))) (q (q (q (w 0x8743fd41ed8052 0x77e0ef87fa83e3 0x1fea0f1c1e30ff5 0x2643fd41d783ae) (w 0x7ce12b822a8133 0x1fea10ec257045d 0x24c3fd42238446 0x23604687fa8127)) (q (w 0x1fea113c2710ff5 0x7643fd4097812e 0x8ae13587fa83b3 0x1fea10dc21b0ff5) (w 0x1d043fd422f947a 0x8e651f87fa846b 0x1fea132cb090ff5 0x2c143fd426b9576))) (q (q (w 0x9ce4fe87fa84e3 0x1fea13bc8fd0ff5 0x95c5ba427999fa 0xa1e6c987fa84f7) (w 0x1fea147cd8d0ff5 0x95c6d042939922 0xa8e12b8db28543 0x1fea152cdfd0ff5)) (q (w 0x385c3fd42a79c3e 0xab670387fa8557 0x1fea15bcd5b0ff5 0x39b43fd42bf9cc6) (w 0xb4e74d87fa858b 0x1fea16fcd3d0ff5 0x27fc3fd42e59d4e 0xc6676787fa8617)))))) (q (q (q (q (q (w 0x1fea18dcc370ff5 0x3a843fd43259e12 0xcce72d87fa8663 0x1fea19dcae70ff5) (w 0x2dbc3fd43539dde 0xe6e79587fa8703 0x1fea1d3cf190ff5 0x95c62943a99eae)) (q (w 0xeb679b87fa8757 0x1fea1d9ce4f0ff5 0x3c9c3fd43b79efe 0xf2e5fc87fa8793) (w 0x24721e6d0010ff5 0x95c88743d184ae 0x9fe13f87fa87b3 0x1fea1edcb0f0ff5))) (q (q (w 0x95c45a43e593d2 0x10364fc87fa87fb 0x1fea207c79d0ff5 0x11dc3fd438b8716) (w 0x106683987fa8827 0x1fea212cf950ff5 0x380c3fd442793f6 0x10ce73c87fa885f)) (q (w 0x1fea21cc25714ed 0x34b43fd443ba2a2 0x11467b487fa888b 0x1fea229d14f0ff5) (w 0x2c0c3fd4437886e 0x5660ac87fa88b3 0x1fea22ecf8f0ff5 0x32643fd445f9a66)))) (q (q (q (w 0x119e5c687fa88c7 0x1fea235c7510ff5 0x26143fd446d9ca6 0x17e02f87fa88e3) (w 0x1fea23bce230ff5 0x46d43fd44819552 0x12262bf87fa890f 0x1fea245d1af0ff5)) (q (w 0x2a043fd44ada32e 0x12c68e787fa895f 0x1fea259c5130ff5 0x2f7c3fd40d181a2) (w 0x12de73587fa896b 0x1fea261cf1f0ff5 0x95c46744cd9cba 0x13d68e487fa89cb))) (q (q (w 0x1fea27ecdc50ff5 0x1e1c3fd45019da2 0x141689c87fa8a07 0x1fea0eac1d50ff5) (w 0x95c654405b80b6 0x144e3c887fa8a0f 0x1fea28cc2571f49 0x2e7c3fd452da3fa)) (q (w 0x14d688f87fa8a5f 0x1fea29bd1330ff5 0x252c3fd4541a43a 0x151e65987fa8a8b) (w 0x1fea2a4d2350ff5 0x3c043fd454da426 0x15564ed87fa8aa3 0x1fea2abca890ff5))))) (q (q (q (q (w 0x326c3fd45599912 0x157e7f987fa8ab7 0x1fea2b1ce3b0ff5 0x1bdc3fd45699e1a) (w 0x15c692087fa8ad7 0x1fea2bccb330ff5 0x3b9c3fd457fa456 0x167691187fa8b03)) (q (w 0x1fea2dac7570ff5 0x39443fd45b7950a 0x16ee92287fa8b73 0x1fea2decba90ff5) (w 0x284c3fd41338266 0x17164a887fa8b7f 0x1fea2e4d14b0ff5 0x38cc3fd45cb9b4a))) (q (q (w 0xda61b487fa8ba3 0x1fea2ecd2210ff5 0x35043fd442b8856 0x17de88c87fa8bb7) (w 0x1fea057c0af0ff5 0x13243fd45ff8efe 0x187e6c887fa8993 0x1fea1cac3950ff5)) (q (w 0x95c27042b98572 0x188632987fa89c3 0x1fea311c9350ff5 0x2af43fd462b93b2) (w 0x93612687fa8c5f 0x1fea1ebc3d70ff5 0x29ec3fd415d82ba 0xa7e14f87fa8c6f)))) (q (q (q (w 0x1fea041c0830ff5 0x18143fd463f9806 0x191e64187fa8c0b 0x1fea0f2c1e50ff5) (w 0x3c943fd432b8656 0x147628e87fa8c97 0x1fea180c3010ff5 0x56c3fd46539bf2)) (q (w 0x8601087fa82b7 0x1fea14ac2950ff5 0x25ec3fd46578d0a 0x95e12b84ca8ccb) (w 0x1fea13ac2750ff5 0x68c3fd407b80f6 0x29605287fa8347 0x1fea120c2410ff5))) (q (q (w 0x8fc3fd44cb95ae 0x41608287fa847f 0x1fea0a8c1510ff5 0x2043fd4667998e) (w 0xa5e14b87fa8103 0x1fea027c04f0ff5 0x7043fd466991ea 0x2b605687fa8383)) (q (w 0x1fea119c2330ff5 0x18c3fd42d785ae 0x19ae65d87fa80c7 0x1fea089c1130ff5) (w 0x4343fd4125824a 0x19b649387fa821b 0x20120d8c1b10ff5 0x2a840ce46778086)))))))) (q (q (q (q (q (q (q (w 0x29fc0a881910052 0x31c00981950496 0x67636687df2142 0x90c027802f0209) (w 0x31c00981950496 0x6744068617033a 0x6761ae8802809f 0x1c421aec7c30d19)) (q (w 0x12e20081490096 0x4c0ca86c3027d 0x13c36480c70d9a 0xcea027c80d0496) (w 0x185c201817b03a2 0x17540638013032a 0x1632027c809009e 0x672063c589208a))) (q (q (w 0x1ff44048013009e 0x8c2009c6cf0496 0x43fc404f8d62 0x4b40e1413f8026) (w 0x8442f7837e825b 0x5261fd85ed0bca 0x3fa0bdc0131001 0x1e3c16c419d8026)) (q (w 0x1e941c1874b1492 0xcee18b88311462 0xdfe53f81371d59 0x1fda201c9251029) (w 0x13c4185823d0262 0xa1c0058cb90206 0x5247e788ba8d0b 0x16441598663035a)))) (q (q (q (w 0xb6442388068293 0x524342880509f2 0x1f5c3e589070f1e 0x1d143a3874b1372) (w 0x1ffc8ec83570e86 0x4fc17a842b0806 0x526848817b062e 0x14f427f80150199)) (q (w 0x46c46de803b1516 0xacc0d481ef1086 0x1cd44dc83170026 0xd5c8ec87430fae) (w 0x158c4c38f488353 0x2c782823c835b 0x6b409b8145104e 0x115c25187ec835b))) (q (q (w 0x6b42be8575030e 0x227a0c3c8030c32 0x1dac064859b0862 0x14f429d83cf13be) (w 0x58c662903f108e 0x6a40c3880509f2 0x265c3e589070f1e 0x1d1c3a587350ee2)) (q (w 0x100c8ec87430e8a 0x305c18b82f50856 0x4fc492817b0292 0x1eca064c1491c4e) (w 0x19f43a184b90ee2 0x52618b906d0706 0x3ab404082111ff9 0x324404418787f6))))) (q (q (q (q (w 0x18cc2f240c9833a 0x6a653f8e8d07f6 0x1b04064c0c91025 0x5e4267865c835b) (w 0x178c1bd82cf23ca 0x2b3410883e70846 0xa9c226896f0aa6 0x2eb4199880515aa)) (q (w 0x46408480270052 0x19140a88657138e 0x6bc1bf8d4d1126 0xbd421589650026) (w 0x5e685087df14fe 0x209c85f85390069 0x6cc4a988d70fda 0x1cd40c389c70362))) (q (q (w 0x36c483687430e8a 0x1f7c2168a7f02f2 0x4c850896523d2 0x6b436585d505ea) (w 0x350a01ac13f0192 0x3243ef837f0796 0x61e0bd813f006a 0x32417a81790361)) (q (w 0x4fc0d68035032a 0x32436581870fbe 0xd6409880b0c36 0x2112064d21b0015) (w 0x3f320bcc8410c1a 0x32843d38b910022 0x23bc31286fa8023 0x235c1ab8531189e)))) (q (q (q (w 0x33a418541878c1a 0x46c43a180ef0e6a 0x203a0d6c35718be 0x2420c3c9c7030e) (w 0x240a0d8cb910232 0x32fa01ac0350d8a 0x1374288806b074a 0x1c143b889970306)) (q (w 0x239a0d9c7930f12 0x24437f81190e6e 0x225c42588cd0362 0x222c78b888883df) (w 0x25544ce926e85b3 0xf9c2f786e886f7 0xb621bfc5ed0bce 0x1d8a16cc83701f6))) (q (q (w 0x14442ba91f50816 0x1e043c787430f92 0x134439e8735025e 0xd5c1bf8211066a) (w 0x10b42ea85311002 0x974631412f8906 0x1b8c3a18ca10f4e 0x1cf439c87350dca)) (q (w 0xe144de8bbc84bb 0x4c073886e8797 0x20fc27c8a2081cf 0x51475644039092) (w 0x20142018a7f0016 0xfec333807111da 0x288441f440b805e 0xa1c4c385ba8847)))))) (q (q (q (q (q (w 0xeec27885d90846 0x279c460442385fe 0x12e66e884c888af 0x4c418580ef010d) (w 0x413c74a84b90016 0x21e0f582f5100a 0x82222bc4571171 0x38fc06183550c5a)) (q (w 0x4c57688b3105e 0x30e40284570906 0x410c6948a23105d 0x201422b84830186) (w 0x209471e8b288187 0x200404380c31196 0x39c20588050806 0x4c17a80350062))) (q (q (w 0xd401882f50846 0xc43fc40878026 0x160a061c013006a 0x21c83540e78242) (w 0x7ac0fb8070810f 0x392090d06b07f6 0x152483580e58c8a 0x46459441af835e)) (q (w 0x7de077830b0fee 0x204c0fb86430fed 0x2584073882a83ef 0x483c2b688030c1e) (w 0x48454881af03ee 0xd406187ff1002 0x34e2043c0870026 0x15e4138406180c2)))) (q (q (q (w 0x394073c051225a 0x30c0ca906b08e2 0x212a043c087006a 0x2aac57688430d7e) (w 0x20dc41a82f51092 0x39600980350062 0x1c6c75781bf1ec5 0x5a2090c6dd0e2a)) (q (w 0x2c42b866b225a 0x13240054169826e 0x158c0b491b101de 0x3b618b80ed026e) (w 0x6b43a5878f20f1 0xc5c076881523b2 0x2052076c4a31012 0xc5c27c81699086))) (q (q (w 0x476475e8842835b 0x3b440281ad119a 0x3b618b82b30d7e 0xec00a80c50241) (w 0x26e439a8dbd1e5a 0x62483685830e86 0x175418b80ed0d7e 0x21c00980350b2a)) (q (w 0x5ec06187ff0566 0x1b2c00980ff1026 0x21e82c8015810e 0x31c81f81cd158d) (w 0x1f5c483897309aa 0x1d0c3a389b90ee2 0x162c12f84348187 0xe241a88d190e16))))) (q (q (q (q (w 0x175424180c320da 0x30e18b82b30b2a 0x31609b83fb1bad 0x1ccc373825912e9) (w 0xf62076c3570e9a 0x35dc64641218b12 0x21a0d6c3fb026e 0x1b2c04341af8d7e)) (q (w 0x113c5f68874837f 0x327448f852b0a62 0x1e6c35f88830cc6 0x22048d4887710e2) (w 0x39441c41f78026 0x4c01a8031107e 0xcd4131897281cb 0x1d0c1ab89b90e6a))) (q (q (w 0xbd400984bb1152 0x11cc8cc42598c3a 0xbfc278816886a3 0x6b44614169862e) (w 0x233442a833b0186 0x1ec454540c3900a 0x210c8d880ed09a6 0x9640b488050186)) (q (w 0x3941598035062e 0x489a061c0150c3a 0x2304379918b04b6 0x229c17f840709e2) (w 0x32320b4c3570c3a 0x26c1fe41ad826e 0x25f47ef81f284b3 0x229454785a11f7e)))) (q (q (q (w 0x6b412c8071142e 0xbc1fd83d91aee 0xec06041ad8a1e 0x1d0c07a87b10e6a) (w 0xacc62f91b101da 0x17d447740c186ae 0x1c2c38f86e11a32 0x15d207ac7970f32)) (q (w 0x1f246318259976a 0x1ebc3eb874d0f1e 0x3d42c580a70f62 0x13dc06083150626) (w 0x23048ff803d09e6 0x23a40b48805035a 0x39406188cb114e 0xbd40fb82b3035e))) (q (q (w 0x21c01a85950baa 0x6fc00a861d02f6 0x4c9358876814f 0x3f40e782fc8183) (w 0x396935888a8187 0x36d432481211171 0x233433180ed0f62 0x19dc18b926b113a)) (q (w 0x6bc072861d0566 0x4c05380150182 0x5493588ca802b 0x21c36580a70026) (w 0x2a7c6e8840c802b 0x19e460580e10016 0x11dc2ce81d90396 0x21e2c686bf1136))))))) (q (q (q (q (q (q (w 0x542c6837520d5 0x1fe435f8087006a 0xbd401a80130062 0x301428c4087802a) (w 0x762c6801d07f2 0x21c053c6bf20b1 0x89c6ac8710810f 0x19e47078b890326)) (q (w 0x485435681cb0c46 0x156c1db800b180a 0x592060c58d057e 0x226c368800b0d5a) (w 0x3062c684250182 0xc400a87f920b2 0x3960098087006a 0xeac0e382cf0dad))) (q (q (w 0x1f45ed85c1093e 0x1fe4060858d03ea 0x3e2203ec0130062 0x3fe432c83ab01c2) (w 0x386434786610b66 0xa82076c4f90b1a 0x2a5c1d18ddd0762 0x241c82780ec81eb)) (q (w 0x13e4298918b0f1a 0x201444588971112 0xc43fc80c1003a 0x3b2090c07d0026) (w 0x48c298878d120e 0x201443b888310ea 0xc43fc80c1003a 0xb3a076c07d0026)))) (q (q (q (w 0xeac7fc81c7092e 0x40fc34685b30cc2 0x7440284f9062e 0xbd400980310ff2) (w 0x5401a858d0f8e 0xe2412f82f68247 0x48c3e1874d0e66 0x3042c687c70562)) (q (w 0x5401887f9010e 0x48e18b8013006a 0x27dc07acc5901e9 0x48c59186611c32) (w 0x1f400e88050b1a 0xbd404380c10c3a 0xd400a80310ff2 0xbda091c3170026))) (q (q (w 0x26e439a833504c6 0x47643e387430562 0x227446680f506ae 0x48418b80ed0246) (w 0x1fe4060858d0c3a 0x5407280130062 0x3b604382f5006a 0x428c7fc84970015)) (q (w 0x298c22786611bba 0xe1a090c3571316 0x1d0c3c487c904b2 0xcdc109812c8247) (w 0x26e439a80c3066a 0x48c27b918a8187 0xc5418980c30f12 0x12ac3e382b10242))))) (q (q (q (q (w 0xd5c30e88a701ea 0x220444a88cb11d2 0x1f407688c123fe 0x74402858d01ca) (w 0xc43fc80870182 0xbd401a80150026 0x30945c481928187 0x147c1fa8dc70746)) (q (w 0x5f460f827b0016 0x7d403e8bdb093e 0x30400e80c302ca 0x4c01887f9010e) (w 0x5417a80350b1a 0x3d6a061c19d003b 0x307c13d800b0a3e 0x1f45ed849f02fa))) (q (q (w 0x304061816503ea 0x740ca8043010e 0xc400a87f90b1a 0x5601a82f50026) (w 0xd5c19a401d8d7a 0x1b14054906a8063 0x41aa03ec01d002a 0x21e01a80150732)) (q (w 0x4c41a83290361 0x7cc2f540c390ee 0xe1a072c02f07f6 0x4ec2ba81890c5a) (w 0x23cc04887430f12 0x21bc06188350652 0xc2a061c8770026 0x4ec3fb40ed828a)))) (q (q (q (w 0xce41b80910066 0xcd462787351861 0xcd2019c03306ae 0x222c41f835704ba) (w 0xce15981ef0066 0x30c019806117a5 0x203c46d852b01da 0x199c108800b00e2)) (q (w 0x7400983fb0bd6 0x201483580350a3a 0x186072901a8067 0x182404380338066) (w 0x21e00a86c5003a 0x199c03888ed0065 0x41ac01a808707ea 0xacc1ab87be8067))) (q (q (w 0x4642b789b313c6 0x10a45fb847f0a4e 0xcc2108a4d18e2 0x162400e80350026) (w 0xce04383f500fa 0x2fdc80d406180c2 0xcc0308421149a 0x1b14043801d006a)) (q (w 0x28ac1c34033802a 0x13cc22d862d0eb6 0xe401e857509ee 0x1e2493580398a62) (w 0x14443c189970e9a 0x220c43a85310906 0x4c437887d10ee 0x7401a85950baa)))))) (q (q (q (q (q (w 0x1f616c889680c3 0x212c461837723c9 0x211401c883c810f 0x46ac14580108073) (w 0xe441f40119722 0x317c63183150022 0x1b943c786e30e86 0xcd439e87390e6a)) (q (w 0x4c03e808706ae 0x7401a85950baa 0x4640280610566 0xe6445812f1111) (w 0x1aa45858b511491 0x318c313862d0522 0x1cd43c787430f92 0xe41ab83350e7a))) (q (q (w 0x4440a8a7f101e 0x8440e5800b05aa 0x4c76b84330b7a 0xacc01a801d002a) (w 0xcc216880500c2 0x212c92188c28023 0x1214627823a8073 0x1ec44bf864d0d36)) (q (w 0xc4c18a87790f26 0x20f481783cb128a 0xacc17a8805117e 0x313c45b408786ae) (w 0xdec29880c7108a 0x20142ca85d5010e 0x3961ab85890566 0x39441f837b1171)))) (q (q (q (w 0x20142ea807d0072 0x112a072c5890566 0x3dbc15780b30b4e 0x3764005896315aa) (w 0x178c0728a7f0bee 0xd400e80130022 0x10b440283e700c2 0x266c19a40118066)) (q (w 0x20dc23c83570a22 0x120c15991e50256 0x1ebc23c921e81eb 0x179c2c480c7007e) (w 0xcfc24180f50422 0x3d615985d521e2 0x644005802915e5 0x65407a8a7f0c8a))) (q (q (w 0x4c1f380610022 0xd42168033003a 0x3fd2008c8050a26 0x23c42d3847d0166) (w 0x99453f80d30c8a 0x20dc373803080c3 0x120c063803f0f62 0x18401c80e521e2)) (q (w 0x84400587ff0566 0x17942f586670b12 0x144c1cc88050022 0xd400a85d50026) (w 0x10b400e86090066 0x2c1c41f4011a0d6 0x120c8e140318026 0x1ac2278018807f))))) (q (q (q (q (w 0x45c4d5880909e2 0x6600a803505fe 0x22e4043897f0df1 0x18640288bf1186) (w 0xdec47282250fe9 0x10cc0e582d500c2 0x6440280e500fa 0x16542ea80130062)) (q (w 0x10b400a8683006a 0x9dc3ff82b307e2 0x1f600e80330022 0x80c33f850b0d39) (w 0x169c7fa82af159a 0x9dc00985e50b42 0x29fc66e811704ca 0x5403e83f10742))) (q (q (w 0xd40088033003a 0x440098277226a 0x54362905920d6 0xce00e80c28023) (w 0x3ec09d8a0b1061 0x313a03ec84b0122 0x1f603e88ef06ae 0x3ec35489450fa9)) (q (w 0x1f4466883f06ae 0x14ac0bd80330566 0x2c0388805101e 0x199c2f783991bb2) (w 0xfec2f586031fbe 0x5401a85d5005e 0xce00881f1003a 0xf1421f80190061)))) (q (q (q (w 0x45c1cc8cb514fe 0x7400a80350776 0x3e7a00cc7ff0066 0x3ec3858a7109ee) (w 0x120c2c5812b1472 0xacc46180391096 0xf2c18980608073 0xd5c40282b306f6)) (q (w 0x2c1c1e285ae80c3 0x442ca803900c2 0x1ffc2ea817b100a 0x740198019085a) (w 0x20fa01cc013006a 0x175401c88cd00c2 0xcc00e80350b2a 0x6600c87ff02f6))) (q (q (w 0x4644dc84e70615 0x73463182090e86 0x376456a835704fa 0xacc00c8a7f102a) (w 0x740f8817b0ffe 0x5436290590022 0x18943544011a0d6 0x1b1400840198aea)) (q (w 0x1b1c00980ff002a 0x125c6584011802a 0x1d7411c83a2803b 0x2c03f83f9003a) (w 0x2a458085bd090e 0x416400ec58d18ba 0x4401a80150d7a 0xce24f865e8023))))))))) (q (q (q (q (q (q (q (q (w 0x54362801120d5 0x4c0008a7c8023 0x212c1ab8172802b 0xe60469134806b) (w 0xc2a030c01121b9 0x24ec30f4071936e 0xe40c8818f01de 0x1f60ca80110026)) (q (w 0x1fe53f861f0615 0x182043c1330b75 0x30e40a80918d7e 0x3ada03eca9100f9) (w 0x1b2c41f40c78022 0x204c1c785aa81a7 0x26e44838dbd039a 0x31c62f87430e8e))) (q (q (w 0x91a072c0110b26 0x3948e98317010e 0x4c00080c705ea 0x332043c0110b26) (w 0x2a2c020841709f6 0x204c331873f1086 0x1f5c3e58abf0076 0x1d0c3a280fd0e6a)) (q (w 0xd5c1598c5f2362 0x205404388051522 0xee3ff817b0122 0x23745438aed1085) (w 0x185c5648a4711be 0x4c0bd87ff0076 0xee06380910022 0x1d945e98063145d)))) (q (q (q (w 0x36e2043cf47032a 0xe40c7872d0232 0x30c1ab808700fa 0x6547a387ff1002) (w 0x18400882f50076 0xee00980010122 0x31841d282df0895 0x10441e7852b0292)) (q (w 0x15dc2b98805089e 0x20f440b868f051a 0x8f44dc89070f1e 0x1d0c3a3874b108e) (w 0x20fc5178c5f15da 0x4417a91d31092 0xec0098001018e 0x5ec3ff80c306ae))) (q (q (w 0x18f455185e0819b 0x13c413e904f089e 0xa1c1ca80ef1d02 0xbd42dd83bb05fe) (w 0x1c440340e5a02a 0x37741d284db01de 0x1e3c2bb844f1d02 0x211c3a1874b0ee2)) (q (w 0x20148278e9518be 0x5ec3ff80c301ca 0x4c0088061018e 0x1c640480cd05ea) (w 0x277c218870f002d 0x331423f83cf09aa 0x1cd43c78dff1872 0x14ec29e8d610cc2))))) (q (q (q (q (w 0x1d2c3a6852b0d42 0xe0c423867d0e86 0x91c829831723b2 0x39440280712262) (w 0x1ffc0618357019a 0x44030801302f6 0x5e063803b0b2a 0x113c0178c611ba5)) (q (w 0x15dc45e88290a56 0x1e3c423823d0ae6 0x2374543874b15da 0x223c43d88df0502) (w 0x185c5648a470ff2 0x24400882f5002e 0x31c01d80130002 0x3b1c2529182802f))) (q (q (w 0xce40f1800b0422 0x1cdc08c861f01ae 0xe4396818f0322 0x1ffc400835700fa) (w 0x6547a380c3010e 0x4404882f5002e 0x4c0008061018e 0x3332008c0610d96)) (q (w 0x153c630401783c6 0x18436280108077 0x792030cacf0023 0x77c2e682a7159a) (w 0x4c0d581310016 0x1c61858a7f0322 0x20cc424811d107d 0x1f600980010022)))) (q (q (q (w 0x77c2e6852f0799 0x1c2043c005000e 0x443fe40718992 0x30e27a84ca8123) (w 0x31e09f8a7f0122 0x403444240cd9206 0x24c442d886910d6 0x44066859300ba)) (q (w 0x1ff2066c9030026 0x33451280e58642 0x4400980011206 0xcd42bb887681eb) (w 0x1d0c3a587350f1e 0x5dc158834f070e 0x293c19580eb0986 0x2cc0de8d5f159a))) (q (q (w 0x11c413e8e95089e 0x42c10880451926 0x493c30f81a31fea 0x41fc31f84cb1fee) (w 0x3d453f809123a2 0x4c48180cd01ca 0xaf40e540cd8022 0x3bc58a830903e2)) (q (w 0x317c001827d0622 0x424c0f0806b18c6 0x271c00583570a62 0x5e44b291e923d6) (w 0x2a403d808b0026 0x33435e83db0b22 0x6f2001c92900c2 0xc6c030c31f04ea)))))) (q (q (q (q (q (w 0x1af40c8807107b6 0xc53f809109ea 0x332001c0cd0026 0xc52040a98d7a) (w 0x1b54076800a8007 0x4c8f440e5805e 0x3b40c3892881db 0x1a644a183fb0ffe)) (q (w 0xc35e83db0016 0x3d604880cd0116 0x290207ec5d1096d 0x440418440f581ea) (w 0x2c16588db093e 0x163c30341178116 0x271a08bc08b022e 0x24a407691eb120a))) (q (q (w 0x45c018806b0ffe 0xc04886bd012e 0x3b607a83c5019a 0xc6c322807100c1) (w 0x4c1ed800b09ea 0x18604586bd14fe 0x64403884b10379 0x2d6408589710016)) (q (w 0x1c60458a7f0026 0x6f4339855d18e9 0x2b5406a83030cb6 0xfcc1858a610952) (w 0xf9407e8053008e 0x250c1c080092396 0x1842c78ba500e2 0x24404586bd01ca)))) (q (q (q (w 0x4c00180ed14fe 0xc7c11f4003819a 0x3fdc7fa912d14de 0x292023d1d100f6) (w 0x19b44034053a476 0x72c0f8823104fa 0x14c018907f23a2 0x8fc188831f0ffe)) (q (w 0x22c02383c5012e 0x334001809100f6 0x3d4c92740538152 0x14c86e40618996) (w 0x324c059860480a7 0x3fd4927821b08e2 0x47447fb80470c3e 0x14c53f80910116))) (q (q (w 0x3da023c0cd0006 0x922029c399073a 0xb2c24f84c3058a 0x22c017800b0026) (w 0x1c40e0806080e3 0x24435e91d1003a 0x18606680470006 0x23cc3a18c5f15c5)) (q (w 0x2efc18880ef0306 0xc416f82cb0986 0x454c030806b078a 0x1af400e807120fe) (w 0xc04880cd008e 0x3ac53081768063 0x293c5668d5f037a 0x11c464980450166))))) (q (q (q (q (w 0x2b547fa924f0346 0xc453f863f0c3e 0x2448e886bd003a 0x4c0668003008e) (w 0x7627a81908007 0x4c018d0f50072 0x4400187fd032a 0x4148e583e4808b)) (q (w 0x43d4023c043032a 0x1160018013008a 0x1d92018c1950061 0x1ff40188043024a) (w 0x11c2030c0130022 0x18401c80718c3e 0x1ff402291d10062 0x440098003032a))) (q (q (w 0x11609f86c70007 0x72030d167100d 0xbc0d0401d94fe 0x3a8c8a4407ba49e) (w 0xd42418c3c812f 0x20d43348589107a 0xc8402e80ad002a 0x1b0483f80130002)) (q (w 0x2440018415100a 0x5600186c71206 0x240c00a8a7f0185 0x451240158122) (w 0xc36380150026 0x324c2c28470806b 0x29fc56a924f0c3e 0x2448e88015006a)))) (q (q (q (w 0x130200ac9030006 0x7436383210cd2 0x1ff483f81950006 0xe4818011002a) (w 0x11401aca7f00e1 0x6543fe91d10006 0xe0088903002a 0x4fa00ac21106fd)) (q (w 0x17600180458d8a 0x3b7a038c6cb00f9 0x42c0c889710962 0xa645a1407d94fe) (w 0x2a635f8002814b 0xd4a056c1a90005 0x6f403484bf08e6 0x4c4187897915f6))) (q (q (w 0x7418d800b01ba 0x13d426f83af0616 0xc2c0738aad14fe 0x74c441406989ea) (w 0x30e440887710ea 0x232c46690c51171 0x120c00a84d0819b 0x33405d88e91182)) (q (w 0x2c09881891492 0xc2c07381190026 0x2b4061880509ea 0x2a42ea859100ba) (w 0x13d4043842d0122 0x2ee200ac09100ba 0x1a41d780df0742 0x5455684df0016))))))) (q (q (q (q (q (q (w 0x2b453f80030026 0x13d418580e70b22 0xc365809100ba 0x5436580a4802b) (w 0xc36280910006 0x212416b80d2802b 0xc00a80130002 0x442407e405d8122)) (q (w 0x1a600184130396 0x29604b91590015 0x17600186c500b9 0x3aec2fd906508b1) (w 0x21c005831b01be 0x29fc27a838b0616 0x1a403e9208810f 0x1b2c07280a50012))) (q (q (w 0x4c04382990b1e 0x5402e8a7f0006 0x17606380158122 0x493c00980010b6d) (w 0x5404891d100ba 0xb4c31e823480d3 0x36b4612806900fb 0xc02e859322e6)) (q (w 0x1b14048801523a2 0x21c3fc405d8006 0x1d0c3b884da80d3 0x9f41d28e950712) (w 0x1ec92791e301de 0x29fc56a807f1fea 0x8cc0e08805027e 0x41fc009800100d2)))) (q (q (q (w 0x1742bf831123a2 0x1b140488003002a 0x2ec41f40158006 0x7442486cb1eb2) (w 0x11c038401d832a 0x543fe8003003a 0x7600980010022 0x1fe2018c6cb0061)) (q (w 0x45cc612807d020a 0x748e880310b26 0x65400180130002 0x4400a87fd0086) (w 0x4fa018c0030d8a 0x7403491d1006a 0x65400180130002 0xc400880150ffa))) (q (q (w 0x4244000c0030d8a 0x5682c80008007 0x22948c485a71c59 0x1b540058d77028a) (w 0x41ec802f07f6 0x7609f8003180e 0xcb40338eb509c5 0x32d449781bd15f6)) (q (w 0x37c54b81dd031a 0x3dd405c8e2d125a 0x42c5aa84bd215a 0x1afc00983bb05fe) (w 0xc600e813f0006 0x20141168f070029 0x10b400e85d50062 0xd640480150122))))) (q (q (q (q (w 0xf2021c78110fd 0x23044658729033e 0xc44028035008f 0x17542ca842d003a) (w 0xc04880150d7e 0x412b884c8063 0x24401880358006 0x42340004031802a)) (q (w 0xc47a3800080bb 0x1a630b88dc8063 0x1c624f8c1d1bcd 0x1ee75c89d70015) (w 0x205440389a10fed 0x2c8d387ff00fb 0x11bc1f190a3100a 0x1b046038015003a))) (q (q (w 0xc0488031027e 0x1fc12b816480ff 0x17401880030002 0x6d203fc0310d96) (w 0x469c4178e3f0086 0x2304851800b0202 0xd400e846f180e 0x2014308835711c6)) (q (w 0x4360841511d2 0x4c44a88810062 0x4403f886b0006 0x403f8069027e) (w 0x42e401790b0803b 0x743fe813f032a 0x42e403d40318022 0x403e80da806b)))) (q (q (q (w 0xd401881650cee 0x4fc07f86c1032a 0xc008801d0ffa 0x1b2c000908b0026) (w 0x174009801d01fe 0x4c00e80ff0d96 0x436280148003 0xe40790ab0003)) (q (w 0x132a00ac0990219 0x304c4db401d855a 0xc608584991e92 0xd608380990481) (w 0xa021cd431001 0x48694045808a 0x14dc8e887fc80bb 0xc0088045011a))) (q (q (w 0xe6c0ad832c8023 0x164c5b885350216 0x2ce460a83c280d3 0x2dc42ef864108f6) (w 0x45dc13f8a1f0b86 0x4040ad8e2d0396 0x42c082710016 0x47440228c070006)) (q (w 0x4c008809100d2 0xc02e80450002 0x176000905c8023 0x1b1400186cb0022) (w 0xd405d40118006 0xd671391df1162 0x22544458ded112d 0x4401a809080d3)))))) (q (q (q (q (q (w 0x2a01ac001008a 0x42c00884c9002a 0x1b2c01a4015808a 0x2e6489840358006) (w 0x7407782ad0346 0x201400091d100ee 0x3a5400186bf00e2 0xd40488031026e)) (q (w 0x400a03dc0450022 0x10040c980ef1732 0xe8c1dc800b0096 0x42c68c0f164a) (w 0xc35f8071100a 0x24401881371d2a 0x1ec0228011006a 0xc603d80011592))) (q (q (w 0x41c00581bd0cd5 0x4009820b003a 0x4400186bf00e2 0x1004547401d808a) (w 0x454196404b953e 0x2dc4607804b1baa 0xc400980710b1a 0xc01a80110d7e)) (q (w 0x456480450122 0x24401a8031003a 0x4514423914c8027 0xc4474a8d612262) (w 0x18fc00a907f00ee 0xc35f80010afe 0x4c0088035008a 0x405200ac05d0122)))) (q (q (q (w 0x4435f800100ee 0x760488003006a 0x25c42fe92090395 0x5545b88aa51cce) (w 0x2f646ea80030b1a 0x2012018c0450022 0xc4188879500ea 0x21c445388a9113a)) (q (w 0x740bd861d1592 0x1afc0008013002a 0x24400180350022 0x1b2c0ce80030d96) (w 0x600186c50006 0x315c0644003865e 0x31142a283fb0102 0x25042c880a10002))) (q (q (w 0x46000842d07f6 0x66c3fc40138fbe 0xa4c8c98a5a802b 0x760008d27069a) (w 0x2018c2c10001 0xd8c00040358586 0x12e1b68000808b 0x202ec36b0001)) (q (w 0x8a400040718442 0x1de622800080eb 0x203dc96d0001 0x534000407d829e) (w 0x21e0a0800080ff 0x2048c14b0001 0xd0c00040a5828e 0x2b609e80008153))))) (q (q (q (q (w 0x205dc1350001 0xd9c00040c38286 0x32609c8000818f 0x2066c3470001) (w 0xd2400040d38696 0x3761b9800081b7 0x2072c34d0001 0x86400040e7940a)) (q (w 0x3b6111800081d7 0x207ac2cd0001 0xcf400040f7858e 0x4161b8800081fb) (w 0x2085c36f0001 0x27d4000410d8682 0x45e1178000822b 0x208ecb310001))) (q (q (w 0x2d1c0004121962e 0x4ae5e18000824b 0x2096cc570001 0x9e4000412f84e6) (w 0x4ce55c80008263 0x209accc10001 0x33c400041379aca 0x4ee33a80008273)) (q (w 0x209ec2930001 0xc715413f98ce 0x50e15280008283 0x20a2c2b70001) (w 0x45d400041478a12 0x52e3f780008293 0x20a6ca6d0001 0xb94000414f9c2a)))) (q (q (q (w 0x56e636800082ab 0x20b2cf0b0001 0x256400041699dfa 0x5de620800082e7) (w 0x20bdce0d0001 0x31e4000417d9e06 0x6267648000830f 0x20cdc3a70001)) (q (w 0x3cbc000419d8752 0x68e1d680008343 0x20d4c3b30001 0xf2400041ab9dda) (w 0x6be7c58000835b 0x20d8cca50001 0xc06541bf956e 0x70680580008197))) (q (q (w 0x20e7c9950001 0xf4400041d39a26 0x79687d800083c3 0x20f7c4190001) (w 0x208400041f1884e 0x7d652f800083e7 0x20fbcea50001 0x1594000420986b2)) (q (w 0x84e21780008417 0x210cc4390001 0x2c64000421ba102 0x88e52a80008443) (w 0x2112cb8b0001 0x499c000422988be 0x8be2318000845b 0x2119c4670001)))))))) (q (q (q (q (q (q (w 0x17c00042359e1e 0x8e6240800080bf 0x211dd2050001 0x482c000423f98ee) (w 0x92647d80008483 0x212bc71d0001 0x1224000425986ca 0x97654a800084b7)) (q (w 0x212fcc350001 0x12bc00040a18142 0x996259800084c7 0x2068c0d10001) (w 0xa6c0004271896a 0x15602a800084e7 0x213ac4cd0001 0x30b40004277963e))) (q (q (w 0x9ee8bd800084f3 0x2140cb110001 0x42a400041e983d2 0x57e0af8000850f) (w 0x2145d12f0001 0x47e4000428da04e 0xa6628180008527 0x20eac1d50001)) (q (w 0x355c000429ba082 0x16e02d8000854b 0x2153c2bb0001 0x150400042ad8d2e) (w 0xade2a280008567 0x215dc5470001 0xc15a42bd8b9e 0xad62a880008007)))) (q (q (q (w 0x2160c5550001 0x471c00042c38aae 0xb1e2ac8000858b 0x2164c2c90001) (w 0x497c000401b8036 0xb362b480008597 0x2167c56b0001 0x349c00042d38ae2)) (q (w 0xb666fb800085af 0x216fc5b50001 0x172400042e58b8a 0xbde1b4800085eb) (w 0x2187c5610001 0x2bc00043139706 0xc6e2ff8000815f 0x200fc01f0001))) (q (q (w 0x1dcc00043218c42 0xcbe31780008653 0x219aca0f0001 0xf5c000418b8316) (w 0x2d605a8000866f 0x219ccab10001 0x22ac000433b93de 0xc7618e8000867b)) (q (w 0x219fc6370001 0x23840004341943a 0xd1e5d780008687 0x2041c0830001) (w 0x321400043498c8e 0x633280008697 0x52c1a6cf6f0395 0x2021aac2d706a7))))) (q (q (q (q (w 0x4c520435787ce 0xb7c03d80328027 0x21b46f688188067 0x2e04005435990d6) (w 0xfda042c499010a 0x126404286810f8a 0x43d2042c2e71c0a 0x486c2cf42e78d92)) (q (w 0x419413943638036 0x97c33743238646 0x339453184f90a56 0x290c86583170cc6) (w 0x1b3435f80952242 0xd3c03b801305be 0x3c8c865436581b6 0x113c29585751486))) (q (q (w 0xef4246844b0a4a 0xda68b484fc86cf 0x432c890853f032d 0x72c02e87f71486) (w 0xd9c40286cd06d2 0xf4c1f783a30d7e 0xb941b2921b1582 0x36c1a780770026)) (q (w 0xd9603b88090486 0x198c29f83171b35 0x290c86590e12242 0x202400986cd012a) (w 0xdae04380130d7e 0xe8a1b2c36500ee 0x486c54b8ac10f6e 0x124c005824306db)))) (q (q (q (w 0x3b4009865f093e 0x1dc2c78365105a 0x124c33d865c86cb 0x20b41b4836d0396) (w 0x432c18b871286db 0x4cc29580951486 0x200458e880501c2 0x1bd428d86bf0d9a)) (q (w 0x2f14070817b0266 0x2a4076801305be 0xdbe03b836501fa 0xd9c292854f05d5) (w 0xf4c1f783a3091a 0x198c724835c85d7 0x290c865831709f2 0xbac40285e9012a))) (q (q (w 0x2b0435f86cd1002 0x2a41b7921b00ee 0x2c74121801306ca 0xda412142eb80ee) (w 0x3f4175807b0426 0x1dc07683650152 0x198c02042eb8026 0x477c866906f05f2)) (q (w 0xd3c06886b105f3 0x8e400880cd01ca 0xd762c8805f0bde 0xdf40b6816b0179) (w 0x1b3416140bd8d9a 0x7fc05e84750a96 0x45dc0e581330462 0x9e416b91bf01c2)))))) (q (q (q (q (q (w 0xbe205ec31d0452 0x4334837809f06c2 0x2f404381ad0d62 0x17c11c85ef06ba) (w 0xbac00982e50b22 0x2e4441b40bd8022 0x1d34382838710b6 0x2754000888a8267)) (q (w 0x1e4c7598863107e 0x2c0ce88050266 0x1ac425f9169037e 0x21c03f80d104fa) (w 0x394131834f0232 0x62415940d1819a 0x72c118916f03ae 0x34401a80f522ee))) (q (q (w 0x4c1728011017a 0x10fc14f40bd85d6 0xd3429486f502b2 0x39407091770396) (w 0xb9413c801d05ae 0x56618b816081a3 0xbac009836b01a1 0xdb400540d1817a)) (q (w 0x394131807f0486 0x90a0b6c58f05ca 0x8c40eb800b056e 0xd407a91770396) (w 0xbac05e80d102da 0x172a05ec01305ca 0x2f2068c4bf0d7e 0x4a05ec0131dd2)))) (q (q (q (w 0x1d9205ec0bd0d8a 0x1644197416d8d92 0x1dc116822104ea 0xb2c0ef8304833b) (w 0x6fc1be814f0016 0x6b4884815b019a 0x8d40ce807d00fe 0x676125807704fe)) (q (w 0x1b140ebc3631685 0x7fe00980bd033a 0x4c0ff819d0485 0x1acc02f4013817a) (w 0x2f652085910452 0x157c0cec02b2291 0xad452041ffa436 0x2f62c880bd046b))) (q (q (w 0xd4a175c0771481 0x4d416b800b2436 0x2f415b82eb05f3 0x342c19e40bd8fbe) (w 0x5fc03580ef065f 0x1d0c40288f30302 0x47a418b82570002 0xad43618179159e)) (q (w 0x29042c888130232 0x46544754001817a 0x1fe40c088f30f12 0x486c0e7880f1c52) (w 0x1b0c14a834d00d6 0xa5608c8013054a 0x203c314860d033d 0x204c56791e9062e))))) (q (q (q (w 0x2f41758001052a 0x140490d819c8003 0x676066813700f6 0xd32000c0011481) (w 0x18342344295806a 0x1b0c11a42ed85da 0x3321a9c59105da 0x3741e28297052a)) (q (w 0xa563618bd30eca 0x486c1e281cf1ad9 0xa5c16082ec852f 0x31c84f4295852a) (w 0x17425481fe852f 0xa5c5e9876503e6 0xd4c14a8013033a 0x2f415b82eb0002))) (q (q (w 0x2f654f81448003 0x640480010fbd 0x7ce05e813d0289 0x8d214ac6bd0001) (w 0x73a11ac2950b22 0xcba14bcee10596 0x112201bc2e3006e 0x203c1f3846111d6)) (q (w 0x30bc50c844f16ae 0x20145c880fb0dfe 0x47ac4e38531006e 0xac0a442e3959e) (w 0x46417187f885db 0x1dc17c82b7052e 0x8d415b82950026 0x2359482))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,74962256289213461229191214),(1,1992482575180009390086),(7,7708172374925484602595248007774234),(8,1058472370967797806),(9,1035951074295660590),(10,86867928424477),(11,1044962121035604014),(12,940940819941210074808477777952),(13,117661637206151),(14,579422134675060176569446064174),(15,8523359626942741372974),(16,1058469619772219438),(23,14698537099),(24,12148170899),(25,68312389252322244730699822),(26,12148170866),(27,21468370176672700650945878523735882212962952536090),(28,8265006123571105611809),(29,986398280094212210),(30,19109802627395240610011181250073182240),(31,284753715308082447078618554382),(32,37783211994006760236449824),(33,105563586428961),(34,12953559221),(35,2810231492345650046603944957387731330558181408),(37,16980091061),(39,1085473624478236718),(41,1121523315238363278),(42,136901480046743),(43,15717511525130361974661126),(44,129207784546474),(45,134705946468398),(46,12685058205),(47,129758144512046),(48,12766128746953534160922),(49,5111763977948954719372634825564206),(52,7140032177226853643078973828366365),(56,15772000427),(57,8486470661088258187378),(58,15771984011),(59,15771983918),(60,2535600813684069096083428248813612),(61,98415552807026),(62,14698111115),(63,14698111123),(64,69520872489714884996612142),(65,581897712522117480069255290926),(66,623996741834741925980799418482),(67,14698127515),(68,79724190687278),(69,136903090692231),(70,87420906364974),(72,14698143899),(73,87420772114478),(74,128658296979510),(75,579425459663930110096941596806),(76,87420772081710),(78,8080642274971020574766),(79,126457662898204),(80,12281856078),(82,10671579275),(83,2072623),(84,12013887643),(86,10537361547),(87,74961924031618763497300014),(90,100616723734642),(91,995415378846400626),(92,69823509831548701609443443),(93,10671595675),(94,8670987648019868114990),(96,623996741871657917279189745710),(97,10671579283),(98,581898015048891426242169028723),(99,12953559197),(100,10537361555),(101,4206091864025759563782),(102,12617924778),(103,131955221250102),(104,72846414640353093813936174),(105,12617859226),(106,14161666199),(109,12617924762),(110,16980091037),(114,11946770586),(115,12282388594),(116,66498779238556251163148428),(117,11611234350),(118,11476754478),(120,136355549888632),(122,12013690994),(123,12282388627),(126,12685041835),(127,15033958433),(130,16980091053),(133,12684992669),(134,12684976283),(136,26297162157928485549760538),(137,8523382166934332252206),(138,10671579270),(139,113811265773614),(142,124258908299378),(144,100616455241842),(145,4594123668199524474959420227150868515209469984),(146,16443154602),(147,7140032174808780489829781929721886),(148,1042382087327481035551121268767),(149,106114818760861),(150,120410080436338),(151,129758144315438),(152,8375614537016328380462),(153,8782758782368213235033796889542682),(154,93468824330354),(155,12617859219),(156,12953559208),(157,136904365744242),(158,819739803905843246),(159,100616455241875),(160,1008893738108371040),(161,103365905563694),(162,8670987648019867975726),(163,134153036259442),(164,129203757498414),(165,95118091730990),(166,12416622746),(167,12416622762),(168,581901339336528359999671418926),(170,846761402475528238),(171,1042382087327481035551121268758),(172,299601136580988802734108131342),(173,100617327837352),(174,6383339152709354840110),(175,1139510772894089331),(176,19647110820264355939172366),(177,12987052816778924843040),(178,824252201572737178),(179,309521584070553915114050027549),(180,8043694750227223527580),(182,1121519463121944609),(183,871582331471090706600543387680),(184,70730204160229230425260170),(185,103366375325810),(186,41210611604507597074156980532410581022),(187,101167352037490),(188,131956831666206),(189,120410080772243),(190,134154512949362),(194,7140032177226632345205983198953504),(195,136903292002418),(196,129208053096587),(197,136901479989383),(203,41874373565388964303945757211415248928),(205,97868145844270),(206,579421832480525782656261963822),(207,1117015866782564441),(208,139100369076378),(209,103365704048686),(210,85771571437601),(211,9150593986729276547159),(212,101716369686574),(213,12147990675),(214,986385086827159598),(215,120960977100914),(216,14698111110),(217,7160203125073955357503323803738134),(218,104576695600647841765367834),(219,1761376),(220,8855491097759551512599),(221,131957100085276),(223,16980091048),(224,95117487751214),(225,222104838832168),(231,10537361542),(232,106114751537198),(233,12684951709),(234,1058446529088340014),(235,74962034928284578392498222),(236,127004935774254),(237,19647258430245742634549270),(239,100616522227758),(240,1035946124077326383),(241,127004801294382),(242,118209849516179),(243,23021416385294900060731287759221440807959687061530),(244,100614911615090),(245,9150666051477992169518),(246,896304297448423559),(247,8670793958046955520046),(248,87421241876526),(249,71032730812578761410502702),(250,846777345595490438),(251,101167351980179),(252,1085484072322023622),(253,127006882013353),(254,8671010166018608849031),(255,70730204160213833235882030),(258,8486322022506594091054),(260,846763050601955374),(261,11806681854848652394528),(262,7600878292668978028559),(263,105563720646689),(265,846769099258085422),(266,2430993581946599215423835047471378728346714140),(267,8634058125027579355278),(268,1053940179675463727),(269,129207784521867),(270,1053936882281431087),(271,8523413695980551921847),(272,100616723710066),(273,846776797584769139),(274,71032730812568864195575854),(275,94019452526638),(276,129205233991726),(277,97318256042030),(278,129204562903086),(279,1058470168857100334),(280,96768433111086),(281,98966717947950),(282,4868347825001955846881543553663008),(283,131956630732914),(284,1139543212648316974),(285,129205234171950),(286,4612122915974116999197),(287,103366375194738),(288,129203958825006),(289,15705358542),(290,128452353101016640017219596),(291,136355147006072),(292,12617703571),(293,1581239),(294,1085494515131858990),(297,10551947455322220896270),(299,11806974588824431476768),(300,12953428014),(301,824257148502597678),(302,8670789457197181001843),(303,120960977658003),(305,120408469757998),(306,986388934379495470),(308,588028701397273819942153306190846405967904),(309,103915459821614),(310,97318255845422),(311,9298212968722586116187),(312,129204428587054),(313,136901547188390),(314,8892154900677513232430),(315,101716369662106),(316,819748601005752435),(317,1135030261802688605),(319,1085468126920122414),(320,132506923581613),(322,765690009562390577),(323,109413688991858),(325,1040440377856041074),(326,8043627186336402997391),(327,70730204160225929273098286),(329,7896134315035445354610),(331,71032435394429564788752430),(332,8670866018390040985646),(333,106115020046450),(334,97318121644078),(335,72846414752957380297039918),(336,8523413684433464639535),(337,69823804979453883109654575),(338,106115020177522),(339,1049439330035351702),(340,240186664156269352916145717279),(341,101716235460654),(342,8375646061114745315443),(345,8670663344861400154158),(346,1135039063265132590),(347,1035941725963640878),(348,1085494517681938478),(349,87421308985390),(350,986388935117717638),(351,1085496717980573742),(352,9298217485518836449326),(353,76170997470221978421116974),(354,136904835522726),(355,100615985356846),(356,1017933376915955826),(357,129202750808110),(358,1058472915756965934),(359,1040432129304059950),(360,819754100241612915),(361,1040432131183296558),(363,12148097178),(364,120408470012063),(365,4612122915974116933661),(366,114859759342597481028821024),(367,94018043166766),(368,8043748798918967836787),(370,1085493966248714286),(371,136904231338017),(373,131956831772718),(374,1058455323369594926),(378,8671010126431492587566),(379,846761401334513710),(380,7637717743124064649262),(383,127008090284239),(384,1085458779393286190),(389,932332544376094766),(391,123709756686493),(393,14429708334),(396,6789226065277897228334),(397,819742552684912686),(398,129202952192046),(400,1121528264383021102),(401,136901479964718),(402,1085460978416599086),(403,136352328261814),(404,1080993118688264238),(405,833264898251276334),(407,581901339631788867263732498478),(408,1085481320052777006),(409,96767157788718),(410,100617327558790),(411,756691059396722734),(412,120410953302163),(413,120407194779790),(414,8671005642622873157678),(415,623989486729883347116083355694),(416,8670816491989286207622),(417,86446866464004036719018015),(418,9298023790046486437952),(419,1058445979601313907),(420,131955220693038),(421,103364764524658),(422,810742502336348206),(424,1085481322938622097),(426,93468824289326),(427,69520872399636293499838510),(428,7140032177225303954452694742515744),(433,113811735502894),(436,1085481320992268334),(444,1085481321059459118),(447,581900129045392941349270601788),(448,4746653365566915461923491409870894),(449,299610809352780439751368302624),(454,623994324019910590635405590667),(456,1117019163707097185),(457,579423642696077408315296374816),(474,10588994101595125514272),(475,1085494518957285422),(482,113809185431598),(483,9150580471538992431218),(485,215421214094086426220741001247),(486,932338592495231022),(489,986402131404865678),(490,995414828620832910),(495,932332544376094859),(496,1040455773166624969),(498,720663361889591342),(500,69291121041790809157195973726378098714),(501,12765628834200420605963),(502,1032495794575179479080858001434),(513,5030631860631401515556407588683806),(514,579422134970316159343226077299),(515,8892389116448727556303),(519,1085496713215565870),(525,537320986753730234229943689230),(526,113813212414094),(527,995415378242396298),(530,1135036313881370670),(533,8671005642624014049326),(537,1121523315976249390),(539,7932924208294592069678),(541,1040455773166034990),(546,1040428280677720110),(547,114363102060679),(552,8523368657782637125678),(553,1044962121572474926),(554,1080987069696835665),(558,720663361889640494),(565,1085462628623540270),(566,571992983282032842037309366318),(568,932333094467485742),(572,9298167939323516395550),(579,1058470171138678830),(581,1085494515199189038),(583,118211795902578),(585,120410819158130),(590,118211661160562),(591,120410684416114),(592,981904030141407347),(594,1085460978416574510),(595,981901281160478835),(598,1040445324785672238),(607,132503030603822),(609,1040432681274720302),(619,1121523315909517519),(624,71032915266509249379713071),(626,7674777888648294653999),(640,932338592495321134),(642,1040455770146414638),(643,69823804979453883109933103),(656,9298276037812422615155),(657,72846340961464289342849070),(662,579425459663898571157533876270),(667,1085458779393343534),(678,8523220006007638736942),(685,1085494518957006894),(687,932341891030114350),(694,131956026753114),(695,138554572914812),(701,1121530463204606041),(704,1085496714423746606),(710,129208120270962),(712,15436898419),(713,15705333875),(715,309521584070576447957808676896),(716,131956429406304),(732,1049437680767713326),(734,1040455772629164078),(735,1040424433326628910),(747,9298212968722585886781),(748,1058459725174235182),(749,72846303838283764163731502),(760,240186967199498103152342990870),(763,1040424983082360878),(764,1085497268139065425),(789,72846451511323793389076526),(799,8523220008206661992494),(805,1040437628204556334),(807,134705409843314),(808,134705409581170),(809,720663361621123118),(810,124808731189362),(812,134155586650226),(813,134154512908402),(815,124258908258418),(824,1139547610090455154),(840,131957100593242),(853,1040449725315268631),(856,132504104607790),(858,131957100298294),(859,134705007009907),(874,100615985488010),(878,222652312666118),(886,118211594018951),(890,120410617782426),(894,990912328638914707),(897,128105185640615),(898,3547423),(919,10588683330128273858582),(927,14020088512500852293692),(934,3547457),(935,1062974317032202355),(940,1022601344229814078840305811543),(946,1008911880251637793),(952,3383639),(954,284755528881373903497283764246),(958,27808651527870649867649038),(962,19647258394216945615552526),(967,3514721),(980,124255217016946),(981,3416435),(995,124259109585010),(997,3416445),(1003,3383667),(1005,623989487689375270816709279792),(1007,16108011726),(1016,1121523314097201198),(1032,1950094376806252576),(1053,8539508527287539113596986302324758),(1066,9298276029016866521177),(1071,9150593984536427307062),(1091,69955653855569445169670854628402978838),(1100,7018337710537631101633530939990094),(1101,9150666051479267237934),(1112,126458871267424),(1113,9150666047630171045977),(1132,4340945741489597362302450498011150),(1133,1058466322848080019),(1145,3383583),(1155,3449209),(1157,8043748803866770071667),(1160,1058473471284658290),(1162,8855148803293056737310),(1164,29319698112917294823981078),(1172,131956832206944),(1176,74962256293718162583183475),(1182,71334740879533037279838348),(1187,1040440377856114857),(1195,1117015867454455957),(1199,12987471686730588627024),(1205,1044962120431624238),(1207,1013423728900579470),(1211,1135043461982617785),(1214,1085495068377850032),(1217,37783211994024354503131168),(1220,2892097),(1223,309520072249192106574746091552),(1224,309521584070549411513952895005),(1227,3383643),(1228,1589821252104175642),(1234,29319845686888028388589600),(1242,123709286916303),(1244,3383607),(1245,1445722008624758840),(1246,2629943),(1247,16108044494),(1251,131956832157786),(1252,26599578080260235488083990),(1253,36573843362474465589395478),(1254,16926990841650492131721238),(1255,1292563332980850710),(1257,12655011423452152913952),(1262,11474266657253639839758),(1264,131955221053470),(1265,131955221332032),(1269,131956831813771),(1284,15385107038258567241778),(1288,1062978720179241074),(1290,2535600816706494325583344669671456),(1292,3416411),(1293,34760011924706101771321366),(1295,1085494517078237230),(1298,131957100101662),(1302,126457662914590),(1303,128656686170142),(1307,19647110820264355939139598),(1309,8265123215508995563547),(1312,16108044518),(1313,136355147202680),(1314,70730241089747271422132338),(1315,128657893621807),(1316,1135030266030686301),(1317,129206173802669),(1318,1135039063399211180),(1320,1040445877024571527),(1321,11806208971939372072977),(1324,3039553),(1325,8634062630277010899082),(1329,37783211921949166198521888),(1333,710640149700285549333606301718),(1336,27808651527870649867649046),(1340,1135043461982617789),(1342,9298275992726473170974),(1343,113810124955694),(1347,9150639008432972570679),(1351,76170591763467142023053466),(1352,136343804387383),(1357,8523368653384993456151),(1360,1058466322848465038),(1362,129207784038539),(1363,96718529974000387191210001),(1366,8043748803868984664179),(1369,8634062628074900676755),(1381,118761685377159),(1382,1080969475833340048),(1383,131956831862838),(1384,932336942758183047),(1385,8486470663288824971407),(1386,93469629595694),(1388,16108044367),(1391,1040449725315760270),(1393,138554573144188),(1403,309521583812322030925807845408),(1413,871585958248666644077842006032),(1414,134150553231474),(1417,26296202859673312393682958),(1418,96768432914478),(1422,128658297323616),(1430,118211594494102),(1436,127007620407462),(1439,130304812982440),(1440,15975443353523779272733),(1442,32342344752912628957028366),(1446,9298194926832661831741),(1450,1040449725517127830),(1451,12765709902292852490266),(1453,1013413832088191132),(1454,114363102093451),(1464,1085494518957400233),(1480,10551929453568162258970),(1481,846816880043695580120248672326),(1482,1040449724912812182),(1483,100617193595030),(1506,98416425255046),(1507,8265136746105329164432),(1512,128656686448704),(1513,1008911880251736097),(1514,1032495794575179479632694444058),(1520,309519165923766794971811274812),(1540,299607786041985620508739362830),(1548,37783211944481459865616416),(1559,29319845686869884500394006),(1561,41210936123061253803760776063729524762),(1567,1085494518957351078),(1569,1085484072321605767),(1575,37783101264017565484982304),(1580,1085496717980852429),(1582,1121523315976560841),(1588,1135041810500395123),(1589,10403111055),(1598,932332544577454225),(1600,1044962122311327951),(1610,3579082731498452017181),(1614,36574286124867380446691360),(1616,10551929453568162258958),(1621,121510599155912),(1622,1058460275534053515),(1623,8265006121922577219617),(1636,990912328840200339),(1642,1040449725315375251),(1645,72846304045475188767637681),(1647,936862535436583047),(1663,972895730905047175),(1665,128656686366774),(1679,240188176272891670371462545434),(1687,1040445326731919498),(1692,1058466873409659027),(1697,85771571175457),(1699,124807925784691),(1712,128657491869786),(1713,1040428282355720238),(1715,1040448076048335047),(1721,9297870667657008095262),(1725,8523382168583801094294),(1726,309521584070576447408052830240),(1729,9298023808193931911324),(1741,37783211921949165929889821),(1748,1135039063399309484),(1750,1040455773166624934),(1751,1135043461982658749),(1757,8486470661086043594866),(1759,1044962121573064870),(1761,1135037413930401981),(1772,932341891298746414),(1773,1121528813870399654),(1775,916151799441142539984130727986),(1780,12987642854850899345440),(1782,106390084357094681826557981),(1785,26296202859679909463449614),(1791,130573139157396080288268344),(1797,69520872336584250657857686),(1799,8523413693231168536710),(1800,1058472919313989746),(1812,1135026963334570077),(1816,9150666051479267647654),(1818,136355885252797),(1836,765704855117422638),(1844,12987016787981905813536),(1856,936862535235395630),(1858,981901830581215370),(1866,136354475982937),(1867,11843354666614263267366),(1870,9298167930527289598045),(1876,9298167934925336166493),(1878,1058466322848104590),(1882,103916131229846),(1894,1085481323139948679),(1899,9298240006267967209642),(1904,8043492070650799120522),(1906,819742004003135622),(1912,7600770212331275804806),(1919,1040455768535589002),(1930,101167351849095),(1934,968375087236792467),(1945,15101272279),(1949,15705358383),(1953,106113476558881),(1955,1916975),(1967,1135036313881682090),(1968,9298240006267967348906),(1971,8338910223695174844530),(1975,93469830922286),(1986,10604478497),(1998,932332544376094855),(2000,8523413693231168536719),(2003,968387730009702535),(2019,8486515704233438339277),(2020,11437733493362508881970),(2026,968374537145081902),(2031,129206173704365),(2035,103916131229862),(2037,101167352037399),(2038,7505105637502890508614596360028190),(2040,623992510224929416717212721184),(2042,96768164479022),(2043,1040432130646196270),(2051,16107815019),(2056,117659959279639),(2057,1917007),(2058,1917134),(2063,792356585258722879859044245536),(2065,9298140877039728304144),(2069,15975290212992829071374),(2072,11843201539279130247199),(2073,981871590655615111),(2087,136352328237113),(2089,9150639026031869763671),(2092,1966127),(2093,126456722743360),(2094,1687599),(2096,9298275991627162722397),(2098,100616656707630),(2099,123155906691105),(2101,1966286),(2102,11806461178467179749408),(2103,126457663193152),(2111,1499200),(2114,119310837670039),(2115,1581103),(2120,1884207),(2124,1040455771018895529),(2129,1058460275534192779),(2135,986406525491798130),(2137,106393220434204796455190560),(2138,138546586230899),(2141,1581152),(2144,106114751733806),(2147,74962256293718160435380270),(2148,1040432681274703918),(2149,138554170458236),(2150,138553901826172),(2152,1884239),(2154,97318390079534),(2156,106114953125934),(2157,1917041),(2158,1966314),(2160,128658296766492),(2161,128658297274458),(2170,123158188507169),(2178,131956831649820),(2180,132503030833198),(2190,126458468614234),(2192,128658297061440),(2194,16712024294),(2196,15348200029416728420384),(2200,128657894522976),(2202,123158188392481),(2205,11807033199941621514272),(2206,86871888109601),(2207,105563720744993),(2209,15436882126),(2210,138554170261628),(2227,12765664862997775466522),(2228,132503030800430),(2231,792727003308638254),(2233,1044962122311065646),(2235,132503232192558),(2238,12765664863547799822362),(2243,9150512907648506642489),(2244,1058466323049865370),(2245,12987070831177367224352),(2249,950359589014364275),(2271,927828394523099279),(2273,26297162157928485549760526),(2280,127005875298350),(2281,9150449851754554531870),(2285,8855301933380122583070),(2286,65891069377486606404386848),(2287,136354878570616),(2288,8043428983966091583535),(2292,131956831944768),(2293,138554573111420),(2303,9298276029017134923869),(2304,1044962120432017454),(2305,128104447197230),(2311,136355549659256),(2312,1085473073916936225),(2314,1058472916428152946),(2316,1058466323519627468),(2317,113809051148334),(2339,97317987409966),(2350,1843247),(2353,131957100380224),(2358,1040455772025577518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2536394 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5656582ed09d9 0xc7211ac2350fbd 0x5fc0c1811900d6 0x4173823482ff) (w 0x14f403c40019012 0x1f2c48386a30d16 0x1d143a3835f06b6 0x198c18b82570082)) (q (w 0x218445d88c31112 0x13ac221831c8083 0x144428b847f0232 0x265c0bf80ef07ce) (w 0x1f543e488050e0a 0x260c35184f109f2 0x10440a86630a62 0x179c2f685ef0d9a))) (q (q (w 0x1dc40986bf0b22 0x35c165800a8083 0x46440a8037806e 0x1e603b82b705f2) (w 0x1e248c581e7112d 0x201427c834311e6 0x46435f86cd00f2 0x10440382b705f2)) (q (w 0x4c00080771026 0xbe408c803680f3 0xd5a01bc077056e 0x265c0c08b5700d6) (w 0x58c3c987890e0a 0x21b42988037100a 0xbe408c880700f2 0x435f82b70082)))) (q (q (q (w 0x1fe403b88130026 0xde40480010d8a 0xdc36683790ec9 0x7ca01bc0770002) (w 0x10940a240418b22 0x2c207822c80f3 0x42cc6dd82950caa 0x5fc8c580ef09e2)) (q (w 0x1d0c3a588f30f1e 0x14c4837831704ae 0x447440986bf00f2 0x1e24868818480f3) (w 0x1e4402834311e6 0x1e635f90cd0082 0x1e4432861910b9 0x401b8a2d0d9a))) (q (q (w 0xdc36288b10026 0x73c15940798002 0x1d9425283250112 0x104366807917a6) (w 0x40098077006e 0x2034309819e806f 0x61635f800080f3 0xac428089b91f91)) (q (w 0x82c06681370e86 0x1e464e41e7862e 0x198c2989121062e 0x290c87190cb0d9a) (w 0xdc0c2800103e7 0x82e01b80950026 0xd3c13e81ff0411 0x43843a6906d0712))))) (q (q (q (q (w 0x438c8c5823d0f26 0x1b348908079062e 0x40098a432196 0x82c0c282b7006e) (w 0x43628037012a 0x1b343b240799012 0x417280d100f2 0x601b8243006e)) (q (w 0xe4201bc3630721 0x1e601b8145000a 0x3c741bf84831159 0x8e459f88cd1492) (w 0x3341a7892904fe 0x7bc19a800b039e 0x1dc0008363090e 0x4c45c859100be))) (q (q (w 0x2f4552831c812b 0x164403c8095028a 0x18aa03cc0010026 0x5f417489771d0a) (w 0x2c77080df0612 0x40cc0df86d1081e 0x7540b980b5085a 0x1e405080e70442)) (q (w 0x4125801300ee 0x90c00081d700f3 0x1b1415a407980f2 0xf140e040958d7a) (w 0x164404a8a40828b 0x72c18f827282fb 0x61619180eb044e 0x19320bec6c502f9)))) (q (q (q (w 0xfac28880030bba 0x1f2c07980f905ba 0x6cc3a689970fae 0x120c3c987890f16) (w 0x3ce0be80788007 0x3e6075818b05bd 0x4160e581050345 0xe1c0bec06b0509)) (q (w 0xfb441e88890302 0x1e4c3c5874d0e0a 0x4641a78a491cd2 0x5cc05a88150fee) (w 0x92c03b86bd045a 0x1b1440780e70142 0x29241f491288317 0x5cc05a8119069e))) (q (q (w 0x1cc23f80f90442 0x163c33882c9023a 0x10b407380130316 0x3cc362880f0142) (w 0x94a0c5c00100f2 0x1d1437f838702fa 0x1fdc08c834f07da 0x8b40b980b5102a)) (q (w 0x203c07380770d7a 0x9ec5f040b58d8a 0x3ac005833f0442 0x20540398fd508fe) (w 0x19c4164811d0396 0x2d42c788c70276 0x62c41f88b91116 0x39c191824b0026)))))) (q (q (q (q (q (w 0x1b1440780a1085a 0x43d4000807901e6 0xb0a000c0010496 0x1bf40c686cd02d6) (w 0x464c06c86b30c12 0x17c114827905ae 0x1dc117822d00b2 0x55c3c640138122)) (q (w 0x200452184f902c6 0x14942958a410d9a 0xc2c07780d50ffa 0xc4c0098091100a) (w 0x4c12180010b22 0x16640480010b22 0x6542388ab30809 0x24418d801300b2))) (q (q (w 0x4e00083130b22 0xb2c15780b30321 0xcf412086c31d02 0x3d7c12886350532) (w 0x17c0208dd914fe 0x1662c880770856 0x1ff452086bf03e5 0x2c74000801300b2)) (q (w 0x90c000801300b2 0x1ce000801300b2 0xadc14781ed012d 0x90c03cc31314fe) (w 0x4c02c8073032a 0x26418e40138002 0x2902039c42b0566 0xd403d81cb06d2)))) (q (q (q (w 0xc2c0a580d50cbe 0x1cc2c78a7f005e 0x90c00080130122 0x4c000809100e6) (w 0x2d618b82568167 0x3ce36186bf23d1 0x292416085170fb5 0x1dc04083e701e6)) (q (w 0x1d3405a899714fe 0x13e44af87930f12 0x1ff40598313100a 0x45bc13e80bb0232) (w 0x204c00980730186 0xb2c7b783cd1c16 0x3a042278077040a 0x42158a7f0532))) (q (q (w 0x107c35d40f39012 0x19440e586011fbe 0x4760df80cd006a 0x477c04f84f905b5) (w 0xb0445890cd20de 0x2c04c8241023a 0x45bc13e80f3017a 0x10ac03980bb0186)) (q (w 0x4189880500ee 0x3d9a04fc0b30026 0x1c2c780f38152 0x29fc04b80290616) (w 0xadc296828f0626 0x400980b3013e 0x69204fc09f0486 0x26401c807b0256))))) (q (q (q (q (w 0x4c22e818f07ca 0x4e000809f032a 0xe603c82cb02a1 0x41aa03cc2cb0679) (w 0x64408a80270a6e 0x2340c88039011a 0x2cc00980bb034a 0x4e000809f032a)) (q (w 0xe653f80390321 0x2c72009c0131011 0xd8c01b8141063a 0x2640c9403794fe) (w 0x2ce1c8809f820e 0x2640ef81490485 0x2cc05280c30016 0x24c19a40b3806e))) (q (q (w 0x41e18e822d0132 0x401b80b31161 0x4489280138026 0x1ae43628ed6806f) (w 0x464c117805f0a4a 0x8b411482d70b22 0x244009807700e6 0xde01b82430002)) (q (w 0xc741478029012d 0xc4c53f82b70616 0x25c0208072812f 0xdc00080970486) (w 0x15d44cc89c680e7 0x113c36286bd1492 0xa640408e8107ce 0x4a040ca7f00ee)))) (q (q (q (w 0xd8440840b38d7a 0x1ac40da91210f06 0x290487190cb21c2 0x3d9c13e8313100a) (w 0x14b40ff80a90166 0x4c18980810b1e 0x2c05d8119006e 0x403980a50186)) (q (w 0x2f436282368103 0x1cc01b80130082 0x202404082430102 0xe402082428103) (w 0x5740e54041832a 0x2a403d8e59004e 0x1e42c7813b1ece 0xc4c0d2808d0322))) (q (q (w 0x20401b8041032a 0x30c05280bb0026 0x404a013c00100e6 0x50444e86530596) (w 0xdc01c8073004e 0x9e0008081032a 0x3b40c286d50675 0x1540f88334806f)) (q (w 0xde132803705b2 0x9c18582bb0da9 0x408382430002 0x7dc18c4041804e) (w 0xc4c045838080ab 0x2942c880950486 0x72c127916e80e7 0x3e418f807302e6))))))) (q (q (q (q (q (q (w 0x10405280c300aa 0x4c01380370646 0x1b2c52040018002 0x9e36080848027) (w 0xde4da8cdf0745 0x1062a184930a49 0xcc7e3921b006d 0x4417c858f004e)) (q (w 0x9e0008041005e 0xb0c15a8655061d 0x8c486c824f22ee 0x1b040c482b30046) (w 0xc74116822905ae 0x9c121800100ee 0xce36582b4804f 0x201bc5910d82))) (q (q (w 0xdc52040418d82 0x15600086cb0002 0x1962039c2d70395 0xbaa03cc0fd14f2) (w 0xaca040c0010d96 0xc74118802313d6 0x2b4a011c0550102 0x461a042c6ed021e)) (q (w 0x1fe46f98c0920b6 0x14043fe8085100a 0x19543678023248e 0xc7403586c1056a) (w 0xac409a88130002 0x204069834f01ca 0xadc17c402380aa 0x1b2c0118a40810b)))) (q (q (q (w 0x1047af40238002 0x2045c591035a 0x2d48f44037806e 0xcbc8084095959e) (w 0x4640bf818100d6 0x4415b8023052e 0x31c29c91048167 0x271c8f58095001e)) (q (w 0xdf204ac34f00ee 0x1d0c04a40f9959a 0x1bfc4798a190f96 0x4401181190166) (w 0x2002011c0411026 0xd43fe90d903ce 0x154011823b019a 0x1b2c0bc80771026))) (q (q (w 0x43658a410002 0x10607d89ce8047 0x1560c08b910419 0x436580230fbd) (w 0x1b2c3608f608047 0x42c8808b0452 0x2148a1408b80ee 0x21601b80770002)) (q (w 0xf34015896f041d 0x1b3c89f81cf2436 0x21403b80230002 0x25614e820e8057) (w 0x2ce02e810b0396 0x33401a91770fbd 0x44fc064916f0166 0xdc042802b0d9e))))) (q (q (q (q (w 0x4c011800100ee 0x35cc41b40238002 0x436380228057 0x404580128047) (w 0xdc02c8012806f 0x9a009c0230002 0x9e00980230122 0x29fc14c85851d01)) (q (w 0x163c079852c806f 0xe404b80c3006e 0x8c1898001056e 0x2009c0270026) (w 0x436380132286 0x419415583048027 0x3740258ee10396 0x9540198077019a))) (q (q (w 0x121c19a81ef019a 0x44050859100be 0x4c0008021085a 0x436587df00ee) (w 0x600086cb1482 0x56a008c1df0015 0x4fa011c29d21aa 0x1b5416f8193044e)) (q (w 0x4009809f01da 0x2b52019c0e5004f 0xcd40f880930606 0x4c04f80270066) (w 0x26456a40278002 0x30c0088081022a 0x40098027014a 0x203c11690da8003)))) (q (q (q (w 0xf7490185d28023 0xefc90d844b0b5a 0x127c1e3401383c6 0x127c52d4027835e) (w 0xde03b90dc8067 0xe6348803f0d69 0x72a01fc077137d 0x192c16b805984b2)) (q (w 0x20601b805f8002 0x100c40090110f09 0x2d543608085900a 0x358c13e829d237e) (w 0x1ac0408001020a 0x464c114834f063a 0xdc13c80d905ae 0xa444c8408b8022))) (q (q (w 0x216c43688610fc2 0x25e8278df28127 0x212c8368a591fd9 0x20143fe8097106e) (w 0x204c158918916aa 0x8a41a7831d00d6 0x9e406c82d72326 0x27e30788d8812f)) (q (w 0x169c277880f209e 0xac40e5824f0462 0x464c114831d00d6 0xad413c80d905ae) (w 0xdc040808b012e 0x358a079c0010022 0x28c0798105853a 0x9e4003808b012e)))))) (q (q (q (q (q (w 0x44000831d027a 0x498a045c081006e 0x1ac51286b51812 0x204c0698355069e) (w 0x23241c98862812f 0x25c40240f39116 0x20401b80011262 0x1ca04bc08b0b26)) (q (w 0x25c4df407382be 0xd1c89f408b8116 0x44f204bc2d70396 0xb5c0e592630216) (w 0x20401b809701a6 0x2546b140978116 0x4040808b012e 0x45c1a44081806e))) (q (q (w 0x411881e30016 0xdc069824f026a 0x14041a4408b8102 0x4d404581cb03b2) (w 0xdc0408011006a 0x192c09c40118002 0x22e36680108103 0x97a04ac35910c5)) (q (w 0xbfc1f083391956 0x222c3c48dec812f 0x30244798897103a 0x3a740ba411d9942) (w 0x1ac4098443023a 0x165a095cff50b62 0x225c445834509f2 0x41b418b90308277)))) (q (q (q (w 0x9a453541418276 0x2c4c65083150e0a 0x40c41c2414b81f6 0x1aa412287d082a3) (w 0x15c0e185f30512 0x1b436e8151062a 0x41843f9814b00de 0x232c44a88e911ba)) (q (w 0x13e411e40578282 0x20dc8e988491096 0x7341138057107e 0x34410887f70256) (w 0x72c0d580bf05aa 0x3ac03b8593076e 0x14fc2cb4057869e 0x21b440c885f10c6))) (q (q (w 0x8ac61f406d90d6 0x15c036406f8002 0x164c1db81cb0356 0x20141a780eb00ee) (w 0x25c03786cb00af 0x164c2de82df0116 0x1be000801100ee 0xeec6d68227042d)) (q (w 0x28ec0ed40bf80ee 0x292409d8197062e 0x47c08840d181f6 0x344460882f0906) (w 0x5d41368217074a 0x6ac524806d00ae 0xd3c07583b70396 0x1dc2c980bf100a))))) (q (q (q (q (w 0x22c06d806f0d96 0x72c0d085bd05be 0x1dc2c98001076e 0x85a02bc0eb0022) (w 0x1be03b8ff50b4a 0x15a095c1a70fb5 0x72c2de82df0062 0x3ac0088001076e)) (q (w 0x101202bc0770b26 0x3b400082df0876 0x5020a5c0770b26 0x164c7078247039a) (w 0x1741a787f900da 0x1dc2c983b70396 0x126c365880501d6 0x296c35f814b000e))) (q (q (w 0x15c07680110002 0x45120a0c0770116 0x91c6818bd102ce 0x52e36587f71492) (w 0x35848a2826f0e7d 0x2f4483687450f96 0x50402e814a82a3 0xedc0e5808b01b6)) (q (w 0x1dc2c980570d7e 0x15e07580010022 0xc40a0c55b05bd 0x442c983b70396) (w 0x1dc02b80eb0002 0xb7c0d581ca80af 0x1d9425f8445076e 0x15c36686cb17a6)))) (q (q (q (w 0x403b80eb0b26 0x30240ba40578022 0x3aa403688050276 0x1b2c2d384ef17a6) (w 0x72c1a38581057e 0x1ac07080d9069e 0x8a416b827900be 0x1cc409831d045a)) (q (w 0x15c00080110916 0x2014068806c82af 0x205c29c8a6281a3 0x474c41e884b14fa) (w 0x15c072415b906e 0x1b408e817482bb 0x42c402852b0d96 0x72c03580970a4a))) (q (q (w 0x9e4409834f2326 0x7406982d706aa 0x762c9848b00e6 0x342036cb550295) (w 0x42c0ad806d0d96 0x464c0e5881301b2 0x34c16b8279069e 0x7600e848b00e6)) (q (w 0xa036c3171625 0x217c431918b0a62 0x22c00e4003900a 0x15c000801102ba) (w 0x1854401401d82ae 0x20345e9876500c6 0x65436686cb00c7 0x122c0398157003a)))))))) (q (q (q (q (q (q (q (w 0x76008800100ae 0x127417f8daf0cb5 0x20244e984d880af 0x196c23f9011033e) (w 0x72c19b82f11492 0x2bda039c80501d6 0x21b443088630a62 0x29e432d847f2386)) (q (w 0xa7c32083a10bde 0x287c03583a50882 0x1cc12685c322d2 0xd3c03b86cb0b2a) (w 0x9c35f8057100a 0x11e40ba40739026 0x15c402802700e6 0xb7c17b807b069e))) (q (q (w 0x1afc36586cd0572 0x3b40088001003a 0x2f4482783ca804f 0xe94088811b0196) (w 0x1ac098863b12d6 0x1afc36586cd023a 0x340c3fb800d00ee 0x3ac0e5833705aa)) (q (w 0x1dc06d834f0ff2 0x9450f400d900a 0x341234057849a 0x124c16f807900ae) (w 0x296c522803308fe 0x3b400880010d7e 0x7406d8077004e 0x18e4032893c801b)))) (q (q (q (w 0x114c18085c10c62 0x127424782df03c6 0x402e82f10cb6 0x148a019c0ed01d6) (w 0x370c19386410156 0x127432d8a790742 0x45a402b80a305be 0xcc0e5824d0b86)) (q (w 0x435f86cd016e 0x7406d80eb0022 0xce03b80ed0812 0x340c12383832261) (w 0x1902032ca4917a2 0xe7459c80739b86 0x45a450f80570786 0x1740e581d90b86))) (q (q (w 0x34019880500ca 0x1b2c36680db069e 0x1dc00880010d7e 0x84a006c02701d6) (w 0x407e807b00ae 0x654031402781da 0x1b3403b8027001a 0x4400e86bf0d96)) (q (w 0x404474a89ca801b 0x11fc4be85b3209e 0x14a42938a8f100a 0x3a5c8364027813a) (w 0x21845a288628067 0x2004019886710ba 0x45c02680270ff2 0x1fdc0e681e300f6))))) (q (q (q (q (w 0x42c1188a11227e 0xac4035881304aa 0xd541a781cb22ee 0x122c06982d701ca) (w 0x1b3436586bf001a 0x360008011003a 0x498c09483931165 0x201435a8b910e02)) (q (w 0x164c49886c10023 0x3403b81190ff2 0x29c200ec0010d86 0x2b8c34884830a72) (w 0x6d2013c8052022 0x1bfc57186911432 0x9c51240639722 0x74032c7f7004f))) (q (q (w 0x4c16f80c900fe 0x164c000893101e2 0x76006811900ee 0x1b0c36080110805) (w 0x1ad2008c80501e2 0x1e63fb8a2500c6 0x7603b801d137d 0x28940cc90bb24c5)) (q (w 0xb7c06487f7002a 0x1dc2c980010026 0x1dc006801d137e 0x3403f81408027) (w 0x400980770b26 0x7635f8012802b 0x221c50c917d034d 0x2e4407d86ff0e02)))) (q (q (q (w 0x2184001885a8117 0x2924045886710da 0xac0ba4003900a 0x1b343658a490006) (w 0xb7c40280c9003a 0x46400085bd017e 0x4c03b8593001a 0xe03b9015002a)) (q (w 0x32425f844505bd 0x1b343658bd30eca 0x3400080130006 0x58c19f906c8007) (w 0x23cc3a1878900d2 0xd8460c40139722 0x218442d885f10c6 0xd845ea401590da))) (q (q (w 0x1bfc44a88e91182 0x212a009cb910026 0x4c41b91d31b36 0x29244028661002a) (w 0x1fc66a81470fee 0x1afc15c82df0412 0x46401b86cd0d96 0xc00680a9021a)) (q (w 0xc1a4401d8002 0x18ec098402b803a 0x1a62ad90af08a6 0x44c482983170479) (w 0x340c1238bd1228a 0xb7c03488050117 0x34043807f0fee 0x1b2c366801d00ee)))))) (q (q (q (q (q (w 0x4001802b0d7e 0x1c140c087f880d3 0x193c17983111bfe 0x13c44ab806b0dda) (w 0x170431d84510262 0x15c22981cb0b66 0x3ac08c82090ab6 0x1dc00680a9021a)) (q (w 0xc01586cb003a 0x131c28640978002 0x37c0a38b2d09d2 0x3b404b81531dc2) (w 0xac365800d021a 0xed204bc0690006 0x35848a2913120a6 0x78c18087f900aa))) (q (q (w 0x3408681190412 0x1afc365801d00ee 0x1a400080030056 0x1fda034c097100a) (w 0x25c40280690116 0xac36686cb0d7e 0x3e1200ec077003a 0xd2400081eb0412)) (q (w 0xc00e800d021a 0x1b2c18087648057 0x8240f1802b0d9a 0x434001801d1f0a) (w 0x212001c00d0002 0x72c0358d6304fa 0x1b0c1a7804b069a 0x76001800102be)))) (q (q (q (w 0x33541dd85d90015 0x351c226402b8002 0x4dc14681690a02 0x1b0400e4069844a) (w 0x7646b182071b7e 0x1a40af804b0396 0x425681b1039e 0x72a00ec003001a)) (q (w 0x2043684085808a 0x93c024838c812f 0x4256916f0016 0x93c5668b5a813b) (w 0x2a656a8231078a 0x9c4135896f055d 0x225c0da88888157 0x24c37f8c091432))) (q (q (w 0x2ac03583c50302 0x30cc05481d91a8e 0x201404b808102b6 0x747b087f70056) (w 0x6c40e78069069e 0x46400084ad1026 0x3200ec003001a 0x7ec157402b8362)) (q (w 0x340d686c302be 0x78c56a8025059a 0x20601580010006 0x2e544b581fb0ba5) (w 0x4362049c2cb03c6 0x11612780f9008a 0x1bfc3d585210c91 0xac43fc880500aa))))) (q (q (q (q (w 0x16240498045019a 0x2b540128081056a 0x6b401582cd03c6 0x3408c8001010e) (w 0x902015c01d0006 0x1166b1829d1de2 0x483c4f18e970169 0x21e0e68081819e)) (q (w 0x33414682b10292 0x73c01586c3037e 0x34001801d008a 0x96404240938002) (w 0x1ff483689e2810b 0x204c0c088f30e86 0x13ba04bcad500d6 0x13ba054c0d701be))) (q (q (w 0x18241d084a71dca 0x45bc0a9824f0e9e 0x46404b8d470152 0x4022808502b6) (w 0xc0e7801d017a 0x24c015834f001a 0x33c03689e28157 0x1b6402806b1026)) (q (w 0x4cc3c1860f1131 0x734036827104fa 0x2ac4028c33012e 0x4641a7808502b6) (w 0x7402281cf0056 0x24c000800d0006 0x1b66178598808b 0x1b407784ef2021)))) (q (q (q (w 0x1b3c22a8a490ff2 0xe84253808103a2 0x4bc0e68d470c12 0x5a40e482b10292) (w 0x88c0668137051a 0x73c04980450476 0xac05e80030232 0x88a022c00d003a)) (q (w 0x1b636180dd159a 0x33c4f08c0913c5 0x2822040c34f018e 0x60437f856d0a42) (w 0x20406682b113c2 0x204c0fe880500da 0x40cc8b78ad500d6 0x11400382cd03c6))) (q (q (w 0x464000801d0056 0x2a00ec003001a 0x226c005402b895a 0x34000807f00fa) (w 0xaa022c01d0b26 0x42015c0c9015a 0x46400e85931262 0xac03c8001001a)) (q (w 0x4640008931100a 0x742c98003001a 0x4600e89bf008a 0x466a840f0015) (w 0xae0158000803b 0x11636580d102b5 0x1a4036c34f0272 0x6c435f801d0056))))))) (q (q (q (q (q (q (w 0x122c00684ad1026 0x7600080030022 0x94015c63b12d5 0x2c0f1807995aa) (w 0x3403f807d035a 0x1f600080030022 0x2b5411884bf0145 0x103c0a980a91a8e)) (q (w 0x204a040c0bd039e 0x8ec09c834f008a 0x2040e7848b0d7e 0xc008801d00fa) (w 0x45f2049c001001a 0x4ca04bc12b1492 0x25c09b8783069e 0x1ac420786cb02a6))) (q (q (w 0x204402809304fa 0x7403e8119039e 0xc00886bf001a 0x20cc05a88368103) (w 0x1ec43a6870500aa 0x17406682b11bbe 0x204c0fe81cb100a 0x40cc0278ad50b02)) (q (w 0x1afc04082cd03c6 0x7403e80bd0b12 0x44245800d0232 0x6c200ec0010006) (w 0x50a027c001095a 0x1afc027848b00da 0x12b40e780111026 0x4001916f19aa)))) (q (q (q (w 0xd3c0224055801a 0x4dc1988152808b 0x1ac466d81cf008a 0x204c02786bf00aa) (w 0xc008800d095a 0x11600e85930002 0x50a02ac6bf0021 0x3243668151069e)) (q (w 0x344098d0322de 0x11400e80110006 0x542036c05500fa 0x340c5e882470bae) (w 0x204c0ac8d028103 0x78c56a8bd100d6 0x20406480ad0016 0x1b413e86b1145e))) (q (q (w 0x74022807d00aa 0x3408c80010022 0x73c7a140118006 0x440018001095a) (w 0x73c89f401d801a 0x3400084ad003a 0x419a00ec0110006 0x2141cb81d10d9e)) (q (w 0x432582590352 0x2cc1114045832a 0x2b48b782f5159a 0x44fc02280010192) (w 0x44001800d008a 0x45ba00ec01d137e 0x48445e984bf0192 0x4400e86cd0d96))))) (q (q (q (q (w 0x162008c003001a 0x76000864b054a 0x12c2d3896f0da1 0xd409280cd0cb2) (w 0x5141e28ad5069a 0x13e48088918808b 0x2b7c227880501e6 0x464028804916ba)) (q (w 0x196a025ca251026 0x2c0ce80df0d5e 0x74360804b00f6 0xca400184ad0362) (w 0x12e00680010022 0x1d0c35a906d24c5 0x1ac1a7818111e6 0x28944098b150286))) (q (q (w 0x74194800d0232 0x15600080030022 0x1ad40dc904f1399 0xd34402819b0562) (w 0x464028804915be 0x93c5ad4051944a 0x1545668051033a 0x1140d8804b0da2)) (q (w 0x7400684ad039e 0x400883290006 0x83a022c0110692 0x73c0f18ad50112) (w 0x400680451f0a 0x1160018011003a 0x48542c68f5f22dd 0x198400a404b8002)))) (q (q (q (w 0x292432d81750026 0x37c1a788050fee 0x2c0ce8cd50192 0x12b4198804f00f6) (w 0x12c365801d0232 0x4400080450d7e 0x52009c00d0006 0x1fe43308805023a)) (q (w 0xd3c2d3865b09de 0x3d406b80df0fee 0x50c03588130f52 0x8c458a916f039e) (w 0x1afc365801d035a 0xc0088001008a 0x14546b04015801a 0x2f441c38743132e))) (q (q (w 0x37c005826304f6 0x33432d834f08fe 0x44240e58035024a 0x7408c801504fa) (w 0x1afc02586cb0916 0xc0088001008a 0x45ba008c013001a 0x400381e300f2)) (q (w 0x440e78f848027 0x3400180450026 0x38c484c90c88007 0x2782006d1d1218e) (w 0x36a42c381950f0a 0x4bc35986d1149a 0x3bc5e29085009a 0x6a45cb81fb1e2a)))))) (q (q (q (q (q (w 0x34c1a7824f0396 0x2b3413e806b20fe 0x140412582310046 0x52403b82d301ee) (w 0xc8e8800d0b26 0x5844f040118002 0xc3401083110eca 0x4408c825b1de2)) (q (w 0x9f401180f70a02 0x52411882d300d6 0x41fc125859300ee 0x4001800d23a2) (w 0xe7c71a8b0c8023 0xa2c0f482930016 0x8fc0a681cb0656 0x28421681770242))) (q (q (w 0x4744073843701d6 0x2b64050401381da 0xc00680110b1a 0x924005400d8002) (w 0x72c15380291fce 0x164c5b885ab24da 0x474403b80eb01da 0x460008003001a)) (q (w 0x9d488481a90985 0x348e880110462 0xcca008c0010006 0x153400582870056) (w 0x48416980ed0026 0x4744006801101ce 0x2892001c0010006 0x3fc43c2400d8072)))) (q (q (q (w 0x26944634011a4c6 0x3aa4931860b1fe2 0x203c22783a3092a 0x89c037844b083a) (w 0x1b240d085a90b62 0x36c1a781ab0d8e 0x3ac21981cb0062 0x164c000800318ba)) (q (w 0xf54664401380ee 0x10f41f7869d0746 0x47fa83d30b4a 0x1a5454d8010802b) (w 0x110c2d58a251d3a 0x203c00a806b044e 0x1b1c36481a100ee 0xbc41a7814d0356))) (q (q (w 0x72c16f803101b6 0xc62e80eb0866 0x28ec4e440158002 0x3bc3c48573144a) (w 0x12845c980e30ee2 0x3200ec80509e2 0x7434e806f00d6 0xeec40280151492)) (q (w 0x1b1c0d08013074a 0xbc417781ab029a 0x72c16f803101b6 0xc03b85930866) (w 0x1dc4df80eb0002 0x4e08f8062801b 0x1d2c3e5878f0031 0x498c46383870e8a))))) (q (q (q (q (w 0x12547548ae30c16 0xd3c0d0880f0226 0x10cc0e5803101b6 0x400180770b26) (w 0x4c348401581d6 0x1fe43fb80150d6a 0x1b2436381ab159a 0xc40d08053100a)) (q (w 0x3ac21981cb05be 0xc006826d04fa 0xfc00080770b26 0x4e2de89be801b) (w 0x5603b85930002 0x72c36381ab17a5 0x403b85930866 0x3400186c901d6))) (q (q (w 0xb7a006c01505be 0x1dc2c9807f0026 0xfa009c001001a 0x5603b85930b7a) (w 0x1fdc0138cd5007d 0x4c00a82df039e 0x3408c80770d7a 0x1b1c87a80030002)) (q (w 0x42006c0030d92 0x1ac8c48a250372 0x468c985250a56 0x131434e8311013d) (w 0x74c23685670b46 0x28c15a81050396 0x1adc402801114b6 0x1ac29286f51af6)))) (q (q (q (w 0x203c1589193069e 0x34c1aa86c701b2 0xb5c13c80e5027a 0x400186bd00be) (w 0x43c05c4011801a 0x5600682788027 0x72c00cc10b01a5 0x5ba00ec3bb0fe2)) (q (w 0x1dc43a68789070e 0x1a742788b930ef2 0x4bc30483a118d2 0x358c1d2844304fa) (w 0x74c0d487f10b8e 0xd1c36383c5069e 0x1af4364831d0452 0x6e44ee82fc8043))) (q (q (w 0x2c540e6806b0d6a 0x74c06940238462 0x84013c5930a0a 0x4001801d100a) (w 0xd0a00ec011001a 0x47c3be40218082 0x8601088610906 0x20fc1c38989024d)) (q (w 0x73401091db106e 0x29245aa8231100a 0x1ac1e2834f1b06 0x1fdc1589193178a) (w 0x8b418e82290d8e 0x400186bd0d92 0x540048011001a 0x40ac3c94009803a))))))))) (q (q (q (q (q (q (q (w 0x20242b986910376 0x2924278806b144a 0x1af426b82ff00a6 0x8a00ac0010006) (w 0x34c51282b11b06 0x201435e86c901ca 0x240068003002a 0x3416b8011003a)) (q (w 0x9e404181ca8013 0x340008027068e 0x278200ac0090022 0x351c27788050042) (w 0x360c5248231039a 0x2f1436387f700d6 0x8a409e82b12326 0x1b2415a822d063a))) (q (q (w 0x4400680030d7a 0x244df80150012 0x182004c00d05ae 0x460c086ff1432) (w 0x20fc24189151a3d 0xf9c0358011107a 0x292c0a2826b100a 0x2741be8a4919aa)) (q (w 0x73c11181b10d8e 0x400186bd0d92 0x460048119001a 0x4a00ac1cf0011) (w 0x54009c06519aa 0xc35e80110362 0x4600481190002 0x168c34e841b1011)))) (q (q (q (w 0x2924138823100d6 0x1f6a00ac6bd0d8e 0x5248be85a30af6 0xabc09983c50f06) (w 0x2924364832104fa 0x20f200ec6bd0d8e 0x40442788a1b002a 0x7411885a30d3a)) (q (w 0x2745248cd5100a 0x1a40a786c7069e 0xc35e832100b6 0x71c08c800d0002) (w 0x440d881cf0392 0x73c0d880130012 0x46400080030d7a 0x1f2c00740118012))) (q (q (w 0xe1c3a18745132e 0x32541b088a3189e 0x27842b6856f0b32 0x1fdc524811913c6) (w 0x26fc35e86c90d8e 0x2400881b1039e 0x88a004c00d0006 0x1b241578acd049e)) (q (w 0x8c404480250fe2 0x72a007c1e315aa 0x32bc3b28347020a 0x8b413c80d90d8e) (w 0xf141a640118d92 0x1b1c0b64013828a 0x444df80030026 0xc006800f0012))))) (q (q (q (q (w 0x1b1c5e940118002 0x24009c6c9039e 0x4001800d001e 0x240098010802b) (w 0x4001800d001e 0x3400a82d68013 0xca486e40098012 0x2b32004c0010012)) (q (w 0x294406a802d0162 0x78c1df921b0abe 0x1b14004400d8692 0x5946c140098006) (w 0x3e125822d0452 0x3c2c982c522e5 0x88435e83230462 0x9cc18f832b030a))) (q (q (w 0x24000800323a2 0x941629200801f 0x12463582cf0016 0x9cc18f832b001e) (w 0x400491d10006 0x203453f90068007 0x72c0ec90c11fea 0xc000807701d6)) (q (w 0x2bc14d400980be 0xc00080090392 0x29fc13580d28013 0xac40438230801f) (w 0x3c111822d049e 0x2401b8313003e 0x3c4df80010006 0xc01b8313003e)))) (q (q (q (w 0x350c93140118002 0x6341f28bc5045a 0x64008819508ba 0x17dc0048313003e) (w 0x260018001006e 0x4609a82330015 0x401b85f70012 0x35418540098006)) (q (w 0x196c00ac3490027 0x2bc01a821305e2 0x400481c70392 0x17dc00540098006) (w 0x29400080eb0033 0xd2200ec0030186 0x74057800b03d6 0x400480a50186))) (q (q (w 0x8636480098006 0x278c2cc8c4f1349 0x203c22a8ea90ade 0x1b1c1a79193011a) (w 0x88c1168347063a 0x724075800f0d7a 0x702011c313003e 0x8c4df4025811a)) (q (w 0x740108009001e 0xc189801f01d6 0x42c02140238002 0x84012802301a6) (w 0x400f80eb003a 0x231a010c0030626 0x498c3058691131e 0xec1a7866115c6)))))) (q (q (q (q (q (w 0x196c0de827d101e 0x3fd40058bc502aa 0xc2c00b80130762 0x16fc0768a7f08e2) (w 0xd2400081d90006 0x1fc42df85c7226a 0x1b2436386bd0396 0x401083290012)) (q (w 0x61a011c0eb0006 0x840048023002a 0xb5c00840158006 0xc00080150bee) (w 0x5c1a440118042 0x4010801d0b72 0x4406182df0132 0x340c340158006))) (q (q (w 0x30c36482df002a 0x2400180110042 0x29406180190002 0x2600180010022) (w 0xcc09d400d8d9a 0x1ff4365834f0562 0x2014111822d068e 0x8c40e6815f0392)) (q (w 0xc4c00f80eb2212 0x3ac409800f202a 0x2f42008c313003e 0x2f14085822d1a86) (w 0x440ca818d01a6 0x3c36285db001a 0x3ac235801d004a 0x400f81c9038a)))) (q (q (q (w 0x3600480030626 0xe7459c80730695 0x15c53f83c305be 0x9342e19169143e) (w 0xc4c07581cb03b2 0x1afc36286cd0182 0x240018001001a 0x2c0618134801f)) (q (w 0xc119800f0bee 0x22a007c00d0002 0xd4178865b0026 0x84c02e87f70d96) (w 0x3c1898805038e 0x1afc36286cd0182 0x240018001001a 0x1b2c15c808a801f))) (q (q (w 0x29400540118fee 0x3c05d80c30022 0x1afc36286cd0182 0x44028009001a) (w 0x3e82004c0030626 0x3fdc0838a7f0b26 0xc4c00f80eb003a 0x400491d10006)) (q (w 0xb1c15d800a801b 0x4744006863f0242 0x600080030012 0x1cbc51b4003a122) (w 0x29c00040098306 0xbec4de913a801b 0x3e548826704c2 0x34ba008d05d0001))))) (q (q (q (q (w 0x4e7568aa100fe 0x14c007c00f1001 0x1ac00180110002 0x5e82c8000802b) (w 0x201c0db8d7d1025 0x13c440a88011522 0x5c20382ff0d8a 0x66001800d0022)) (q (w 0x1b144008a910011 0x400c880501f6 0x1aac00a4019802e 0x5603580110006) (w 0x2252007c00f0001 0x76444888b142a 0x201407d86c5001d 0x3e00b8019002a))) (q (q (w 0x3a009c02f0025 0x141a007c0170d9a 0x566d68c810402 0x185c4478a870011) (w 0x223c54382a88013 0x185c1338261148e 0x5440280fb0012 0x1b2c00085930d8a)) (q (w 0xc008800f002e 0x1ff43fc80170d9a 0x3e36280168013 0x86a00ac9bb0711) (w 0x784005401987fe 0x534196401f8002 0x2c4a381e519aa 0x48645564021866a)))) (q (q (q (w 0x164400c801f19fe 0x8e31985ea803f 0x961ff807509ca 0xeec2038aad0042) (w 0x5c007824b0002 0x7a010c0110012 0x24010859118b2 0x291a00fc0170022)) (q (w 0x1f043c7918b1e66 0x22f42d984f10d12 0x87c64082ff0cc6 0x164c79d88dd11be) (w 0x4400486bf003e 0x5c0008617001e 0x4fc13b8308803f 0x1c4005807f11b6))) (q (q (w 0x860178335057a 0x186c007842d008d 0x1b2c35f80010c2e 0x6c0108805002e) (w 0x9e0048011003e 0x17c200ec01d112d 0xe9407782030bf2 0x251c09f83070bbe)) (q (w 0x72c0ee85c316e2 0xd040d580e50216 0x120c01e8a490192 0x230c0058855119a) (w 0xcd440286cb0d7e 0xb633191dc8057 0xd840fa80c90fed 0x13e4005802d069e))))))) (q (q (q (q (q (w 0x201400e802b1012 0xae12586bf0d96 0xe140c183111fd5 0x377c3d8874d0e0a) (w 0x34c03582b1069e 0x18cc5ae8cad01ca 0x942f585890b4e 0xac1ff80750032)) (q (w 0x20140108027003a 0x10b412586bf0d96 0x430b861b001e 0x2400f801b002e) (w 0x430d880b0022 0x1fe40008617101a 0x1b3400b86cb21ea 0xf041704009802e))) (q (q (w 0xb440e4821c801f 0x242a00fc21904f2 0x97400540218212 0x2f1c0c640258012) (w 0xfec69c817b011e 0x8a013cead11b6 0x2c03a90a307fe 0x3a011c0090202)) (q (w 0x3e08480c30122 0xae0778e951075 0x29441df846502e1 0x7e42f180e4805b) (w 0xeec5aa849101c2 0x3272018c0010546 0xc5c3318531033e 0x223446288d511ae)))) (q (q (q (w 0x1afc01888bb10ca 0x9436280270206 0x430d80170012 0xa8c79d40318022) (w 0x4400080310b26 0x11cc3ac88068063 0x230a019c5730f12 0xcc80f8361007a)) (q (w 0x15cc10a87930e9a 0x201400e8e29033e 0xa0c85a80148067 0x1f6200ad1ff2046) (w 0x15cc3c9874d14a6 0x31f474a904f002a 0x187400e861b0066 0x3440488050c2e))) (q (q (w 0x400b80090d8a 0x2401280270022 0x185c40680310022 0xe4446240158002) (w 0x1c40e582ad16e2 0xcd40fa80e51d6a 0x8c36283df0016 0x430d80170012)) (q (w 0x185c40680150022 0xac430400b8002 0x3bc6f487750f1a 0x120c4e54015900a) (w 0x14ac00a88b91196 0x170c0e5805d01d2 0x67c827801d0b66 0x3bc5688ddb0b5a))))) (q (q (q (q (w 0x113c7d3801b100a 0x26c0c781bd088e 0xd441d0800500ce 0x178c4058f9d0052) (w 0x9e406283470d7e 0xd4422681bd003e 0x6c0c78c430052 0x1c04d8f9d1f4e)) (q (w 0x5c004800b000a 0x430e86170c36 0x45400440058022 0x25c8b391e08017) (w 0x15d455388ca802b 0x1d343c480951616 0x7400a8783132e 0xf9c402800d1492))) (q (q (w 0x113c239844d0036 0x29441df86c5001e 0x26c05d80910232 0x185c30e80050016) (w 0x2400880170002 0x240488020801b 0x265c0918b40801f 0x235c5a684f70f06)) (q (w 0x1afc432803d22fa 0x12ac007801b115e 0x209c62c85330746 0x164445d888d118a) (w 0x2ec0488119001a 0x1874002800b1d9a 0x44000861b0c2e 0x3cea006c0170012)))) (q (q (q (w 0x2c04d800d005a 0x4400280a50122 0x3fc00b80090002 0x148438000800b) (w 0x1492e8000800b 0x4c0968efe800b 0xbc002858d07f6 0xa843e38d668013)) (q (w 0x10b4050800100f6 0xd4381400b800a 0xefc7b389111c22 0xa0462c800b000e) (w 0x284270880c800f 0x430b8005085a 0x2400c80068017 0x203c0058f470b1a))) (q (w 0x1400880010c22 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h55 h59 h61 h76 h95 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2536394 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3925 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1000 82),Z1898,Z2788⟩,⟨⟨Z328,Z4063,Z328,Z328⟩,Z1187,Z2067,(R Z3017 u114 114)⟩,⟨Z550,Z1375,Z2250,Z3463⟩,⟨(R (R Z748 u31 31) u47 47),Z1617,(R u128 Z2478 128),Z3739⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3950,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1058,(R u98 Z1937 98),Z2859⟩,⟨⟨Z347,Z4109,Z347,Z347⟩,Z1216,(R Z2111 u97 97),Z3196⟩,⟨Z628,Z1425,(R (R Z2323 u111 111) u125 125),Z3536⟩,⟨Z787,(R u98 Z1739 98),Z2623,Z3816⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3975,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1094 18),Z1991,(R Z2908 u119 119)⟩,⟨⟨(R u1 Z408 1),Z4131,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1267,(R u98 Z2151 98),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z654,Z1481,Z2351,Z3613⟩,⟨(R u18 Z891 18),Z1792,Z2679,Z3863⟩⟩,⟨⟨⟨Z281,Z4040,Z281,Z281⟩,(R u55 Z1139 55),Z2031,Z2965⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),Z2200,Z3328⟩,⟨Z705,Z1516,Z2378,Z3651⟩,⟨Z961,(R u98 Z1839 98),Z2736,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3931 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1010 82),(R Z1904 u97 97),(R Z2805 u114 114)⟩,⟨⟨Z332,Z4069,Z332,Z332⟩,Z1196,(R Z2088 u33 33),(R (R Z3092 u59 59) u64 64)⟩,⟨Z556,(R (R Z1390 u95 95) u123 123),Z2257,Z3489⟩,⟨Z752,(R (R Z1631 u31 31) u64 64),Z2488,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3956,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1069,(R u98 Z1948 98),(R u55 Z2865 55)⟩,⟨⟨Z377,Z4113,Z377,Z377⟩,Z1224,(R Z2116 u97 97),(R (R Z3201 u61 61) u64 64)⟩,⟨Z633,(R Z1444 u76 76),(R (R Z2328 u111 111) u125 125),Z3560⟩,⟨Z797,Z1753,(R (R Z2641 u119 119) u123 123),Z3833⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3979,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4137,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,(R u98 Z2158 98),(R u128 (R u127 Z3297 127) 128)⟩,⟨Z659,(R (R Z1496 u95 95) u125 125),Z2361,Z3617⟩,⟨(R u82 Z910 82),Z1799,Z2683,Z3873⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4046,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1150 u31 31),Z2042,Z2978⟩,⟨⟨Z504,Z4167,Z504,Z504⟩,(R u82 Z1325 82),(R (R Z2219 u111 111) u123 123),Z3341⟩,⟨Z712,Z1530,Z2435,Z3684⟩,⟨(R Z966 u81 81),Z1866,(R Z2749 u119 119),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3937 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R u34 Z1916 34),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z336,Z4075,Z336,Z336⟩,Z1202,Z2094,(R u128 Z3109 128)⟩,⟨(R Z560 u76 76),Z1394,(R (R Z2297 u47 47) u61 61),Z3496⟩,⟨(R (R Z775 u95 95) u111 111),(R u128 Z1650 128),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3763⟩⟩,⟨⟨⟨Z194,Z3960,Z194,Z194⟩,(R Z1074 u81 81),(R u55 Z1964 55),(R u128 Z2896 128)⟩,⟨⟨Z398,Z4119,Z398,Z398⟩,Z1235,(R u34 Z2125 34),(R u128 Z3217 128)⟩,⟨Z645,Z1453,Z2332,Z3578⟩,⟨Z811,Z1778,(R (R Z2646 u119 119) u123 123),Z3841⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4028,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),Z2013,Z2947⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1285 u81 81),Z2170,(R u128 Z3316 128)⟩,⟨Z665,Z1501,Z2365,Z3632⟩,⟨Z935,(R u34 Z1813 34),(R Z2697 u114 114),Z3877⟩⟩,⟨⟨⟨Z308,Z4053,Z308,Z308⟩,Z1167,Z2046,Z2992⟩,⟨Z524,(R u82 Z1332 82),Z2223,Z3417⟩,⟨Z719,Z1535,(R (R Z2456 u47 47) u64 64),Z3716⟩,⟨(R u18 Z972 18),Z1881,Z2755,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1051,(R u34 Z1923 34),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z343,Z4103,Z343,Z343⟩,Z1212,Z2102,(R u128 Z3116 128)⟩,⟨Z618,Z1407,(R (R Z2302 u47 47) u61 61),Z3521⟩,⟨Z780,(R u34 Z1719 34),Z2598,Z3774⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3969,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1082 18),(R u55 Z1977 55),(R u128 Z2902 128)⟩,⟨⟨Z402,Z4124,Z402,Z402⟩,(R Z1260 u17 17),(R u34 Z2134 34),Z3223⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),Z2339,Z3593⟩,⟨(R Z826 u76 76),Z1782,Z2656,Z3858⟩⟩,⟨⟨⟨Z261,Z4034,Z261,Z261⟩,Z1130,Z2021,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),(R (R Z2193 u47 47) u59 59),Z3323⟩,⟨Z694,Z1510,Z2374,Z3639⟩,⟨Z950,(R u98 Z1829 98),(R u55 Z2704 55),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z317,Z4059,Z317,Z317⟩,(R (R Z1180 u95 95) u119 119),Z2058,Z2998⟩,⟨Z530,(R (R Z1364 u31 31) u59 59),Z2229,Z3456⟩,⟨Z723,Z1542,(R u128 Z2473 128),Z3724⟩,⟨(R u18 Z985 18),Z1888,Z2781,(R (R Z3919 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3928 u12 12) u76 76),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1007 82),(R Z1900 u97 97),Z2789⟩,⟨⟨Z329,Z4064,Z329,Z329⟩,Z1190,Z2076,Z3071⟩,⟨Z551,Z1381,Z2252,Z3465⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R u128 Z2480 128),Z3741⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3951,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1063,(R u98 Z1938 98),(R u55 Z2860 55)⟩,⟨⟨Z348,Z4110,Z348,Z348⟩,Z1217,(R Z2112 u97 97),(R (R Z3198 u61 61) u64 64)⟩,⟨Z630,Z1429,(R Z2324 u111 111),Z3546⟩,⟨Z791,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2624,Z3823⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3976,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1095 18),Z1997,Z2912⟩,⟨⟨(R u1 Z415 1),Z4132,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1268,(R u98 Z2152 98),(R u128 (R u127 Z3294 127) 128)⟩,⟨Z656,Z1490,Z2356,Z3614⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1794 u97 97),Z2680,Z3864⟩⟩,⟨⟨⟨Z287,Z4041,Z287,Z287⟩,(R u55 Z1142 55),Z2039,Z2966⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,(R u82 Z1319 82),Z2205,Z3333⟩,⟨Z706,Z1527,Z2379,Z3661⟩,⟨Z962,(R u98 Z1841 98),Z2745,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3934 u12 12) u76 76),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1011 82),(R u34 Z1906 34),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z333,Z4070,Z333,Z333⟩,Z1197,(R Z2089 u33 33),(R (R Z3093 u59 59) u64 64)⟩,⟨Z557,(R Z1391 u123 123),(R Z2271 u76 76),Z3491⟩,⟨Z761,(R u128 Z1645 128),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3957,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1070 u81 81),Z1955,(R u55 Z2866 55)⟩,⟨⟨Z386,Z4114,Z386,Z386⟩,Z1225,Z2117,(R u128 Z3214 128)⟩,⟨Z634,(R Z1445 u76 76),Z2329,Z3572⟩,⟨Z805,Z1763,(R (R Z2642 u119 119) u123 123),Z3835⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3980,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1108 82),(R (R Z2009 u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4139,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1277,(R u98 Z2160 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z660,(R (R Z1497 u95 95) u125 125),Z2362,Z3618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1800 34),(R Z2694 u114 114),Z3874⟩⟩,⟨⟨⟨Z300,Z4048,Z300,Z300⟩,Z1156,Z2043,(R Z2989 u50 50)⟩,⟨(R (R Z509 u66 66) u76 76),(R u82 Z1328 82),(R Z2220 u123 123),Z3372⟩,⟨Z713,Z1532,Z2446,Z3697⟩,⟨(R Z967 u81 81),Z1872,(R (R Z2750 u119 119) u125 125),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3938 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,(R u34 Z1917 34),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z340,Z4076,Z340,Z340⟩,Z1205,Z2096,(R u128 Z3110 128)⟩,⟨(R Z561 u76 76),Z1395,(R Z2298 u47 47),Z3498⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 Z1651 128),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3764⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3964,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1076,(R u55 Z1968 55),(R u128 Z2899 128)⟩,⟨⟨Z399,Z4120,Z399,Z399⟩,Z1248,(R u34 Z2128 34),(R u128 Z3218 128)⟩,⟨Z646,Z1464,Z2333,Z3579⟩,⟨Z812,Z1779,Z2647,Z3848⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4029,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1119 82),Z2016,Z2948⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1286 u81 81),Z2174,Z3317⟩,⟨Z666,Z1502,Z2368,Z3633⟩,⟨(R Z940 u17 17),(R u98 Z1826 98),(R Z2699 u114 114),Z3878⟩⟩,⟨⟨⟨Z309,Z4054,Z309,Z309⟩,(R Z1176 u95 95),Z2047,Z2994⟩,⟨Z525,Z1337,Z2224,Z3427⟩,⟨Z720,Z1536,(R (R Z2458 u47 47) u64 64),Z3718⟩,⟨(R u18 Z974 18),Z1882,Z2762,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3945,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1052,(R u34 Z1924 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z344,Z4104,Z344,Z344⟩,Z1213,Z2103,Z3117⟩,⟨Z620,Z1412,Z2307,Z3524⟩,⟨Z781,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u55 Z2600 55),Z3794⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3970,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R Z1980 u47 47),(R u128 Z2903 128)⟩,⟨⟨Z403,Z4127,Z403,Z403⟩,Z1262,(R u34 Z2137 34),(R Z3228 u125 125)⟩,⟨Z651,(R (R Z1473 u31 31) u61 61),Z2341,Z3594⟩,⟨(R Z828 u76 76),Z1789,Z2664,Z3859⟩⟩,⟨⟨⟨Z262,Z4035,Z262,Z262⟩,(R u55 Z1133 55),Z2025,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4159,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1302 18),(R (R Z2195 u47 47) u59 59),Z3324⟩,⟨Z695,Z1513,Z2375,Z3641⟩,⟨Z951,(R u98 Z1836 98),Z2706,Z3896⟩⟩,⟨⟨⟨Z318,Z4060,Z318,Z318⟩,(R (R Z1181 u95 95) u119 119),Z2059,Z3001⟩,⟨Z531,(R (R Z1366 u31 31) u59 59),Z2231,Z3458⟩,⟨Z724,Z1548,Z2474,Z3733⟩,⟨(R u82 Z997 82),Z1892,Z2782,(R (R Z3922 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3929 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),(R Z1901 u97 97),Z2795⟩,⟨⟨Z330,Z4067,Z330,Z330⟩,Z1191,Z2080,Z3085⟩,⟨Z554,(R Z1388 u95 95),Z2254,Z3467⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u128 Z2481 128),Z3745⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3952,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1064,(R u98 Z1942 98),(R u55 Z2862 55)⟩,⟨⟨Z353,Z4111,Z353,Z353⟩,Z1218,(R Z2114 u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨Z631,(R Z1441 u76 76),(R (R Z2325 u111 111) u125 125),Z3553⟩,⟨Z792,Z1746,Z2630,Z3824⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3977,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1100,(R (R Z2005 u111 111) u119 119),Z2922⟩,⟨⟨(R u1 Z417 1),Z4135,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1271,(R u98 Z2154 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z657,(R Z1494 u95 95),Z2357,Z3615⟩,⟨(R u82 Z906 82),(R Z1795 u97 97),Z2681,Z3866⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4044,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u55 Z1145 55),Z2040,Z2969⟩,⟨⟨(R (R Z483 u2 2) u12 12),Z4164,(R (R Z483 u2 2) u12 12),(R (R Z483 u2 2) u12 12)⟩,(R u82 Z1322 82),Z2211,Z3337⟩,⟨Z707,Z1528,Z2380,Z3670⟩,⟨Z963,Z1850,(R (R Z2747 u119 119) u125 125),Z3903⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3935 u12 12) u76 76),Z88,Z88⟩,(R u82 Z1012 82),(R u34 Z1910 34),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z334,Z4073,Z334,Z334⟩,Z1199,Z2091,(R (R Z3094 u59 59) u64 64)⟩,⟨Z558,(R (R Z1392 u95 95) u123 123),(R Z2275 u76 76),Z3493⟩,⟨(R (R Z773 u95 95) u111 111),(R u128 Z1647 128),Z2525,Z3760⟩⟩,⟨⟨⟨Z139,Z3958,Z139,Z139⟩,(R Z1071 u81 81),Z1958,(R u55 Z2869 55)⟩,⟨⟨Z395,Z4115,Z395,Z395⟩,Z1228,(R u34 Z2119 34),(R u128 Z3215 128)⟩,⟨Z637,(R Z1446 u76 76),Z2330,Z3574⟩,⟨Z806,(R Z1769 u33 33),(R Z2643 u119 119),Z3837⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4019,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4140,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,(R u98 Z2161 98),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z663,(R (R Z1499 u95 95) u125 125),Z2363,Z3619⟩,⟨Z917,(R u34 Z1810 34),(R Z2695 u114 114),Z3875⟩⟩,⟨⟨⟨Z302,Z4049,Z302,Z302⟩,Z1158,Z2044,(R Z2990 u50 50)⟩,⟨(R (R Z511 u66 66) u76 76),(R u82 Z1329 82),(R (R Z2221 u111 111) u123 123),Z3385⟩,⟨Z717,Z1533,Z2448,Z3703⟩,⟨Z970,(R Z1875 u33 33),(R (R Z2752 u119 119) u125 125),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3939 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R u34 Z1918 34),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z341,Z4077,Z341,Z341⟩,Z1210,Z2097,(R u128 Z3114 128)⟩,⟨(R Z562 u76 76),Z1399,(R (R Z2299 u47 47) u61 61),Z3505⟩,⟨Z777,(R u128 Z1652 128),Z2594,Z3765⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3965,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1077 18),(R u55 Z1970 55),(R u128 Z2900 128)⟩,⟨⟨Z400,Z4121,Z400,Z400⟩,(R Z1256 u17 17),(R u34 Z2131 34),(R u128 Z3219 128)⟩,⟨Z647,(R (R Z1469 u31 31) u61 61),Z2335,Z3589⟩,⟨Z813,Z1780,Z2652,Z3849⟩⟩,⟨⟨⟨Z244,Z4030,Z244,Z244⟩,(R u82 Z1120 82),Z2019,Z2958⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R (R Z2191 u47 47) u59 59),Z3318⟩,⟨Z669,Z1503,Z2370,Z3635⟩,⟨Z948,(R u98 Z1827 98),Z2700,Z3879⟩⟩,⟨⟨⟨Z310,Z4055,Z310,Z310⟩,(R (R Z1177 u95 95) u119 119),Z2053,Z2995⟩,⟨Z528,Z1341,Z2226,Z3451⟩,⟨Z721,Z1538,(R (R Z2459 u47 47) u64 64),Z3719⟩,⟨(R u18 Z981 18),Z1886,Z2773,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3946,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,(R u98 Z1932 98),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z345,Z4105,Z345,Z345⟩,Z1214,Z2106,(R Z3121 u123 123)⟩,⟨Z621,Z1421,Z2309,Z3525⟩,⟨Z785,(R u98 Z1735 98),(R u55 Z2601 55),Z3799⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3971,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1088 18),Z1985,Z2904⟩,⟨⟨Z405,Z4128,Z405,Z405⟩,Z1264,(R u98 Z2145 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z652,Z1478,Z2343,Z3595⟩,⟨(R Z829 u76 76),Z1790,(R Z2670 u50 50),Z3860⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4038,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1135,Z2026,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),(R (R Z2196 u47 47) u59 59),Z3325⟩,⟨Z700,Z1514,Z2376,Z3642⟩,⟨Z952,(R u98 Z1837 98),(R u55 Z2712 55),Z3897⟩⟩,⟨⟨⟨Z320,Z4061,Z320,Z320⟩,Z1182,Z2063,(R Z3015 u114 114)⟩,⟨Z532,(R (R Z1367 u31 31) u59 59),Z2235,Z3460⟩,⟨Z735,Z1552,(R u128 Z2475 128),Z3735⟩,⟨(R u82 Z998 82),Z1893,Z2783,(R (R Z3923 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3930 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),(R Z1903 u97 97),(R Z2804 u114 114)⟩,⟨⟨Z331,Z4068,Z331,Z331⟩,Z1192,(R Z2086 u33 33),Z3087⟩,⟨Z555,(R (R Z1389 u95 95) u123 123),Z2255,Z3488⟩,⟨Z751,(R (R Z1630 u31 31) u64 64),(R Z2483 u111 111),Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3955,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1065,(R u98 Z1943 98),(R u55 Z2863 55)⟩,⟨⟨Z363,Z4112,Z363,Z363⟩,Z1222,(R Z2115 u97 97),(R (R Z3200 u61 61) u64 64)⟩,⟨Z632,(R Z1443 u76 76),(R (R Z2326 u111 111) u125 125),Z3559⟩,⟨Z793,Z1751,Z2636,Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3978,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),(R Z2006 u111 111),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4136,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1273,(R u98 Z2157 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z658,(R (R Z1495 u95 95) u125 125),Z2359,Z3616⟩,⟨(R u82 Z907 82),(R Z1796 u97 97),Z2682,Z3868⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4045,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u55 Z1148 55),Z2041,Z2977⟩,⟨⟨Z491,Z4166,Z491,Z491⟩,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3339⟩,⟨Z709,Z1529,Z2381,Z3680⟩,⟨(R Z964 u81 81),Z1852,(R (R Z2748 u119 119) u125 125),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3936 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,(R u34 Z1911 34),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z335,Z4074,Z335,Z335⟩,Z1200,Z2093,(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z559 u76 76),(R (R Z1393 u95 95) u123 123),Z2276,Z3495⟩,⟨(R (R Z774 u95 95) u111 111),(R u128 Z1648 128),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3762⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3959,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R Z1072 u81 81),(R u55 Z1961 55),Z2872⟩,⟨⟨Z396,Z4118,Z396,Z396⟩,Z1234,(R u34 Z2122 34),(R u128 Z3216 128)⟩,⟨Z638,Z1447,Z2331,Z3575⟩,⟨Z807,Z1777,(R (R Z2645 u119 119) u123 123),Z3840⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4025,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),Z2011,Z2946⟩,⟨⟨(R u1 Z426 1),Z4153,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1282 u81 81),(R u98 Z2163 98),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z664,Z1500,Z2364,Z3620⟩,⟨Z934,(R u34 Z1811 34),(R Z2696 u114 114),Z3876⟩⟩,⟨⟨⟨Z305,Z4050,Z305,Z305⟩,Z1161,Z2045,(R Z2991 u50 50)⟩,⟨Z512,(R u82 Z1331 82),(R (R Z2222 u111 111) u123 123),Z3395⟩,⟨Z718,Z1534,Z2453,Z3706⟩,⟨(R u18 Z971 18),Z1880,Z2753,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3940,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1046 u17 17),(R u34 Z1922 34),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z342,Z4078,Z342,Z342⟩,Z1211,Z2100,(R u128 Z3115 128)⟩,⟨(R Z563 u76 76),Z1401,(R (R Z2300 u47 47) u61 61),Z3506⟩,⟨Z779,(R Z1653 u95 95),(R u55 Z2595 55),Z3773⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3966,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R u55 Z1974 55),Z2901⟩,⟨⟨Z401,Z4123,Z401,Z401⟩,(R Z1259 u17 17),(R u34 Z2132 34),Z3222⟩,⟨Z648,(R (R Z1470 u31 31) u61 61),Z2337,Z3591⟩,⟨Z817,Z1781,Z2655,Z3854⟩⟩,⟨⟨⟨Z249,Z4033,Z249,Z249⟩,Z1129,Z2020,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1290 18),(R Z2192 u47 47),Z3321⟩,⟨Z670,Z1504,Z2371,Z3637⟩,⟨Z949,(R u98 Z1828 98),(R u55 Z2701 55),Z3881⟩⟩,⟨⟨⟨Z315,Z4056,Z315,Z315⟩,(R (R Z1179 u95 95) u119 119),Z2056,Z2997⟩,⟨Z529,(R (R Z1363 u31 31) u59 59),Z2228,Z3452⟩,⟨Z722,Z1540,(R (R Z2460 u47 47) u64 64),Z3722⟩,⟨(R u18 Z983 18),Z1887,(R Z2776 u50 50),(R (R Z3918 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3949,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1057,(R u98 Z1936 98),(R u55 Z2829 55)⟩,⟨⟨Z346,Z4108,Z346,Z346⟩,Z1215,Z2109,Z3177⟩,⟨Z622,Z1424,Z2320,Z3531⟩,⟨Z786,(R u98 Z1736 98),(R u55 Z2606 55),Z3813⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3972,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),Z1988,(R u128 Z2905 128)⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,Z1265,(R u98 Z2148 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z653,Z1479,Z2345,Z3596⟩,⟨(R u18 Z890 18),Z1791,Z2678,Z3861⟩⟩,⟨⟨⟨Z276,Z4039,Z276,Z276⟩,(R u55 Z1136 55),Z2029,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4161,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1306 18),Z2198,Z3327⟩,⟨Z701,Z1515,Z2377,Z3644⟩,⟨Z960,(R u98 Z1838 98),Z2733,Z3900⟩⟩,⟨⟨⟨Z323,Z4062,Z323,Z323⟩,Z1184,Z2064,(R Z3016 u114 114)⟩,⟨(R Z536 u12 12),Z1370,Z2240,Z3462⟩,⟨(R (R Z747 u31 31) u47 47),Z1606,(R u128 Z2477 128),Z3737⟩,⟨(R u82 Z999 82),Z1894,Z2787,(R (R Z3924 u12 12) u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
