import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2576960 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 117657408552976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357598865) (lf 12953559217) (lf 128108608413863)) (node (node (lf 112710479126669) (lf 136350046027806) (lf 112710479126669) (lf 112710479126669)) (lf 12416589993) (lf 129207314768011) (lf 66528306159669)) (node (node (lf 47830836371463) (lf 12482797626) (lf 47830836371463) (lf 47830836371463)) (lf 106114751733905) (lf 5704933397) (lf 3375385)) (node (node (lf 981886983952629915) (lf 15033213024) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279021593) (lf 120960977617098) (lf 3359063))) (node (node (node (lf 10134560903) (lf 105563317338136) (lf 10134560903) (lf 10134560903)) (lf 8265006124671490523280) (lf 696397) (lf 130307900334283)) (node (node (lf 711647915559436422) (lf 14631067738) (lf 711647915559436422) (lf 711647915559436422)) (lf 129204361715851) (lf 13758980237) (lf 1693419988130267224)) (node (node (lf 963870386419851398) (lf 119859653066816) (lf 963870386419851398) (lf 963870386419851398)) (lf 1089971177462849698) (lf 9003002018649834406036) (lf 3195173)) (node (node (lf 121506572181645) (lf 16643981413) (lf 121506572181645) (lf 121506572181645)) (lf 1414163272303001642) (lf 123709890977997) (lf 3514795))) (node (node (node (lf 110511187370119) (lf 11678220316) (lf 110511187370119) (lf 110511187370119)) (lf 1417385) (lf 127007083520135) (lf 139104127639757)) (node (node (lf 7674566190327676371080) (lf 12215238710) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218155) (lf 6510223437) (lf 16980549853)) (node (node (lf 119309428007061) (lf 1876163) (lf 119309428007061) (lf 119309428007061)) (lf 16443187381) (lf 53332287348821) (lf 3408183)) (node (node (lf 87421577519247) (lf 136355683172466) (lf 87421577519247) (lf 87421577519247)) (lf 35738222026781) (lf 9298167940976408625308) (lf 3391859))) (node (node (node (lf 10403045515) (lf 138548935098396) (lf 10403045515) (lf 10403045515)) (lf 127005875364007) (lf 15638012103) (lf 64329148424243)) (node (node (lf 10182981059645553156114) (lf 102266795671606) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 96218677297294) (lf 63228026216531) (lf 3162371)) (node (node (lf 32437673615371) (lf 15369683030) (lf 32437673615371) (lf 32437673615371)) (lf 101167352135830) (lf 136904298930391) (lf 3522881)) (node (lf 53328528793617) (lf 106115557138589) (lf 1859683) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 15436218384) (lf 1335435) (lf 1335435)) (lf 123705863954577) (lf 12953460897) (lf 1044962122311188646)) (node (node (lf 1171471) (lf 12214255651) (lf 1171471) (lf 1171471)) (lf 15637749897) (lf 1053962173196812426) (lf 112434676543674628493180980)) (node (node (lf 100615985504407) (lf 123157785346106) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827363070096) (lf 6241820693) (lf 3244315)) (node (node (lf 85837127663781805736280084) (lf 16107962464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719529) (lf 1810525) (lf 3539287))) (node (node (node (lf 11208351879) (lf 119856968712216) (lf 11208351879) (lf 11208351879)) (lf 417827) (lf 1745091) (lf 129758144512202)) (node (node (lf 82209907429036952849072140) (lf 1884195) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8633913991695749628042) (lf 15906611405) (lf 16712114409)) (node (node (lf 48932092911641) (lf 15436611648) (lf 48932092911641) (lf 48932092911641)) (lf 3825639475) (lf 1540279456911474710) (lf 3326245)) (node (node (lf 8117414157133615939732) (lf 1917158) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414162721943142426) (lf 139103053766861) (lf 3309923))) (node (node (node (lf 900812294115631238) (lf 10469531676) (lf 900812294115631238) (lf 900812294115631238)) (lf 1876141) (lf 1646665) (lf 9298240007368016167084)) (node (node (lf 7674638256168252833928) (lf 1597614) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 132505178579089) (lf 1139544861982818492)) (node (node (lf 7969714099905612644488) (lf 1917123) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9002857885867424759956) (lf 53332287348761) (lf 3359035)) (node (lf 87971601793166) (lf 68723839311925) (lf 53332287299617) (lf 3309941))) (node (node (node (lf 13624369291) (lf 102265185058846) (lf 13624369291) (lf 13624369291)) (lf 8486322021408760414342) (lf 14027399305) (lf 1666395090623021106)) (node (node (lf 116560313385109) (lf 117659958689846) (lf 116560313385109) (lf 116560313385109)) (lf 1369121227708629008) (lf 102158438020455122562727954) (lf 3326211)) (node (node (lf 87421711769739) (lf 133055269191766) (lf 87421711769739) (lf 87421711769739)) (lf 35737953558581) (lf 136903762043033) (lf 3227973)) (node (lf 53328528777241) (lf 139100905906333) (lf 8929260084949279064226) (lf 3383707)))) (node (node (node (node (lf 1006706695) (lf 136349106503696) (lf 1006706695) (lf 1006706695)) (lf 106113677893777) (lf 614467) (lf 1621353596925313064)) (node (node (lf 2080497671) (lf 12885426211) (lf 2080497671) (lf 2080497671)) (lf 102816082665643) (lf 5436448781) (lf 139104664576181)) (node (node (lf 118209782161559) (lf 15704997946) (lf 118209782161559) (lf 118209782161559)) (lf 92484965266054652776169490) (lf 16443416787) (lf 3522845)) (node (node (lf 86322065875085) (lf 1884261) (lf 86322065875085) (lf 86322065875085)) (lf 136901614297257) (lf 53332555816989) (lf 3490139))) (node (node (node (lf 13356032135) (lf 15704719384) (lf 13356032135) (lf 13356032135)) (lf 1466531) (lf 1745101) (lf 1062978719843958954)) (node (node (lf 97316511015049) (lf 1966115) (lf 97316511015049) (lf 97316511015049)) (lf 7315234859) (lf 663627) (lf 1121530463204868280)) (node (node (lf 84122774184073) (lf 136352327729216) (lf 84122774184073) (lf 84122774184073)) (lf 7852204085) (lf 119311441748119) (lf 3309867)) (node (node (lf 1302559) (lf 16913318012) (lf 1302559) (lf 1302559)) (lf 102816351084699) (lf 123709890863261) (lf 3309929))) (node (node (node (lf 1006739467) (lf 123155772080156) (lf 1006739467) (lf 1006739467)) (lf 1324080283297005574) (lf 5973352521) (lf 132507057856689)) (node (node (lf 5570207763) (lf 1425509) (lf 5570207763) (lf 5570207763)) (lf 97318524510375) (lf 1080987069898653896) (lf 2072769)) (node (node (lf 7969822190145161560200) (lf 16241942642) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396146674501730326) (lf 66526426865689) (lf 3506491)) (node (lf 18144022470681) (lf 106115557187757) (lf 1585320401054597152) (lf 3424633))) (node (node (node (lf 42332338626571) (lf 117658348077086) (lf 42332338626571) (lf 42332338626571)) (lf 7046832169) (lf 8560262142083443769480) (lf 133605898215603)) (node (node (lf 30238650343447) (lf 15369420854) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 133605361377491) (lf 3547567)) (node (node (lf 120407060603019) (lf 14630559834) (lf 120407060603019) (lf 120407060603019)) (lf 66524816023607) (lf 9150593986187708924056) (lf 3391821)) (node (lf 35736342700049) (lf 1581121) (lf 893029) (lf 9663963152)))) (node (node (node (node (lf 2617368583) (lf 10939990040) (lf 2617368583) (lf 2617368583)) (lf 7084274890716363292816) (lf 1663171) (lf 136904835915977)) (node (node (lf 96216999387271) (lf 1597603) (lf 96216999387271) (lf 96216999387271)) (lf 129205167038635) (lf 100344827939109294114947084) (lf 9150688575524852891828)) (node (node (lf 118209782145159) (lf 138550948364346) (lf 118209782145159) (lf 118209782145159)) (lf 133602945179827) (lf 14564368533) (lf 3473695)) (node (node (lf 103914654638221) (lf 1966181) (lf 103914654638221) (lf 103914654638221)) (lf 136902151184537) (lf 68725987057741) (lf 3375457))) (node (node (node (lf 9740205152083120300038) (lf 138548666662936) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 10773348927599370633250) (lf 5839069255) (lf 1639370194458083372)) (node (node (lf 97317584773257) (lf 16643981347) (lf 97317584773257) (lf 97317584773257)) (lf 7315365933) (lf 614415) (lf 1711436585663037500)) (node (node (lf 119307280507017) (lf 14630469699) (lf 119307280507017) (lf 119307280507017)) (lf 12148170901) (lf 118761685926038) (lf 3277107)) (node (node (lf 1288047087694561294) (lf 16913350780) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 102816283967642) (lf 9298167940976811344076) (lf 3342701))) (node (node (node (lf 9597722763) (lf 15704752156) (lf 9597722763) (lf 9597722763)) (lf 100616656707719) (lf 5973286921) (lf 16175145137)) (node (node (lf 3422773267) (lf 1966254) (lf 3422773267) (lf 3422773267)) (lf 96768768688294) (lf 1080987069898621072) (lf 1974497)) (node (node (lf 50029859676187) (lf 16913031292) (lf 50029859676187) (lf 50029859676187)) (lf 101717107859607) (lf 123709622509781) (lf 3408193)) (node (lf 18144022437905) (lf 139100906021045) (lf 15101304993) (lf 3187075))) (node (node (node (lf 95117487743115) (lf 15436333086) (lf 95117487743115) (lf 95117487743115)) (lf 11879653543) (lf 6107521035) (lf 133605831098546)) (node (node (lf 30238650327059) (lf 133053121708086) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607919) (lf 1744981) (lf 3457297)) (node (node (lf 120409073901723) (lf 16107913306) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023605) (lf 1558296054712582170) (lf 3162451)) (node (lf 88521357631641) (lf 1441187618913386528) (lf 1941733) (lf 102264245534736))))) (node (node (node (node (node (lf 1138823) (lf 119856431841296) (lf 1138823) (lf 1138823)) (lf 106113677910169) (lf 12953559201) (lf 127008828350631)) (node (node (lf 112711552966797) (lf 138549069316126) (lf 112711552966797) (lf 112711552966797)) (lf 11879653513) (lf 1053962173263995074) (lf 68727597867093)) (node (node (lf 47832447049751) (lf 13087752250) (lf 47832447049751) (lf 47832447049751)) (lf 132503030800529) (lf 6241853525) (lf 3424537)) (node (node (lf 981886983818403978) (lf 15369764960) (lf 981886983818403978) (lf 981886983818403978)) (lf 106115288719541) (lf 120960977617050) (lf 3408215))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 11208302727) (lf 11208302727)) (lf 1335331) (lf 11953940565911115726914) (lf 130307900334251)) (node (node (lf 783705509597364358) (lf 15033172003) (lf 783705509597364358) (lf 783705509597364358)) (lf 129205167022219) (lf 14832771277) (lf 1693419988130267192)) (node (node (lf 1253401) (lf 123158187999296) (lf 1253401) (lf 1253401)) (lf 1089973376486105250) (lf 1761367) (lf 3227941)) (node (node (lf 121508719730837) (lf 16644874360) (lf 121508719730837) (lf 121508719730837)) (lf 1414163272303001626) (lf 139103322218715) (lf 3539297))) (node (node (node (lf 92919001391241) (lf 100066027552796) (lf 92919001391241) (lf 92919001391241)) (lf 1482921) (lf 127008023044231) (lf 139104127639725)) (node (node (lf 7674638247921714299016) (lf 12483674170) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 6510223433) (lf 16980549821)) (node (node (lf 119307817394313) (lf 1884227) (lf 119307817394313) (lf 119307817394313)) (lf 12685058197) (lf 66526426882133) (lf 3424567)) (node (node (lf 720663361889681550) (lf 138554706460786) (lf 720663361889681550) (lf 720663361889681550)) (lf 68723839311931) (lf 1843297) (lf 3424627))) (node (node (node (lf 11476787339) (lf 10940039198) (lf 11476787339) (lf 11476787339)) (lf 127005338427527) (lf 13490512009) (lf 1666395641519816786)) (node (node (lf 99516339658901) (lf 105565330604086) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 50033618214931) (lf 3187075)) (node (node (lf 50029859659787) (lf 15436791894) (lf 50029859659787) (lf 50029859659787)) (lf 101167352037526) (lf 123709622509721) (lf 3547567)) (node (lf 53330676293663) (lf 106115557073053) (lf 1594329250314862626) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 15704653840) (lf 1597579) (lf 1597579)) (lf 88521223381137) (lf 869298094524989600) (lf 127558852591782)) (node (node (lf 17043571204103) (lf 12215148598) (lf 17043571204103) (lf 17043571204103)) (lf 8560118009301034123400) (lf 1679437) (lf 136905641320661)) (node (node (lf 118208171548823) (lf 12483076154) (lf 118208171548823) (lf 118208171548823)) (lf 1466419) (lf 7852433429) (lf 3375389)) (node (node (lf 85837127663781805736280076) (lf 133055940280416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115288719513) (lf 53332555817045) (lf 3359067))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (lf 811043) (lf 1679561) (lf 129758144512170)) (node (node (lf 82209907429036952849072136) (lf 1884323) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1417261) (lf 14832738445) (lf 16712016089)) (node (node (lf 84628054144109948558278664) (lf 15705047104) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 7852171315) (lf 1540279456911376406) (lf 3162407)) (node (node (lf 8117414157133615939724) (lf 1966310) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399648939) (lf 121510733389981) (lf 3342691))) (node (node (node (lf 900812294652502150) (lf 13087506460) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876149) (lf 5436416071) (lf 9298226494919463764140)) (node (node (lf 1543675923) (lf 14362722390) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 123709085524113) (lf 2072825)) (node (node (lf 7969822190145161576596) (lf 1966147) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 66526426882121) (lf 3391803)) (node (lf 87971601760398) (lf 68723839311917) (lf 1585320401323098192) (lf 3252619))) (node (node (node (lf 13624500363) (lf 105563719991326) (lf 13624500363) (lf 13624500363)) (lf 1384489) (lf 15638143177) (lf 134706483716307)) (node (node (lf 116560313417877) (lf 119858981978166) (lf 116560313417877) (lf 116560313417877)) (lf 106114751783085) (lf 120410953392339) (lf 3350935)) (node (node (lf 102815008792731) (lf 136353804124246) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136309) (lf 123709622493337) (lf 3260741)) (node (lf 35736342732817) (lf 7084401006900703232156) (lf 8929278099347788546210) (lf 83572547584016)))) (node (node (node (node (lf 1543577607) (lf 138548129792016) (lf 1543577607) (lf 1543577607)) (lf 123705863938193) (lf 680003) (lf 136905372803303)) (node (node (lf 87420906365067) (lf 12886237248) (lf 87420906365067) (lf 87420906365067)) (lf 96218878664843) (lf 7315628109) (lf 134706483601589)) (node (node (lf 100615985488007) (lf 16107651130) (lf 100615985488007) (lf 100615985488007)) (lf 92487031301390908245950482) (lf 14295916693) (lf 3359007)) (node (node (lf 103914386186389) (lf 1884389) (lf 103914386186389) (lf 103914386186389)) (lf 136901614297241) (lf 68725718605901) (lf 3539291))) (node (node (node (lf 7305658333200028598407) (lf 16107372568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1859747) (lf 1876173) (lf 129207784521898)) (node (node (lf 114908697059465) (lf 1966243) (lf 114908697059465) (lf 114908697059465)) (lf 3288702989) (lf 663623) (lf 2072701)) (node (node (lf 101715094462613) (lf 138551351017536) (lf 101715094462613) (lf 101715094462613)) (lf 7852171285) (lf 119311441649815) (lf 3211569)) (node (node (lf 17044242358287) (lf 1966314) (lf 17044242358287) (lf 17044242358287)) (lf 103366643826858) (lf 139103322218653) (lf 3342697))) (node (node (node (lf 1812062219) (lf 10469810204) (lf 1812062219) (lf 1812062219)) (lf 100617059377319) (lf 7047094345) (lf 16175177937)) (node (node (lf 1812127763) (lf 1876142) (lf 1812127763) (lf 1812127763)) (lf 97318524477583) (lf 1008921229187940496) (lf 2040049)) (node (node (lf 1269787) (lf 16643981379) (lf 1269787) (lf 1269787)) (lf 1396146124410372118) (lf 66526963769417) (lf 3522875)) (node (lf 18144022470673) (lf 106115557187741) (lf 12986944727638820388896) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 119857371365406) (lf 24740957921293) (lf 24740957921293)) (lf 3825541129) (lf 1663051) (lf 134156727894226)) (node (node (lf 47830836387863) (lf 15436529718) (lf 47830836387863) (lf 47830836387863)) (lf 97318524493969) (lf 981902380739748034) (lf 3383707)) (node (node (lf 120409073885339) (lf 15369715802) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 1794139) (lf 3359055)) (node (lf 53328528744465) (lf 35738222010417) (lf 958565) (lf 10939924496)))) (node (node (node (node (lf 2617434119) (lf 11678187544) (lf 2617434119) (lf 2617434119)) (lf 8265006124671624773784) (lf 1728707) (lf 136904835915945)) (node (node (lf 96217938927759) (lf 14362001443) (lf 96217938927759) (lf 96217938927759)) (lf 129204227498123) (lf 14027432139) (lf 9298276040562678857908)) (node (node (lf 819742003801809030) (lf 12885450816) (lf 819742003801809030) (lf 819742003801809030)) (lf 133603213615283) (lf 16443482325) (lf 3490079)) (node (node (lf 121506840682637) (lf 1966309) (lf 121506840682637) (lf 121506840682637)) (lf 9150449853405433594024) (lf 68725987057693) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 86871887822876) (lf 84122371432583) (lf 84122371432583)) (lf 1384611) (lf 4899528711) (lf 139104396091627)) (node (node (lf 114910844559497) (lf 16644333688) (lf 114910844559497) (lf 114910844559497)) (lf 7315234829) (lf 581647) (lf 1711436585662906428)) (node (node (lf 119309428007063) (lf 14631329882) (lf 119309428007063) (lf 119309428007063)) (lf 16443154611) (lf 118761685827734) (lf 3309875)) (node (node (lf 1288046537603203086) (lf 16242311282) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1548349) (lf 9298167940976811344028) (lf 3285391))) (node (node (node (lf 10403029131) (lf 16107405340) (lf 10403029131) (lf 10403029131)) (lf 127005875314855) (lf 7047028745) (lf 16174948529)) (node (node (lf 5570256915) (lf 16241770610) (lf 5570256915) (lf 5570256915)) (lf 792729753094504590) (lf 1728595) (lf 1974465)) (node (node (lf 50031738724379) (lf 119861129461846) (lf 50031738724379) (lf 50031738724379)) (lf 100617327796375) (lf 136903762043093) (lf 3440961)) (node (lf 35736342749209) (lf 103916399599773) (lf 15101272273) (lf 3219847))) (node (node (node (lf 95118293049483) (lf 15704768542) (lf 95118293049483) (lf 95118293049483)) (lf 12416524455) (lf 129207314784459) (lf 2007157)) (node (node (lf 47830836371475) (lf 136351656640566) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849681) (lf 5973385299) (lf 3522833)) (node (node (lf 120409073868939) (lf 133055537627226) (lf 120409073868939) (lf 120409073868939)) (lf 35737953443865) (lf 1558295504352788506) (lf 3277139)) (node (lf 88521357631633) (lf 1441187618644951072) (lf 2007269) (lf 105562780467216))))) (node (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (lf 123705863954585) (lf 12953526449) (lf 127558852821190)) (node (node (lf 774704907479523466) (lf 1425443) (lf 774704907479523466) (lf 774704907479523466)) (lf 15637815465) (lf 981896882577490058) (lf 68727597867061)) (node (node (lf 47832446984199) (lf 117660227125306) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607889) (lf 7852466261) (lf 3490073)) (node (node (lf 981886983952621706) (lf 15436873824) (lf 981886983952621706) (lf 981886983952621706)) (lf 101717107974297) (lf 120960977551514) (lf 3424599))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (lf 319523) (lf 1646787) (lf 130307900137643)) (node (node (lf 783713206178758790) (lf 15033720928) (lf 783713206178758790) (lf 783713206178758790)) (lf 6862972516324592599178) (lf 15906513101) (lf 1693419988130136120)) (node (node (lf 48929945346057) (lf 12885729344) (lf 48929945346057) (lf 48929945346057)) (lf 1089973376620322978) (lf 48934106587159) (lf 3260709)) (node (node (lf 6936696433977169445004) (lf 16912449637) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1414163272302936090) (lf 123709890977949) (lf 3162467))) (node (node (node (lf 110511187435657) (lf 102265050841116) (lf 110511187435657) (lf 110511187435657)) (lf 1876137) (lf 963880284776317062) (lf 130307900154029)) (node (node (lf 7674638256168252850316) (lf 12886327360) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686285) (lf 6510223377) (lf 16980484317)) (node (node (lf 119309428007049) (lf 1884355) (lf 119309428007049) (lf 119309428007049)) (lf 16443220149) (lf 53332287348809) (lf 3506487)) (node (node (lf 720663361889681550) (lf 138555109113976) (lf 720663361889681550) (lf 720663361889681550)) (lf 68723570860077) (lf 53332555800609) (lf 3506547))) (node (node (node (lf 13624270987) (lf 11678236702) (lf 13624270987) (lf 13624270987)) (lf 127005875298439) (lf 14564335817) (lf 1666395641519816754)) (node (node (lf 117108525703317) (lf 12214362166) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605713) (lf 63228026183699) (lf 3227907)) (node (node (lf 50031738740763) (lf 15705227350) (lf 50031738740763) (lf 50031738740763)) (lf 100617260679318) (lf 136903762043081) (lf 3178821)) (node (lf 18143888220177) (lf 139101174472861) (lf 133606435250403) (lf 3506557)))) (node (node (node (node (lf 106663500660870) (lf 16107307024) (lf 106663500660870) (lf 106663500660870)) (lf 106113677893785) (lf 1597507) (lf 127008761233574)) (node (node (lf 2080514063) (lf 12482723875) (lf 2080514063) (lf 2080514063)) (lf 1400875) (lf 6241787981) (lf 136905641320629)) (node (node (lf 100615582834823) (lf 15369453626) (lf 100615582834823) (lf 100615582834823)) (lf 63225878470707) (lf 14564368595) (lf 3391773)) (node (node (lf 103914654638235) (lf 136354475212896) (lf 103914654638235) (lf 103914654638235)) (lf 136902151184567) (lf 53332555817037) (lf 3391835))) (node (node (node (lf 11208417415) (lf 15369175064) (lf 11208417415) (lf 11208417415)) (lf 1368227) (lf 1745097) (lf 1062978719843958954)) (node (node (lf 82209907429036952849055752) (lf 1916963) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288703019) (lf 15906480269) (lf 16712016057)) (node (node (lf 84628054252200188107210772) (lf 16107700288) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 4094107701) (lf 1540278906820018198) (lf 3309863)) (node (node (lf 8117414155484147122316) (lf 16242229362) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399648923) (lf 139103053766813) (lf 3211625))) (node (node (node (lf 900812294652559497) (lf 117658213859356) (lf 900812294652559497) (lf 900812294652559497)) (lf 1026919682631073954) (lf 7047028807) (lf 9298240007367613317292)) (node (node (lf 1812111379) (lf 14631157850) (lf 1812111379) (lf 1812111379)) (lf 15906218125) (lf 132505178546321) (lf 2072817)) (node (node (lf 7969822186296669536392) (lf 1966275) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146674501828646) (lf 66526426882073) (lf 3440955)) (node (lf 87421510402190) (lf 68723839311901) (lf 1585320401323098144) (lf 3375481))) (node (node (node (lf 7453250302387237781643) (lf 10603749406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288670247) (lf 14564270217) (lf 134706483716275)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 97318524526737) (lf 133605092925651) (lf 3449251)) (node (node (lf 120407194837147) (lf 138552827412566) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558569) (lf 123709622395033) (lf 3293509)) (node (lf 53328528777233) (lf 9298023808194401697964) (lf 827491) (lf 85771570872336)))) (node (node (node (node (lf 2617319431) (lf 85772107743256) (lf 2617319431) (lf 2617319431)) (lf 106113677861009) (lf 811075) (lf 132506789404873)) (node (node (lf 96216999387275) (lf 1597475) (lf 96216999387275) (lf 96216999387275)) (lf 129204361732267) (lf 6241755149) (lf 136905641074869)) (node (node (lf 118208171532423) (lf 133053390143546) (lf 118208171532423) (lf 118208171532423)) (lf 92487031319405306755432466) (lf 14832836821) (lf 3408159)) (node (node (lf 121506572230805) (lf 1917029) (lf 121506572230805) (lf 121506572230805)) (lf 106115288703129) (lf 68725718605853) (lf 3244381))) (node (node (node (lf 22541666230281) (lf 133051108442136) (lf 22541666230281) (lf 22541666230281)) (lf 368675) (lf 1026937276964864194) (lf 1941613)) (node (node (lf 97316510998665) (lf 16241279011) (lf 97316510998665) (lf 97316510998665)) (lf 7315267629) (lf 663567) (lf 68727329235005)) (node (node (lf 119307280507029) (lf 14362001475) (lf 119307280507029) (lf 119307280507029)) (lf 12416622771) (lf 118211661586583) (lf 3244337)) (node (node (lf 1288047087694594070) (lf 16242262130) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 103366643826842) (lf 139103053717661) (lf 3244397))) (node (node (node (lf 2885902347) (lf 15369207836) (lf 2885902347) (lf 2885902347)) (lf 96218610196615) (lf 5436416009) (lf 16175177905)) (node (node (lf 3422740499) (lf 1884334) (lf 3422740499) (lf 3422740499)) (lf 96218744414351) (lf 1080978823225868432) (lf 2040033)) (node (node (lf 17044376608779) (lf 16644595832) (lf 17044376608779) (lf 17044376608779)) (lf 101717107957927) (lf 66526963769369) (lf 3350935)) (node (lf 35736342749213) (lf 139101174472891) (lf 15101305049) (lf 3506553))) (node (node (node (lf 9887797121271134789642) (lf 123155906297886) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7046897705) (lf 6107537483) (lf 134156727894194)) (node (node (lf 30238247673863) (lf 15704965174) (lf 30238247673863) (lf 30238247673863)) (lf 132503030849705) (lf 1089988771796639938) (lf 3211529)) (node (node (lf 102815008776331) (lf 15436824666) (lf 102815008776331) (lf 102815008776331)) (lf 66524279136281) (lf 1558296054712647754) (lf 3457359)) (node (lf 53330676293657) (lf 1441187618913452080) (lf 1876195) (lf 11678122000)))) (node (node (node (node (lf 4765048839) (lf 100065759117336) (lf 4765048839) (lf 4765048839)) (lf 8265006124671624773776) (lf 1859779) (lf 8855486620552901755048)) (node (node (lf 96217938911371) (lf 14362632278) (lf 96217938911371) (lf 96217938911371)) (lf 102816082649227) (lf 14832738507) (lf 2039929)) (node (node (lf 963857191877664902) (lf 13087801408) (lf 963857191877664902) (lf 963857191877664902)) (lf 133603213631667) (lf 14832803989) (lf 3522847)) (node (node (lf 121508719763613) (lf 16241279077) (lf 121508719763613) (lf 121508719763613)) (lf 9150449853405299277976) (lf 105180088500219139439820828) (lf 3440993))) (node (node (node (lf 92918464454791) (lf 10469269532) (lf 92918464454791) (lf 92918464454791)) (lf 1417379) (lf 127008023060679) (lf 132507057873101)) (node (node (lf 114910844690577) (lf 16912449571) (lf 114910844690577) (lf 114910844690577)) (lf 11879686315) (lf 1504246260973486094) (lf 1711436585126035516)) (node (node (lf 101715094446217) (lf 15033172035) (lf 101715094446217) (lf 101715094446217)) (lf 12685090997) (lf 118211594469526) (lf 3326259)) (node (node (lf 88521357615255) (lf 16644964472) (lf 88521357615255) (lf 88521357615255)) (lf 35738222026805) (lf 9298167940976811278492) (lf 3482023))) (node (node (node (lf 11476770955) (lf 133051376877596) (lf 11476770955) (lf 11476770955)) (lf 127004935774343) (lf 14027399367) (lf 1085497268139327664)) (node (node (lf 5570453523) (lf 16644423800) (lf 5570453523) (lf 5570453523)) (lf 96768768688270) (lf 50033618231379) (lf 1843393)) (node (node (lf 32437673615379) (lf 123159664394326) (lf 32437673615379) (lf 32437673615379)) (lf 828762948696850582) (lf 119311441764505) (lf 3473729)) (node (lf 53328528793625) (lf 139100906021037) (lf 15101272225) (lf 3375485))) (node (node (node (lf 112710479093899) (lf 16107421726) (lf 112710479093899) (lf 112710479093899)) (lf 11342766217) (lf 120410282221707) (lf 68727597867123)) (node (node (lf 47832446984211) (lf 138550679928886) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766673) (lf 6241820755) (lf 3178773)) (node (node (lf 837756402579759242) (lf 136354072559706) (lf 837756402579759242) (lf 837756402579759242)) (lf 66524816023593) (lf 121510733439179) (lf 3293523)) (node (lf 106113677910173) (lf 11806208974138999439392) (lf 128108608643271) (lf 9664225296))))) (node (node (node (node (node (lf 1597575) (lf 9664503824) (lf 1597575) (lf 1597575)) (lf 106113677910161) (lf 12953526433) (lf 127558852821158)) (node (node (lf 918828891648401546) (lf 1425571) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637881001) (lf 1053954476615417994) (lf 112434528969722038816768052)) (node (node (lf 87421443301511) (lf 119859250413626) (lf 87421443301511) (lf 87421443301511)) (lf 8855301943827497320616) (lf 5973385237) (lf 3522841)) (node (node (lf 1286173) (lf 15705309280) (lf 1286173) (lf 1286173)) (lf 136901614297269) (lf 120410617757850) (lf 3490135))) (node (node (node (lf 10134610055) (lf 117657945423896) (lf 10134610055) (lf 10134610055)) (lf 352291) (lf 1679555) (lf 129207851638955)) (node (node (lf 1187857) (lf 1876131) (lf 1187857) (lf 1187857)) (lf 8633913990596238000266) (lf 14027432077) (lf 1693419987324829752)) (node (node (lf 48932092846101) (lf 15369502784) (lf 48932092846101) (lf 48932092846101)) (lf 1482805) (lf 1540279456911474758) (lf 3309861)) (node (node (lf 8117288054694580748428) (lf 16913309820) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11584825526706189451290) (lf 121510733455517) (lf 3228003))) (node (node (node (lf 110512261243017) (lf 105563585773596) (lf 110512261243017) (lf 110512261243017)) (lf 1482925) (lf 1035937878814244998) (lf 9298240007368016167116)) (node (node (lf 7674638256168252850312) (lf 1425475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 123709085556881) (lf 16980484285)) (node (node (lf 6789122479188201341064) (lf 1916995) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443154581) (lf 66526963769431) (lf 3522871)) (node (lf 87971601793174) (lf 68723570860061) (lf 53332555735073) (lf 3539315))) (node (node (node (lf 11476885643) (lf 100066161770526) (lf 11476885643) (lf 11476885643)) (lf 6715398561535624495238) (lf 15638077641) (lf 1666395641519685682)) (node (node (lf 117110136348821) (lf 13087719478) (lf 117110136348821) (lf 117110136348821)) (lf 35737416572945) (lf 102157552558725185994768402) (lf 3293443)) (node (node (lf 85232590957988797898440714) (lf 16107880534) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1515577) (lf 119311441666201) (lf 3195205)) (node (lf 35736342732825) (lf 139100905971869) (lf 8634112179769926238370) (lf 3539325)))) (node (node (node (node (lf 1105927) (lf 133050571571216) (lf 1105927) (lf 1105927)) (lf 123705863938201) (lf 581699) (lf 1908841)) (node (node (lf 2080497675) (lf 12483584058) (lf 2080497675) (lf 2080497675)) (lf 1342096881098178570) (lf 7315529805) (lf 139104664576213)) (node (node (lf 118207768879239) (lf 15436562490) (lf 118207768879239) (lf 118207768879239)) (lf 63225610002451) (lf 14832804051) (lf 3490077)) (node (node (lf 121506840682651) (lf 138553498501216) (lf 121506840682651) (lf 121506840682651)) (lf 101717107875993) (lf 68725987057755) (lf 3440987))) (node (node (node (lf 13355901063) (lf 15436283928) (lf 13355901063) (lf 13355901063)) (lf 1400995) (lf 1876169) (lf 129758144315562)) (node (node (lf 79724190736521) (lf 1917091) (lf 79724190736521) (lf 79724190736521)) (lf 3020251149) (lf 8707854109071898132620) (lf 136904835801273)) (node (node (lf 84628054252200188107210760) (lf 133053792796736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825639445) (lf 119311441748167) (lf 3244331)) (node (node (lf 8117414157133615890572) (lf 16644882552) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399583387) (lf 123709890928797) (lf 3228009))) (node (node (node (lf 1138699) (lf 119857237147676) (lf 1138699) (lf 1138699)) (lf 1368103) (lf 4899528713) (lf 16175177961)) (node (node (lf 3422724115) (lf 15033811040) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488486540) (lf 132506252353681) (lf 2072801)) (node (node (lf 7969822190145161576584) (lf 16241279043) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396146674501828630) (lf 66526963769429) (lf 3473723)) (node (lf 1318945) (lf 106115557187765) (lf 1585320401323032608) (lf 3408249))) (node (node (node (lf 15944059559947) (lf 13087522846) (lf 15944059559947) (lf 15944059559947)) (lf 3825606697) (lf 15638012041) (lf 134706483585203)) (node (node (lf 17044108140563) (lf 12214640694) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849709) (lf 133605361361107) (lf 3514795)) (node (node (lf 102814874558603) (lf 123159932829786) (lf 102814874558603) (lf 102814874558603)) (lf 35737953558553) (lf 9150593986187843240136) (lf 3342661)) (node (lf 53330676293661) (lf 9298023808193998979228) (lf 860261) (lf 86871082516496)))) (node (node (node (node (lf 1543626759) (lf 86871619387416) (lf 1543626759) (lf 1543626759)) (lf 123705863905425) (lf 1630403) (lf 132506789404841)) (node (node (lf 87420906365063) (lf 1335363) (lf 87420906365063) (lf 87420906365063)) (lf 102815948431499) (lf 7315496973) (lf 9298276040563618513108)) (node (node (lf 118209782210711) (lf 136351925076026) (lf 118209782210711) (lf 118209782210711)) (lf 102816619602099) (lf 16443449557) (lf 3440927)) (node (node (lf 121508719730843) (lf 1917157) (lf 121508719730843) (lf 121508719730843)) (lf 106115288604825) (lf 68725987057749) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 136349643374616) (lf 40133852274697) (lf 40133852274697)) (lf 368681) (lf 1630279) (lf 68726792233005)) (node (node (lf 114910844559501) (lf 16241680498) (lf 114910844559501) (lf 114910844559501)) (lf 4094009357) (lf 614471) (lf 1711436585663037532)) (node (node (lf 101715094462601) (lf 14362894422) (lf 101715094462601) (lf 101715094462601)) (lf 12685058227) (lf 118761685926086) (lf 3162419)) (node (node (lf 1288047087694594062) (lf 16644915320) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 103366643761306) (lf 139103053652125) (lf 3309933))) (node (node (node (lf 5033385995) (lf 15436316700) (lf 5033385995) (lf 5033385995)) (lf 127005338443943) (lf 7047159881) (lf 16175145169)) (node (node (lf 5570224147) (lf 1917102) (lf 5570224147) (lf 5570224147)) (lf 792729753094504590) (lf 1080987069898653840) (lf 2040001)) (node (node (lf 32437673631771) (lf 16912449603) (lf 32437673631771) (lf 32437673631771)) (lf 101717107957911) (lf 66526426767385) (lf 3375425)) (node (lf 53328528793629) (lf 103916399665309) (lf 15101305041) (lf 3539321))) (node (node (node (lf 86321394720907) (lf 15369224222) (lf 86321394720907) (lf 86321394720907)) (lf 7046766601) (lf 50032947060747) (lf 134156727763122)) (node (node (lf 47832447000599) (lf 16107618358) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783057) (lf 1089990970819895490) (lf 3178765)) (node (node (lf 120407194820747) (lf 15705260122) (lf 120407194820747) (lf 120407194820747)) (lf 35737953542169) (lf 1558296054712647706) (lf 3539279)) (node (lf 53330676293649) (lf 1441187618913452064) (lf 1908965) (lf 100065222246416)))) (node (node (node (node (lf 9597689991) (lf 102264782405656) (lf 9597689991) (lf 9597689991)) (lf 8265006124671624741008) (lf 630857) (lf 9150666052578913616040)) (node (node (lf 96217938911367) (lf 14630469667) (lf 96217938911367) (lf 96217938911367)) (lf 129205167055019) (lf 15906480331) (lf 66528305946681)) (node (node (lf 963870386017198214) (lf 117660629778496) (lf 963870386017198214) (lf 963870386017198214)) (lf 837769598330101922) (lf 16443416725) (lf 3178789)) (node (node (lf 103914386137229) (lf 16242221170) (lf 103914386137229) (lf 103914386137229)) (lf 1531963) (lf 123709890978005) (lf 3490145))) (node (node (node (lf 110510650499207) (lf 10940022812) (lf 110510650499207) (lf 110510650499207)) (lf 1482915) (lf 118210990497927) (lf 132507057873069)) (node (node (lf 6493974569610265067656) (lf 16912769148) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992683) (lf 1712209) (lf 16980549869)) (node (node (lf 119307280490633) (lf 15033983072) (lf 119307280490633) (lf 119307280490633)) (lf 12416622741) (lf 1777753) (lf 3359031)) (node (node (lf 88521357615247) (lf 16913399932) (lf 88521357615247) (lf 88521357615247)) (lf 35738222026797) (lf 9298154428528259072156) (lf 3359091))) (node (node (node (lf 13624254603) (lf 136349911810076) (lf 13624254603) (lf 13624254603)) (lf 100617059360903) (lf 14564270279) (lf 1990771)) (node (node (lf 10182981059645284720658) (lf 16912859260) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 96768768655502) (lf 63227757764691) (lf 1135043461647171776)) (node (node (lf 50029859659795) (lf 14362124374) (lf 50029859659795) (lf 50029859659795)) (lf 101167352135846) (lf 123709622509769) (lf 3506497)) (node (lf 35736342749201) (lf 139100906021021) (lf 1013430876934635680) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 133051511095326) (lf 95118293082253) (lf 95118293082253)) (lf 15637749927) (lf 129206375243915) (lf 66528306159701)) (node (node (lf 30238650327047) (lf 105565599039546) (lf 30238650327047) (lf 30238650327047)) (lf 132503030833297) (lf 7852433491) (lf 3277077)) (node (node (lf 981871590655615114) (lf 138553095848026) (lf 981871590655615114) (lf 981871590655615114)) (lf 66524816023577) (lf 121510733439131) (lf 3342675)) (node (lf 123705863954589) (lf 12953559225) (lf 128108608643239) (lf 13087408144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d24e3c4f10a6d 0x1fa438949c988ca 0x6d44e6c7571397 0x27462aa882e939f) (w 0x20ca4e9c9cd07f1 0x27564de89890aaa 0xfec3b0c6f10ec1 0x26bc4e8898493af)) (q (w 0xfec377875e93a3 0x1f4c3e849d98e36 0x18124eec75b13b7 0x159c21a49df8bca) (w 0x278e3e9879c93c3 0x279e2e889e58fa2 0x78c2e849e98d4a 0x27b64e5879893d7))) (q (q (w 0x1d224f7c7e90f99 0x27c63cc87498fd2 0x27ce35289dd07f5 0x187a4f7c9ef0e7d) (w 0x126c4e449f584fe 0x1c76378871c93ef 0xa3431549f9836e 0x27f614f82e093f7)) (q (w 0x216a4ffc31d0765 0xa7c4344a018782 0x43c29d4a0390ca 0x281e0b281b6940b) (w 0x28260f181df1009 0x32505c2630c15 0x8240e54a0d8462 0x1cde3ec87368413)))) (q (q (q (w 0xc4e11c83130e3e 0xd32507c1170399 0x145c3394a1186e2 0xfd2509c4ed0a72) (w 0xd0434d4a158786 0x2866011804a942f 0x286e22e84650a75 0x287616e80650c5d)) (q (w 0x287e14a82ef0c7e 0x28860ee80f10371 0x1d5a511c335063d 0x289e1d08a258e92) (w 0x28a60f183c307ee 0x1da2203c4070395 0x167421187950f96 0x1e5613086068b3b))) (q (q (w 0x6e2515c63b0c51 0x1e6a516c3f9139a 0x72a517c7df0fc2 0x42c0e34a318216) (w 0x28d643288cb1467 0x28de49b889d0019 0x222c51cc09d0019 0x237a51dc8c111ce)) (q (w 0x28e645f89591472 0x1e7a51ec6f30fb9 0x28fe3af879f8f42 0x1ef43ba4a418b9e) (w 0x1d0e37687428eeb 0x173a389ca3d0e25 0x1f843ac4a4393da 0x5c40064a458fbe))))) (q (q (q (q (w 0x29263f4878a948f 0x1bbc3a84a4b8f32 0x293e3f0874a949b 0x29343c84a518e2a) (w 0x223c5238906949b 0x22840064a479206 0x5cc0b788a19276 0x29243ee4a47948e)) (q (w 0x295652083f894a7 0x295e45f89590019 0x224e48e88930019 0x2296452893f0019) (w 0x223e481888f0019 0x1eec3924a5982d2 0x296e06f82390dfe 0x1ca421186eb0edd))) (q (q (w 0x27862ae89e094bb 0x3252fc00b02f9 0x298621a88a7914e 0x298e20c841b0b01) (w 0xd4239fc7e90e7d 0x42c51b4a6593de 0x29a64ee86a494cf 0xe8a535c73f0ead)) (q (w 0x1bbc3a24a6d8616 0x29c638d835114df 0x1c5c539c7d30f09 0x1e0253bc52b14eb) (w 0x29e63e687818fd2 0x3253dc7430e2d 0xb72445c8e71116 0xdc44b54a7d8526)))) (q (q (q (w 0xd9253fc91f11d2 0x151c47d4a8184c2 0x1e62541c8ed11d2 0x1f843ef4a858f02) (w 0x1bbe377871a950f 0x23b449183711319 0x258444e824c8e37 0x2a263b28422913b)) (q (w 0x22fe4d388bf0499 0x1bae11c86eb0e51 0x1ca6211832f0ede 0x19d2545c09d0391) (w 0x2a3e2fa8a8d8bf6 0x2a461da80670765 0xd92549ca3f07f1 0xb6254ac22d0462))) (q (q (w 0x2740e64a97853e 0x14f254dc1751533 0x18ba54ec4170836 0x293c3a04a9f853e) (w 0x2a8e1a983a31543 0x1dca552c5e50c55 0x1f843c647738fd2 0x2a9e2f286788f1b)) (q (w 0x2aa64d88613137d 0x2aae46f82f9137d 0x2ab612b86170c15 0xd0c28e81a301d5) (w 0x2ac6130860a955f 0x2182559c26105c1 0x237a55ac3c30782 0x26e255bc841079a)))))) (q (q (q (q (q (w 0x183255cc859079a 0x6e255dc417083a 0x23240064abd93b2 0x2a540064abf910e) (w 0x17ec3394a95953a 0xa7416e4ac18bea 0x1a431785ea9587 0x151c46e4ac58016)) (q (w 0x16544b74ac79196 0x11c2564c851131e 0x1f4c3e14acb8c2a 0x2fa566c74d0f87) (w 0x1efa567c05d00c6 0x7e40e347e98fd2 0xe6a569c10b15a3 0xfda56ac241048e))) (q (q (w 0x1f843a04ad7948a 0x28f43df4ad98f82 0x174e4f285d28f7f 0x1f8a51ec28708e1) (w 0x1bb63e886bb0dda 0x192a56dc1150019 0x7f40e3464b8bf2 0xfdc51283a295bb)) (q (w 0x2b863ec86e095bf 0x1a92571c60f0d45 0x1554352467f8cfe 0x2b9e33e888095cb) (w 0x1223e0c7e10f81 0xdc44954ae988da 0x2b9c4414aeb936e 0x2bb6185835c95cf)))) (q (q (q (w 0x1b8637186e10001 0x1a9a371c67d0ccd 0xa9a577c35113de 0x143c2e04af1857a) (w 0xdbc1b8883695e7 0x2bde51283a495eb 0xdc44624af987ee 0x1bc43a94afb9182)) (q (w 0x1d4e1ba8ae48de3 0x7322e9c5550ba6 0x17d42f44ae581da 0x1d243ee45e98466) (w 0x18ca57fc3a315fb 0x1aea580c06700d2 0x1943194aff95fe 0x18ec3154b0380c6))) (q (q (w 0x93c14682e0960b 0x2c2601882de960f 0x21aa550caa10699 0xdc44aa4b0b86e2) (w 0x18c0e44b0d923a 0xb0c16e4b0f80ce 0x9e416e42bf857e 0x2c4e18683a29623)) (q (w 0x2c5620c841b0b0d 0x1d943bcc7d90ef1 0x2c6630786a6962f 0x24c2304c60f0c11) (w 0x13c42c34b1b86ea 0x2c7e2d08434963b 0x1a8a590c3c7108d 0x19c0e44a6594ca))))) (q (q (q (q (w 0xc429e4b2385ba 0x145421a4b25805a 0x2ca622f8538964f 0xc22595c49d0b05) (w 0x157c21a4b2d848e 0xd8c4714b2f8ab2 0x238a598c36706ea 0x9041ce4b33861a)) (q (w 0x2cde2878434966b 0x1e0a58fc59f163d 0x1a923a5c74b0fc2 0x17640e44b398a9a) (w 0xa841704b3b80ca 0x209440c800c967b 0x1bcc3ee86bc9033 0x457087648de7))) (q (q (w 0xf8c0d247658846 0x8ec0064ae180f6 0x2cfe04981c88477 0xd7a5a0c31d06c9) (w 0xc741dc4b4386ce 0x297652e8238968b 0x11122f3c5f50bcd 0x2a4c2e64b4788be)) (q (w 0x16ec21885bc9527 0x16f627885388b77 0x19ca5a4c9e11409 0x13bc2c18b4b8a36) (w 0x2d3e2f288d4969b 0x14f25a8c5a50b05 0xaec52e4b299652 0xde41be850b092e)))) (q (q (q (w 0x6240c586bb0d7a 0x1d5c38587dd07ee 0x1c2e59585868577 0x17a2595c0f30369) (w 0x29440db4b538c06 0x2d561e181df0746 0xd601a8381025d 0xe0623a84790ec9)) (q (w 0x11d6233845d0c15 0x160c2c08069090d 0xd3c53d81b896af 0x2d6e1e683f696b3) (w 0x19be19d866f0d31 0xed2534ca6907ed 0x1bcc3c54b5d82f2 0x189c1dc46f38aea))) (q (q (w 0x12a3c5c1790b0e 0x17425afc02508c6 0x6d25b0c52b150a 0x15ac21a4b6382ca) (w 0xd141d9456b8ada 0x27b42e84b658676 0x23426281b716cf 0x2dae0ab81b496d3)) (q (w 0x26325b6c9e70d4d 0x12125b7c98f0d96 0x2dc620c843509d6 0x324062801f0095) (w 0x2dd62c7857896e7 0xfba588cb1105c1 0x17325bbc6dd0d9e 0x1f125bcc5771496))))))) (q (q (q (q (q (q (w 0x2dee3c886630f42 0x72a5bec6410c51 0xc7433a4b7f8402 0x2e0e0b681c89703) (w 0x1a2c126863f0c3d 0x8040e14b858d26 0x29bc3c34b878126 0x2e261dd83b694df)) (q (w 0x17325c5ca7b069d 0x6e23c2c78513c6 0x6d24f1c52914ea 0x29dc0da4b8d96ce) (w 0x1dc0364a778206 0x2e461518b44971f 0x96c5c9c6170c0d 0x2e5e26185d0972b))) (q (q (w 0xd8a5ccc79b0b99 0x108a12cc259071e 0x9745c9476f8ede 0x181a5c9c24d0c9a) (w 0x2e143028b9b8062 0x1a4c3478b930482 0x2e7621885e50ce6 0x1af25cfc1111035)) (q (w 0x73c0e34a45948a 0x1e1e3d087869743 0x14da5d1c2a31419 0x1d845ad4ba5888e) (w 0x73c0e44ba78f46 0x1d1e3b187469753 0x14e25d5c0650391 0x23125d6c537005e)))) (q (q (q (w 0xf1c1d14baf8786 0x96c1a988c09763 0x93430b8607049e 0x1f843a088d90c7e) (w 0x221c2c786b70fbe 0x1f7e076863511a6 0x2e14303835b04cd 0x1b643264bb38bca)) (q (w 0x1f7c4678bb30482 0x234c5ce84310a72 0x145c349867b110e 0x1a3c46f86790616) (w 0x1f7e46a85e50ce6 0x2e145d9c4450c09 0x2eca5c2c5e50482 0x2e14326824d0c2e))) (q (q (w 0x10c446488cd0fbe 0x1a4c44388d3173a 0x23542f286730d1e 0x1604034800c8fbf) (w 0x19cc28d87df169a 0x221c46a85e5173a 0x2e923efc8c911a6 0x27b40db4b85975a)) (q (w 0x18f44d54b9d8b9e 0x234c46487df086a 0x18c5d182a4974b 0x96c5d1831e9767) (w 0x186c30286070062 0x18cc19d824d0d36 0x2e942f286730cf2 0x10d424f86410c8a))))) (q (q (q (q (w 0x232446988870fbe 0x2e9608181b48fbf 0x1a243b687970f91 0xa041b146898846) (w 0x1e745398528976b 0x2ee61528632976f 0x186c5ddc25b0c0d 0x1a3418c8674977b)) (q (w 0x1da63b48422977f 0x181430380310889 0x2f0e120861f1783 0x18325e2c60f1781) (w 0xed24fac60513ea 0x12145dc4bc7868a 0x1114133860c9773 0xc6418d8bb90006))) (q (q (w 0x17945e08617049a 0x13bc27685110cea 0x236431f863d086a 0x1f7c46488d3110e) (w 0xd8a3efc8d50bca 0xec0604bb9871a 0x11ec2d085809793 0x187613f861c9797)) (q (w 0x15c25e6c1650af1 0x2f3e29b853d0222 0x1a6a3b6c76d0845 0x2f4633986790676) (w 0x325e9c9e50d41 0x5a456d81cb012e 0x28d443288410fea 0x73c0f181ef03ee)))) (q (q (q (w 0x28d629188c9110e 0x108a56dc6cd11bd 0x1e843c84b17962e 0x2f560bd85868f23) (w 0x17325ebc103069d 0x1ac2424ba7974e 0x2e7a5ecc62b0c52 0x2e7e4628afb06fe)) (q (w 0x2f0a4eec9dd07ed 0xec400682a5175a 0x1a2c03584850b06 0x19cc21885170a36) (w 0x234c44386d90cf2 0x1b545e84bc39192 0x18a44698bc30d9e 0x1f7c46a8aa50bca))) (q (q (w 0x2b1c30786a09787 0x2f6e46e88c91782 0x1d341d386db175d 0x2eb45ed87d10fa6) (w 0x54c1d8800d1186 0xa344648887169a 0x145c33c830b0cf6 0x19cc34788df0d16)) (q (w 0x236403588c9090a 0x18a455288cf0862 0x2f0c46a87df0bca 0x1a2e57e86ba874f) (w 0x236436686d317a1 0x23542f288d3074e 0x71c03081ca874f 0x221e1bf8a688fa3)))))) (q (q (q (q (q (w 0xd925d7c08d036d 0x10742f44bc38062 0x286613e8a188bd3 0x179a5a9c41716a5) (w 0x8c419145e78466 0x99e11682668647 0x13ca34bc5fb0d2d 0x17ec34c44f38836)) (q (w 0x17ae11985ea8d33 0xc82222c4170889 0x106c27b43218462 0xa9611782a489ef) (w 0x1212153c22f054d 0x106c27a44858832 0x9a6116826889eb 0x111a192c2310649))) (q (q (w 0x8c418f4447882e 0x285e2fd8a16863f 0xaa234dc5fb0d35 0x106424342a9845e) (w 0x120e20c8482890f 0x27da244c4190911 0x17dc30f49f78832 0x19362fc864c8c3f)) (q (w 0x1922323c5f90c8d 0x8c451146498bf2 0x288e1178af08463 0x19ba578c417168d) (w 0x89c147466f8bf6 0x18462f78610851f 0xc52343c5f30d0d 0x8a418843158452)))) (q (q (q (w 0x18e62f886388623 0x139a274c41309d1 0x89412844e78826 0x8ae11585e284a3) (w 0x9622f1c09d1679 0x8a41894259821a 0x2cc61bf8b308627 0xe02562c2331589)) (q (w 0x8bc5d943818822 0x2e4e0028b92968f 0x2373c6e70001 0x1b9400046e98dd2) (w 0x1b9638f82388003 0x8e238fc7210471 0x1c9411c47218e46 0x8e639382388e47))) (q (q (w 0x108a392c7670845 0x1dc424c44238ed6 0x1c363f0870c8933 0x1c0a24cc7e10931) (w 0x1ef437c47038fa6 0x1c163d087048df3 0x1bea387c7a10e1d 0x1d8c38346fb8ec6)) (q (w 0x1c463b187108e0f 0x1caa393c7d90f49 0x1f6c38f472b8fb2 0x1c963ed87248e3f) (w 0x1eba3b1c7cb0f4d 0x1f2c00047678f96 0x1c863e587208003 0x1c8a3b4c7cb0ed1))))) (q (q (q (q (w 0x1eec21147238f76 0x1dae3cb877c8847 0x1db2373c7970dcd 0x1d5439e476d8f2e) (w 0x1ba63aa86e88e7b 0x32116c22d0019 0x8cc006423f847e 0x88e111800c8467)) (q (w 0x32117c22f0019 0x225c006423d847a 0x1dc6431800c8eab 0x323bec8ab0019) (w 0x22cc0064797916e 0x1e9641f800c8f43 0x323d3c8bb0019 0x1fcc00647af915e))) (q (q (w 0x16002824c801b 0x932004c0090499 0x1054115424d9132 0x2504453422b8bda) (w 0x1eee20e85e68bdb 0x19ba2f5c5f50bd5 0x1074119466f8a22 0x88e44a82228467)) (q (w 0x9323aac40d0ea9 0x21bc3b8424d9282 0x1df64a2877c8ee3 0x1e823cbc9510f2d) (w 0x212c3d247a1929a 0x1e9e4aa87a68f4b 0x323d7c9490f5d 0x19c562400d8ffe)))) (q (q (q (w 0x1f2e0f08b688f7b 0x1db23e9c5f91725 0x13ca2a1c54b0a86 0x2ec23ecca0d0886) (w 0xd5c11847db82b6 0x240028a0c8fc3 0x20fe1e083f68fe7 0x14a239dc6e70e75)) (q (w 0x2d2a431c6a514f2 0x144433c48958a1e 0x54c0e445118cea 0x40407d86e8912f) (w 0xf2c37548998372 0x1af45298578914f 0x22ae1e3859502b6 0xfda457c1130465))) (q (q (w 0x17845e248b386fe 0x6ac1a180e8916f 0xd8a562c1a71177 0xa1c30f4b4b84ca) (w 0x1ba43d54b6986c6 0x240028abe9727 0x2ece26d86769763 0x19ca5e2c265157d)) (q (w 0x110c29e4bdd8cf6 0x15e4272838097bf 0x294c2bb4be18aee 0x218e07b886294a7) (w 0xf1c0ad8a530d75 0x2f8e160864c94a7 0xa41164be58c66 0x218e1ba886297cf)))))))) (q (q (q (q (q (q (q (w 0x16541e686ed0d49 0x22dc35046ed8cfa 0x1db43db48b78cc6 0x1eb43084be98c72) (w 0x2e4c1154beb8e3e 0x2fb604b81ca9727 0x2afa5f7cbad157d 0x2eb42c0858300d2)) (q (w 0x28c25f9c4eb17e3 0x16545294bf5840a 0x2fde54386b894a7 0x6ba5bdcb7b0ae9) (w 0xac29e4bf981d2 0x2ec64698bb097f7 0x172a5fec1ef1525 0x1e6c2938bff8966))) (q (q (w 0x30063c7878d14e6 0x12dc2e58a850a4d 0x300660085750962 0x3002601c2750c21) (w 0x42c29c4c0589c2 0x16d42db8434980f 0x302e25c81b69813 0x15d2606c5e10cd1)) (q (w 0x179426d862908e6 0x7d41fb4c0f874e 0x304e51a881a9823 0x18e260ac4f70a6d) (w 0x305e35b86bb0572 0x2f860db801717c1 0x181260cc7b50c71 0x2d8a60dc43d0c2a)))) (q (q (q (w 0x2dd25f0c16517c2 0xe3c5d84c0b9816 0xed41b0832707b6 0x1ba407f88c10622) (w 0x3b4461830b1082 0x19940a9815902c6 0x1fa40db81b917c2 0x1f9c3ee871d1492)) (q (w 0x13946038865182e 0x1ea41158b7b09b6 0x1db43b787b50e72 0x12d426087690846) (w 0x231c46885c90962 0x2fba188c53f110a 0xc2c151866709b6 0x139629f83b5076e))) (q (q (w 0x54c0b58c0b10c9 0x2adc1e188c309ca 0x1fa454386bb0776 0x1e643cd871d1492) (w 0x19f418885cf0f46 0x1b3446288df146a 0x153c2aa881b0db6 0x236446e8ac70aa6)) (q (w 0x107c60b431191ae 0x1bac3d987b90c22 0x1a9415c8275065a 0x276c35b86bb0d42) (w 0x172c3cd879d150e 0x13960fa8c12883f 0x1eac185822b0cc9 0x2bec5cf86eb06c2))))) (q (q (q (q (w 0xae41e4827506ce 0x1adc35d86a10d4a 0x1e743f48a8713b6 0x13942e687990f36) (w 0x1b3446288df0cfa 0xc4460288cb0db6 0x236446e888511a2 0xc442c78ada8623)) (q (w 0x10f4302431191b2 0x1ce62f28c1a8b93 0x235c46d88d50fbe 0x28162218a048f73) (w 0x1794314847f157e 0xe9c276843511aa 0x235c46d88d31192 0x1ee429f85551036))) (q (q (w 0x2ade39c88d4946b 0x236446d88d7146a 0x28d618888dd158e 0x139636d84e51189) (w 0x1fd401480230181 0x110c26281cf0c1a 0x1e6c55f85cb0b9a 0x1e3423f84a10936)) (q (w 0x23542f28c0f0c52 0x23241d384ed086a 0x236c51a87b911a6 0x236c55b88d90622) (w 0x1ee646b831111b2 0x235455bc5e517a1 0x234c31d87df085a 0x136c46c831111b6)))) (q (q (q (w 0x28d43dc88cb1802 0x2d3c5ec4b7b91ae 0x15cc46483a70856 0x235c60084db11b6) (w 0xc443dc88cb16f6 0x17943144311946a 0x237c36688d88f73 0xc46188858f146b)) (q (w 0x2d3e34784ed0ce5 0x19d25bdc43d0c15 0x35c2744b9f8d22 0x277a06bc5270a56) (w 0x2b6a5d8c7df0c2a 0x12042c24be18b2e 0x2afc600c17117df 0x235c3ef8bb10882))) (q (q (w 0x130c58b80d6980b 0x13bc1d34b178966 0x302e46988c9086a 0x18544ef8441157d) (w 0x1ee4035847b1816 0x166c4208c05154a 0x235c2c486cd11be 0x304e0b68582981f)) (q (w 0x300e3508c030d49 0x5b43eb89f910c9 0x1eb42c18c0302a6 0x171c293872509b6) (w 0x234425984b50986 0x2f122e3c589118e 0x3b42c083630902 0x27e6293852b09b6)))))) (q (q (q (q (q (w 0x1eb639287ad1805 0xd9c57d89f90872 0x235446388d10d4a 0x19404b8abe93f3) (w 0x1fd40b681c90b0a 0x27ac0e781f710ca 0x27e43ea879f0ba2 0x162436d88c50b8e)) (q (w 0x19f42cc8ac71196 0x166c42088dd11b6 0x235c4668c0f15b6 0x21922e3c31111aa) (w 0x22dc4f584db1826 0x23143d684490986 0x1f043ce87cd0db6 0x171c3c18a730f02))) (q (q (w 0x166c2cc867d1082 0x232460788db15b6 0x162446e88c711a2 0xc4446688d5158e) (w 0x139a2e3c8d917c2 0x22de332866301ba 0x19f43d687cd0fd2 0xe9a4fcca890ef2)) (q (w 0x8aa57dc4f10e72 0x27e63b689f90f52 0x2f1631e847b0c51 0x1f543cf84e50ba1) (w 0x110c592860a97c3 0x303e2c08481157e 0xaf43fa84c90cb9 0x5cc43282a50f96)))) (q (q (q (w 0x1614033815302da 0x10d431e847b0c5e 0x1a843078c0f09d6 0x27e422484c317c2) (w 0x166c2cc867d1082 0x231c46888d31192 0x2bec46d85230b12 0x233446a88d911ae)) (q (w 0x236436688df0b2e 0x27e62e3831111ba 0x2f862c28171157d 0x2f7a607c3e10011) (w 0x10f45a44c138232 0x11ec2408435157e 0x2f8260ec8d31192 0x235c5f98c1d140a))) (q (q (w 0x23342cd884111aa 0x155440d853f0b12 0x27e418885c7146a 0x13c45f845c791ba) (w 0x1f3c5438c1693f3 0x19f43b487ad0f6a 0x300c3b387b48ed3 0x2a1c3e68767982e)) (q (w 0x137c29387830f02 0x12cc26184c10ed2 0x2b6c33e841f0cfa 0x237444288c711a2) (w 0x107e2e388cb11b2 0x130c3d68a79162d 0x1bac3d944df8982 0x300c15c832d04ea))))) (q (q (q (q (w 0x1adc35d86a10d4a 0x1e0c3c08a870f9a 0x13e455b84db0a4e 0x137e26184b309be) (w 0x1ac04b823d168d 0x5b455287b90392 0x78c4208865180a 0x73c36d88c503de)) (q (w 0x2c5c539879d0b9a 0x137c33d86830cea 0x232426084c50fea 0x221446388d111a6) (w 0x237c2f288cb11ba 0x171c46c88d70d9a 0x233446a841f11b6 0x11245f544df8622))) (q (q (w 0x2f6c15c832d04ea 0x1adc35d86a10d4a 0x235446e888511a2 0x1ee423d8c0a8ed3) (w 0x28d64ef8bb10c2a 0x149c3b484db17b9 0x1e743c08a8713b6 0x237c2e587990f36)) (q (w 0x179446586cd09be 0x235446b8a35086e 0x171c46c841f11b6 0x1fd226fc311119a) (w 0x73c02e80630182 0x172c2e68abf098a 0x1e74231845d0882 0x1ee43198a730fbe)))) (q (q (q (w 0x179426d857d0a4e 0x1b3455b4769886e 0x28d426f88950ed2 0x234c46a88d70bca) (w 0x236c2e388d91196 0x107e18888cd083e 0x1e7454389db0ecd 0x173226fc67d0f36)) (q (w 0x130c26084df09ca 0x108445b44df91b2 0x1c9c3da822b182e 0x8e437287210ed6) (w 0x1a9415c8275065a 0x276c35d86b70d42 0x1e6c3ce87e9150e 0x19f426f85cb0f32))) (q (q (w 0x236c291888511a2 0x236446a88d715f6 0x236446e8adb119a 0x2c740b885c084eb) (w 0x107c2e382748573 0x28bc2e642758622 0x173220fc6bb065b 0x2bfa210c3f7147e)) (q (w 0x210446183c7061a 0x161c0a9817102f6 0x2afc08884811182 0x206c29f8539175a) (w 0x22da26fc67d0aaa 0x1de41158c170f7e 0x1db454487a90f6e 0x13340f087f489cb))))))) (q (q (q (q (q (q (w 0x42c23885cf10ca 0x99c3e280470f3e 0x14ec30586630222 0x10f430a85e11692) (w 0x122c26084351836 0x137c26d84eb09ca 0x231c46888d31192 0x153c2a385530a7e)) (q (w 0x19f42aa881b119a 0x122e46a88db11ae 0x1204215842d0571 0x2afc46b84f1074e) (w 0x122c27889f9175a 0x14fc2e385c30d66 0x9d418888cd158e 0x9d646c8adb11ba))) (q (q (w 0xa2a15cc0ed0a51 0x1cb4128428b8086 0x161403386328623 0x118430343a78902) (w 0xf541db448b8c1a 0x139658c860a89bf 0x2ff22e3cbb70b99 0xd1434d47278782)) (q (w 0x1ee424e8bd88ecf 0x110c29d47698bca 0xedc19b83208ed7 0x14ea3efc3b90f6f) (w 0x290c0da47f5887e 0x230e50683b8910b 0x19d2464c06b076d 0xeda466c6910636)))) (q (q (q (w 0x234e15188d182de 0x235621884f51795 0x9d613a86d9119d 0x160c33b815314d9) (w 0x235e14c864c919f 0x18a213ac27511b1 0x305246bc63311ae 0x161246ec42d087a)) (q (w 0xc741af48df890e 0x16ac2d3843493f3 0x18cc2548be2946b 0x1cbc1474a798c52) (w 0x4543b54abf8e42 0x2b6e08a853a958f 0xf1c2e78a2f0d79 0x1b4c46c4a2f8b36))) (q (q (w 0x1814018826691b3 0xcd41914afb8c0e 0x99457fc36506c6 0x156c21a4b178226) (w 0x19c152455b8aca 0x159631486330c8a 0x1daa2e4c6190b91 0x117c5e04b198232)) (q (w 0x128c4e44b478c0a 0x13d42c049c98a2a 0x2ede1e183f69763 0x2df25e5c3c307f1) (w 0xc841d94b7d88f6 0x2f6e26d8c0697b3 0x2a4a5eec043029d 0x2b5c35d4be18786))))) (q (q (q (q (w 0x2f8e0fa8be095af 0x16025f8c0f10369 0x2d2a5f9c4a9093e 0x128c21a4b4b821a) (w 0x301618e83b497fb 0x9d2605c07f017d 0x13cc339427591b2 0x17262f285c891b3)) (q (w 0x1cca60bc2c10549 0x1ac238fc2e90e3e 0x28d42c246b186ce 0x307633e86ba8e67) (w 0x6da60fc9e50b99 0x19841a74c2182a6 0x309608181b89847 0x1a1a613c3290625))) (q (q (w 0x2c9a343c76d0f92 0x183c30547c9893a 0x275e4eb87a29853 0x30ae21584310add) (w 0x2cda616c337063d 0x151c2e84b37893a 0x1a8422987ac985f 0x30c63cc87cd0ba2)) (q (w 0x27d2619c50d09ed 0x174261ac60508d6 0x1e1c3e24bd397a6 0x30e62708528986f) (w 0x29a261dc4e10a4d 0x28341da4c3d8cfa 0x7c41bf89f2987f 0x3106185835e93e7)))) (q (q (q (w 0x107a621c0f116b1 0x1ada622c59b03da 0x4240e54c47865a 0x11ac142861e9893) (w 0x21e25080869897 0x27d2250c15b0aed 0x91c3264c4d8bca 0x8b2627c6bf0d36)) (q (w 0x98c2f34c51805a 0x23da2f3c29f05be 0x315647e8c538d9a 0x13142e78c578b36) (w 0x1fdc476875f0f3e 0x31661fc82050402 0x72462dc1691115 0x317e04d88c098bb))) (q (q (w 0x1b34421859b11f9 0x13143fb88f703f6 0x23f41ef884298c3 0xeec549858f0b22) (w 0x195416e4c63876e 0x23d41508c658c5e 0x23d2633c8c111ee 0x319e6338c698902)) (q (w 0x2a4c63183c311c1 0x23f4317858f00d2 0xb7436682e30caa 0x230447b88f50542) (w 0x2f862c78be098d7 0x23aa636c2a10c5d 0x222c51d8c6718d6 0x31be4eb85d098cf)))))) (q (q (q (q (q (w 0x31843fb8c5f0391 0x31c62e885cd098a 0x141c19780d114b5 0x15dc13782b3024e) (w 0xfdc1fc818b0312 0x1e643b087111492 0x15da093c3c10f46 0x1554524881d17b6)) (q (w 0x23f447d8a830576 0x114447b86cd0da6 0x319c29f81270b9e 0x238447583c10b22) (w 0x5a40ba81771086 0x23bc44488e502a6 0x1ca2093c88b0b86 0x9bc15984910a0e))) (q (q (w 0x3172197c18b0312 0x207462f81cb020e 0x7d43fb884310ce 0x73c0fb81ef03c6) (w 0x148c5418c668a0f 0x14ea394c5070b86 0x1b6c4714a5b8ac6 0x163c2c288ea97b7)) (q (w 0x27c4604c738b12 0x2e9e2cd8ba698eb 0x31de1e6859b1525 0x23da51dcc751475) (w 0x31e64718c758db6 0x207263dc37f11f5 0xa7c1dc4c7d8216 0x23ec36588fc98ff)))) (q (q (q (w 0x320e033822e9903 0x32162c78a411795 0xb7c033802d045d 0x239c17188c105ba) (w 0x32263938c78990f 0x23ec541855518f9 0x141c0934c7d8b86 0x31f436b8c8b91c6)) (q (w 0x210c00185911912 0x23840bb88eb02d2 0x17943194c8982ea 0x323e36c88f6991b) (w 0x32266448c9191da 0x123439286f50071 0x173422984ff04ee 0x1a9c352812f0ba2))) (q (q (w 0x276c381879f0a52 0x1d5c3ad875f0f02 0x239447d837f07f6 0x23a42a481f511de) (w 0xb7c17d88f68073 0x222c0168a3b1182 0x23f213bc7f71912 0x16442ca88ed0d9e)) (q (w 0x1bd636b88e289ff 0x2302381c58f18a9 0x1c9651d82e305be 0x31d46454c89805a) (w 0x9dc64788ed1912 0x322636988f684ef 0xfdc1bf8c8b91f6 0x80440e81cf0ec2))))) (q (q (q (q (w 0x7ec42188e10782 0x9dc0e5820711c6 0x3202649c7f71476 0x17442e785550b36) (w 0x155463085cc9903 0x20746408c8911f6 0x73c10488ed0402 0x9dc0e581fb1086)) (q (w 0x324c3d187f71476 0xec433c4c9382f2 0x230447c82dd0bce 0xdfc5bc86ed09b6) (w 0x1b4c47e88fb0aaa 0x73c0a988e70d9a 0x80440e820711c6 0x13fc10488ed05c6))) (q (q (w 0xc0c1884311d6 0x28ec13b81cb03f6 0x1bb647b8c930fee 0x324e644855511f5) (w 0x23b40e786ed024d 0x72c10388e30412 0x1bb63fb8a3b04ee 0x23b41008c931039)) (q (w 0x28ec13b81cb0412 0xdfc1fd4c958fee 0x17343d187611916 0x80440e84ff192a) (w 0x238c37681fb1086 0x1fdc10488ed040e 0x28ec13b81cb039e 0x322e36988fa89ff)))) (q (q (q (w 0x32046308c930e4d 0xf041fc875f0f3e 0x13fc475817911c2 0x7ec4218201103a) (w 0x23b410388e30dda 0x72c0e787f70412 0x173a13bca3b04ee 0x1dac47944ff898a)) (q (w 0x1bb46448a828ddb 0x49c0de85c30a7e 0xb9c19583128ddb 0x2f8c35d83a305ca) (w 0x138c2708c550786 0x7e4470881d16f2 0x9dc0a988ef02d6 0x1e6c54387a30de2))) (q (q (w 0x37a189c6ed0b9a 0x311419986e10dfa 0x6245bc84e309ba 0x1e8c388818b00de) (w 0x314c47e83cd0b9a 0xc4c42182210246 0x54c44488e511d2 0xfc42e18277014e)) (q (w 0x1be3768127001e 0x2de447984db17bd 0x6f40a986ed00de 0x13fa037c703024e) (w 0x23f42cd83a513e2 0x23dc16e86cd051a 0xf0462c82e31182 0x5b447088430442))))))))) (q (q (q (q (q (q (q (q (w 0x28ec03788eb02f2 0x170c13b80a702a6 0x1c9c470406f87e2 0x321c5c181791086) (w 0x8e206fca3b0396 0xddc1bd80e100e6 0x1bf4056812f0256 0xe0437386e1006e)) (q (w 0x138c26e84c508f2 0x37c4758b790af2 0x1e6437d87071492 0x222447285cd0f46) (w 0x321c076815311de 0x23a42a4800f04ee 0x49c083881d022a 0xde51d806f0396))) (q (q (w 0x315c42140738e06 0xdc03988eb1706 0x324463c8a3b00de 0x1be5228bca806f) (w 0x1ce47186dd11d9 0x1ca056c1f103e6 0x316c42181eb03da 0x72c056881d020e)) (q (w 0x28ec13b8037039e 0x1c431b8498806f 0x1c8c274859308ee 0x1bfc3bc86e10846) (w 0x34433e80e10dfa 0x1a9422783330a02 0xd4097812d0a52 0x1e74383878113b6)))) (q (q (q (w 0x2d843d187990f36 0xdfc26285490ba2 0x1b3436988fd11f6 0x29c110818711ee) (w 0x3b4477888911ca 0x31d447181c9039e 0x207408a88e9001e 0x28ec01b81cd020e)) (q (w 0xdfc1fe40358b86 0x23f447d8761079a 0x173436686d30f46 0x238c0e78c6111ee) (w 0x41c40e854918ea 0xb408a88e90e4a 0x1fdc0fd8843039a 0x28ec01b81c9006a))) (q (q (w 0x238c1e683f880e3 0x210c016872518ea 0x1d8401a87f703f6 0x152403885d10f46) (w 0x7240e78107103a 0xdc0e6811511d2 0x1b2c01c40719476 0xd4392807111fa)) (q (w 0x3c63a88e301da 0x41c40e8115005a 0x324451d8037039a 0xe615183b8806b) (w 0x42c3b088b31039 0x1ca463888e90f46 0x73c0e688fb18fa 0x323c4768a3b0392))))) (q (q (q (q (w 0xd463a88e3006e 0x31f463340719912 0x7240e781cd0d96 0x31d44718a3b006e) (w 0xde64788ed006a 0x210c47088d311e9 0x23f4039c3cd0786 0x222c03883bb006e)) (q (w 0xd663a88e3006a 0x31b201bc3bb00e5 0x1af446088f50c6a 0x173c3cd8a87006e) (w 0x1d2415d40718a0e 0x1972039c157074a 0x2864215846f0c96 0x238403988430416))) (q (q (w 0xa4c15080c50186 0x23ec146805d053a 0x1b4c17d82dd05be 0x130c3fb88f7012a) (w 0x23bc44488e5098a 0x141c359803510ce 0x1c603884bf006e 0x1ce2aa837f0841)) (q (w 0x31cc038c0711181 0xf6c1eb8008815b 0x59442188e1076e 0x31a44758b7502b2) (w 0x9e41fc87571492 0x230416e82e105c6 0x2b4239806500d6 0x141c01a886711e2)))) (q (q (q (w 0x5c44754037806e 0x1c42cd858f1086 0x1ba201bc03700d2 0xfda038c15d02c2) (w 0x1aea056c3790792 0x3461e483f70662 0x37e1e18af71795 0x1b94370800f1419)) (q (w 0xfdc35e826f056a 0x239c1db83b90776 0x344477888911ca 0x1e8c3b0879b150e) (w 0x183431382e0824f 0x16bc21a412b84c6 0xcdc1dc42778b62 0x222a189c3b70577))) (q (q (w 0x198a198c8f10012 0xdf437543338cfa 0x300c35283cb0f66 0x2a1c4ed80ad0d76) (w 0x1e8c3cd879d0ec2 0x219c47181e30b9a 0x222433e80350db6 0x23e4224853f11de)) (q (w 0x23f422f88f313be 0x11ac47a88f70d9a 0x23dc6458c8f11da 0x13144f387ac86ef) (w 0xe062cc859703ee 0x23b42b689f31039 0xbec47187f70702 0x23bc47282e305f2)))))) (q (q (q (q (q (w 0xddc46084490a7e 0x23f464488fb0cfa 0x277c47c88f70d9a 0x11ac22f88f311ea) (w 0xcc4030823e8703 0x188412b82dd18e6 0x181430588ed0c46 0x197436c8a0b0c7e)) (q (w 0x1b3447e83770702 0x23d447988f71182 0x119422f846b11ce 0xe062c88b7886ef) (w 0x15d2198c0050661 0x143433943fd896e 0x2f1421a84218a2e 0x25463544498bca))) (q (q (w 0x1b6447685071182 0x113e47b86db11c6 0x58c14f812718c5 0x6dc470815302be) (w 0x230401a8867140e 0x163c2e687a30e3a 0x238c28386cd11fa 0x23dc36c88ed0db6)) (q (w 0x2f3414f88e0824f 0x49c04484b905ba 0x17343cc8a49089e 0x23f401a88670b1e) (w 0x1b6447685070d9a 0x230417d86db11c6 0x4ac445415f91ee 0x16642e6444f98d2)))) (q (q (q (w 0x6dc4e587991862 0x54c33e844f0112 0x11242c0858311f2 0x23c4473815f11d6) (w 0xddc29f88ef11ca 0x13e401a886711ea 0x2304479850d0a2a 0x1b3447e86d311f6)) (q (w 0x238c36c88ed0a0e 0x49a227c8f70db6 0x54c2c188eb006e 0x113c3fb808d0f96) (w 0x1b6447e88e311da 0x143447b86cd0db6 0x219c47a853f0a2a 0xdc445444f806a))) (q (q (w 0x2340934477821e 0x11cc470862f0546 0x136c5bc857502ca 0x15c447184770a7a) (w 0x1b4c36d863d0ade 0xddc227843511ea 0x29242e188e711e2 0x7842c785cd0f32)) (q (w 0x126629f803510ce 0x2f1447c85e10665 0x1fa424c88eb0892 0x78426285d10f32) (w 0x23cc01a88670a7e 0x11dc29e84db11f6 0x23f42b886db11c6 0x23dc369856f0d9a))))) (q (q (q (q (w 0x23d447388f1086a 0x112622785c306ee 0x222c23bc09905bd 0x23ac5e285ff006e) (w 0x1fdc17d815f0cba 0x2304479853f0892 0x238c36688fd0c7a 0x113c21a88f70db6)) (q (w 0x23d447388f106ee 0x112636c88ec806f 0x222a01bc8f7006e 0x195c3178a0b0542) (w 0x126c25288c111e6 0x1f2a227c03711ee 0x23ac433849982ca 0x134c0af88ea89bb))) (q (q (w 0x272429f85db0b02 0x113c21a850d006e 0x138e47388f106ee 0x1c742c180891841) (w 0x189c3d188eb05ba 0x18140f189eb02be 0x219c47684d311c6 0x176c32d86db0cae)) (q (w 0x272425f853f006a 0x230447b88f3006e 0xddc22784350a1a 0xde27188e711e2) (w 0xeda227c2fb05b9 0x179421044e3853e 0x140617782dc89f3 0x172a01bc03711e9)))) (q (q (q (w 0x197c5a9456d8b1e 0xb7c51182e08b27 0x1bb617d82de8c6f 0x54c0b587cb10cd) (w 0x2384421829f076e 0xfe45e583bb079a 0x7dc2e887a30ec2 0xbec47187f7098a)) (q (w 0x1ada37dc2e305f2 0x160c54388eb0b1e 0x1f2c2e881530f36 0x110c44546b7898a) (w 0x160463486211782 0x1adc3fb815f11d6 0x238c47c81e30cfa 0x1b6c31a84f910ce))) (q (q (w 0x23f437d865d006a 0x23d401b853f0d9a 0x23ec46088f711e6 0x10d428685151912) (w 0x57e47388f106ee 0x2784222802b1611 0x19f4352837f103a 0xdc29f84f911f2)) (q (w 0x322447d88f311ea 0x239c4788377086a 0x279447b88c105f6 0x1b3447e853f13d6) (w 0xddc26984bf11ee 0x23dc0af8bdb0b86 0x134e12b860682bf 0x57c310c03510cd))))))) (q (q (q (q (q (q (w 0x1ade1e18c3c82bf 0x238c59888f903ba 0xd436d8a1310ce 0x23844f08533103a) (w 0xb64015829f15e2 0x1bec30085fd05be 0x10d436688fd02be 0xddc29f88f111ce)) (q (w 0x23dc47988f5006e 0x57e64488fb1182 0x23ac1508089024d 0x17f45e2862b05be) (w 0x2304479865d0c02 0x49e47a88f70c7a 0x1bec1bbc6cd11f9 0x23d447b88c1024e))) (q (q (w 0xd42c084dc824f 0x132454f87f711c2 0x14bc09389c90936 0x170c0af863d1856) (w 0xdc29f88f111ce 0x322446088f711ea 0x72201bc8f70892 0x15d2093c16b03fe)) (q (w 0xeca0afc5cd1496 0x127c24244498636 0xcc226ec6330c56 0xf8c1f0833191e2) (w 0x1ee42f28be48df7 0x2d1c23584348e07 0x14ea388c5e509f2 0xb62391c1cb0056)))) (q (q (q (w 0xe5c198472584ae 0x7b441d4727872a 0x1eb6628853a8e53 0x1834307824f15dd) (w 0x9c50647b38c0a 0x10d428a85829167 0x2bdc1fc49e78e16 0x281e19b83ee93e7)) (q (w 0x30cc29d4a238586 0x16142878bfc9477 0xcec18f4a458b0e 0x18da525c6790ce6) (w 0x111a577c2e100ce 0x14f429c8af788be 0x2cc627886789613 0x13c4339833b0cf1))) (q (q (w 0x2d1c18f8678968f 0xa743ef4b7589e2 0x2f6e1308362979b 0x2f7e117822d05c1) (w 0x1814306827f04cd 0x2f960fa882897c7 0x72a5fec405017d 0x7ac1fc4c21822a)) (q (w 0x5dc4524c2b8782 0x2a8655083a29863 0xedc1dc83cf0641 0x315625485c0988b) (w 0x18a262bc4a90c99 0x182a60bc633182e 0x2b343334c5988d6 0x318e186866698c3))))) (q (q (q (q (w 0x319e23986350c5d 0x1b2634c30d0699 0x118429d4c6b8336 0x1cfc1a64c6d88d6) (w 0xb340364c718eae 0xac57b4c738582 0x161257bc53d0a72 0xb2c3264c7994f2)) (q (w 0xa4015860c98fb 0x14e421e89e69903 0x14ea4f3ca9d0a7a 0x44c51b4c87887a) (w 0x322e017860c9913 0x283208fc003023d 0x324e1b1835f0226 0x25fa64ac50f09e9))) (q (q (w 0x127c3194c978cfa 0x40c294449f8c56 0x326e04080c89933 0x248c43581e10ff5) (w 0x11ec2d08584993b 0x21f40ab885a8b43 0x166c2e64c9f9226 0x328e31f862a9943)) (q (w 0xeda652c10316b1 0x31f624f862b18fa 0x267c00480050f2d 0xbc41758004994f) (w 0xbc417587f29953 0x24002888e9957 0x27c0e54cad921a 0x8b416c4caf820e)))) (q (q (q (w 0x9340048005045e 0x32ce3cf87c49963 0x2f9a65ac0610141 0x2f9e16e82d900c2) (w 0xeda65bc175076d 0x32ee1488cb997ce 0x32f643788771962 0x32fe2bf850f09ed)) (q (w 0x21dc00280090ee1 0x1400488929983 0x144450b4cc3924e 0x27c4494a178cea) (w 0x331e3df8c1c998b 0x332604e809f047d 0x1a92662c09d1989 0x5d44494c1f983e))) (q (q (w 0x333624584449997 0x181a667c5e50c19 0xcf41d94cd18bca 0xa0413d82d899a7) (w 0x335e1008bec99ab 0x13ca66cc3dd17b1 0x1c2c2434cdb8a1e 0x1040a444878b0e)) (q (w 0xb8414a86368083 0x337e321862a99bb 0x27c0e64ce1852a 0xa4415f83b699c7) (w 0x334e19a8cd299cb 0x339e2c7859110c1 0xc22674c2050395 0x155440a4ceb8db2)))))) (q (q (q (q (q (w 0x15544144ced90be 0xcd41b24cef92fa 0x26c04e800c99e3 0xec41704cf3813e) (w 0x4546714cf586ca 0x33e608b8a9499ef 0x174267dc25f06c9 0x6fc1db4cfd898a)) (q (w 0x24c04b8a9499ff 0x5e41db4d01822e 0x213c2cd897e9a07 0x13144084ce799ce) (w 0x72403183b69a0b 0x22cc1da4d0782ea 0x1e1461c48b38392 0x22ce68388b28f0b))) (q (q (w 0x72a26ec29f09b9 0x18ca683c9fd005a 0xb44fe4d09853e 0x2ece33d8bb29a17) (w 0x2b22686c6d91259 0x2eb408d4ac999ce 0x98c16f4d0f8a72 0x95423b4d119902)) (q (w 0xa741178cc11a27 0x8b268ac86f0522 0xb7416c8099012a 0x1dc268ac86f1a2a) (w 0xfd268bc099012a 0x132c21a4d1998e2 0xb416f4d1b898e 0xbbc6604d1d804e)))) (q (q (q (w 0x91c65e4d1f85ea 0x32f616582c70482 0x1612690c2951945 0x1ac3144d2382e2) (w 0x10ac26c4d258c56 0x18c15344d789ae 0x9ec1208cd505be 0x133421a427b8502)) (q (w 0x13360b98582854f 0x21ca26cc46b0c3d 0x117c4ef4d278b1e 0x96c18f4d2988d6) (w 0x34b630d86069a57 0x330430b8d2b0c0d 0x18cc38182c11746 0x2e8e2f2886f0f72))) (q (q (w 0xb3416581ad1075 0x220c31a864d1156 0x34be30f8afa9157 0x2da2698c28706c5) (w 0x2364348831f0d9a 0x121421887d917a2 0x2f04017803110ee 0x1ac3b884410886)) (q (w 0x219246cc5e510de 0xc7c6988cc1052a 0x10d427786730d26 0xbc5e088d908f6) (w 0x1dc422184410062 0x1ac2f2887710de 0x23641cf8a0291b3 0x2da6221877091b3))))) (q (q (q (q (w 0x34ce21a847b09e5 0x2da469984410ee1 0x1ac46c86790a22 0x23662f2887710de) (w 0x34ce27984810ee1 0x34cc33986bf17a1 0x21dc216843d0882 0x1afe2f288d90c56)) (q (w 0x2f041208ca30c3d 0x1a3c3b884430fa6 0x120427786730d26 0x127c35f84350c56) (w 0x1794437887711b2 0x32f418e8afa9a67 0x328c30f88ab10d2 0x144444a862b1982))) (q (q (w 0x21bc43b849f086a 0x95c43248ab8bca 0x90432686170c0e 0x19cc349851f1156) (w 0x1a422284ed169e 0x34cc43984850006 0x18ac24f86bf086a 0x21dc437847311b2)) (q (w 0x1a4c5d1451f8bca 0x14442768b4f0ce6 0xd8235fc5e50862 0x2bec18c88ab942e) (w 0x181a46cc2430c3e 0x19d418f825b1a62 0x14d446c869b1982 0x10d431e864117a2)))) (q (q (q (w 0xa8415184450d7e 0xb0443b886f0006 0x179428f86330f72 0x13cc3208bd08d7f) (w 0xa9246cc5e5086a 0x1f4c328831b05be 0x18cc3dc82c10e06 0x179428884311902)) (q (w 0x2d3c31d887c969f 0x2f04222860111b2 0x21dc43786bf16d2 0x18ee28f87b90bca) (w 0x19cc349868f0fa5 0x21f2347c43109de 0x11143478435178a 0x1ee4160887710de))) (q (q (w 0x18ec2f2851f0c66 0x2c740338b688d1f 0x147c319863b0d1e 0x1b6443a463b8bca) (w 0x18cc15088648d1f 0x218a28fc5e50a3e 0x147c3b846bf8a9a 0xc7a28fc63b0882)) (q (w 0x1b4c43e463b86c6 0x1ab41b1451f8a3e 0x18f430a84348fa7 0x187c215870290c7) (w 0x1444346869110c6 0x2f8c66083190cea 0x1ac150829b0f72 0x9fc43b886f0006)))))))) (q (q (q (q (q (q (q (w 0x147c4ef85e50c1a 0x219413187708537 0xa6c28f85e50c1a 0x277c327887c8537) (w 0x179414d862b0a3e 0x147e03481848537 0x20aa233c4670c3d 0x2632346c5470a9a)) (q (w 0x219634688370a92 0x23664ae8555104d 0x13525a7c555102d 0x25aa26ac42d0862) (w 0x28da432c86511b2 0x1efc35c4b69952a 0x14dc2308b848f7f 0x20d42a4898a9747))) (q (q (w 0x34c603182d8997b 0xb5a699c32306bd 0x14ea69ac28d0112 0xf846604d37888e) (w 0xa8450e4d3987c6 0x34c669882de943b 0x19a269dc29b10fd 0x30de2708c39186e)) (q (w 0x34f6142827f05bd 0x2b0a5f8c1d117e1 0xa745064ac3813a 0x2b2269fc3b5076e) (w 0x299a6a0c5890b06 0x7240e380270126 0x1fbc0fb887494cf 0xc041984a099412)))) (q (q (q (w 0x38c0a84d4385fa 0x146407185709a8b 0xf040f78a548a33 0x351e083888a94ab) (w 0x31422f5c41d0bd5 0x17c0434c518836 0x18762fb861c810f 0x1c9a644c1171911)) (q (w 0x282464e47278716 0x1a3634688d89413 0x2cda3e4c4190f91 0x4246a348d98836) (w 0x32760838cd6966f 0x33ea280c2950a01 0x17d43de4cd78232 0x1f6620d87d88f7b))) (q (q (w 0x2d22431c5f910c5 0x2b045e84b49800e 0x1a1e2f9868697a3 0x31da522cb151489) (w 0x1ac2424c7783de 0x1fca67dc6290c56 0x7d403947f3849a 0x179e00385e680e7)) (q (w 0x351e288869b0ce9 0x2bfa5fdc02717f5 0xc0be4d4984be 0x352e017860a82fb) (w 0x11126a6c5890b05 0x2e6e4ef85e51736 0x204a6a7c0030305 0x13143f64d51898a))))) (q (q (q (q (w 0x355601380a09aa7 0x355e1c483831961 0x33ea6acc00b1125 0xa4c11e4d5b8bf2) (w 0xa4e6ac83191986 0x2f9a6acc1e9108d 0x122c30f4d5d80ce 0x5a40e44d5f8c0e)) (q (w 0x2c8a6b1c09d1ac3 0x19c42f44b23813a 0x359e08481c69acb 0x18ac314806b0549) (w 0x35ae12f822c9ad3 0x44c5ef4c939926 0x35be0178a0c9adb 0x19326b8c3c71839))) (q (q (w 0x2f7a6b9c62b093e 0xbc41268ca90012 0x243d34d7585d6 0x18326bbc9a3000a) (w 0x30e44ae4ccd999a 0x19f44b64d7992de 0x1b344994d7b92d2 0x35fe36e89889afb)) (q (w 0x355616f8d311aa9 0x32c26c0c29505b1 0xd826c1c3d1079e 0xc7450b4d858222) (w 0x36262d88b2e9b0f 0x269a6abc5f51aad 0x362e4d1899f0cfa 0x1e9c52b867d194d)))) (q (q (q (w 0x362e6c580050012 0x17d400280090465 0x363e18b87f29b1b 0x36464df867d1375) (w 0x364e42e859512f5 0x5fa6cac67d11f5 0x32e26cbc3b700d2 0x98c2f44d99853e)) (q (w 0x36762048cb89b37 0x107420c842711ad 0x367e278867291af 0x2f526d0c4f11759) (w 0xf6c6c74da38902 0xb826d2c3b9076e 0xb41b04da78132 0x1dc26d4c31d13f2))) (q (q (w 0x117c5934dab80c2 0x36b629c853d153a 0x36be18583bb0765 0x2aca6d8c54d1871) (w 0x10dc3044db380c2 0xa401383628c13 0xee403082be9b6b 0x9c6d54db78766)) (q (w 0x36e6163862a9b57 0x9841af4dbb9ae6 0x353626d8d4c9b7b 0x2ece2bb8bb30d75) (w 0x1c926dfc6db10f9 0xa6c43d4dc185e2 0xa7c6e04dc390fe 0x371e08b8bda9b8b)))))) (q (q (q (q (q (w 0x19926e4c30d069d 0x33546c647bf8f7e 0xe446c64dcb99a6 0x35bc1af4dcd870e) (w 0x2e065e38b809adf 0x20625e3c1151031 0x20b4002882d0012 0x136c63083a89b9f)) (q (w 0x31862c2858102a6 0x1eba139c27314b9 0x37464cb8009000a 0x351a6e9c005045d) (w 0xe341c48dd59b1a 0x37660ab884e9baf 0x376e33287c30e2d 0x37626eec4c90869))) (q (q (w 0xf541d94dd982ca 0x93c14682d887ab 0x40c07888269bbf 0x2400288a49bc3) (w 0x56c0b2883a9bc7 0x379e0ac88449bcb 0x378440e80f311d1 0x7640ee88049bc3)) (q (w 0x260e4c18de29bd3 0x264c00480050ef9 0x1c2c6d685829bc7 0x11ac4e34deb89e2) (w 0x11944e34ded88c2 0x17f45d14def88ba 0x10d43e48895138e 0x1c2c58a8b1d1bda)))) (q (q (q (w 0x2fc22fec4f10b06 0x35941dc4ba382ae 0x2f540bd82a30c66 0x2fc614c8cde97ab) (w 0x27f214cc29913fd 0x337e2788bfb164a 0x35960e48027038d 0x36ea6f8c47b0c5d)) (q (w 0xa3a6f9c62b0caa 0x37d61d083a300aa 0x8ba256c4ad0c99 0x13846314df7821e) (w 0x11a4059804898c7 0x37ee14083069bf3 0xd561d9835505b1 0x107420d842917a1))) (q (q (w 0x37fe04d844e9bfb 0x31259ac2471669 0x2412700c2cd058e 0x24dc1dd83c31b32) (w 0x1b6c48f86cd12da 0x38162cb876c9c07 0xd42608c37f1821 0x1d5c18a873f01aa)) (q (w 0x351a06ac3f51a32 0x346406a830b064e 0x229e1e488a681ab 0x241414f8df31971) (w 0x1acc49b83bb0786 0x7240b48a369a33 0x20044268caf0136 0x78c0fb81ef10e2))))) (q (q (q (q (w 0x381e0fa8827039e 0x22ce0b588b3038d 0x35cc6f982cb1971 0x2132704c29f0c56) (w 0x78c0f788711166 0xfd41fd83bb039e 0x382e50a8905126e 0x299e426816b14cd)) (q (w 0x38362cc85970edd 0x259a707c4810c65 0x1b4c4b34e118db2 0x2e5e2a98b969c27) (w 0x1db2702c5991c09 0x1af435d848f0d06 0x381c5cb8e050b9e 0x25744af89351196))) (q (q (w 0x1e7c709896b0786 0x1ea43ac875f150e 0x381c465448f8456 0x38444ae848f1796) (w 0x19f406a4683920a 0x1ae44748a7f1af6 0x25ac31a824f04c2 0x1b4c3158df305b2)) (q (w 0x178449b8e09053e 0x259435983f112c6 0xe7c11587ab0e7a 0x1d6454388cb0d06) (w 0x35468c88ca81ab 0x200206ac9650bc2 0x7bc413887114ce 0x73c0fa81e303ee)))) (q (q (q (w 0x209c5a58a368e7b 0x234c1b6837b11d2 0xf341e5884d0dd6 0xd9c1fc83bb0792) (w 0x1cf444d895f1c16 0x38444ae868301aa 0x8ac3d5896512c6 0xdee708848e81ab)) (q (w 0x18d435e8b971c09 0x24d4465829f0c56 0x1ea44b285e112be 0x1d64543896b0456) (w 0x1cf4369875f0f3e 0x24144b386d912ba 0x380c465437b86f6 0x25944b3837b091f))) (q (q (w 0x35ba1bdc0d505c6 0x9845ed860d1a62 0x381c1fb836714fe 0x232c4b386d912ba) (w 0xfc44b185e1126e 0xdec70983c305c6 0x98453f468381aa 0xa7c70182d907ee)) (q (w 0x1b4c4ae873d1196 0x1a0c48289670db2 0x25941f8896306f6 0x34ca06ac0d505c6) (w 0x9b4128437b8cbe 0xd9c6de8a7e8d07 0x20061f88e0707ee 0x98468e8d31146d))))))) (q (q (q (q (q (q (w 0x11745e0482797b6 0x185c269484d8c0a 0x94600d82509137 0x3544b686cd12cd) (w 0x181c69e8d5e81ab 0x35be36d896694cf 0x380e1b9836b0dd5 0x35606a8d6f123d)) (q (w 0x28326b7c29d1b6d 0x34f4698835f0056 0x18346af8285050e 0x6926dbc79504c2) (w 0x26c0e44e0980ee 0x384e15082dc9c23 0x32042224e159606 0x28da70bc48b0c1a))) (q (q (w 0x25453e4e1984c6 0x32ce659866494fb 0x108a70dc6e91c19 0x165c273877b172e) (w 0x1aec06e858f0b32 0x25a46bd86630cca 0x257406a895f126a 0x25ac366896d0db2)) (q (w 0x110421a40d58da6 0x28dc5e28c810256 0x19ec35d858f12b6 0xe8418585110cea) (w 0x2a943148d25051a 0x1b644ae893712c2 0x25b436d891f0786 0x181a06ec9670d9a)))) (q (q (q (w 0x19543278e151c32 0x258c06ec96701ba 0x1d6454387570e92 0x381c366896d1796) (w 0x1b6c48f86d912ba 0x17944b1495b92ce 0x1e7c06a895b12bf 0x1d643af87e9150e)) (q (w 0x25b41e18bcb0eae 0x1b644ae8e070d9a 0x256e4b386db123e 0x28da4b0c48117a9) (w 0x385416c82dd0052 0x259c366895f1be6 0x257e4ad8905053e 0x182c032802b146d))) (q (q (w 0x36bc06a4bd593fa 0x1fa4543879f1422 0x1d5c3ac875f0e7e 0x9844748a7f1c16) (w 0x381c369896b049e 0x1b6c48f86d912ba 0x257c4ad8905053e 0x23a64b386cd12da)) (q (w 0x196432a8bd50c5d 0x259c2f488e905b2 0x257c4ad8905053e 0x2f565fb875891d3) (w 0x346431583f90c6a 0xa7c4af8d7b11d2 0x2574703895b120a 0x247c366896d0db2))))) (q (q (q (q (w 0x259c369896b0db6 0x2a1c3cf80d491d3 0x1d5c3ac875f0fd2 0x23a647488ca81ab) (w 0x256e13083671881 0xb7a474c8e912c9 0x2a1c06e495f84be 0x17943ab87590e92)) (q (w 0x200418c8a7e81bb 0x226c44e80dd07ee 0x258c4b285e51a42 0x25b448283c30da6) (w 0x1b644ae8e070d9a 0x3764b386db123e 0x352400cdb512bd 0x25b436d891f0786))) (q (q (w 0x209c4b1489d8d9a 0xfdc1b38a7f104f 0x23a417186d3113a 0x381c366896d0786) (w 0x1b6c48f86d912ba 0x37648280dd12ce 0x232a44ec169167d 0x385451b40dd81ba)) (q (w 0xb7401489630bca 0xb8c4b2829f05b2 0x257e46580dd11d2 0x29fc47482e3104d) (w 0x257c06a83f706ce 0x1b644ae80dd0e7a 0x259c36986db123e 0xb8c4b2848f1196)))) (q (q (q (w 0x372a06ac96711d2 0x367206ecb35053a 0x584370448f8806 0x209e12b8d2c8e7b) (w 0x1c8460c48cb8bca 0x139e273866891d3 0x13ca4aec63d1be1 0x2eca4afc6790a22)) (q (w 0xb7a4b2ca870f1a 0x93c508496b8112 0x2cd607f86e094ff 0x32c00b84510ec9) (w 0x1aec24880510a16 0x6dc0da85cd0b9e 0x1e7c3ee818b0312 0x1d443a4870f0dde))) (q (q (w 0xf1c0ab859b0746 0x14639586e4802f 0x32e3ab87491625 0x173c3d1871d175d) (w 0x12465278b128313 0x2cd2387c15d0e79 0x1a04332472b81f2 0x1cf63d482390456)) (q (w 0x1b92438cde110e1 0x5944b24b358e56 0x2ece0b28a6d0b1e 0x2fde15e82c70c5d) (w 0x309a153c4c9054d 0x30661d283a101b2 0x309e044828d1565 0x2832620c07f0189)))))) (q (q (q (q (q (w 0x2f6c1af8d311a3a 0xa1c5dd4d1984c2 0x34b618c8b9e9777 0xd7a6bdc0e30351) (w 0x34ca6cec337067a 0xe146a24daf84a6 0x381e0328bf69be3 0x382e42e867d10c1)) (q (w 0xc5270ac3711085 0x163c4be473b8e76 0x1ad43524e19938a 0x387e3e683f71c3b) (w 0x199a710c0230299 0xa744684e2389c2 0x4384816691a3 0x103c209852c8003))) (q (q (w 0x1c2616f827482cf 0x38961718089049e 0x36611480d90e75 0xdb4114c2e707f5) (w 0x40c5c58ba48e77 0x389e2c786ba9717 0x26e2322c6450c5d 0x21e2714c9b10bca)) (q (w 0x215a14dc87b0536 0xa7c6d34e2b8c1a 0x38b612789fc9b4f 0x10e42a284c316c1) (w 0x17342a388109c5f 0x354c6174e3189fe 0x35446174e3390be 0x38c4719859b138a)))) (q (q (q (w 0x38ce262880c9c63 0x17dc4a08bc11325 0x182a4a0c5f5085e 0xbb416e461b8c36) (w 0x2bd463d881c9c6b 0x2bd458d882098f7 0x378407b88169637 0x246e94e378a46)) (q (w 0xf644c14dd3849a 0xc0c3f94e3987ba 0x10dc6144e3b85fe 0x38f6560899e9853) (w 0x18ba71fca751849 0x8b41af4e418902 0x204c2c788029c87 0x349e69388829007))) (q (q (w 0x391642d83cd137d 0x34ca723c06102fd 0x17bc3504d3384b6 0xc2c6c24e498be6) (w 0x107420b86049c97 0xbfe17f8c409c9b 0x6aa14bc297076d 0xc0bf4c4180fe)) (q (w 0x39464538e0c9c9f 0x61219dc33b0fe5 0x17944d94e538006 0x2040d34e559356) (w 0x396628f84ae9caf 0x169c72dc0e5034d 0x390e5068e429cbb 0x2f7272fc0711c19))))) (q (q (q (q (w 0xc646c24bdd871e 0x5bc4524e61870a 0x399603b80c09cc7 0x1fb272cce590355) (w 0x1a9a733c1ef03ee 0x70a734c3710a8e 0x330204bc107012e 0x217a0e1c3db07ae)) (q (w 0xdc46bb4e159c2a 0x3940a84e6b8662 0x2400287a49cdb 0x2e1e0b48b869cdf) (w 0x39c600480050f41 0x39ce18684e10cd1 0x22c44cc894b14b9 0x39d60b487ae94bb))) (q (q (w 0x39de4dc858f12ed 0xb261f682c9034d 0x211a73cc39b029d 0x5bc4494e7b83ae) (w 0xaf615e8dd29cfb 0x39fe0eb81e10fd9 0x257a740c02d0291 0x14342b74e838fe6)) (q (w 0x39fc39487ee9d0b 0x39fe0e988508e53 0x3a1e20c84810475 0x3a2641981f51259) (w 0x3a2e0f181dd1041 0x3a360f181f5102d 0x2282741cd8d1d05 0x39c2747c009000a)))) (q (q (w 0x25cc7474e719336 0x3a3e2aa891692e7 0x131440885550fd5 0x1ee2748c5cd0b9e) (w 0x2712749cc8d0582 0x207a74ac8390aaa 0x166c42f4e8f9d1e 0x17342c78d509d2f)) (q (w 0x166c42d4e998ba2 0x163c74a4e9b937e 0x3a5c4e24e9d9d22 0x3a7674e8e989d2f) (w 0x3a7e0f081f3102d 0x3a7c3f781dd0fd5 0x3a8636b8d769d3f 0x3a8e10882fd0815)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(11,20771215915279992755492794126762762269),(26,12215115830),(27,14564114486),(28,1058448728715903115),(32,65289410570967669760229511),(40,10884029392041627942946),(55,309517654212968340240143351840),(56,123615100291544634567647238),(57,4464548965583463874585),(67,111611974123661),(75,5903674260600472608903),(86,11806479223652350337056),(101,11843327642267988451354),(104,114859759342597481028821024),(106,1753174),(107,846853145309220565352855535686),(108,282270278373146871828672757766),(110,614086873110203745706987159691),(111,37781330205425513064038426),(143,963870386017198219),(147,1013412731167154318),(149,71032915212461105579409543),(175,29319845736440270149992480),(179,188022327369750),(190,837756402579759239),(196,29319845686869884500394001),(225,6973711525362110013470),(260,1013397337400287374),(273,9262120995),(276,11806208971938969419793),(277,2900067),(278,106663836205190),(279,106664104640646),(280,102266998014131),(281,15234842758),(284,14905419600110310195234),(285,106663970422918),(286,106664238858374),(287,106664775729286),(294,107214464712872),(296,161630893957143),(300,100616656593031),(307,819750800968704134),(308,1035927981128999046),(313,16617053857906804222971016431100248073),(314,174),(315,8412728729037172129949),(317,1053944579802652841),(325,70124486732194071539032209),(327,163830185680906),(329,4929100957977402469016370397888576),(331,846779545893945483),(332,8966176069101918019757),(333,16308748318),(338,837765199746654346),(339,8892357580805304238225),(340,1053944579064422538),(348,1540314091594899538),(349,851283146058317978),(350,1026919682966642856),(351,103915594293390),(356,41875144472763757057525538908229812372),(383,72845455256526777952116878),(392,222104033484806),(393,102816485294234),(394,11289920815357093109778),(399,102266796671155),(400,133053122248883),(401,133053390684339),(402,133053390700723),(406,1715924790516842528),(407,212523165492200682788326650029407069528578917757329434),(408,819754099772031030),(409,13651153631026661310546),(413,1103507265045233832),(426,56826413437437686773571754),(443,132503365976118),(445,6863017558368784269427),(448,29319808829438021958082586),(467,1058470172011749515),(490,1139516821147631786),(510,1558296054712647751),(515,869296443579613326),(527,37783211944482009621430304),(528,133605831155925),(529,14794739153262386675778),(546,117661167575174),(547,126457260597382),(548,1094478076094881962),(551,1085463728873414798),(563,1117024664621293736),(570,127007620407462),(571,792729752825897095),(577,128657491853515),(578,119860459298954),(579,1053962723422060682),(580,128657491845258),(581,127008761258150),(583,7158205998143471173793),(584,15385102504420222361626),(588,3579078226248215027729),(591,129207784546474),(592,12765561280206010277917),(598,1135039063398908045),(614,990912328639144093),(617,1044962122311000233),(618,131955691233424),(619,131956429430928),(620,1117024664621359272),(622,8670987648018593210506),(623,1139516821147566234),(625,1058449279075868826),(626,113647550331341190040584248),(627,7505328435577908255056601729613842),(628,12470512453668838203410),(633,119861130461395),(634,133055269994707),(635,133055538430163),(636,1094503917571219669),(639,1585320401322639377),(640,1085496714558021774),(643,819708462857895969),(648,133605831123122),(652,74961665934843113161072789),(655,981896331680530587),(673,122408203798455938494070850),(685,9187505488733838868674),(690,71032730754029767500349595),(693,8412728726838417309849),(694,12987070831177367224400),(713,124807925784691),(718,2028478672963555933725056765018140),(720,1058469622188712090),(733,1135030266232520860),(734,1094495120471548054),(739,29319845722928921511723030),(740,9187573052624927908041),(745,299616551934913576221182001177),(753,1058442130840871051),(755,68613440138143526198296711),(756,16242229475),(757,16242262243),(758,15369060486),(766,8966167083895043580058),(772,1040455769877454919),(776,197919140020264),(781,1121523314097201318),(782,1080992019110232231),(783,1117024664621220008),(784,12214255646),(795,8633913992245169733770),(796,200118431744044),(797,6863017556719449718934),(802,1058458625931321514),(803,1135039063399416012),(804,1135039063399415980),(805,1135037413930401964),(806,1135039063399170220),(823,136355885244595),(831,13872496542212319518776),(833,161631497936902),(835,297140974714950986839901093940),(836,2515308503280075497729613917339700),(837,1418702609883824188),(838,1008923974476701785),(839,132501755133982),(843,1135043461982863572),(844,1117027414004367540),(845,1135043461982617780),(856,1121530463204868153),(859,309521584070535900715809177632),(863,4464634531228745654297),(880,14351864145614343323654),(881,13651153631026661179442),(882,14315123789751604543522),(883,14942159955973048975366),(884,15089733908562725388294),(885,15089887040847405711394),(886,1085463728604979342),(887,3514655),(888,3547451),(889,37782916774058281973399612),(890,136901411995702),(892,3481873),(893,7121294492848293650486),(897,76171292834334579537576138),(898,3514649),(899,3547417),(900,11812520078),(901,120410617782426),(902,3416349),(903,117570471193471488694116358),(904,601709892008019875145216262338),(905,3121439),(909,9150593972441799458873),(910,3547423),(911,30225064172449968842620944),(912,14647165183078376472610),(913,7969961801734012715143),(914,1040428282691272873),(915,869296444452053046),(916,711654512695975969),(917,117570471175457090184601610),(921,68916852301775236653883546),(923,3186995),(924,8966203116541158547657),(925,11806208971389213605905),(926,8195009592078595277545054084071458),(927,3383607),(929,3449143),(931,3547447),(932,3383611),(933,2810171),(937,13872496542762679066649),(938,9262121027),(944,3547457),(945,3252579),(946,2028448957264014187361744988487686),(947,1135043461982617789),(948,73450951463264434129682626),(949,1040450275608019079),(950,14942313105852063088706),(951,15052993570294320398402),(952,86870680715294),(953,3383631),(954,3481935),(956,3187027),(958,15436169350),(960,3383639),(962,284755528881373903497283764246),(963,3514711),(965,71032767710572707816292511),(966,3416411),(968,3514715),(970,1044962122311065775),(971,133050169081970),(975,3514721),(976,16107257990),(978,85771169087516),(979,136348703965304),(982,7969961822627082592394),(983,15704604806),(985,571996609764109550677930729494),(987,8929066404873313271962),(988,1094504467595583690),(989,15705358563),(990,1090000867430719627),(991,37783212025555599678210098),(992,3416435),(993,3449203),(996,1026942225639629000),(997,436897544447148049),(1000,87971601760395),(1001,1121524412602171542),(1004,69823509818040105039192202),(1005,11585118278274758623261),(1007,1089973926376063130),(1008,102266997989527),(1012,3383667),(1017,1026919683100868776),(1018,972895730502123655),(1024,828762948562706567),(1025,9298140877039728304144),(1036,83572145831960),(1043,1121523315976298665),(1055,11806208973589243494429),(1062,8560329705974331482306),(1073,72846525446946367144100034),(1074,1117015867252736089),(1080,7896026205551489368087),(1090,29319845686869884500394006),(1091,36574286084320138514137113),(1093,100064820248630),(1095,102263843504186),(1097,105562378387520),(1098,133605831188693),(1099,87971601694747),(1100,8296213655892576140887563882840074),(1101,1085494518957334697),(1102,720663362090967179),(1104,119856029548634),(1106,123154564431968),(1107,123617277192009961460531234),(1109,76171477315281164491440278),(1111,1022417731398590602),(1113,7158183480144327598237),(1115,916177787583101432530488442964),(1117,544757696257672149703024877708),(1119,1135006073687965820),(1121,7158178967198448566406),(1124,914334090999840907),(1125,9187573052624927580329),(1126,1139544311555645621),(1127,777500098112323837167787278395),(1128,846779546028187787),(1129,1058449279075721355),(1130,8929282601297611768013),(1131,1135039063264878779),(1132,1026942225236975816),(1134,8929264583050610270409),(1135,8634067138824306376842),(1140,32946918275615548856664098),(1184,1876182),(1197,1040432130981044275),(1198,1085496717511073962),(1199,1094498968896454834),(1200,1058472370967634059),(1202,1032515441575152628765896966170),(1205,96768768655375),(1209,981883686357368922),(1217,1008905284121591904),(1251,1094495120471548102),(1252,1026942225639678146),(1253,3383583),(1254,2629919),(1255,1445673074652561430),(1256,1117019166458708057),(1257,1292568831210160160),(1258,1117024664016846937),(1259,1589806406348177440),(1260,1292568830941724704),(1261,3449209),(1262,1697892797673570336),(1263,1094503917638443206),(1264,8412692696941886718105),(1265,26599578134303431016497166),(1266,3088737),(1267,69823878784448976383066262),(1268,36574286124865180886564896),(1269,12986944725439260139551),(1270,2892063),(1271,3088695),(1272,2892091),(1273,19647258443765338347929626),(1274,74962256293719262832951494),(1275,1026940026280878283),(1276,1094477526137757862),(1277,129758144512043),(1278,1058448728514674830),(1279,1094478076094898346),(1280,1080949676838461499),(1281,1058439931279917086),(1282,1040450275608043655),(1283,9298023808193931870364),(1284,1008911880251637793),(1285,1044962120431952007),(1286,106664641511558),(1287,968374535870169230),(1288,11437526296992653131814),(1289,1094498968695120022),(1290,11806479192865622130736),(1291,9298276039463032791218),(1292,109962371203209),(1293,118211527385238),(1294,1062978716488294539),(1295,1085496714558021771),(1296,10551974489564368805902),(1297,9298023808193931911324),(1298,2629947),(1299,1445688469694595114),(1300,309514328670813196232205615135),(1301,1139543212648317130),(1302,19647258394216945615552526),(1303,37782916796570231252451357),(1304,968361891486441614),(1305,968361891486449817),(1306,8412710713539151020189),(1307,117657006293078),(1308,1134994526869438588),(1309,8929206034605851328662),(1310,65289669010057027776749704),(1311,2892097),(1312,1445708812874547232),(1313,1292586425543950368),(1314,8412701700842472407194),(1315,707150362641645626),(1316,3383643),(1317,1094498968359354550),(1318,2842939),(1319,3416379),(1320,2580767),(1321,4612208486017445355549),(1322,29319845686888028321480733),(1323,138547727220860),(1324,6862904954082770862138),(1325,1013428126947156118),(1326,72538648572195291275821096),(1327,878304192523108507),(1328,7822338331541016494214),(1329,14765744323),(1330,36574286156372784414244886),(1331,74962256293718159898493070),(1332,36574286084320138514333728),(1333,2629943),(1334,1414228693312036890),(1335,2810167),(1336,1292563883072208918),(1337,3449175),(1338,2810143),(1339,26599578080272879938953242),(1340,9298240006267967611082),(1341,2547999),(1342,792729753295659147),(1343,11437733493362508881970),(1344,1040432131183337622),(1345,9150593984536427307062),(1346,2892119),(1347,3416445),(1348,14315123807345938333762),(1349,788217906391629963),(1350,133606032556210),(1351,16309330098),(1352,103366643826827),(1353,29319845722916825407553568),(1354,968374535266058374),(1355,1058448728581857446),(1356,788217356300238987),(1357,842269348257251467),(1358,14430003350),(1359,1062978718233223343),(1360,18136064262251954405949466),(1361,18136064257745605194104854),(1362,1094504467595583658),(1363,1094503917571162290),(1364,138555177115772),(1365,138551418560636),(1366,1085494517078286505),(1367,14832607381),(1368,1044962120432017583),(1369,1040432130981970062),(1370,1134992872366907451),(1371,623996742166823858302160109778),(1372,1135035759427330109),(1373,15503745190),(1374,19647110820264355939139598),(1375,30225064149931420949954570),(1376,16309330130),(1377,842269899086880907),(1378,66498742218954119836795020),(1379,1040450275608092807),(1380,1135030266030686301),(1381,72846304000435343800713352),(1382,3039547),(1383,6494024117452704669832),(1384,716158662750707862),(1385,968361341596418201),(1386,1116998273120780461),(1387,37783211921949166198521888),(1388,3039543),(1389,972895730300870791),(1390,869282149794267286),(1391,19647258443769736931311642),(1392,58337054090517623562469515),(1393,1693481561117065272),(1394,87421510336535),(1395,9298275992726473170974),(1396,977373487780929670),(1397,1117021363333701687),(1398,828762947891413043),(1399,8633913992245169840270),(1400,119311374540934),(1401,9298167940976341516444),(1402,1116976274834137143),(1403,1035946125889290383),(1404,19647258443769736394440730),(1405,8560329705972183711912),(1406,3121467),(1407,1089973376687325334),(1408,129207784136843),(1409,129207784038539),(1410,1139543212648317098),(1411,96216797241383),(1412,1035946125889290374),(1413,7084261359569871495198),(1414,1116999922856960055),(1415,94018982895755),(1416,96218677321870),(1417,11585073225236054728730),(1418,14698438810),(1419,8929264565456209174663),(1420,1040450275608289415),(1421,1116998270905163831),(1422,1094495120404332698),(1423,8412728729038447247554),(1424,7084252354570109820987),(1425,792729752423358603),(1426,118211594215559),(1427,8412710712439907877058),(1428,118211594494102),(1429,10551929440923711389721),(1430,8855301946026721869968),(1431,8412728726839155589314),(1432,1094498968963571890),(1433,7084369442662863298611),(1434,16616688722534411402086030355577626634),(1435,716156463526002742),(1436,13872496542762007986201),(1437,8302030240298048897163),(1438,1058442130840731787),(1439,720663361889640587),(1440,1094477526070509718),(1441,100617260679225),(1442,1094477526070542490),(1443,1094498968963571893),(1444,8412683683694915035271),(1445,1040432681274515591),(1446,1094498968963555482),(1447,5829855740962542395422),(1448,1013430326775750810),(1449,133056142303399),(1450,309504657042854804172140847118),(1451,8634067138824709439682),(1452,16926990841650492131688462),(1453,11806479192865420607517),(1454,986391685037965471),(1455,109412682498185),(1456,29319698144468883111936022),(1457,10551947470165694996502),(1458,134702725243050),(1459,1292586425275514912),(1460,824241204443005014),(1461,10551803340134145040406),(1462,36573843403007411857326112),(1463,123153624793184),(1464,68916704768357243251392650),(1465,515043509127709532471063355532),(1466,8966135553749580988598),(1467,1013413832088191132),(1468,29319845736440270149648410),(1469,1044962121573015718),(1470,1139539913509396685),(1471,716156463458951310),(1472,73450582312183786861117594),(1473,986376289995956366),(1474,8486475169637500256450),(1475,5866771764703841624203),(1476,102815746965565),(1477,26296202859679909463449626),(1478,29319698112917294823981078),(1479,61057026490673648194666635),(1480,8966176068551893532811),(1481,3652752582862803386374),(1482,1085494518957400233),(1483,1585333595798052896),(1484,1873550777474809888),(1485,8966176093294126874824),(1486,29319845686869884500393998),(1487,1139544311555596466),(1488,87421510402081),(1489,10551803352778528759833),(1490,10551929453568162258970),(1491,37782510927659966457446429),(1492,87421510336545),(1493,914318695958003851),(1494,118761685926023),(1495,1288047087694594065),(1496,8929215044004330766538),(1497,8458542304514273450104985848602655),(1498,824256049930616982),(1499,11806479192865622130720),(1500,1121502422369616022),(1501,1040455771153162409),(1502,1121523315976364201),(1503,1121529913046130869),(1504,8560329705974331408578),(1505,896316943107276935),(1506,1085496717980950733),(1507,7932816107608877383704),(1508,62870046267194771252543623),(1509,11806479192865622065184),(1510,8929066404873044705419),(1511,614085967264501865862003212471),(1512,9298276039463033012434),(1513,36574286156395326617550880),(1514,1445724207648178236),(1515,11437373169657520209951),(1516,8929070911221921120426),(1517,1040432681274695830),(1518,65288746528717261354746001),(1519,873794544507895942),(1520,309514329630174497402702397472),(1521,8523413684433464967302),(1522,8043465016613079097377),(1523,873795096478564507),(1524,32946918311657541894422572),(1525,31737992437986521172475938),(1526,720663361621205127),(1527,1058466873409224843),(1528,1139539913509134509),(1529,130306826453197),(1530,1013428124329910414),(1531,129206173704365),(1532,544757697290793403921059741836),(1533,118211594018951),(1534,58337496812368794716569736),(1535,1585320401323098183),(1536,1058466873409249419),(1537,13873572905823675023432),(1538,1094478076094898330),(1539,972895731106177177),(1540,9335079443521531822237),(1541,53199119357155448965939336),(1542,1666456664415027250),(1543,68915893012521213693763723),(1544,11806461196059701379097),(1545,1040449725516931207),(1546,8929206035155875692742),(1547,8670987639222433071242),(1548,52174511276858908223245567086349860904),(1549,1085494518957662409),(1550,14020088512500852293692),(1551,36574286124867380446691360),(1552,968361891486351495),(1553,93696068076206599713513494),(1554,10551929453568162258958),(1555,1040432130980929551),(1556,127004733939783),(1557,11806208973588706598929),(1558,103916332564659),(1559,12987052816778589241376),(1560,8265127720761850642528),(1561,133055538471123),(1562,74962256293719262833090758),(1563,34760233285634986286137366),(1564,12618090910408166268950),(1565,12618090910408166268998),(1566,309521584070535900715876286496),(1567,7158183480143924772998),(1568,66497856833787026402918545),(1569,16926990841650492131713038),(1570,8929093429220057890970),(1571,37783211994024354570240032),(1572,824246703410585742),(1573,1117024664621359281),(1574,614091710584585833374241325254),(1575,9150688574425945243852),(1576,116009685147786),(1577,16980033590),(1578,9298226489421435928732),(1579,1135039063399309484),(1580,1040450824424702118),(1581,6715331001493094449206),(1582,55012028466727876450893878),(1583,819742553087795254),(1584,544759813427198308464242081834),(1585,111829918476942290041921591),(1586,8892389100502855794830),(1587,129204025663563),(1588,11437499272096421175334),(1589,547230554390646771201988477067),(1590,128107534688406),(1591,29319698112935438443741216),(1592,1445686270402904102),(1593,8744666513181148037259),(1594,12953501750),(1595,4612122915974116933661),(1596,76171182131347190535766170),(1597,1116992773347090489),(1598,76171182131347188388020378),(1599,1058448728716075162),(1600,127008760782983),(1601,106664104779910),(1602,309514329630138468605683433504),(1603,1040450275608436886),(1604,824246153117778006),(1605,1040455769877831815),(1606,1094503917571096746),(1607,15100985398),(1608,12214599734),(1609,7158165463547801493642),(1610,133055739773139),(1611,9298140864396686942298),(1612,12617969311018801094687),(1613,62871706577752443885592712),(1614,87421443252359),(1615,1080966175754780699),(1616,12987070831177165439005),(1617,1085496717980573866),(1618,26296202859679909463449614),(1619,1089970077414260850),(1620,8412584591307564245127),(1621,68915929924028158407221423),(1622,837768498281513018),(1623,788217906391621767),(1624,8412526042313250930856),(1625,1589834447854518322),(1626,711653962940539014),(1627,846779545692659851),(1628,7158183480145401471146),(1629,7158183480145401471149),(1630,8929233021562488823895),(1631,133055739748507),(1632,810742502202261534),(1633,864790096045736000),(1634,864787346394046528),(1635,13688047119174080364604),(1636,873797845257543823),(1637,7084391984856363483200),(1638,1040455773099180166),(1639,1094503917571063974),(1640,1094503917638443174),(1641,102816753819818),(1642,101716571013289),(1643,968374537145409671),(1644,76473487157030168680571050),(1645,121510666354899),(1646,6862977020473640075402),(1647,73450914497709894297575559),(1648,1139539913509036205),(1649,788217356300238983),(1650,842269349196808334),(1651,1135026963334570077),(1652,1013397337601654926),(1653,8301899621616076521616),(1654,9150287705671201398812),(1655,9150566928848098377817),(1656,833266548525547670),(1657,96217938911248),(1658,56524034363536096271450254),(1659,968370137823658119),(1660,968374535870038150),(1661,1062978719844090060),(1662,1585320401054203921),(1663,6936818038314403881103),(1664,968374535870095503),(1665,986391685037899935),(1666,1116971880478941265),(1667,71031291772860937777823879),(1668,1058470170803527855),(1669,8670811983991209574535),(1670,15101067328),(1671,7969961829223346978968),(1672,1040455770549117063),(1673,792729753027223687),(1674,56523923687580201645121566),(1675,788216805940387870),(1676,8523269561548874842287),(1677,8412728724089973784721),(1678,96768768532615),(1679,8892141388779454971934),(1680,1085496717980590253),(1681,990912328102027403),(1682,129758144512139),(1683,9298140884736309698590),(1684,1094503917571219657),(1685,8523233530552564129959),(1686,1139544311555612853),(1687,614090803558139179633424580776),(1688,96768768655499),(1689,73148535320217816925634729),(1690,792729752825061391),(1691,8486475169636828758150),(1692,7121294485151041167390),(1693,1058472916629209118),(1694,128104850071694),(1695,7158183480145334190214),(1696,9298167934925336166493),(1697,7121262966551994310710),(1698,65288783476248604570755208),(1699,9298276039463032750258),(1700,8929061901823173116039),(1701,1044962118284271751),(1702,120406858768467),(1703,981886983818403975),(1704,1134986279256858705),(1705,702640713217220636),(1706,6494042135150621548688),(1707,68613661539609205741576364),(1708,7084252339176946802713),(1709,1058471821681836236),(1710,873795096478441611),(1711,9150666051479267508390),(1712,720663362090942603),(1713,788217906391654539),(1714,87971601793159),(1715,824246703410593945),(1716,8707921672960638042284),(1717,873798944769237130),(1718,58639654547857848767987850),(1719,842270998598623371),(1720,114852565094406981989916701),(1721,9298240006267967209642),(1722,8412584591307564245134),(1723,1116991675178483832),(1724,846818694760842776950768074774),(1725,66497856869815823421882521),(1726,132504037064768),(1727,16107708512),(1728,1058442681200779430),(1729,68915893012529460567990440),(1730,968375087236792473),(1731,76171477315281164759933111),(1732,68917073748281861346967709),(1733,76171477310752275358351477),(1734,124806650757288),(1735,8412557571359201657000),(1736,1135040163111444597),(1737,8929206002164486258781),(1738,9150404784419448447030),(1739,65893947393870761792094364),(1740,8670843516337842946223),(1741,1089995916138832007),(1742,103916131229862),(1743,1099011914909573335),(1744,1094495120471548039),(1745,1058466323049701515),(1746,68915671624569631903293594),(1747,8670811983992216232071),(1748,1094477526137757831),(1749,711653963410300958),(1750,8412710711340798935190),(1751,73146875104243433854066857),(1752,103367622207080622914215958),(1753,8523220017004298854539),(1754,101167351849095),(1755,74962256293718161173700783),(1756,1058470169125691562),(1757,9298240006267967250602),(1758,1040432681274720431),(1759,12953305118),(1760,1040437628540108969),(1761,127004197142558),(1762,8671010152272834715817),(1763,8523364137141049614495),(1764,11437499272096421175318),(1765,8375664084311025746090),(1766,1121521114201645228),(1767,810742502202212376),(1768,128654941454504),(1769,1026919682631098536),(1770,76171477315255875388407976),(1771,623995229164649726271867469996),(1772,981870484633411611),(1773,1292596872448065586),(1774,72846193301957052722593937),(1775,96768767647783),(1776,963870386016215063),(1777,126455918198952),(1778,711654509138894875),(1779,6862891406993494630427),(1780,1008885483583037465),(1781,8966144560948835467414),(1782,1094502817254269129),(1783,1094495120404390089),(1784,65288746582760457151651976),(1785,1135036313881682090),(1786,11585897383967863488556),(1787,7932973744041330139274),(1788,941344690694856838),(1789,8855301948225745174700),(1790,138555110088899),(1791,1085463728873529489),(1792,8744693534779314937998),(1793,123617129618052973334986786),(1794,122408351372412926619615298),(1795,1058443230822129803),(1796,56825417187140972093513867),(1797,9298248970029465772060),(1798,123315045737123898500644930),(1799,1058470171944239243),(1800,788217906391629969),(1801,1058442681200525451),(1802,9150404801458388541468),(1803,1040455773099180175),(1804,9298276025712023183453),(1805,20771215915288153484462596383238602758),(1806,113643639274780257918885944),(1807,8357145076113027251948350610014240),(1808,65288783413194361027068039),(1809,13651113095329869389874),(1810,3288653839),(1811,14020088509750865256508),(1812,138554774413436),(1813,1017922378578231324),(1814,1058448728514478119),(1815,436896997509955606),(1816,871585959133831136440144814112),(1817,131951059804241),(1818,788225053955334286),(1819,6715326495140123959319),(1820,9335061411529963667552),(1821,8892357563211104788625),(1822,15369650290),(1823,12654858277971051143182),(1824,1062978719373934731),(1825,873799495061684358),(1826,1135039057962213437),(1827,981871590655615119),(1828,206716307021912),(1829,968375087236587571),(1830,15571148995),(1831,981871590655615111),(1832,20771215915288153484462613428554760226),(1833,981886983952621703),(1834,16309420259),(1835,66498483964537087903039633),(1836,321263112565330333312722423503567937839244),(1837,66498779112442267255906444),(1838,66196547657538609962229900),(1839,170157800778040553344717702170278820536326),(1840,1094492919233421465),(1841,8264983604474263158880),(1842,62870046285209169762017416),(1843,702640713217089569),(1844,113643491624268673533354039),(1845,74960116241692341310070841),(1846,65289853400915678606860424),(1847,8412526040113757782044),(1848,131953476337832),(1849,111829881506892948957519927),(1850,1053929734516465798),(1851,1135035763588341853),(1852,41210449345230768672792641907717226632),(1853,7084252339176946802719),(1854,7084391983756851855424),(1855,8264843959342521901073),(1856,65288156192370657376403591),(1857,73450656238788712510881960),(1858,9150593986187843231944),(1859,1058466322579792006),(1860,1080969473886527521),(1861,864774697848676383),(1862,711652310518341665),(1863,9150422813660022513722),(1864,106394622395774242019573792),(1865,1094503917571096749),(1866,9298275989428407902297),(1867,9298275991627162722397),(1868,106394769933672195751084064),(1869,1135039057962475613),(1870,871585959133813122041635364896),(1871,711652313672720417),(1872,869293695673106552),(1873,7121289990348513452177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576960,get4 s2576960 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576960 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a961f183e112e5 0x2f42753c0271681 0x33bc67e4ea98842 0x200e7488e9d1006) (w 0x3a461c187f31bad 0x25fa751c3e31d45 0x375a755c91902ca 0x4641194dd78706)) (q (w 0x3abe1f18c0e9d5b 0x34ca758c4c5101d 0x17dc3024d338486 0x934002822c9d67) (w 0x8440d44eb58012 0xa643dd8d868423 0xbc2998af08533 0x2bc60ac89068a67))) (q (q (w 0x213a75bc6db1065 0x39ba75ccb6b16c6 0x29e45d84e6f90aa 0x102a5d8c43108f6) (w 0x259a75dc3d3041a 0xa9275ec8330a92 0x5dc0e44b0f961e 0x12947004ebf8126)) (q (w 0x2fb2323c6490c8e 0x45c0e54e018226 0x2b046f54d019a02 0x2fea560c4f102ee) (w 0x8f47484ec189e2 0x17b41c4838d1bfa 0x314234804a871b 0x5a40e34469817e)))) (q (q (q (w 0x37e600f8df89d23 0x36aa166c2cd0959 0x42c5e341c18382 0x17f62fb85fc895b) (w 0x38da53ec2ed14f9 0x7ec44e4bc78696 0x2e0618b8b80913b 0x23a25f4c5f117d1)) (q (w 0x2c5439948e98be2 0x5e0eb80168e67 0x2e9a6d5c5e50ce5 0x2f145d84ba783de) (w 0x38de089822e9763 0x13d4287843111bd 0xac51d44f5890e 0xb046e948df97f6))) (q (q (w 0xe060ad83808583 0x260a51dc2b10741 0x59c49a4ec387c2 0x3b1e1658d729d8b) (w 0x3b2642b815b12e9 0x357a54bc253152d 0x151c4844ecb84c2 0x235c65c4905920a)) (q (w 0x153441748d7853e 0xa7c6b94ecd92c6 0x2aec68c4ecf87a2 0x2344044ed184c2) (w 0x201473f88749da7 0x151c4b64e7f8e52 0x10a45e7496d931e 0x163c4ba4bcf882e))))) (q (q (q (q (w 0x3b5e67688509dab 0x3b66441808d1025 0x16026d7c2431b5d 0x55c1d14edb89e2) (w 0x346276fc3c71dbb 0x2e32770c38905e2 0x27544bc8e3302ca 0x3b8e43e89131312)) (q (w 0xe826b8c5951ae1 0x151c4c44ee5851a 0x245a773c9bd12ce 0x1b6c4d54905920a) (w 0x3bae46b89a89dd3 0x1b4436d84030812 0xa7c6dd840a8807 0x17a420189a91d9e))) (q (q (w 0x100e36886db04ea 0x374a767cd1d0239 0xffc7754eed8522 0x1b6c3688403080a) (w 0x2a44721440384ea 0xf3c1e88dd49dd7 0x27e46d482531dd6 0x37563688dfd063a)) (q (w 0x37541ff82991bad 0x2f3a14cc6d1063a 0x100a5e7c4250836 0x32aa14cc2750532) (w 0x9841af8d19062e 0x355c14883548807 0x17d4201840507fe 0xa641308abb1b6e)))) (q (q (q (w 0x287214cc2750db6 0x94c69843558c6a 0x100e04a8e1287ff 0x2ac422281111dc5) (w 0x10ac254861f0b0a 0x6943178e7f0c9a 0xa8402c806100ca 0x1b447218b3d0bc6)) (q (w 0x3b8407682990dba 0x100417b82eb0812 0x32ac18c85eb0672 0xd7c68c8bdb0bea) (w 0x9d41308abb1b6e 0x2f4a6eacee90db6 0x38cc30789bd1b22 0xbc74f88651562))) (q (q (w 0x375458b8b4b0232 0xbdc14c86dd0da2 0x2f6c2fa8cab0632 0x2aec6db835f1a32) (w 0x3ba436d827504c2 0xa6636e86db1312 0x2db25e9c22f1ae5 0x19c43078c1310ca)) (q (w 0xd9474f8e331562 0x347404c809f0056 0xd9c36e86d1071a 0x17ac16f8d310716) (w 0x98416c8d57052a 0x9d47748ecb080a 0x26f436d82990712 0x1b6c36e89890db6)))))) (q (q (q (q (q (w 0x3a2c746886a8533 0xe2e0f987fa8713 0xe3666281f719e5 0x207a5b6c1f51031) (w 0x351a6abc8ff03ea 0x2e443dd8b819702 0xe340e54b91863a 0x2da26eac1cf0212)) (q (w 0x361c7214dd78222 0x2dfa770cdfd0466 0xcb47134b7f8136 0x26c110432d8b1e) (w 0x38261058e089c4f 0x21ac0eb8e7d108d 0xf7c4594ccb9996 0x39f608880d49167))) (q (q (w 0x20ea51bc111146d 0x1dc2771c17502de 0x5ac3d24eeb8212 0x136c2c485c69ddf) (w 0x20822e3c5870b0a 0x359c59f8ef18716 0x3bac0e34ef3839e 0x352775c8190ee2)) (q (w 0x3bd629f85470a72 0x211c08481e91041 0x1840e781690396 0x39ee73d886a9def) (w 0x205254acc891529 0x383a644c1690212 0x375c40c4e0f8542 0x3be610581a49baf)))) (q (q (q (w 0x8ec11f81230739 0x148c5e78dd71c86 0x7bc0f1883a979f 0x16b42c14dd79cf6) (w 0x24a40f188789cf7 0x3bae0fa8eea9df7 0x2ba60a58ae9028d 0x332c77ec1e30ee1)) (q (w 0x3bf677e88929997 0x2db64498dd516d9 0x283a0d6c3390359 0x5d43d34dd5813a) (w 0x3c060fc8d669dff 0x13dc216850d1a6d 0x34de36689c28a1b 0x9d2781c095089d))) (q (q (w 0x2c0c6f98f0585ba 0x17a44d482a3160a 0xa7413a4f079356 0x3c1c18e83b91e13) (w 0x2c0c6f982dc9e0f 0x18cc20c8a0c9e17 0x17a44d4829f0772 0x2e02783c2751e0e)) (q (w 0xee414f87bb0d9a 0x26ac7838275063a 0x3c1e61c89ac9703 0x8a2286c50d1611) (w 0x1264404422986fa 0x3b454c8879121e 0x3a643cc87811e0e 0x6e21bec0d50a8e))))) (q (q (q (q (w 0x21e43d1871d1da6 0x3b408889d11d32 0x3c0c1be8dd50a1a 0x9d44d482a1160a) (w 0x2e044d585c30bd2 0x2afe1138abe86fb 0xf0c17183550d79 0x24a44d8858f17c2)) (q (w 0xd5674c879b150e 0x3c2a1ffc2f507fd 0x39844e84be18542 0x243c1aa854701aa) (w 0xa8478185c30532 0x287c3668be11b1a 0xdf44d4827507fe 0x351a1aacb811356))) (q (q (w 0x8bc11f8a0d160a 0x1274242437d8466 0x3a6636689aa9703 0xb621aac3550ef9) (w 0x25d2769c2f504a6 0x19f420f435586aa 0x18d42c48c46883f 0x1fe2623c6290b0a)) (q (w 0x12043be4f07898a 0x17a44d6867d188e 0x311e1aa89b11352 0x3545e78e0f1351) (w 0xa6413a8c470a8e 0x1b342f483550b86 0x2e447704bcf9356 0x1e0415c88aa9723)))) (q (q (q (w 0x2f2c00487570632 0x24a44dc82e305de 0xb7448789410f76 0xffc032806b0902) (w 0x151c13a877d01aa 0x136c2788b9101aa 0x26ac14c85830b0a 0x2f2a15cc355179e)) (q (w 0x24a44dc894185c6 0x1ac24082dd121e 0x1e8c3b0877d00ca 0xa642c48b910b9a) (w 0x2742623c3550b0e 0x151c77a80d50222 0x20824e8c5c3188e 0x18d41c286bd0786))) (q (q (w 0x3634338862f06c2 0x26a450f8be10542 0x243c14d89b101e6 0x3b43cd8a99150e) (w 0xffc2a385c70b9a 0x13c42be877d01aa 0x16245c8827513a2 0x2f3c4d582990572)) (q (w 0xae64d586cd06aa 0x107a1aac3cd10ad 0x2c043be4361878e 0xffe15c89a90bd2) (w 0x274629181771529 0x1a4030806718c9 0x2a5628a8b84943f 0x1b3450f8dfd06f9))))))) (q (q (q (q (q (q (w 0xae41ff89a904ea 0x7d43f542b99356 0x42459f83ff83ee 0x224a59fc1cf1de6) (w 0x6c40e38b3f1dd6 0x7d46444b3f839e 0x18477b81cb03de 0x5bc6654b91839e)) (q (w 0x7bc3d24bcf9bae 0x319644a85b8988f 0xa6415c8b3f1df5 0x211c0f687fa967f) (w 0x2e445b64c899cce 0xae414c8b3f1df6 0x78c49342b984ea 0x1146ee487790ee))) (q (q (w 0x2545678e5d018a 0xbec0058f0300ee 0x2cfe15c89ae959f 0x2db652783c31765) (w 0x36a25c8c33d06b9 0xa047764ccb9b0e 0x15926eec2df05c2 0x1e922b2c5a108f6)) (q (w 0xa741dc45a183d6 0x3bae28981489ccf 0x3bb620d84170a6d 0x390c1b281090739) (w 0x8fc11d822d141a 0x11f40bd85849de7 0x30d67598c349def 0x3bcc212841713e9)))) (q (q (q (w 0x16122f6c2330bda 0x2eec6994bab9756 0x3ace5668b129a67 0x2b365898acd0cd1) (w 0x10d2438cbc710e1 0x15842af89a312aa 0x3c2e2b08eec978f 0x2fb2786c1eb0fd5)) (q (w 0x42c5bf4bed822a 0x79c0f887ec9e1f 0x283411f8d469e23 0x3c3440a4f138466) (w 0x2f4e11e8bd29e1b 0x3c56116823b1abd 0x2fba5e9c23317a5 0x7c40064bef82ee))) (q (q (w 0x3c660ba87a09e2f 0x14da391c1150e45 0x106c5254f1b88ba 0x17945254f1d883a) (w 0x2c0c0e44f1f970a 0x53c19f80ea9e43 0x3c4478640eb8292 0x2c6e58d88e29e1b)) (q (w 0x120a772c30b1dc9 0x15dc4bb4f11893a 0xac013853a9e47 0x77c0ea87ec9e4b) (w 0x3c9e0b285768fdb 0x20c4794c3c300e5 0x3cae4c3892b136e 0x3a7c4158de910e9))))) (q (q (q (q (w 0x261c0f1892a9bd3 0x3cb60f189209d3f 0x25f44908f291051 0x7dc4054f2992de) (w 0x3cb679688729e5f 0x21aa798ce9f10f5 0x746423882103a2 0x2482799c1db1029)) (q (w 0x7d44184be597ca 0x76c48e4f359256 0x12a444a85be9e6f 0x2eda79cc7690bca) (w 0x17d46ad4f3b8ec2 0x10ac21685b89ab7 0x28e79280a29e7b 0x351a797cf2f130d))) (q (q (w 0x5a466487d90466 0x71c0e5850f088e 0x42c6038caf0a76 0x16ec0fc8f3d0b76) (w 0x1b642c48f2b1e7f 0x2012795c2750da6 0xffe1ff882b03e2 0x22740e5811517bd)) (q (w 0x16ec79f83ff0136 0x5a40514f41839e 0xffc08581c70396 0x19c466b40a3839e) (w 0x12743b48629088e 0x14ec28785b90952 0x3d0e79e81170a72 0x1e7c3b48e9d1309)))) (q (q (q (w 0x2edc2dc875f0952 0x3d0c78f8c7b0a1e 0xe7c2c48f3f1e52 0x19c45e14e9d9e7a) (w 0x12743b48629088e 0x14ec28785b90952 0x2f0e79e81170a72 0xdf274ece9d04e9)) (q (w 0x7ec391c89d0e46 0x1b642dd86d31d3a 0x1c8c0514e9d9e56 0x3a740e786d31e82) (w 0x28e79586d90b76 0x16e425487691251 0x28c5e18f1f0a1e 0x1b6479e839f1e56))) (q (q (w 0x38a431440a38db6 0x143c46c85b90952 0xe7c4dc8bc31e3e 0x28c4d386d91e7a) (w 0x1c8e3ac8bb68147 0x202c5b68715175d 0x25ba46cc165130e 0xdc439149a79e5a)) (q (w 0x261c47a89b716da 0xb641468af88e47 0x1c8c68c826106ce 0x5941e182751352) (w 0x17942548c648e47 0x29b433b4af98ed2 0x1f9c287851b0de2 0x18d425486bd0b72)))))) (q (q (q (q (q (w 0x13140c44a6d8b12 0x3c9c52683a48313 0xbec46c4bc382ca 0x24ac74f82750e46) (w 0x127431747238536 0x2f0c2dc8a6d051a 0x24a426d850f0786 0x5943918af9170a)) (q (w 0x28c79e85890536 0x25d2051c6d30db2 0x1b64051897715f2 0x2be44d840a38db6) (w 0x28c36c88d99372 0x1bca536c9b30147 0x2f4453c84db08e6 0x1da42f28635112a))) (q (q (w 0x24b25e1c5891356 0x29b40518bc30786 0x319657c89aa9787 0x29b463286dd1785) (w 0x28c4bc4bc38146 0x17e413b4bc39786 0x1da42e48f3915f2 0x28c4d58bc314da)) (q (w 0x29b644e87ae8b93 0x2eca5e1c3931b09 0x3c945e44bb3949e 0x28c2e489be9793) (w 0x17260ea8f328147 0x71a2eac5d50145 0x7e40858caf1cea 0x16ec36f872304ea)))) (q (q (q (w 0x3cf428a857115f2 0x2be44bb80a30baa 0x26c44b47238baa 0x1b4c4d9489783f6) (w 0x175457c872318cb 0x2db65b68b988e47 0x2c3c0a3836515a9 0x19c404f801f0052)) (q (w 0x18c0ca8af706fa 0x18a431781c70396 0xe7c4d5810b03f2 0x2db20cac5150ae2) (w 0x24a44c288791df6 0x12a429f8589032a 0x16ec4d48975093a 0x28c28a85b91e7a))) (q (q (w 0x26aa051c7230baa 0x28c39181958da6 0x1c8e36d89b28147 0x2be47744af78146) (w 0x23642ea80a315ee 0x10fc5a440a38baa 0x236679a89868bab 0x2bde4d986cd0145)) (q (w 0x248c42881d510e9 0x29c40da4b0f9bae 0x3a64362876894e3 0x1b92051c0a315ee) (w 0x4643fa4af786f2 0x2d2604a8efc8feb 0x2db61ff8ef11245 0x2e6618f82311a89))))) (q (q (q (q (w 0x16e2500ca011259 0x109c2148dfd1e16 0x107420d86730d82 0x16ea051c0a30853) (w 0x79c41d46c18db2 0x7460e885c9102e 0x26aa2e4c6c11365 0x172479c86c18db2)) (q (w 0x27403645bb8b76 0x24422e4c3b7111e 0x9d42e4822f053a 0x1b4c2b845c9958e) (w 0x7e42e48f3d0a2a 0x63c0ce8f110146 0x66e2dd86d90336 0x15c618d82910fe5))) (q (q (w 0xed46fb876b1419 0x87c48888d1076e 0x172668e876a843f 0x244461fc8d1187d) (w 0x28c10f82fb0b92 0x16ec36c818f033a 0x2ab4002419b8336 0x30fc148831b0886)) (q (w 0x9d210fc3b7076a 0x87c488419b8336 0x10cc0c7819d0146 0x16ec36c85150b72) (w 0x24420c7c2750336 0x2a2c789419b8146 0x6760b586d31aca 0x87e1db85710769)))) (q (q (q (w 0xfec0dc82e51669 0x1c7454380d10e76 0x58c3d1879b0ec2 0x131404681890b9e) (w 0x26dc40588f506e2 0x261c4a388ad132a 0x6742c4892b0536 0x16ec36c818f0336)) (q (w 0x361c06e8ee08a2b 0x335c1b289f90222 0x26e206ec31d04c2 0x1b4c0cd80dd0a2a) (w 0x11de131847681bb 0x14560b7822f17cd 0x95c3928d31045d 0xf6c1eb8dd10ae3))) (q (q (w 0xbec23b8515187e 0x3762dd819b01ba 0x15c465888771305 0x145461f83d707b6) (w 0x37450482fb08ee 0x1b640c7819b033a 0x37613a89770b76 0x63e4ff8c831809)) (q (w 0x26a20cdc16b15a5 0x282a06ec6db01ba 0x95c30d419d8886 0x110c131860c8a2b) (w 0x283411783b28ae3 0x5bc119461b91a2 0x1e6e0b58cf68e77 0x8ba405c3971d75)))))))) (q (q (q (q (q (q (q (w 0x65c1dc8877853a 0x63e18e8cd7031e 0x243a06ec0dd1365 0x28c06e86d915f2) (w 0x2a52051c0a31226 0x2a2c4614a958a1e 0x32e2461c16b0f36 0x2cd61fb82e30776)) (q (w 0xecc5d6867109b9 0x234614f861b11a2 0x19c4687804702a1 0xee46c68dcb031e) (w 0xf5c0d183db18fa 0x176446188d1032e 0x1b646ad8b2f086a 0xa7c2dd85af0b62))) (q (q (w 0x127454f404781ba 0x2a542dc418f8952 0x11c79e8af9031e 0x11e13a80a301ba) (w 0x1fba051c2a11d59 0xfea06ec83b03d6 0x7bc4c4418f966a 0x1d8c3da41a390b6)) (q (w 0x26340f18880893b 0x23b40f188668b77 0x1b343b489b28ec7 0x1b344d580470d8a) (w 0x389c0e64047808e 0x19c4ff4769838e 0x10a402347b5980a 0x3763f680dc808f)))) (q (q (q (w 0x10a66b88afd0fb5 0x1fb613b8d8911b9 0x230e1d18afd1839 0x234625c84b11739) (w 0x1e640db84b50b9d 0x15e43c98a490e3a 0x335c11748d191a2 0xd9c1858ade952b)) (q (w 0x2b7e1308bdb06ca 0xd6c506802705c1 0x3784438886695f3 0x2bf60ff884690e3) (w 0x14b2551c3c71545 0xf1c4874b3594ea 0x297c58a4b9d90ae 0x30fe0148268980b))) (q (q (w 0x379a250ca4d0941 0x6e268cc1b516c6 0x9c46f4d5b811a 0x35c603b81a691bf) (w 0x17aa3f6c5a50fd9 0x11dc16c8ccd052a 0x27340db4d8585da 0x173a6f0c1571856)) (q (w 0x6da6f3c4c10b1a 0x5cc6d24df782ae 0x389e1408dae9b4b 0x472714c2fb101d) (w 0x36c3b24e758006 0x3343b240db89fa 0xe3c14544fd8a12 0x270212dc25b0c2e))))) (q (q (q (q (w 0x3340da428b8da6 0x1e5a066c0ef025a 0x302077cb87193a 0x3bc4074509854e) (w 0x20d40f7885d03ee 0x3be0f1887f03ea 0x142609880e50a11 0x41c3b2c89d0f2d)) (q (w 0x20d442e880f01de 0x7d40f781f710fe 0x41c3cb40ef83c6 0x3a7636d89ba970f) (w 0x3be0778e9f925e 0x3ab60d389c902a1 0x6ea778c0b7035d 0x5d401c4f0b82a6))) (q (q (w 0x3c46252862e8073 0x262c789c6d91375 0x6ba077c0ef1e3f 0xb3632682cd0596) (w 0x3c9e0d3813f0191 0x3ca603b8169034d 0x2c42795c385194d 0x1b6c4974f2d853e)) (q (w 0x3cd610181c69e67 0xfec1fb826d114d 0x30e661c8920914f 0x363c16c8e0705c1) (w 0x224a703c29d06b6 0x35ac1b14f398232 0x35f66be892c9ad7 0x163c491859515f9)))) (q (q (q (w 0x3394588800895fb 0x9843064f3f853a 0x2ce633e8b389e83 0x18fe315863f18f9) (w 0xb7263ec1151125 0x2cd40dd4a239446 0x3ace7598c629e87 0x2f7a7a2c2f504e9)) (q (w 0x14047a3c009000a 0x3d2653d8dc88a03 0x244a7a5ccd317b1 0x184c7264f4d861a) (w 0x208407b88e28c27 0x2c6e63d8b1a9e9f 0x24da550c30d1541 0x39345e04c7b9dda))) (q (q (w 0x3d4652883a49783 0x346675c8d19120d 0x3ae6314849b19f5 0x374a0c7c29f031d) (w 0x3cc2944f53852a 0xa5471a4f558a9a 0x369c18d8d9a9c6b 0x26401d80c69b37)) (q (w 0x395e2d88e569eaf 0x173226ac4d51589 0x27640db4f598b1e 0x20426480c893b3) (w 0xf441758cb88993 0xac22243d18522 0xb7461f82d89973 0x2fae1388bea987f)))))) (q (q (q (q (q (w 0x29fa65cc45d1971 0x15fc2794a7f8616 0xf5c658457f8a1e 0x1a7c6314f5b87b6) (w 0x1d1c0818c991b92 0x1e3c3e18a730f26 0x15143b7469f89c2 0x2c4413445458a82)) (q (w 0x27c610426985c2 0xb941738af69843 0x26aa57bc3f907ee 0x5bc3d04f5d84c2) (w 0x3d867ae83629ebf 0xb6466a82c31ce1 0xa747ae8f63867a 0x18469f4f659ec2))) (q (q (w 0x3d94001894d05c2 0xa627b2cf5d053a 0x2ee414c4f678dae 0x54c1db42999eba) (w 0xfec3ab89cb175e 0xd9c16c8f6305c6 0x203404f887d03be 0xc5c7ae8ddd0132)) (q (w 0x3d943d0899b1ec2 0x26ca14cc299125a 0xa6614c8bb9853e 0x37761c2838f1ce1) (w 0xa667ae829906c9 0x44c3d08f191ccd 0xa046984f198532 0x347454a811c9ebb)))) (q (q (q (w 0xa0478c894d19aa 0xa641ac83571eba 0x26a208ecddd1ce2 0x27f429586a71852) (w 0x1d6c044878113b6 0xb8c1fd8abd0eae 0x3b44b3854d1d9e 0x20cc43e81db137a)) (q (w 0xb8404a83089853 0x3d7614e8ecf9a62 0xb846b68a951851 0xd5c1ac8367129a) (w 0x9c3d04a958532 0xa641ac8f5d152a 0xe0c49682431bba 0xe44738411d823a))) (q (q (w 0xfda08ec11d070e 0x3d8c1d94383939e 0xd641ab811d0522 0xfe208ec35f0532) (w 0xf3c49681d5139e 0xafc5f38f4705c6 0x21f41dd899b129a 0x3d7c030885b02a6)) (q (w 0x474129825f0f42 0xa640768f190772 0x21f40ef8a2c823b 0x32ac04e880d125a) (w 0x2be4044809505c6 0xc5c1ad82e105b2 0x266c4a683bb023a 0x2be208ec29901da))))) (q (q (q (q (w 0xafe1ad82e100c2 0x253408e83b3076e 0x1e8208ecbb90532 0x165442c42998232) (w 0xdc447f43579372 0x3bc6124359922e 0x244a1c3c8f910fe 0x248a4e7c97902ca)) (q (w 0x31fc13a4a959d16 0x2ee624988e895f3 0x1c92614ca511dbd 0x29bc6e44cab85ea) (w 0x35b607b852b14df 0x29440dd4e8b8a9a 0x2eda0ddcedf02ae 0x13a278ccdc914d6))) (q (q (w 0x13a6295852d09f6 0x14aa27dc47b0e65 0xdc41454f5d8976 0x3d862d68c009ebf) (w 0x28da7b1c371166d 0x17a426e4a37821a 0xdbc0ed8c429ecb 0x52c2368b269ed3)) (q (w 0xa8c65b446d828e 0xe3c1c28972964f 0x3dae0e781ca996f 0x1b2205ec0bd1de1) (w 0x3092778c5fb0bf2 0x161a7b6c103166a 0x1fca579c58515e6 0x3b4c16c8f6f85de)))) (q (q (q (w 0x76c54a4f71862e 0xe244158875152b 0x3dd608e82749ee7 0x30e448f4f778da6) (w 0x3c4624d8f109873 0x26227bcc29d1ee1 0x39141fc4ebd9d7a 0x11fc3174f7b925a)) (q (w 0x349e693887488ff 0x28227bece331311 0x2b227bfc1cf017e 0x11a27c0c17b02de) (w 0x18aa03cc00300f2 0xa544d94469853e 0x3e1604687f69f07 0x33340018c8119b9))) (q (q (w 0x184c4a64f8784c2 0x152407b852a9f13 0x30a66148b6a9f17 0x149a300c6010c39) (w 0x2d0230ec43709b6 0x3a9a7c6c031005e 0x36345464ea78052 0x3e3e1d78be6951b)) (q (w 0x1e5a66cc24719b1 0x98c2454f9182f6 0x3e561ee8ca69f27 0x2d5a7cbc5470b99) (w 0xb025abcd1b09d6 0x23440842c18bf2 0x2a365468dd29f33 0x3e6e18083970815))))))) (q (q (q (q (q (q (w 0x211c43581d30ff5 0x15645e340dd81ba 0x2f1e0ba8eee83a7 0x3e6a54ac1231529) (w 0xc0c12d4eef842a 0x35760058d5c84b7 0x395a794c1fb1e51 0x3bb43d642138426)) (q (w 0x175621585d48f5b 0x2e1203cc24100f1 0x2df45d84b859dda 0x6260f081889763) (w 0x3d1a426ce4d1099 0x7546f04e57849a 0x2fae2f78bea9bc3 0xafa745c3751d15))) (q (q (w 0x104c06d42bf8762 0x3cfe0ba8f3e81b7 0x1422567c20b159d 0x89445345098416) (w 0x3d1e14f82dc914f 0x175215cc69d0571 0x27479f45d5885e 0x2b3e0b88ace9e7f)) (q (w 0x6da31fc29f0c7d 0x15a46d049d393a6 0xe5c1ca80049f37 0x3e7e21b852c9f3b) (w 0x338a325c2cb0c95 0x5b45684fa1820e 0x35960b68d6495a3 0x36327d1c547183d)))) (q (q (q (w 0x399a7d2c3dd07b2 0x2c2c4334e6782f6 0x3e9e51f8f969617 0x8ca7d4ca6b1421) (w 0xb8c4b54fab8886 0x2b047d5853c92d7 0x14fc2724ac189e2 0x3eae26289e889cb)) (q (w 0x1802578cdd915e1 0x291c422446188c2 0x15cc2c4859b0b0a 0x2c540cb8a628c03) (w 0x355c4844197980a 0x355e0ac88d0948f 0x355a7d6c16511a1 0x36ec16e4faf8b22))) (q (q (w 0x60402d81ae9f63 0xb240d44181830a 0x207c1bf89168593 0x52c10a80489f67) (w 0xf7c30d4215829a 0x134c14287249f6b 0x16462c8807289a7 0x6125dac2791769)) (q (w 0x6ac5874fb780c2 0x16ec4984fb9839e 0x3eee58588808b77 0x26f21acc35911c1) (w 0x23dc4968fbd86e2 0x145e28b869a9f7f 0x27e234dc371176d 0x94e1298a970502))))) (q (q (q (q (w 0x2ad442283cd1231 0x6060c081a893f3 0x38027b7c2f51edd 0x32542c34fc183f6) (w 0xf0c0374c958b0a 0x18a4160863280df 0x3f0e0bb88928583 0xc342bd8a4d0751)) (q (w 0xc344e14a4d89c2 0x3f161d283a90786 0x20126c9cd931385 0x3224428892303d6) (w 0x3f1e64e8bd29913 0x120450682330cf1 0x3f2676d84f1175a 0x3832767c2a11d9d))) (q (q (w 0x3f2e2e685d10986 0xe8402a82ad157d 0xdfc4404fcd8746 0x11441974fcf902e) (w 0x11466d080d4865f 0x33027e8c53f0a8e 0x3454660c2ed05e6 0x3f4e36c887c9a2b)) (q (w 0x16727eacdbf1ee5 0x90c68a459d8926 0x36fc7e98b0e9a2b 0x3f5e13182e09fa7) (w 0xecc3b88d9b1b75 0x366446982fb1982 0x21ec1cf886f1406 0x70e7e98d150386)))) (q (q (q (w 0x302a469c6cd10f9 0x234c0e14a038076 0x10a618684288387 0x52235fc4e10d7d) (w 0xeda19fc14f067e 0x379442248d39c8e 0x5666ec890702b2 0x33064d485e91609)) (q (w 0x3456414836f1241 0x1fda6cdc065095d 0x216a6ecc8e303be 0x211a6f2c87d03aa) (w 0xdd41bf88431ece 0x3f4e1c98b4a9c8f 0x29cc29584b313d5 0x27ae4e587990e2e))) (q (q (w 0xfdc2e7832f0b99 0x1c343ab879907f2 0xcbe1e087151396 0x20427eccb1d008d) (w 0x20527edc98d03ee 0x10643194e479c8e 0x3f7e14f8fdd883a 0x1b6c4064fe1831e)) (q (w 0x1cfc61185289fc7 0x7bc4104c238f02 0x21427f2c8151056 0x38b447f4fe783ce) (w 0x2d8c1a88e2d8112 0x3fa638e87471442 0x3fa43d18f591af9 0x2a5458d89310aaa)))))) (q (q (q (q (q (w 0x208447180f10b86 0x6402980009afb 0x6d406683511b92 0x1c7438387471442) (w 0x19f465086a50fae 0x224448d86cd1266 0x3c42e18a950aaa 0xd446e48e2c819b)) (q (w 0x3c438e87471442 0x1e8c066892c952b 0x238c4988d7d152a 0x13f2066c8211636) (w 0x33413a4a9588aa 0x1a2e34583a4819b 0x38446ff8caf1905 0x35f65068c7e9907))) (q (q (w 0x21f2224c3cf0891 0x38b6496880d03be 0x318a6eccdd910cd 0x1aac61a4fe98cfa) (w 0x34a421a46058c0a 0x40c6ad44f989f2 0x1c7416f826111c6 0x34a62a385d10f46)) (q (w 0x30944718cb91561 0x1c742918d290112 0x12fc2a385d10f46 0x196c4358a091252) (w 0x24c436c89230cae 0x224a65cc7fb0da6 0x2c8c4108d29995e 0x1fec49181cf03e6)))) (q (q (q (w 0x3fb650e892a9fd7 0x1e2c7688b3311fd 0x138418583671242 0x198c33289e909b6) (w 0x24ac2f2892f0cfa 0x151c2e887990fd2 0x12fc291884d0bc2 0x196c65c8feb1252)) (q (w 0x24c436c89230cae 0x1e2e36689330da6 0x224a426c4771251 0x194c32d884d1fda) (w 0x196c7f6478b8f16 0x67444946538ca6 0x247c32b86531252 0xec74046538f16))) (q (q (w 0x194e32982748cb7 0x22ea3c5c3430355 0x3d9c329484d80ee 0xd561aa89b08ca7) (w 0x19a433284e1192d 0x2cce2a385269177 0x258c4d78c2f1309 0xd941438d8e992f)) (q (w 0x2d8a65cc5f706c6 0x2caa740cbb7139a 0x2cae41c88831d56 0x20c16784a90355) (w 0xb3e18e895e8107 0xb62346c68d110d 0x221e12f829105de 0x216a53eca7d04e9))))) (q (q (q (q (w 0x3fae5878eab8db2 0x281e63f8a0709c5 0x2c3c0fa8c9d1fc9 0x2e9441d4fed9912) (w 0x16242c28ce69fdf 0x217476d80d49fe3 0x3fce369885a9db7 0x3cfa596c2431659)) (q (w 0xa740018bc70626 0x1b1c03483b69feb 0x27e2363caa5191a 0x21623dac3bb0f6a) (w 0xae40348067191a 0x3fcc42f86d910a2 0x21627fbc85b0006 0x3fdc2c28ff98902))) (q (q (w 0x1b64428858919ce 0x21627fdc85b0d9a 0x161457984a90f72 0xae43668ff71ff2) (w 0x217c42d86d910a2 0x257a7fbc0031fe6 0x2e5473783191cc2 0x205442c85e51d26)) (q (w 0x1b6442882b900e6 0x1ed40018ff310be 0x216c36686db108e 0xfba3dacff71ff6) (w 0x3de45488d6f1b3a 0x9d436d86cd04c2 0x1b6442882b910aa 0xc7f9885f10b6)))) (q (q (q (w 0x2a46559827490ab 0x214415c8ff100c2 0xc7f9885f0db2 0x2bfa6b7c85b0d9a) (w 0x18cc088853b16a6 0x151c676885901aa 0x217c6b7841f0a7e 0x218436c88511fe6)) (q (w 0x21544fc87b510ba 0x216c36686db108e 0x35472583a09adf 0x151c67683670de2) (w 0x1aec20f8ad70fce 0x35bc14680671fe2 0x382c42a884513f2 0x3fcc42f87b510ba))) (q (q (w 0x1b3443086d910a2 0x1ed642d86db108e 0x1ed403580651521 0xc7f9885f0572) (w 0x1ed642d86d910a2 0x20ec5898ba51db5 0x54c0bd8177108a 0x272c3a48ff91fe2)) (q (w 0x385442183f70eae 0x1b6c4238ff30f6a 0x1b644288ce70b12 0x2bca42ac85b0d9a) (w 0x27e477b8f811192 0x162467388550776 0x211c36c88510d9a 0x27e242ac85b0db6))))))))) (q (q (q (q (q (q (q (q (w 0x1b3436d88471e12 0x234442748c990b6 0xedc0a9817b1dc6 0x1b341dd89f91192) (w 0x1b6c42386d910a2 0x2162464c85510b6 0x354c04a844f0542 0x1d7c3cf85cf1082)) (q (w 0x1ed470a88c907ee 0x21547f986db108e 0x1ed642d86d910a2 0x205442acc8304e9) (w 0x73c58781f51912 0x1b6c42888470f6a 0x1ed6425885b0db2 0x3fb45e348c98306))) (q (q (w 0x2bce42883f1161e 0x136c29f8bad01a9 0x15dc50685cd1f2e 0x1d7c52489650f3e) (w 0x2bcc1fb87570eb2 0x3fcc42f884b10a2 0x232475581530f6a 0x35f413a4577909e)) (q (w 0x1ed442c884b1193 0x2bce258857492cb 0x3545d68bc789b6 0x17347cb85cf0a7e) (w 0x1d5c3af8a490f3e 0x21444b28fed07ee 0x3fcc42f885b0db2 0x32746a9496587e2)))) (q (q (q (w 0x2ecc3cf883b0b9e 0x20541fb87590ebe 0x217c42880731fda 0x1e9475583f11fe6) (w 0x1ed42bb8965108a 0x1e922bbc84f10c2 0x1b6442888159fda 0x217c7058ad710b6)) (q (w 0x21841f887b51fe6 0x3e5c29f845092cb 0xfdc3af879f0b9a 0x21443d283f11fda) (w 0x3aac3da8ff310be 0x181a228c9650aee 0x320416f85778cb2 0xb3c70a496584c6))) (q (q (w 0x2b241968fa313f2 0x3fb43668861109e 0x1b6c3da87a5108e 0x1b6442885470a46) (w 0x3832196cff310be 0x149c508844b114e 0x35041da84db0616 0x151c430884910a6)) (q (w 0x229e7f9885f10a2 0x229c0a981791fdd 0x1d8438e87470f02 0x27a43eb87cd0776) (w 0x38547d186a514d2 0x3fb43668ccb1086 0x1b6c3da87a5108e 0x217c36c88510a8e))))) (q (q (q (q (w 0x215a196c32d1fe6 0x391c70a88a79696 0xcb44fc8a6906ce 0x1e944238fed0d9a) (w 0x21442a386db0f6a 0xcb67f9885f0db2 0x217c1b388a71c8d 0x34c70d48a79fe6)) (q (w 0x3e5c2e880550896 0xe8c1d085270a52 0x1d7c3a487810f3e 0x3852673c5470eae) (w 0x339c5db88a7914e 0x20f4429884513f2 0x1b34430800f1092 0x1e9442388511fda))) (q (q (w 0x217c36c86db0f6a 0x136c33a830b1fe6 0x339e196867b0ce6 0x149c12784371c55) (w 0x1d5c39f87811422 0x21442a386db108e 0x35067f9885f0db2 0x149c734844d17d5)) (q (w 0x1e643ce878113b6 0xfec1e586b50b9a 0x210c70a8d4107ee 0xc2c26d8ce71996) (w 0x19ec34286750ce6 0x217c41e8547065a 0x3fb436688611fe6 0x1ed43d2884710a2)))) (q (q (q (w 0x1b82196c6d90db6 0x2de40af80d300ae 0x2f44278884f1592 0x9b407686e51426) (w 0x20f44298a11069e 0x3fb4007885f1092 0xcb406a86d910a2 0x210c43083cb0792)) (q (w 0x1b344fc8ccb1c2a 0x211c7f987b50f4a 0x38742e6444d8db6 0x1d1439f879f0f9a) (w 0x3fb4430885f089a 0x332c70a86d910a2 0x1ed43d286cd13f2 0x113636d88471fe6))) (q (q (w 0x43c342c76b10ad 0x1ad67f9853f1dae 0x3d6241ecea91759 0x3fb4430844d13ae) (w 0x213c26d86d910a2 0xcb406a883d09e2 0x1b344fc8ccb1c2a 0x211c7f987b50f4a)) (q (w 0x15c06c444d8db6 0x1ad45bc815f089a 0x197c4248ab50792 0x211c4288fed001e) (w 0x1b6456484db0db6 0x1e9441e84f1109e 0xcb406a8ff30f6a 0x2b2422886cd10c2)))))) (q (q (q (q (q (w 0x1ed43d2883d09e2 0x1b6c423832d01aa 0x229c7f986d90d9a 0x1e947f986db108e) (w 0xb464540578f6a 0x32041318a6682bf 0x181c1438d5e865b 0x15e02b885a889b)) (q (w 0xa2623782890c3d 0x15c42b85e510b1 0x1146755885080af 0x1e92237c6db10b5) (w 0x12cc29346b5821a 0x1e043b08e1e907b 0x43c3d2484f8f12 0x1a143da87a490a7))) (q (q (w 0x151c67680d510a6 0x14fc7f9885f0f6a 0x14943f486e28d0b 0x1142292cf190eae) (w 0x44c3d244518d0a 0x97c67a81cc8d0b 0x1a143d28853813e 0x1e92453c8410f6a)) (q (w 0x229c34280571a92 0x2052342c8410f6a 0x205642888470f6a 0x160c18584db0dc5) (w 0x2b245ae81790fd2 0xeec4fc87cd0b12 0x382c61e86a5183e 0x205442d86cd10c2)))) (q (q (q (w 0x217c02b885d10a2 0x3fcc3428e1508a2 0x1e92342ceab108e 0x63c2f5885712ca) (w 0x1a944fc87d70ec2 0x1b344308e0b187a 0x21743da884b10b6 0x11447f9885f00ae)) (q (w 0x1ad46b54057908e 0x3522228c7b51096 0x114470a46b5821a 0x217c02b83671c8e) (w 0x3fac42088471fe6 0x18aa02bc46f0d0a 0x5e45ba44519d8e 0x712237cdeb1582))) (q (q (w 0x1e9a315c1690126 0x28fc5db468582d2 0x3cfc14e82ba8f6b 0x42c79a42bb9a7e) (w 0x21060a98ba0902b 0x6b2425cf1b1709 0x2f7a0d6c31f185a 0x2c5a453c09b113a)) (q (w 0x3d04666802f10a6 0xbc43b49d784c2 0x120a509c60d05c2 0xc644af44338866) (w 0x179458081828907 0x7340fe8d4e947f 0x17a2533c1150396 0xbe46ba8fb10892))))) (q (q (q (q (w 0x1c3a55ac29f1e8e 0x22e0dc81b50116 0x1d92560c3df13fd 0x36ec46b476597da) (w 0x1e5a46bc29f08a2 0x214a5d0c09f013a 0x151c65048538226 0x30661f98c189917)) (q (w 0x542665c6d91315 0x82c7934ce78342 0x33d65f586a299db 0x1e5a69fc6cb1381) (w 0x341e46d8ba11a0e 0x7e46578d630f2d 0x27c6854d4191b6 0x342e4da88db0f2e))) (q (q (w 0x236c4a8899f0575 0x342e68581750006 0x24bc04482e31459 0x381c7b38f2d152e) (w 0x138c63f87df0776 0x236c14e80ed133e 0x25ec7d7885c952f 0x3bc54b8f9102de)) (q (w 0x26d40018d0b10fe 0x342e1fc892e952f 0x353e016802713f9 0x236c54b89b50f2e) (w 0x15c43cb4a979e3e 0x354e46d8e0f135a 0x25a26b5cf5f11f1 0x6e443f4d6f9aa6)))) (q (q (q (w 0xc2c54080ed1c6e 0x1d5c4e587490742 0xd9c044828d07ee 0x3b4416f82d91a62) (w 0x236c2f4895104c2 0x367614f89b49aeb 0x294676f8a511bed 0x85c4c5859b0b9d)) (q (w 0x20d425a808d101e 0x1bbc3cf8df71746 0x9841d288f90ea2 0x236c16e82df051a) (w 0x26b40ab83c7039e 0x24544e1885d10fe 0x2ebc71489ba842f 0x2e8e1fc87571396))) (q (q (w 0xb8c0ab83c711b6 0x24bc17c89ba975f 0x236c10b8baf1c0f 0x217443f89c3039e) (w 0xfe47034217922a 0xf1c0e788db05c6 0x2825d7c9c310ba 0xba414780a7009e)) (q (w 0x1c843978735055a 0xfdc156832904de 0xa474e892f07f2 0xe941468baf05b2) (w 0x1c544e58a4f0eae 0x85c0448df714a2 0x267445a887f02ae 0x21741e381cf11b6))))))) (q (q (q (q (q (q (w 0x342a014c9c3122a 0x3cca10bc2e305f2 0x262c2cd828b00e6 0x155414542e990ba) (w 0x20d417489ba8653 0x1c861b88c1885d3 0x1d24390875f16b5 0xb7414686d31382)) (q (w 0xb9417387990f3e 0x3ac452a85cf05c6 0x80c100892f101e 0x262c2cd89bb05d2) (w 0xf1c0e788db133a 0xa47898ba110ba 0xa64e1891511b6 0xfe417187251359))) (q (q (w 0x21fc0db89cb0eae 0xa7c7968089037e 0x236c121824107d6 0x6341dd8153039e) (w 0xf647ca42e9925e 0xd0c2b5814c87b3 0x7c10e8219067a 0x27f46d38ca712ba)) (q (w 0x353c13182c31376 0x25444cf8f9117ce 0xba446d829f031a 0xb8c5d14219935a) (w 0xfae49783bb11b6 0xacc24b836d11d1 0x1af40c783f901a2 0x1c3454387570316)))) (q (q (q (w 0x6dc47c87151396 0x3d1c16c808904c2 0x26b410c8d9307d6 0x73c4a888b510fe) (w 0x63442e83bb02a6 0x270c46d829f125e 0x3d920c6c2e907b2 0x5d4170879704c6)) (q (w 0xa7c0c681bf02f2 0x3b446b5418d91b6 0xfdc1b389bb135a 0xb8c1d287490eae) (w 0x3a7c46d80df0786 0x6fe10b88da81bf 0x148206fc0df1a6d 0xe3c79542178d2a))) (q (q (w 0x31fc19b84e28433 0xbec4dd42b3922a 0x1c9419b8ca685d3 0xfae46d829f18fe) (w 0x20d447c821917b5 0x236c07680f30206 0x148606f89148433 0x2a0234ac5470515)) (q (w 0x1d944b44721866a 0x1cbe6a081fb197a 0x1cd641a85551a7d 0x25440c78bb71229) (w 0xae23b2c0ef11b6 0xdc447c8ed11002 0x1b6c497876506ce 0x1b4c4e0880191b6))))) (q (q (q (q (w 0x97c13082b89317 0x236c1748eb09383 0x29542cd8d3685d3 0xba44dd82f9125e) (w 0x17425d1c2e311b6 0x2f2c3af879f0652 0xbe449786cd1386 0x350441a82e91376)) (q (w 0x3bc46d8ba310ba 0x5ac271432985c6 0x14fc7104ba387ae 0x2e841108c7713fa) (w 0x341c19c89c30f2e 0x2a6c2e183b30d9a 0xa7c669892f152e 0x2ebe46d8ba310ba))) (q (q (w 0x281c0c68ba10395 0x329c5d18baf07b2 0xbe417a82ef05f6 0x26ec54b82e311b6) (w 0xca448a418d936a 0x3b456e418d831a 0x1d1c5db8351125e 0x3ac2194c0ef0ec2)) (q (w 0x3bc2e685cf0e5e 0x30043cb43d98b86 0x16242c7897b0e5f 0xf664da87a307b2) (w 0xf64194836f1e65 0x20d412786cd1386 0x1cd44e143299376 0x1d843cf83d90ba2)))) (q (q (q (w 0x34da1ecc0ef0ebe 0x24bc1b783d90eca 0xb7c04d8eb10db6 0x20d40c688db0652) (w 0x329a194c9bb136a 0xf0c19a8d751776 0xa5471b89c31502 0x24bc16c8d310d9a)) (q (w 0x25447b382611da2 0x26d40c680ef11b6 0x1e5a1ecc9ad1376 0x1cfc1a8824f1a62) (w 0x20fc3b4875701da 0x3bc46d83f106de 0x217441a818d0b86 0x3ccc1ec88f90652))) (q (q (w 0x347467143299376 0xca60c688db0652 0xf6606f828d17cd 0x236c4a8832902a6) (w 0xca64dd818d01de 0x2f9c6c18f5b0ed1 0x2a5c6cc829f0e4a 0x26d44d68329122a)) (q (w 0x170c46d8951133e 0xdc45d34329831a 0xca47d087968e6b 0x1da646d818d1586) (w 0x25443b48d9d17cd 0x26ea3b4c18d11b6 0x236c4a8815307b2 0x1da448a818d01de)))))) (q (q (q (q (q (w 0x236c5d082dc87b3 0x71c36680288f2f 0x26ec3cb82a1170e 0xca46a0818d11b6) (w 0xa64da83d90ed2 0x12d44dd869516c1 0x3bc08183870976 0x63647c802910fe)) (q (w 0x2d4c0b28d5312f5 0x3d1c20187ad122a 0x356c044880f05be 0x21fc07781b9036a) (w 0xca64da88db0052 0xb747a3828d0a41 0x236c04481b3070f 0xf66014887f01de))) (q (q (w 0x21744bd8a350e5d 0x25444cf815702ca 0xa7c3db8c7e8a43 0xf640db8521122a) (w 0xca4076853b087a 0x3bc46d85c91376 0x25a44da802910fe 0x197436f4329831a)) (q (w 0xf4466c82cb0bfe 0xfac16c849f1e22 0x236c4a88d99053e 0x25ea1ecc9b50b86) (w 0x55c0b2885d09f6 0x159c2b483d9122a 0x6dc510883513c2 0x21fc0778951133e)))) (q (q (q (w 0x25a447c89b50052 0x20020c6c329031a 0x1b343d189c30ec2 0x3bc25a89bb0ba2) (w 0x14fc0c689bb0516 0x270a0c6c9b50652 0x26ec145c6cd1316 0x26d40c689cb0eae)) (q (w 0x35bc10c81b8831b 0x25ec3ab8d751396 0x270c0b287650786 0x21fc07786cd01be) (w 0xd9c7b3892f0052 0xa3416f80891da2 0xb6414f8915052a 0x236c4da818d04c2))) (q (q (w 0x29da06fc9ad1376 0x1d5c145418d8966 0x236a10cc1b71396 0x862145c0ef070e) (w 0x26d44dd828b0112 0x21fc07780df02a6 0x116413940df8052 0x2ac2818495056e)) (q (w 0x3ac40c487cb0152 0x203c4ce894f116a 0xbd4653832705f6 0x6fc38c86f905de) (w 0x6dc4e5875707f6 0xbe4497802910fe 0x37c17180ef11b6 0x236c17d880f011a))))) (q (q (q (q (w 0x26ec06f802910fe 0x11640098e5e8313 0x1e7c05585d10b9e 0x1d743af8a2d0df2) (w 0x1b344e18bcb0786 0x3bc4ce894f116a 0x24bc174818905c6 0xbec407808d05f2)) (q (w 0x21fc06f88db1376 0xbbc65382b30052 0x6240a989bb05ea 0x332c4da80df11b6) (w 0xa1413c860a8027 0x37e1318da68053 0x372a009c0131375 0x334c66140ef8586))) (q (q (w 0x3dc465582ef1b7a 0x98416c8f67124e 0x36f407783b28313 0x24b2077c26105b2) (w 0x6267b3829f0312 0xc220dfc0611125 0x3d9c3178bf70caa 0x36f466a826105b2)) (q (w 0x224c5598065012a 0xbec49642199ece 0x864150889284e7 0x7640dc42199ece) (w 0x14ac17d84bb0ff6 0x1f3438e8781125a 0x24c42a686a70fae 0x208448f860f1b9a)))) (q (q (q (w 0x3374305860d10d6 0x44c013810d19ae 0x8640018d1d005e 0x2a046de80ed06ce) (w 0x8660c482611ece 0xbc30586591259 0x98457f88931a3a 0x2bfc73a8f670312)) (q (w 0x48c0c482610362 0x2c5c2f18a0c8517 0x98448e828b10d6 0xa2e7b381890432) (w 0xace49886d31259 0x69438e81cf1ab5 0x6ec33288470f8e 0x24c449985e10cfa))) (q (q (w 0x2240df80590ff6 0xbec36986cd199a 0xa84767886b1566 0xcdc19c80ed0212) (w 0xc8c57f8a0d048e 0x23fc130891d1c4e 0x1ad400982190616 0x23140c4828b1042)) (q (w 0xe3c7a941bb9ece 0x6ec76882d9066a 0x984493828b1042 0x6ee7b388c50432) (w 0xb6468882870525 0x6fe1308f671da2 0xaf466182c71549 0x179418c81bf050a)))))))) (q (q (q (q (q (q (q (w 0x9847b3892719a2 0x194431641bf8432 0x1fcc11f8ecf00ca 0x24743ca85711b72) (w 0x8641308f67124e 0x2acc0c481bf1c4e 0x6e433e8dda8517 0x1fec0ec89311266)) (q (w 0x25441086d30d9a 0x3b450681111d9e 0x332457f8db510d6 0x249c48e87f3066a) (w 0x4c10c830b04c2 0x2247b38189037e 0xa4c177892c8527 0x3d9c559828b0bc2))) (q (q (w 0xa2e0c481bf1c4e 0xa2c1508f3915fd 0x6fc0c482611ece 0x24b4329865c8313) (w 0x1fcc5dd82870c46 0x3b4416c8335052a 0x8640df81bb0312 0x3d9c4628261124e)) (q (w 0x6ee7b3892b0313 0x36f476883191edd 0x86627888ce837f 0x864009428b8cf6) (w 0xa2e14580128433 0x3b42149c6d91065 0x13dc68742b786ce 0x17945e2871085d3)))) (q (q (q (w 0x31a46ef83a08653 0xc343a386f1070f 0x347417d8832871f 0x358c04d81cb1032) (w 0x333c00943d99036 0x11660b4822e87d7 0x13ee2c5858d1511 0x3f92290c84d1e51)) (q (w 0x20ac74683f107b2 0x4a1ecc1cf07fe 0x13e47e446239662 0x19465d980128c5b) (w 0x194e41980f711ed 0xcea34ac0f10525 0x19e4009433b8bf6 0x19e672689448bf7))) (q (q (w 0x1c660238ded163d 0x138a397c1771515 0xf746bb47659602 0x26f23b4c313076e) (w 0xa7c4d787979956 0xb6413083208f6f 0xee41db8d770586 0xa7c4d785e50626)) (q (w 0x1da46bb863f0f6e 0x26bc3cb829f0626 0x3dc44de4321853e 0x83c42f463f9346) (w 0xfe43e583cd131a 0x5340a387570a7e 0x3da40db88371396 0x1b3449889c503be))))) (q (q (q (q (w 0x3d2c19c89bd0db6 0x333c31f88fb17b2 0x3664171830b053e 0x20444408d4f12aa) (w 0x264015801f135e 0x36643d382d3013e 0x54c4aa8089075a 0x274a0a6c32100c2)) (q (w 0x3bfa107c93103be 0xbec5f3463f813e 0x26f4190829f12aa 0xb8c17c820e8ed3) (w 0x26f43b4881117ce 0xeec0a989550112 0x220414f814d0766 0x26f20a6c3210c7e))) (q (q (w 0x5344db420f8db6 0xc8677a85cc829b 0xa2430f828702a1 0x15c0ea892c850f) (w 0x1da636c863f90fa 0x3d746124797961e 0x1e8c3cc871d0f02 0x3b45ed47b78206)) (q (w 0x3dc1ec8f4e9003 0x206e1ec8820901f 0x17c68d80691cb5 0x20d62638419090a) (w 0xb1616282c317f1 0x1fae3f781db0fd5 0x1fac0f881df102d 0x21760dd89288fd7)))) (q (q (q (w 0x21fe0b283c30745 0x36aa45ac3d71b19 0x1212349cab70d26 0x34243b2849f02e6) (w 0xc6c36685e906aa 0x36641d984e31ede 0xa7c4c989450776 0x138e36989ae86ab)) (q (w 0x26c431a86b90cfa 0x4c2f48cc108d2 0x26a41aa829f0fca 0x138a3b2c2751356) (w 0x2d1418588f31422 0xb6412789ab18fe 0x2f9c13a89a9053e 0x9d44d48945053e))) (q (q (w 0x20223b2c7650e8a 0xb8c17d83f903be 0x26ac13a83550eca 0x26c21aac75f1352) (w 0x77c5e587658d9a 0x9d417182fb1012 0x1d9246dc90f1356 0x3f323b2c9ab0786)) (q (w 0x23e6137830d06d2 0x6e425d84b516c1 0x3cc2a4891593d6 0x97c15c84e281e7) (w 0x3602271c2751356 0x1d8446d491f85de 0x325c1ae87a3062e 0x20246f184c5070a)))))) (q (q (q (q (q (w 0x43448f82fb05ea 0x26a436989af0572 0x3cc41789ab04ea 0x2bda18bc963130a) (w 0x325c38787a30ec2 0x20243b284c50f96 0xb7c14f8099121e 0x151c007831705b2)) (q (w 0x26ac36989af0572 0x258c4c889431152 0x138c4d4898504ea 0x290c6ad4317930a) (w 0x2545c744e3898a 0x236e55280128ecb 0x4a497cb4f1101 0x197c19144f189e2))) (q (q (w 0xc6618c80128647 0x4a18dc31b0025 0x19d400946918d22 0x19ce33980128ceb) (w 0x4a33bc6770025 0x197c34b45e58bca 0x1a6632f86988d2f 0x4a2f5c65f0bd5)) (q (w 0x19c4009466d8cda 0x19ae33580128ce3 0x4a27bc65f09ed 0x13bc00944ed89da) (w 0xc9632f832489df 0x1ef218ec31d0025 0x2c7400947bd8cbe 0x17a632f85e8929f)))) (q (q (q (w 0x4a4a8cb4d0025 0x2d04009496397a2 0x25ee55b801292d3 0x4a4c5c65f1829) (w 0x277c00947398e72 0x225644a8012933b 0x4a288c5110025 0x197c46e47b98f72)) (q (w 0x267e4e3801291bb 0x4a4d6c65f162d 0x197c46a48cf919e 0x26d6626801291ab) (w 0x4a210c4210025 0x2d1c00949bb96ea 0x271e32f8afe9387 0x3112381c7030025))) (q (q (w 0x197c5e649d38cbe 0x1c46388801293bf 0x4a521c65f197d 0x361c0094a17942e) (w 0x2a966a38012952f 0x4a55bcb9b0025 0x367c0094add9b42 0x2c5e32f8d9095ff)) (q (w 0x362a58ecda90025 0x27fc0094b318cbe 0x2d065cf801293ff 0x4a5a3cdfd0025) (w 0x337c0094a4b9496 0x16f62de8012969b 0x4a2fec5fd0025 0x37ac0094b4f9bde))))) (q (q (q (q (w 0x2336466801296a7 0x4a5b0cbbf0025 0x257c0094b759a5a 0x2e1e646801292bf) (w 0x4a455c8ab0025 0xa6c00948cb9196 0x2e3e72a80128537 0x4a5cdce930025)) (q (w 0x197c5d84b9f9b56 0x2e8e32f8dae9743 0x4a46fc65f11bd 0x197c286437d86fa) (w 0x2ebe77080128a1b 0x4a5d8c65f1a65 0x87c0094047808e 0x2ece78e8012843f))) (q (q (w 0x13d25a2cb450025 0x3a0c00944f58cbe 0x2efe32f8f4a9777 0x36125e6c65f17b1) (w 0x2a9c0094bd18cbe 0x2f666688012954f 0x1f7a546ca8d0025 0x197c61947df8cbe)) (q (w 0x30567cd801297f3 0x4a60ccea70025 0x3e340094a8f951e 0x311632f8cd89867) (w 0x4a626c65f1929 0x197c7e24c8d9fb2 0x325e7e88012992b 0x4a129c2530025)))) (q (q (q (w 0x2b0400946c78d8e 0x112622480129583 0x4a241c4830025 0x13e4009446f88de) (w 0x28fe51f801289f3 0x275a653c65f1a91 0x197c35a49d78cbe 0xb3e16780128d6b)) (q (w 0x1fb265ecec10025 0x6fc00947ed8cbe 0xba632f82e8837f 0x4a194c3290025) (w 0x1c64009462d8c5a 0x4e34980128cbf 0xe2a349ca011225 0x7f46b1438b83ea))) (q (q (w 0x1b4c4fe89b28e33 0x98c4d54cbf813e 0x2a3265fc6d3197e 0x1eec14883b1119a) (w 0x19d2546cf4717ce 0x33061d98fa50d86 0x54c4c28b7912e9 0x177429f8263039e)) (q (w 0x136c04f81150396 0x1eb467b8179164a 0x1b22665c0030062 0x19bc77887f3058e) (w 0xb4466083ad0636 0x332c2c48ac9151a 0x1eb459285dd17f2 0xc131803104aa))))))) (q (q (q (q (q (w 0x33dc0bc879b000e 0x32fc04f81150396 0x26a432c819c85a3 0x196462543ad9366) (w 0xeb22eecac7033a 0x27c16882df13fa 0xbe41ea88d685a3 0x5d45f38a0d0466)) (q (w 0x35f21d6cfdf053e 0xc4c7ef85f51e7e 0x235a1eac29f075a 0xeb426f83d50db6) (w 0x263a26fc2d1053e 0x137c4d9466f9d2a 0x13743d744df8db6 0xb440ba823302f2))) (q (q (w 0x2a3627884868f37 0xb443d78fdf1af9 0x38f415d4cbf8f36 0x277c00582d109e2) (w 0x33063cd8cbf1baa 0x33946c686c717c1 0x277c04e8f2d04d2 0x3fd2363c29d0626)) (q (w 0x37543638cc10866 0x664036818705a2 0x2743cd8a8b076e 0x137c5118cbf053a) (w 0xa741db83b9013a 0x373a036c79b197e 0x38e466189730b22 0x15c58882bb1346)))) (q (q (q (w 0x3ed41ee86cb16ee 0xc4c66083bb00da 0x2c26f82d1076e 0x42c3cd809d053a) (w 0x22036ccbf1536 0x1f6a0ccc2f305da 0x2e402642d18942 0x182c23580290286)) (q (w 0x2b1c0e582df0066 0x224c66282630886 0x10a4159403398fa 0x5dc0b48921108e) (w 0x13603688ff1532 0x18bc28785d918a9 0x248424085850b0e 0x23fc49988470fb6))) (q (q (w 0x161205cc2a100da 0x13fa0a1c48118d6 0x248c0a1892115fa 0x2e444e81ff0ff6) (w 0xa8404e8933037a 0x54c55188468173 0x293c05c8a8b1ac6 0xd4c3a287410f3e)) (q (w 0x24cc186804d01da 0x178c127806d11fe 0x17945f0404d8066 0xce4958033009a) (w 0xc04e82a104d1 0x2e60198928809b 0x72a134c1691531 0x1fea159c1cf198a))))) (q (q (q (q (w 0x208442381e504e6 0x42c6b18a8b1aba 0x2e40e782b318fa 0x9ce1498fe48173) (w 0x9cc159c1e700ad 0x1ecc0e942738216 0x105c2138eed0a7e 0x7d400688a5114e)) (q (w 0x12b4119836f03e2 0x3b408a82731ac6 0x33ac45241d3839e 0xe3411e823b17ce) (w 0x27c04e809b08b2 0x9cc2d08cf284e7 0x71c0e5809d013e 0x74e0e781d3153a))) (q (q (w 0x33dc54e8a990459 0x1d5c39f8dc884e7 0xf765428c3a85db 0xf620c2c1850355) (w 0x2fb4452442783ea 0x11ae36e88e28867 0x1ae2250c6d111c5 0x137e33e8c1d0b3a)) (q (w 0x1bd227fc13f0181 0xad4375459183c6 0x774310459d8d72 0xbcc04d82de8b43) (w 0x1b3426845d984ae 0x23b40f086208d8f 0x1bd644e8b368dd7 0x7140608077166d)))) (q (q (q (w 0x1b3c3b184a08f37 0x1f6e64e8c5a8943 0x219a250c0350941 0x1b7401a88ed03ae) (w 0x147423648a79086 0x754310451d8862 0x229e42188a711c6 0x268e2b58ce70bbd)) (q (w 0x238c511c30511ed 0x73c0a38b370ec6 0x1e6c3b188e2950b 0x2a1407181911a86) (w 0x31c04080771346 0x73c47388f10182 0x25c3b1479b914e 0x644205888b11c6))) (q (q (w 0x229c03b81cf033e 0x2a1601b81509347 0x2de05b81cf1346 0x2dc2b58e6d1a35) (w 0x73c47388f1094e 0x176c73640b7914e 0xf846a145db9a36 0x1d8c7948b369347)) (w 0x272405e89a311c6 0x239c4788151028e 0x5ec8a7039e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(9,623996741871657937073822146674),(11,2535548817783202240660741470543901),(20,127006882013353),(25,5111739213405217934749683587407904),(26,12215115830),(27,14564114486),(28,1058448728715944075),(32,65289410570967669760229511),(35,121510666362994),(38,8671005642625087955083),(40,10884029392041627942946),(43,1277980),(54,118210050777247),(55,37782916774043986778521632),(56,123615100291544634567647238),(57,4464548965583463874585),(60,53199119357152700186869899),(65,507612242114560930430376452250),(67,111611974123661),(69,7890565457472423925014783756255249),(75,5903674260600472608903),(81,71032767692543465094471831),(86,11806479223652350337056),(91,4239479224109426287797791634145313),(92,76170259600460679507083319),(94,304927730574964774937183384891036333948961),(101,11843327642267988451354),(102,5030619471559233034823523358998559),(104,114859759342597481028821024),(106,1753174),(107,846853145309220565352855535686),(108,282270278373146871828672757766),(109,2028471242300489109506482273075206),(110,864778000343892001),(111,8671010148973494280327),(117,65289816399338940839149704),(119,69823841746828046554751146),(121,3579060199203509887001),(142,131953946189999),(143,963870386017198219),(147,1013412731167154318),(149,71032915212461105579409543),(161,581898013425370781073156456587),(166,1116995523670302840),(172,8043618172539943247899),(175,127008760848519),(179,188022327369750),(190,837756402579759239),(192,544759510679549847462653173908),(194,4462669911486872350414054800588938),(196,129208119910464),(198,26599578129812475840028698),(199,792352656692724705340707766304),(202,2040038),(203,986395533462945950),(204,8412526042863006523531),(205,968376734893449369),(206,1044962121572802695),(209,1080987066340745249),(214,66497783087353573571510412),(221,15503646784),(223,72846304054465343981478002),(224,85222285762590),(225,6899870500373311791134),(232,864778000343957537),(233,571993284996987914976330440737),(260,1013397337400287374),(263,16644579448),(264,66498041368780108440174737),(265,8301958157414907936913),(266,4381495708741934918596408827347078),(267,75263749811297729922900116),(268,777500097263769103972054827067),(271,68915708536074926610923634),(273,9262120995),(276,11806461178465904492561),(277,2900067),(278,106663836205190),(279,106664104640646),(280,102266998014131),(281,15234842758),(284,14905419600110310195234),(285,106663970422918),(286,106664238858374),(287,106664775729286),(294,107214464712872),(296,161630893957143),(297,8670811988390866919538),(300,100616656593031),(301,8892371075658583056529),(307,819750800968704134),(308,788217356501565579),(313,7932888173449789522070),(314,174),(315,8412728729037172129949),(317,1053944579802652841),(323,614090803631881119930512515220),(324,136355549880457),(325,777492843671939859775008243771),(327,163830185680906),(329,15100739608),(331,846779545893945483),(332,1080982120351064202),(333,10604134430),(338,837765199746654346),(339,8892357580805304238225),(340,1053944579064422538),(345,85766269313049),(347,1040432131049119801),(348,1035928528602734689),(349,564559297716255215792646348934),(350,1026919682966642856),(351,58639802157850232190361751),(352,1058470170803470504),(354,544757696995631995089851752600),(356,5111711971772808855189187672096916),(358,623994324093756131316914692244),(359,8338910223695779127410),(360,37782326473739374294351901),(372,539807147055739804713724608627),(374,11843327641718031310870),(383,72845455256526777952116878),(392,222104033484806),(393,102816485294234),(394,11289920815357093109778),(395,69521499733057129358295071),(396,100617462112370),(397,102816485367922),(398,102816619585650),(399,102266796671155),(400,106393220434204796455190560),(401,102266662445171),(402,102266796662899),(404,4888642616122395485350566311772274),(406,9150666051479267565703),(407,390660774542806199975480254115423709274138),(408,819754099772031030),(409,13651153631026661310546),(413,134702188298408),(415,7969808679346279465096),(426,1927667096901656607),(427,1135035759427559515),(428,9150449853955188408377),(432,2535600816706162261670368614023197),(443,132503365976118),(445,6863017558368784269427),(446,74962293205203111157743730),(448,29319808829438023770046493),(449,19647258430245742634549270),(451,52178486817342868605389232924977979442),(452,864778000075071521),(453,864770299802165273),(454,7084337941660029427745),(455,1072109273214080734491128037431),(467,1058470172011749515),(470,71031513187841264158204038),(488,873804443132747949),(490,71032767593466472315478150),(492,1008889883777048600),(494,13023919280029776404550),(501,1058472919313989746),(510,1558296054712647751),(511,1008889889078911009),(513,1058442681200550027),(515,869296443579613326),(527,309521584070576447957808676896),(528,124259378307186),(529,14794739153262386675778),(531,1008889885924794401),(532,37783396492986988307603485),(537,67707778719034290176344160),(546,117661167575174),(547,126457260597382),(548,869297544567799922),(550,9150666051479267647654),(551,1085463728873414798),(552,9298240006267967348906),(556,7158106903557298151558),(560,131957033328807),(563,1117024664621293736),(564,1062978719843836079),(565,123707272462390),(566,4624936620792319960538468557439124),(567,571997215002205999137251573874),(570,127007620407462),(571,1040428282691068039),(575,1062978718434410635),(577,8338910223695510675570),(578,119860459298954),(579,1053962723422060682),(580,128657491845258),(581,127008761258150),(583,7158205998143471173793),(584,15385102504420222361626),(588,3579078226248215027729),(590,2990435),(591,129207784546474),(592,139100435169313),(598,968361341193633816),(612,72845344589573134576918664),(614,990912328639144093),(617,1040455770481967273),(618,4868323061665964209186071452450956),(619,131956429430928),(620,1117024664621359272),(622,8670987648018593210506),(623,4237311749011185027091816076414821594164592668),(625,3579082699059637698577),(626,113647550416927178166837304),(627,7505328435577908255056601729613842),(628,846853145309220564801958363154),(630,118211795902578),(631,120410819158130),(632,120410953375858),(633,119861130461395),(634,8634062632472544362611),(635,119860996235379),(636,71032915325061543570718834),(637,117269494288334069109948482),(638,16617236399593237087901235419493253126),(639,537328847096122236276697055372),(640,596758131740044746872449204366),(643,819708462857895969),(644,40047618242778414478615080542409965708),(646,8486484176832727924851),(648,124259109585010),(650,1121523314097250473),(651,1135043461982658740),(652,74961665934843113161072789),(654,564567458924853888509690454166),(655,981896331680530587),(656,4462655047742924050855373231497355),(658,3579439765654531617179110517549393493321203744),(665,14564253847),(673,122408203798455938494070850),(674,123314123386405015691821122),(685,9187505488733838868674),(690,71032730844111107171762350),(693,8412728726838417309849),(694,12987070831177367224400),(696,1040455773166362759),(699,1085494518957351078),(703,121510397894811),(712,9187298257169476231199),(713,124807925784691),(718,67964488909673283996701188193312374818),(720,819708462119526425),(733,9150593972440189042721),(734,986407080079573106),(739,542278793642921171429886263318),(740,8523368657782637453447),(745,299616551934913576221182001177),(746,118210990121095),(748,1040427732532715665),(749,37887561939548500116266635159762247816),(750,74961924180240301053698183),(753,1058442130840871051),(754,129208120270962),(755,68613440138143526198296711),(756,15436898419),(757,15705333875),(758,614090803557986047898701348998),(765,124258908258418),(766,1049459124130234482),(768,542278794823679445675146977338),(770,1080990919330308294),(772,1040455769877454919),(776,197919140020264),(777,136905372786883),(781,7158183480145334214790),(782,1540347084392824919),(783,1117024664621220008),(784,12214255646),(785,1017933926738837618),(789,5903674262249538723979),(790,4766938254073181667147432194490482),(795,8633913992245169733770),(796,200118431744044),(797,6863017556719449718934),(799,1080969474289664033),(802,1058458625931321514),(803,76171182140358783877128334),(804,1135039063399415980),(805,1135037413930401981),(806,1135039063399170220),(808,1032479775902164654429017956383),(809,1080963976328306711),(813,65288156192370657376477319),(815,70428341721281187605397618),(821,134705409843314),(822,134705409581170),(823,9298276029012705771609),(824,124808731189362),(825,134155586912370),(826,134155586650226),(827,134154512908402),(828,1900739),(831,13872496542212319518776),(833,161631497936902),(834,9150301219222755262584),(835,297140974714950986839901093940),(836,2515308503280075497729613917339700),(837,37783211921946417352228890),(838,4543789635498434097596882393235481),(839,132501755133982),(840,139104664068210),(841,1080969476168712253),(842,1013393482733314071),(843,1135043461982617715),(844,1117027411990839411),(845,96718677800160054364004384),(847,859166961513258265664530341919),(856,1121530463204868153),(858,6863013050369298194547),(859,309521584070535900715809177632),(863,36574286205931623916429337),(864,1884385),(867,1139533865054470344),(880,14351864145614343323654),(881,13651153631026661179442),(882,14315123789751604543522),(883,14942159955973048975366),(884,15089733908562725388294),(885,1008906375713267729),(886,1085463728604979342),(887,3514655),(888,3547451),(889,37782916774058281973399612),(890,5866771764703908732982),(892,3481873),(893,7121294492848293650486),(897,76171182131349938308202610),(898,3514649),(899,3547417),(900,11812520078),(901,120410617782426),(902,3416349),(903,117570471193471488694116358),(904,581901642342904170429558571122),(905,3121439),(908,869290946021531787),(909,9150593972441799458873),(910,3547423),(911,30225064172449968842620944),(912,8523229028602338467990),(913,1917121),(914,1040428282691272873),(915,869296444452053046),(916,711654512695975969),(917,117570471175457090184601610),(919,986384536400289931),(921,8412701696994047139994),(922,37783396411920546150146077),(923,3186995),(924,8892389116448459006066),(925,1022419930287661190),(926,8195009592078595277545054084071458),(927,3383607),(929,3449143),(931,3547447),(932,3383611),(933,2810171),(937,13872496542762679066649),(938,9262121027),(944,3547457),(945,8264961087019841667105),(946,61057211016662830317445259),(947,1135043461982617789),(948,1013415479879106593),(949,1040450275608019079),(950,14942313105852063088706),(951,15052993570294320398402),(952,86870680715294),(953,3383631),(954,3481935),(956,3187027),(958,15436169350),(960,3383639),(962,284755528881373903497283764246),(963,3514711),(965,66497598520821549844570252),(966,3416411),(968,3514715),(970,1044962122311065775),(971,105563720744993),(973,4219196814505774617374394138673185),(975,3514721),(976,16107257990),(978,85771169087516),(979,136348703965304),(982,972895730300936330),(983,15704604806),(985,571996609764109550677930729494),(986,13023964301730452537376),(987,13023797680638599102495),(988,1062978720179503218),(989,15705358563),(990,1062974317032202355),(991,37783212025555599678210098),(992,3416435),(993,3449203),(996,1026942225639629000),(997,436897544447148049),(1000,87971601760395),(1001,1121524412602171542),(1004,69823509818040105039192202),(1005,55011991564231431003709494),(1007,842273197286178931),(1008,102266997989527),(1012,3383667),(1013,711652313672458273),(1014,571997215223593967763821142131),(1017,1026919683100868776),(1018,972895730502393991),(1024,1040432681274695703),(1025,871585959134110364018242494496),(1029,7121285482350571135129),(1031,554655172754491303161277718551),(1034,968380033428308121),(1036,83572145831960),(1037,1008911879848075288),(1043,1121523315976298665),(1050,37887561966790435457993549101581672593),(1054,1540279456911474769),(1055,11806208973589243494429),(1056,87421241008155),(1061,1035946675981140177),(1062,4462655047742850250367179798225035),(1063,849264650346164774728439889952),(1065,842273747377578119),(1066,8892204429827315540113),(1070,12886401088),(1073,72846525446946367144100034),(1074,1117015867252736089),(1080,963870386419859479),(1083,873801143792525446),(1087,94905288935630121780789279),(1090,29319845686869884500394006),(1091,8892172917275381571719),(1093,100064820248630),(1095,102263843504186),(1097,105562378387520),(1098,124259646742642),(1099,788217356501524507),(1100,8296213655892576140887563882840074),(1101,1085494518957334697),(1102,87421711687819),(1104,119856029548634),(1106,123154564431968),(1107,100066027552801),(1109,76171477238696330990370930),(1111,1022417731398590602),(1113,9334926302439818911901),(1114,8375673092609590755485),(1115,916177787583101432530488442964),(1117,916151799441142539984130727986),(1119,1135006073687965820),(1121,309521584070553912365539541018),(1124,8670843515785872228486),(1125,9187537021625127215218),(1126,1139534963089514610),(1127,777500097263769101223275757627),(1128,3579082731495297900570),(1129,65893393987035604224016527),(1130,8670983144970533838963),(1131,9298240006267967332527),(1132,1053965470993154081),(1133,1062978720179241074),(1134,8523377665534265466995),(1135,981902925864427635),(1140,4021732510230617849890),(1148,6368961371981203987926392372650033),(1154,9150593984536695742522),(1162,29319698144460634224582678),(1167,1085496714558021798),(1175,9150296712870456139806),(1184,11806713413031996907552),(1191,986406529451376754),(1192,1017933926604423282),(1197,1040432130981044275),(1198,1085496717511073962),(1199,1017933376915914866),(1200,1058472370967634059),(1201,9298276030116244635762),(1202,1085494518957334663),(1204,842273746773524594),(1205,96218407903247),(1206,9298167937122211668057),(1209,981883686357368922),(1213,623996741871657937073956601970),(1217,1008905284121591904),(1221,8043753311868605218931),(1230,1058473471284658290),(1231,986407080079966322),(1235,8265123235304366096417),(1238,8523233532200489115763),(1242,614090803705735665615608791154),(1245,8338914727845095194738),(1248,824254950284402785),(1249,1017933926738862194),(1251,837770147146154099),(1252,1026942225639678146),(1253,3383583),(1254,2629919),(1255,1080983769818849307),(1256,8080642278820653785222),(1257,7121285485649173102707),(1258,1117024664016846937),(1259,69823804974937088873193587),(1260,19647110820264355939172366),(1261,3449209),(1262,1697892797673570336),(1263,6899902034917157068915),(1264,8412692696941886718105),(1265,26599578134303431016497166),(1266,3088737),(1267,69823878784448976383066262),(1268,36574286124865180886564896),(1269,86744006622064543264923670),(1270,2892063),(1271,3088695),(1272,2892091),(1273,19647258443765338347929626),(1274,74962256293719262832951494),(1275,1026940026280878283),(1276,1135009371148263485),(1277,129758144512043),(1278,1058448728514674830),(1279,846779546565165170),(1280,1080969474154668091),(1281,435807185773817442327222927495),(1282,1040450275608043655),(1283,623992811276126011666770133146),(1284,1008911880251637793),(1285,1044962120431952007),(1286,106664641511558),(1287,968374535870169230),(1288,11437526296992653131814),(1289,571996609616832883499799339150),(1290,11806479192865622130736),(1291,9298276030114432434290),(1292,109962371203209),(1293,118211527385238),(1294,1062978716488294539),(1295,1085496714557874315),(1296,10551974489564368805902),(1297,869294795520090166),(1298,2629947),(1299,1445688469694595114),(1300,309514328670813196232205615135),(1301,1139543212648317130),(1302,19647258394216945615552526),(1303,37782916796570231252451357),(1304,968361891486441614),(1305,968361891486449817),(1306,8412710713539151020189),(1307,824242854582894678),(1308,1134994526869438588),(1309,11585046203638290464813),(1310,65289669010057027776749704),(1311,71032915280008501645238386),(1312,1445708812874547232),(1313,121510196109427),(1314,8412701700842472407194),(1315,8265006138415116664865),(1316,3383643),(1317,1017928976990388338),(1318,284753715308100463677694885914),(1319,3416379),(1320,37781108803955435071840270),(1321,4612208486017445355549),(1322,29319845686888028321480733),(1323,138547727220860),(1324,6862904954082770862138),(1325,1013428126947156118),(1326,72538648572195291275821096),(1327,878304192523108507),(1328,7822338331541016494214),(1329,14765744323),(1330,36574286156372784414244886),(1331,65894390138245978464043143),(1332,36574286084320138514333728),(1333,2629943),(1334,1053929734516383878),(1335,12654984380961251581974),(1336,16926990787607296603275286),(1337,3449175),(1338,2810143),(1339,26599578080272879938953242),(1340,9298240006267967611082),(1341,2547999),(1342,11611021451),(1343,11437787561850562945079),(1344,1040432131183337622),(1345,9150593984536427307062),(1346,55617303037775835265302582),(1347,3416445),(1348,14315123807345938333762),(1349,788217906391629963),(1350,8634062633022300176498),(1351,15369388146),(1352,127005875323022),(1353,29319845722916825407553568),(1354,136128400686889749762659555718424179056646),(1355,76171477238698530483658866),(1356,788217356300238987),(1357,842269348257251467),(1358,14430003350),(1359,1062978718233223343),(1360,34758831188952601950732314),(1361,309502843506551433487194472470),(1362,9298276030114096889970),(1363,1058472920119394418),(1364,138555177115772),(1365,138551418560636),(1366,1085494517078286505),(1367,14832607381),(1368,1044962120432017583),(1369,1040432130981970062),(1370,623992812678263218750029684878),(1371,8671014676764995158130),(1372,1135035759427330109),(1373,15503745190),(1374,19647110820264355939139598),(1375,3689583026114675408906),(1376,9334894775044075135090),(1377,842269899086880907),(1378,66498742218954119836795020),(1379,1040450275608092807),(1380,1135030266030686301),(1381,72846304000435343800713352),(1382,284755830743754298146871984154),(1383,596756015787733446905841197195),(1384,986375740105891990),(1385,968361341596418201),(1386,1116998273120780461),(1387,37783211921949166198521888),(1388,3039543),(1389,972895730300870791),(1390,986407080079450226),(1391,4685689757393953241241532473016346),(1392,58337054090517623562469515),(1393,1693481561117065272),(1394,87421510336535),(1395,9298275992726473170974),(1396,455612715245090992391564951686),(1397,1117021363333701687),(1398,828762947891413043),(1399,8633913992245169840270),(1400,8043618171432042995739),(1401,1558296054712647761),(1402,1116976274834137143),(1403,7870367244415686452791706793541649),(1404,129205167079578),(1405,8560329705972183711912),(1407,1099002568590942322),(1408,129207784136843),(1409,129207784038539),(1410,1139543212648317098),(1411,96216797241383),(1412,1035946125889290374),(1413,7084369466306188484638),(1414,1116999922856960055),(1415,1008911880251736097),(1417,11585073225236054728730),(1418,14698438810),(1419,1135039055613829235),(1420,1040450275608289415),(1421,1116998272919207993),(1422,842274297670066290),(1423,8412728729038447247554),(1424,7084252354570109820987),(1425,792729752423358603),(1426,118211594215559),(1427,1058449279075737739),(1428,118211594494102),(1429,5801393134317497642352485331558432),(1430,1080969475833340048),(1431,8412728726839155589314),(1432,76171477031524700146016371),(1433,12618117935304398225478),(1434,1292580927314640918),(1435,716156463526002742),(1436,113643639274792352479641625),(1437,8302030240298048897163),(1438,1058442130840731787),(1439,1117019163707097185),(1440,1139534962686836850),(1441,100617260679225),(1442,842273747041992818),(1443,138555109695602),(1444,475421871420018393449918898209),(1445,1040432681274515591),(1446,71032472544640484764606578),(1447,986406529921523826),(1448,1013430326775750810),(1449,8412701704137785655410),(1450,309504657042854804172140847118),(1451,38884543823237938542435237913033195665),(1452,16926990841650492131688462),(1453,11806479192865420607517),(1454,986391685037965471),(1455,109412682498185),(1456,1121520564311597170),(1457,10551947470165694996502),(1458,134702725243050),(1459,1292586425275514912),(1460,824241204443005014),(1461,10551803340134145040406),(1462,1008911879848984609),(1463,123153624793184),(1464,68916704768357243251392650),(1465,515043509127709532471063355532),(1466,1139534962821079154),(1468,29319845736440270149648410),(1469,1044962121573015718),(1470,1139539913509396685),(1471,788217356233130129),(1472,121510666264714),(1473,986376289995956366),(1474,1035946675981140168),(1475,1058472919582457970),(1476,102815746965565),(1477,26296202859679909463449626),(1478,29319698112917294823981078),(1479,16107987058),(1480,6973693518111768363158),(1481,3652752582862803386374),(1482,1085494518957400233),(1483,1585333595798052896),(1484,534846318737317434148089176200),(1485,1058472919582482546),(1486,1035930179346604093),(1487,1099007517198532722),(1488,8670987648570161209459),(1489,6863017558368448749683),(1490,10551929453568162258970),(1491,4612122915974116999197),(1492,87421510336545),(1493,8117553768722198642827),(1494,118761685926023),(1495,76171477063055942838435954),(1496,8523413677836462268531),(1497,107214867447922),(1498,100617193595030),(1499,11806479192865622130720),(1500,4021809071424283148322),(1501,68916815462319288170643570),(1502,1121523315976364201),(1503,6936818046562150465651),(1504,1044962122311319752),(1505,1121514516997619865),(1506,1085496717980950733),(1507,1558361475721683025),(1508,534855084408654759800486330503),(1509,11806479192865622065184),(1510,6936818044912748806259),(1511,58035339135439730027274273),(1512,69823362077433436214272115),(1513,9298240006265819447430),(1514,1445724207648178236),(1515,11437373169657520209951),(1516,1058473471284396146),(1517,1040432681274695830),(1518,65288746528717261354746001),(1519,873794544507895942),(1520,1135036313881665675),(1521,8523413684433464967302),(1522,8043645190835213647905),(1523,873795096478564507),(1524,4021768552223655608364),(1525,3874140543242767532066),(1526,968361891486376071),(1527,1058466873409265803),(1528,1139539913509134509),(1529,130306826453197),(1530,1013428124329910414),(1531,129206173704365),(1532,119861331779699),(1533,118211594018951),(1534,58337496812368794716569736),(1535,1585320401323098183),(1536,1058466873409249419),(1537,13873572905823675023432),(1538,986395533261389980),(1539,972895731106177177),(1540,9335079443521531822237),(1541,53199119357155448965939336),(1542,1666456664415027250),(1543,68915893012521213693763723),(1544,11806461196059701379097),(1545,1040449725516931207),(1546,9187464955233519591538),(1547,8670987639222433071242),(1548,842273745229897842),(1549,1085494518957662409),(1550,14020088512500852293692),(1551,36574286124867380446691360),(1552,968370137890807943),(1553,1022573837773095336522956595222),(1554,10551929453568162258958),(1555,1040432130980929551),(1556,37781108803955435071840278),(1557,11806208973588706598929),(1558,103916332564659),(1559,12987052816778589241376),(1560,8265127720761850642528),(1561,896319142465953906),(1562,9150666051479267909830),(1563,34760233285634986286137366),(1564,846816881224440323224990384150),(1565,12618090910408166268998),(1566,309521584070535900715876286496),(1567,8486322025807343861928),(1568,66497856833787026402918545),(1569,16926990841650492131713038),(1570,9334894774494520754291),(1571,5756005721419746385953),(1572,824246703410585742),(1573,1117024664621359281),(1574,986405979695562867),(1575,9150688574425945243852),(1576,116009685147786),(1577,16980033590),(1579,1135039063399309484),(1580,1040450824424702118),(1581,6715331001493094449206),(1582,55012028466727876450893878),(1583,819742553087795254),(1584,544759813427198308464242081834),(1585,111829918476942290041921591),(1586,2040042),(1587,129204025663563),(1588,11437499272096421175334),(1590,128107534688406),(1591,29319698112935438443741216),(1592,1445686270402904102),(1593,8744666513181148037259),(1594,12953501750),(1595,4612122915974116933661),(1596,76171182131347190535766170),(1597,14497112150),(1598,7932964730244871307328),(1599,1058448728716075162),(1600,127008760782983),(1601,72844938756699913473695889),(1602,309514329630138468605683433504),(1603,1040450275608436886),(1604,1008911880117420065),(1605,106390084357094681826557981),(1606,995413728706117746),(1607,15100985398),(1608,12214599734),(1609,7158165463547801493642),(1610,777502511240898437642916806682),(1611,8080281956762583310425),(1612,12617969311018801094687),(1613,62871706577752443885592712),(1614,87421443252359),(1615,1080966175754780699),(1616,12987070831177165439005),(1617,1085496717980573866),(1618,26296202859679909463449614),(1619,6863013050369096867955),(1620,8412584591307564245127),(1621,1085494515534741673),(1622,837768498281513018),(1623,788217906391621767),(1624,8412526042313250930856),(1625,1589834447854518322),(1626,711653962940539014),(1627,8043613682685285965914),(1628,8597025012095827361942),(1629,7158183480145401471149),(1630,986406525491798130),(1633,864790096045736000),(1635,13688047119174080364604),(1636,873797845257543823),(1638,1040455773099180166),(1641,102816753819818),(1642,101716571013289),(1643,968374537145409671),(1645,121510666354899),(1646,6862977020473640075402),(1648,1139539913509036205),(1650,842269349196808334),(1652,1013397337601654926),(1654,4462667441651053929332178511077516),(1655,9150566928848098377817),(1656,833266548525547670),(1658,7626485627524040493631722037280802),(1659,968370137823658119),(1660,968374535870038150),(1661,1062978719844090060),(1662,1585320401054203921),(1663,6936818038314403881103),(1664,968374535937319057),(1665,986391685037899935),(1666,1116971880478941265),(1670,15101067328),(1671,7969961829223346978968),(1672,1040455770549117063),(1673,792729753027223687),(1674,8043645190834743615543),(1675,788216805940387870),(1676,86446239720617418101612566),(1677,8412728724089973784721),(1678,96768768532615),(1679,8892141388779454971934),(1680,1085496717980590253),(1681,990912328102027403),(1682,129758144512139),(1683,9298167939323516395550),(1684,58034896422591360551436352),(1685,8523233530552564129959),(1687,614090803558139179633424580776),(1688,96768768655499),(1690,792729752825061391),(1692,7121294485151041167390),(1693,1058472916629209118),(1694,128104850071694),(1697,7121262966551994310710),(1698,65288783476248604570755208),(1701,1044962118284271751),(1702,120406858768467),(1703,1058448728514551943),(1704,1134986279256858705),(1706,6494042135150621548688),(1707,3579082731495297900573),(1708,7084252339176946802713),(1709,1288047087694561297),(1710,96768768565387),(1711,9150666051479267508390),(1712,720663362090942603),(1713,788217906391654539),(1714,986376289995956359),(1715,824246703410593945),(1716,8707921672960638042284),(1718,284752808613717738307371589657),(1720,66496823744058005491163275),(1721,9298240006267967209642),(1723,1116991675178483832),(1724,846818694760842776950768074774),(1725,66497856869815823421882521),(1727,16107708512),(1729,68915893012529460567990440),(1732,68917073748281861346967709),(1734,124806650757288),(1735,8412557571359201657000),(1738,9150404784419448447030),(1739,65893947393870761792094364),(1740,8670843516337842946223),(1741,71334740861516985543000203),(1745,1058466323049701515),(1746,68916852234211894783967389),(1750,8412710711340798935190),(1752,103367622207080622914215958),(1753,8523220017004298854539),(1754,101167351849095),(1755,74962256293718161173700783),(1757,9298240006267967250602),(1758,1040432681274720431),(1759,12953305118),(1760,1040437628540108969),(1761,127004197142558),(1762,8671010152272834715817),(1763,8523364137141049614495),(1764,11437499272096421175318),(1765,8375664084311025746090),(1768,128654941454504),(1769,1026919682631098536),(1771,864778000343506977),(1772,7084369466307731963937),(1774,1080965627676819609),(1776,19647221500728248306376718),(1777,126455918198952),(1778,1080950782457028641),(1779,1585320401255899168),(1780,1008893188151312417),(1784,65288746582760457151651976),(1785,1135036313881682090),(1786,11585897383967863488556),(1787,10551803340134145040398),(1788,114910240563337),(1789,8855301948225745174700),(1791,1085463728873529489),(1792,824246703410520199),(1793,123617129618052973334986786),(1794,122408351372412926619615298),(1796,56825306493165181198278795),(1798,123315045737123898500644930),(1799,1058470171944280203),(1800,788217906391629969),(1801,1058442681200525451),(1803,1040455773099180175),(1804,9298276025712023183453),(1809,13651113095329869389874),(1810,3288653839),(1814,1080969474289565729),(1815,436896997509955606),(1816,871585959133831136440144814112),(1817,131951059804241),(1818,1058442131310518414),(1821,8892357563211104788625),(1823,12654858277971051143182),(1824,1062978719373934731),(1825,873799495061684358),(1826,1135039057962213437),(1828,206716307021912),(1830,15571148995),(1831,981871590655615111),(1832,20771215915288153484462613428554760226),(1833,981886983952621703),(1835,8412526041763293757582),(1836,321263112565330333312722423503567937839244),(1838,66196547657538609962229900),(1841,8264983604474263158880),(1842,62870046285209169762017416),(1843,986391134678147211),(1844,113643491624268673533354039),(1845,74960116241692341310070841),(1848,131953476337832),(1849,111829881506892948957519927),(1851,1135035763588341853),(1852,41210449345230768672792641907717226632),(1853,1139531116342124698),(1854,100615582834774),(1855,1008893188419747873),(1856,309512515282083774287235506198),(1858,9150593986187843231944),(1859,1058466322579792006),(1860,1080969473886527521),(1861,36574249186331140179812377),(1863,9150422813660022513722),(1864,720663362091008139),(1866,9298275989428407902297),(1867,9298275991627162722397),(1868,2072806),(1869,1135039057962475613),(1872,869293695673106552),(1873,869295894763380881),(1874,8043649714780571410522),(1878,310372248648528833011484091986929035346056),(1879,8412584596254762442891),(1881,287236849089221411937397956634),(1882,1026919682631073959),(1883,12953255960),(1884,1062978719844090065),(1885,7121285486749087408281),(1886,1080987070233772121),(1887,986376289995858059),(1889,67706967192906584519057504),(1890,188030850195478),(1892,1035947771532107803),(1893,74962256293718160435437736),(1894,1035945572240924761),(1895,594282250333222840224126910603),(1896,1040432681274704047),(1897,1085468127255675049),(1898,1035947769452044381),(1900,1134993977180651535),(1902,11584825526706189361181),(1906,1414228700761129019),(1907,1117024664017354841),(1908,1884353),(1909,65289853522512868277403784),(1910,14497276099),(1911,869298093518168209),(1913,74960559017599352578326662),(1916,56825306493165181198278796),(1917,1035933478015475745),(1918,7084261368920888057889),(1920,824246153520562329),(1921,1085463728873414795),(1922,11812552846),(1923,837748702038335546),(1924,12550758539),(1925,1288114707659669518),(1926,702645114417717281),(1927,968370137823649937),(1928,129206643695786),(1930,74962256293718161173332102),(1931,5313283863648569401369),(1932,309519768837001462063827255318),(1936,8670987616130876784779),(1937,12766200861172756529178),(1938,118761685377159),(1942,1058448728514699406),(1943,1053965467771215905),(1944,1053965470993203233),(1947,878307482668359705),(1949,15975443353523980795936),(1950,1135030266232520905),(1951,8412557569709665673355),(1952,1040455772025577647),(1953,26297162157915291007500302),(1954,16174686377),(1955,1058448728581857422),(1956,10588949044705781800982),(1958,1080966172868272179),(1959,7084369463005371957271),(1960,1292566082363932698),(1962,12618117929806504124441),(1963,62870636662092568835793031),(1964,12987070831177367224352),(1965,68915745429563624255717533),(1968,1139539913039126667),(1969,48060446713487482973331513),(1971,1581239),(1973,87421241901089),(1974,26297162157928485549760526),(1975,8892357563211104788655),(1976,596756014607177867081553363110),(1977,1008911880251703329),(1978,16107659447),(1979,16711639223),(1981,96723363809152957745070112),(1982,131956428898385),(1983,554655172533157426116802183201),(1984,9298167922280885215325),(1985,131953140801707),(1986,819734300642762767),(1987,69823804974938738677637293),(1988,16711999683),(1989,12618009843414642122777),(1991,7158187983745028841627),(1993,1040455772226838663),(1995,12987052816778924843040),(1996,1116971880478400527),(1998,8412584594056007590023),(1999,1540340479806816278),(2000,788217356300263559),(2001,36574286124867380379582496),(2002,1139535512979595432),(2003,11843354684208932642848),(2004,11843354666614263267366),(2005,36574286124865179275755537),(2006,3579082731497109848095),(2009,9150422813657874776121),(2011,981886983952621711),(2012,554663635604325655665584472097),(2013,9150449851754554531870),(2014,1117024653345759287),(2015,1117024661869609017),(2016,824246153520488583),(2017,8080538682834816122944),(2019,623994324019852036692283367562),(2021,1010265462141132823407404531744),(2023,9150296712868308394014),(2025,1121523313090437255),(2026,1008893188150403102),(2027,1040427732599685255),(2029,9150593946049359388705),(2030,15772180650),(2031,129205704024239),(2032,96722736381154319414001696),(2033,12953190416),(2035,8264843959344669401113),(2036,916113412467674390415538610231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576960 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c3b187db1751 0x176c05e80e31a86 0x23c43cd80b7017e 0x2f645381cf11ce) (w 0x3942edc2a711ed 0x1e6e47888e7114e 0x1843edc0271115 0x1e6c75681471347)) (q (w 0x73c47388f1016e 0x2a1205bc0bd114e 0x254460479b839e 0x2bf66478762950b) (w 0x1dc0648d4311c6 0x1e6c62f80e3016e 0x2de0e780bd114e 0x2dc44580991181))) (q (q (w 0xa9c6fd40b7817a 0x222a05ec0bf0182 0x2cdc0a48191012e 0x229c03b8037039e) (w 0x1fc39388e315fa 0x2fa04bc0b7114e 0xfb4140816f0fb6 0x69c0d7833d0662)) (q (w 0x73c36a85af15aa 0xfb23cdc8a70942 0x1bd43b147db8586 0x25c45383f10f36) (w 0x69237ac0b70266 0x350c37d80bf1346 0x229c0e78395072e 0x2a14445479b8266)))) (q (q (q (w 0xb0c05e48c1804e 0x41c62d8d631df2 0x30468d8763166e 0x238c37a88c1017e) (w 0x239c47881330f36 0x25c05b88a7039e 0x346c0e58762817b 0x25c47388f10182)) (q (w 0x73c05e814901ca 0x322083c8a7006e 0x1b5468d839b0502 0xfc40838c5f0ec6) (w 0x25c05b88e711e2 0x2f40a480e5067e 0x2de4538037039e 0x238c6a185db0191))) (q (q (w 0x52419f80e5016e 0x23c401b8097017a 0x25e45381cf11ce 0x10d444580630105) (w 0x239c47881a501ca 0x238a041c8a7039e 0x229c04186fb0a0e 0x317c3b1408391da)) (q (w 0x38c77c83e111c6 0x20e45380830662 0x11404180611115 0x2bc05880430076) (w 0xdc2ef4083812e 0x23c4059808304ee 0x11445381cf11ce 0xcf41cd4083812e))))) (q (q (q (q (w 0x238c62e87628163 0xec45381cf0df6 0x323c04180970086 0x4c47048b368167) (w 0x229c0e78c5b038a 0x2cc04180970076 0x4dc511840a816f 0x323c05b876311c6)) (q (w 0x2f604b80b3039e 0x2a0c2e589e50d49 0xbf40628539097e 0x36540a583670e4e) (w 0x128447e80371486 0x23ec3b188e30106 0x23b405b88670b22 0x69405e8589191e))) (q (q (w 0x41e0e780b3114e 0x225433b873b0461 0x31425184350a36 0x239c478872705fa) (w 0x15ba198c8a7039e 0x15fc19882150a3a 0x229c0d288e711e2 0xec0838047039e)) (q (w 0x219c2c880830086 0x1d8c47180b311da 0x229c51a8c8f016e 0x239c04b804511e2) (w 0x1c9c2364083817a 0x23c4041808100fe 0x238c45381cf11ce 0x2f464780b70ec6)))) (q (q (q (w 0x4f46a1840a8107 0x2f645381cf01c6 0x1fc05a87270815 0x238c05e8083035e) (w 0x323c05980b70ec6 0x20e45381cf012e 0x20c3fb86dd0dd5 0x25c01a8dd8812f)) (q (w 0x76c23540838106 0x20c40e803510ce 0x25c2d088ec812f 0x2af2041c083103a) (w 0x235c57d409786ce 0x2d62f288d68167 0x242205bcfdb1261 0x2f647f884503de))) (q (q (w 0x41e3eb86a7136d 0x8561208291187d 0xcc61b889dd0d45 0x9461a782510699) (w 0x1c0058efd127d 0xe541cb8008869b 0x117e22f8c5888d7 0x181a236c6d11035)) (q (w 0x10d42f089290c32 0x93c48e8927186e 0xdbc68a8b1b0252 0xc341a58dc906a6) (w 0x30e40fa8d788253 0x13841fe852c8943 0x1e44250854912de 0x203c09487450f0e)))))) (q (q (q (q (q (w 0x2dba094c0d50696 0x11b435985490a9a 0x26221fec5b301aa 0x138457944bf8d9a) (w 0x1e6425f8be50b96 0x12843c187810f1a 0x16b406a846d07fa 0xff62d986d10b12)) (q (w 0x9d2250c6cd1d11 0x18ac45244bf8136 0x248c1ff8985135a 0x20c1fe80ed0942) (w 0x11b40e78a470252 0x16242da85ad0b6e 0x4a62d986d11ee6 0x73c213893f1165))) (q (q (w 0x16cc09486d11ee6 0x4a425089228253 0x224a094c5b30da2 0xe2c1fec89d17da) (w 0x73c7b9881b1246 0x9d21c5c1290b66 0x10ce219846d9ac6 0xe2c1ff81f5039e)) (q (w 0x4a43688f731036 0x7d47f341298b66 0xe2c6ac89228717 0x4a4367838b9036) (w 0x332470941298da2 0x99e11f824304ce 0x13c42b086cf12c5 0x368c47a43ff8842)))) (q (q (q (w 0x1c2c2ad8add1116 0x23c44dd84f111ce 0x30c6a1821a8843 0x14f40128f850182) (w 0x6d40db80ed0112 0x5e44e588670106 0x305429f85cd0f32 0x222c25184ab15ba)) (q (w 0x54c0b9817b0b82 0x13c404189630842 0x16242e189bb1386 0x3b40da40c3912a) (w 0x16a43d18dad0e3a 0xffc47680c30b9a 0x222c4338add0a7e 0x13c4041817b02f2))) (q (q (w 0x30e2c488f11376 0x22542108c5312c5 0x54c061421b89e2 0xdc56e40c38436) (w 0x30c2c1817b1116 0x23ca061c4f11376 0x30e47a80c30bca 0x23c06b8a75036d)) (q (w 0x2a2403886e90ef2 0x3ee07d81010ede 0x123407d859706ed 0x23bc7cb8b970ba2) (w 0x15cc04188e51112 0x2ada07dc0c301aa 0x1a844b1860f085a 0x136c5cf867b0d9a))))) (q (q (q (q (w 0x1e743c089db0a4e 0x23ec54180fb0f32 0x30c06a85e50da6 0x238447b88f30b86) (w 0x13bc52540fb9922 0x23dc5e28615086a 0x10dc47985e5133a 0x3ee47888e701f6)) (q (w 0x38146ca87b11805 0x86e47d88e511de 0x27404f838d1149 0xd64369891286ef) (w 0xe361a98351061a 0xffe21785f71781 0x29cc3cc8bff1875 0x15b2210c78f1492))) (q (q (w 0x15d425884b707ba 0x3fa21eec4e10842 0xc341c34421998e 0x109430f8678870f) (w 0xf762c783dc885f 0x222a250c17513bd 0x17aa255c23f161a 0x311c44944b193fa)) (q (w 0x22940fb88928a0f 0x3f45c9451d801a 0x1f0c2968e73020a 0x1d3423c84b70f0e) (w 0x13841d48a4d0ea2 0xe0442d40fd861a 0x32c61541059226 0x11e61198ccc8703)))) (q (q (q (w 0x26da2a6c5f507fd 0x3f5a2b0c9870a8e 0x5a43d0456d813e 0x37c11984dc8adf) (w 0x164670c898c8aff 0xa7c2f18dcb1925 0x2aec3658db70bd6 0x11e22d0c6cd04c2)) (q (w 0x8ea2d4c29f0ada 0x16a42f58d5f065a 0x1b342d084a11576 0x8b22d4c2750d96) (w 0x16a412b8263085e 0x168425086cd0d96 0xbd46e8442f84ea 0xdc41fb44a19366))) (q (q (w 0x47c1018a8a8b43 0x284a2d4ca9b02ea 0x17ac3d7800704c6 0x16ce0e58f670b52) (w 0x72c2d98d4f0759 0x1eba1d6c4090392 0x3d9c2d482df04c6 0x33321d6c3ad1e8e)) (q (w 0x27c6e282570bd6 0x32c46c683fe8813 0x39c2204c3cf0812 0x1b6c1e7840905e2) (w 0xf542f54409875a 0x3d9c5df840a87ab 0xb541698cff0b53 0x102404f83d5199a))))))) (q (q (q (q (q (q (w 0x27c23c43ad875a 0x19f457143d5813a 0x1ebc7ef8d988813 0x16ce169809d013e) (w 0x1ebc7ef8be7140d 0xb4c2a685b31eb6 0x2741ea825705aa 0xb4e1d6842f013e)) (q (w 0x26e436c85611879 0x26dc1dd892b1366 0xebc0e481cf0956 0x2b0c7a382dd04c6) (w 0x15b411643d585be 0xa7c4fe80390957 0x1eba01cc91d1256 0xebc2b68bdf1fbe))) (q (q (w 0x399c27a45b382ea 0x2a1c60e835712ee 0x26dc4dc83f90eb2 0xf54171803918fe) (w 0x73c1dd83d7066e 0xe606a85b30392 0x35dc72b868d1059 0xb7a19bccc31662)) (q (w 0xcdc79682570942 0xe41f7812703f2 0xeec2d981c9039e 0x34f42f586068073) (w 0x395a093cf2d04ae 0x49e0938d8d07fe 0xc2c2708b5d12ed 0x158219bc6650cc6)))) (q (q (q (w 0x276c1eac6a50db2 0x26cc4db86b90fc6 0xf544d943ff9372 0x18e21eac9b70cfa) (w 0xcdc15a822b093a 0x1f343b087e907ea 0x19f424983d50fae 0x152c5f54337936e)) (q (w 0xfd435286a3056a 0x1f9c3f1876113b6 0x2bac1ff8337183a 0x24ac33e88f5115a) (w 0xcde19389b71372 0x3f7c4fe8b270955 0xcdc09343d5853e 0x49e01c83d501aa))) (q (q (w 0xcde13183d50f5d 0x25dc4c385610f09 0x73c0fc82051592 0x2a2c08f8d0301da) (w 0xcdc14e8a9b02ea 0x1a8a19bc3d501aa 0x1e044ed852d0c12 0xffe1fd87570eb6)) (q (w 0x25da24ecf631635 0xffc26d84e1090e 0x3b42f581cf037a 0x5ac0e681c9093a) (w 0x26e4495867d1572 0xb7c14e82e3136e 0xf5406a833705c2 0xeb41698039024e))))) (q (q (q (q (w 0x16cc1894039885e 0x27f479683d51d6a 0xe42a68c65053e 0x12c44eb403985a6) (w 0x9d4169803904c2 0x27e459089328073 0x6f67d385a0824f 0x133214ec563180d)) (q (w 0x11a44cb42d38b4a 0xcde13a85f90bea 0xeb6125831f151d 0x293c4cb89fb0741) (w 0xeb41868c690e82 0x9d43ca88f11cd6 0x1b4c4c98607049e 0xf0c2fc85f70bea))) (q (q (w 0x22fc6618337121a 0x1b341258249048a 0x46465342459336 0x91436d899a8493) (w 0x297c2d28a62848b 0x3b478581c08497 0x3bf445241c18112 0x17c03481a6866f)) (q (w 0xeb61058d7080bf 0x27121eac1e31259 0x27e447f43ff92da 0x8340d34127824e) (w 0x73c02f8b0e885f 0x1b3c36c8bd280bf 0x12862be8cda893b 0x19da255c1f91ac5)))) (q (q (q (w 0x6041f28c2d0ece 0x602258cf67008e 0x2fc2518301181e 0x18403e8ea30182) (w 0x1336122816f02e2 0x12bc1f283e30c91 0x17ac61a44f58302 0x11fe03384a908fe)) (q (w 0x363413a82571679 0xf841f283e308a2 0x26ac23f818109ea 0x1a4030807d0962) (w 0x135c0b7806702e2 0x158c2b4820d099a 0x91400589e10aba 0xbc450e89b288a3))) (q (q (w 0x2421784a904ea 0x8340d283e107c6 0x91400589e100fa 0x4d409d813908a2) (w 0x46c09085330a62 0x9d209acf670006 0x9f4141842f9a62 0x11fe30589aa88a3)) (q (w 0xd22258c2451d5d 0x267c19285ad0d2e 0x135e27b8046899b 0x13367b389d30999) (w 0x133436886dd1e79 0x118c04386d7191a 0x6a40d28049085a 0x1740048077041a)))))) (q (q (q (q (q (w 0x114425881a500f6 0x46c1068121026e 0x91409a8f670006 0x544570846a80bb) (w 0xc08d820d00ba 0x17612281351ece 0x83420582eb04e9 0x21e178827480f7)) (q (w 0x834205807b0012 0x46c02e80e30266 0x1761228f670006 0xbc469882571355) (w 0x17602e84b104ea 0x9d203dc09504e9 0x9f414181a985ae 0x12c40c9846b02a2))) (q (q (w 0x19c030820d07c6 0x21c205427d848a 0x602043c20d072e 0x351407180491e7a) (w 0x11ac00486dd0da2 0x83400182dd05d6 0x9f40438275048a 0x1840b8816f00ce)) (q (w 0xc08d813500ba 0x146c34b40499ece 0x60402383250692 0xbf420281310012) (w 0x18410680c50182 0x5bc13e808700b6 0x46c09a805d02e2 0x1b5c7b380030242)))) (q (q (q (w 0x2216bc2450da2 0x102c75180bb1a8a 0x2ff205dc245041a 0x83416b80bb026e) (w 0x9f4043805b00c2 0xc08d813500ba 0x12636d80491ece 0x1a8c353867d07fd)) (q (w 0x176122843480b7 0x2782043c24513ed 0x91459740bb848a 0x4de1228b70826b) (w 0x15aa106c24513e9 0x9144bd427d848a 0x26122800885af 0x156a002c2450009))) (q (q (w 0x9144e442eb848a 0xbf61228a3485e3 0x30221ffc2451369 0x9145224405848a) (w 0x114612287f2886b 0x32a2231c24513cd 0x91438844cd848a 0x14c61228d1a89eb)) (q (w 0x32c2299c2450f91 0x9146c7454b848a 0x156e1228d828a9b 0x2d4a2b5c2451b59) (w 0x9146e945b3848a 0x16de12287328b6b 0x87a2e0c245159d 0x91471d421f848a))))) (q (q (q (q (w 0x176e1228b1e8b97 0x9da2fac2451b11 0x9142804277848a 0xa9e12282a68a03) (w 0x2eea2fbc2451cad 0x91428445f9848a 0x18261228f3e8a13 0xaf2315c2451b49)) (q (w 0x9145ab42bd848a 0x19261228eb48c73 0x3e72331c2451ee1 0x9147b74679848a) (w 0x11be122846e8d2f 0xaea27cc24509f1 0x91455a42bb848a 0x197e122865e8dd7))) (q (q (w 0x1fb2316c2450c59 0x91441a46f5848a 0x4e12280128df7 0xca20dfc245037d) (w 0x9140cc4329848a 0x916122846a8333 0x4ba235c335142d 0x1236246812d152a)) (q (w 0xcca385c2f910f9 0x255a199c413082a 0x1b4c4a947118d9a 0x348444d833a8e4f) (w 0x13c42f28b9f154e 0x63c5db89008e67 0x163c2ba440d881a 0x1fa419987331272)))) (q (q (q (w 0xdc420687571492 0x1b3448d895312ae 0x104c20886db0da6 0x1cce36c893d128e) (w 0x1d8e0f186db1235 0x255c48d869b0e4d 0x3d1c48086cd0db6 0x2343b087fd05f6)) (q (w 0x59c7b687890112 0x1d8c39989350206 0x104c20786d9127a 0x146c3164167928e) (w 0x1ce45e28aff00ba 0x59c463451b8bca 0x2f6453f867482cf 0x39a4352860f0cf6))) (q (q (w 0x1e243c087470f9a 0x24f41b885470a4e 0x1b4c36c891b12a6 0x1794209840f0db6) (w 0x231a316c935128e 0x59c436862d00da 0x1a6c42083a48e4f 0x42c3b086f1051a)) (q (w 0x18d4411879311b6 0x163c37980730aea 0x254c49e89570786 0x1b4c36c86cd1236) (w 0x21b420984110db6 0x17944dd893902ce 0x1c9c480834b128e 0x74c20640738c5a)))))))) (q (q (q (q (q (q (q (w 0x1a942a38935118e 0x1f1c3f487610f9a 0x255c1b883330cfa 0x1b3448d8953127a) (w 0x1cc36d86d30db2 0x250c4a3816710da 0x104c2078b3280e7 0x134c3248d5e82cf)) (q (w 0xa7c36588cd17e2 0x252a05ac5e5016a 0x1b644a5407380e6 0xbd617a82de83a7) (w 0x196450b83190a95 0x1e546908b950d9a 0x251c46385e5037e 0xcce369807311ca))) (q (q (w 0x250a269cdcb152d 0x14ea199c94b0666 0x1d54592803117f2 0x5b40b58169138e) (w 0x1cc47281170666 0xd9c79d89008aeb 0x371c036877712ae 0x250c46384bd0d9a)) (q (w 0x7ec3fe84c51296 0x283c0e38089039e 0x104420781170aea 0x1cc4728f671236) (w 0xe445789c68823 0x9844eb891f0bc6 0x252c4a18947118e 0x15d603988e50666)))) (q (q (q (w 0x3842208c93d0822 0x2a04463462d83f6 0x15d403988e5022e 0x2f6c46345759286) (w 0x15244a988230726 0x3b14293816701da 0x2394209840f126a 0xd9c206416780e6)) (q (w 0x231c3668bdb12ae 0x59c08b894b128e 0x1cc4728f671236 0x1f143b087871286) (w 0x15d418586690f8e 0x1054208884903de 0x23947b3891b0826 0x103e49e833300e6))) (q (q (w 0x160a208c3c11db9 0x1ff2293c47b026e 0x3b4407682fb1ab6 0x103c43681e317b6) (w 0x1cc4728f671236 0x1c422bac943127a 0x252c2ba8367081a 0x246c207886d03c6)) (q (w 0x24f403988e51ece 0x1d8438e8947118e 0x105418586690f8e 0x6e2199c3330826) (w 0x1d8438e83fb12d6 0xb8c0448abc881b 0x1d541508d311566 0x10343c4816719ae))))) (q (q (q (q (w 0x2a046de80ed06ce 0x103c43681e30666 0x98449e8f671236 0x250c463807311ca) (w 0x8b2039c1d3128e 0x59e12f8e0f1fbe 0x74e21684f305ad 0x1b5430283ff0f5a)) (q (w 0xc1f585e50db2 0x121438143338d9e 0x1b3c5f0861f0856 0x267413f86d90daa) (w 0xccc2f28be307d6 0xffc21682d68667 0xcec65186430daa 0x9fc2f286730bf6))) (q (q (w 0xcee46d83eb133a 0x192436a8ca307fd 0x179421684ed0906 0xcec1f5899d04fe) (w 0x313c33a43ff8666 0x218c29d861906b6 0xcec1ff84f300ba 0x179446d849f09f2)) (q (w 0x2c199899d07d6 0x187c21587028677 0x2d845ba851110c6 0x1ac3dc82c10632) (w 0x9fc2f2800b0676 0xcee19983eb133a 0x10ac1678485182d 0x179461a861f0f5a)))) (q (q (q (w 0xccc130899d04fe 0x1b5436c833b07d6 0x1b3c36a82d684ff 0x127c02e843d09e6) (w 0xb3e13f84170bca 0x1934120861f156d 0x121400184448667 0x9fc24f8b8709da)) (q (w 0xcee2f282cf085a 0x187c1ad80b31495 0xccc12085391abe 0x13e446d86d90c9a) (w 0x10b413f8417093e 0x1b542f282cf0a22 0x8fa059c6cf0676 0x1f642798aa50886))) (q (q (w 0x105c2f286d505ae 0x1ee403586cf04fe 0x10c467d42cf8166 0x1c0a167c5e5059e) (w 0x1b3c218833b8db2 0xffe05982cf0c4a 0x1794121831915f5 0x103c69582c0881f)) (q (w 0x18ea207c5e517b2 0x118430f844d0486 0x34ba207c5e5081e 0x103c55288ab0486) (w 0x110c1178be10546 0x1b5416b84f30a6a 0x105c2f2805d0c7a 0xb3c31286cf04fe)))))) (q (q (q (q (q (w 0xcea13fc3ff0166 0xb3c31286cf0856 0x6da059c27f0166 0xbd213fc08f02c6) (w 0x27b47ac42cf84ae 0xcee45a821e85eb 0xffe7e0889d1125 0x9d21c2c3850b69)) (q (w 0x103e58e8f7709a6 0x76c5a180ed0705 0x148c40c822d16d2 0x17ec4af8bc30836) (w 0x1cec3b88893175e 0x5ac0b7817302a6 0xf6c207831d1ece 0x8b64ff8ac10776))) (q (q (w 0xd8c1fc82bf1711 0x272c1b3875706be 0x22417181b713b2 0x6ec14f89fd05b2) (w 0xeca15fc2611576 0x1a045f5435f9722 0x182a207c6a70d4a 0x1dac62881370c2a)) (q (w 0x17209bcbad0886 0x117c27585b708f6 0x104e58c8c1304ca 0x17da20ac4eb00b9) (w 0xa7c7968ce50626 0x11362ea805c885b 0x117e2dc850f0ad5 0x21aa230cf510369)))) (q (q (q (w 0x1fac41087fb03b2 0x21bc79b882483b3 0x24740fb87fe8907 0x59423044d3927e) (w 0x16342c5868889e7 0x1794552451180e6 0x17427c8c868ad7 0x15c413a4575953a)) (q (w 0x244a2fdc5e50ae3 0x24b447b89bd0d36 0x13b429c4605937e 0x15d654e84f90aea) (w 0x8bc312c2a104e9 0x15d424f85fb153a 0x1a445cf45758bca 0x15242e840138026))) (q (q (w 0xd862cd83608a93 0x1c5c53984b31f15 0x17443db887c8c77 0x9fc39584fa8ce7) (w 0x2240a9842c84ff 0x6d227dcc25174a 0x2dea344c34f14f6 0x1dac4d5469198da)) (q (w 0x9d2381c10f0de7 0xbdc496471190ee 0x6dc38986bc8e4f 0x26fc43e8de51c8a) (w 0x34424b88e88e27 0x391445887130316 0x9bc38a8a870e1a 0x3dec42d89bf16b6))))) (q (q (q (q (w 0x21f40db89cb0eae 0x3dec38982b507e2 0xfc40db89cb0eae 0x2a0413a40d190fa) (w 0xfc633d86ba8317 0x138a24bc2f704e9 0x3cc41944e383c2 0x3ce4c481e312ce)) (q (w 0x9d2386c1db1065 0x2c5c4de4713853e 0x1ce664f80d08e67 0xdbc07881db1e31) (w 0x1d8e36789be8eab 0x19cc31d84b51441 0x7744968f6711ee 0x21f441980f31d7a))) (q (q (w 0x14aa31dc98912ce 0x1dde25984b51c7e 0x20fa339c1030ce6 0x2dfc13a42ed85da) (w 0x26cc05989aa8f07 0x26ac51f89b28f0b 0x10a621489be8f0f 0x1e262c78a41176d)) (q (w 0x1e362d089cd1849 0x26fa216c42d04e9 0xc34344478f9e32 0xe0a3c8c913139e) (w 0x24b447b8fbf0206 0xcac22985108f27 0x1a9435385cd1eb2 0x1c5c4e589db0f32)))) (q (q (q (w 0x14460da8b8d0d12 0x9fe5cb807304fd 0x1b9a2a1c0730a85 0x1cc37446e780e6) (w 0x1e6e03988988dd3 0x1db2211c0730845 0x1cc544476d80e6 0x1dbe039876e8f5b)) (q (w 0x1a1a370c0730dc1 0x1cc038468780e6 0x1f160398be880e3 0x38323e4c0731c09) (w 0x1cc00b47d980e6 0x1cae039872a802f 0x2387c0730e1d 0x1cc06c400180e6))) (q (q (w 0x13f603984fc81b3 0x3f2a2a2c0730a89 0x1cc19747eb80e6 0x22e039808a865f) (w 0x137a3f6c0731ca1 0x1cc07e44df80e6 0x1ce039848c81fb 0x26ca15dc1750575)) (q (w 0x2d613a89ab016a 0x2d12036c06d04e9 0x110c4d5422d845a 0x66c43e448d8a7a) (w 0x24b40d18e8903c6 0x61c578419b9312 0x5660d881588fe7 0x336a213c5c3084d))))))) (q (q (q (q (q (q (w 0x3d9c1ff44d789ae 0x1ff60eb8d5687ff 0x3bca162c2470589 0x3d9c2f6480f9ece) (w 0xaee00182ba8bdb 0x282240ec265138d 0x378440648238db2 0x20b6496891310b6)) (q (w 0x20d60818b351749 0x1ba241fc59b15ad 0x13c42c14841811e 0xc3c37087ac9093) (w 0x9d2187c34f0cfe 0x19c4609467f8132 0x97c13a47bb8f76 0x5d40b4812690db))) (q (q (w 0x5dc50f878690ef 0x18cc2f4816902ea 0x19c04e8ab300d2 0xe0440940699372) (w 0x2aac17d893310ee 0x357451f82e3137e 0x24640bb8153009a 0x23f40b4886102ea)) (q (w 0x31ba034c9b900d2 0xe060538d5103ee 0x12123c3c0990dd9 0x1b545fb861f0856) (w 0x182c36c8bb51972 0xa7c60c82d90bd2 0xac12f800309ba 0x20740594877804e)))) (q (q (q (w 0x207601388770d82 0x97c43bc3eb0d81 0x36ec16c48958056 0x97c4e388949133) (w 0xd7c0024895804e 0x97c4438ed30cc6 0x54c15f887c86bf 0x37446b83b70bd2)) (q (w 0x1431586cf0586 0x2cb460c809f19aa 0x3d9c013881d06be 0x225414f82d90132) (w 0x17da013cdb504be 0x33c416f83630502 0xd8c12f800319ba 0xafe12f802713fa))) (q (q (w 0x245c20687d71671 0x207c48c86d51f66 0xd7e06a825f10d2 0x31344d786270c19) (w 0x3b40da815312fa 0x218426d8b50881b 0x207659c8f551656 0x189c61e860d1d99)) (q (w 0x20a441c8c4d0786 0x2dac0a9840d103a 0x3540768b63036a 0x220459c88828c4f) (w 0x1b5406a8627102e 0x1d6c4e5878113b6 0xd7c01783fb0eae 0x46408682df05c6))))) (q (q (q (q (w 0xb8415f80ed0226 0x189e12f802713fa 0xdfc1858dbd105d 0x272c3a4840d0742) (w 0xf0c5e584f30eae 0x10361b380ed051a 0x103441c837f1389 0xd7c31386d51f9e)) (q (w 0x464086802f05c2 0xb8c15f80ed0226 0x97c01389fd05be 0x21721afcf6710ba) (w 0x1c3443e440d9ece 0xd7c0ec86ed081a 0xafc08681131ece 0x21dc367825f004e))) (q (q (w 0x9e15f825f005e 0x1561d080550745 0xea41de83bf157d 0x6dc38a8a4f1626) (w 0xa8416c410d861a 0x16ac60042bf84ae 0x2344168f610c9a 0x9040018e870c5e)) (q (w 0x4321afc80d10fa 0x23dc1af89cf011a 0x266448983231b7a 0x90c49682a1009e) (w 0xa04171887d04d6 0x178c1798e2d101a 0x95c15f828517b2 0x47403087de821b)))) (q (q (q (w 0xa145ec810d13fa 0x4361508257057e 0x3794065c0cb07f1 0x244c4968693193e) (w 0x2fdc3b28308823b 0x3c43c842858542 0x35342e642bf86de 0x1d7c3c0879f0a52)) (q (w 0x163427e43238eae 0x17342e884550022 0x1c143cf812f025a 0xd3c34480530e8a) (w 0x14e07881dd1886 0x1744008816300e5 0x4bc0da8a210b9a 0x77438286ef0f3e))) (q (q (w 0x19845bc401181e2 0x108c18a81630b1a 0x1bf437f87370dc2 0x54067850b01c2) (w 0x774097812d08b6 0xc3c06c40158656 0x58c00c858d08a6 0x6d451085cd0ba2)) (q (w 0x1c0438389cb0f46 0x1a9c1a8832b002a 0x443ea87450ea6 0x15540ee80f100a6) (w 0x567f18b6c8023 0x14e0f981230b86 0x25344d9802d17a5 0x1b6c3688b23080e)))))) (q (q (q (q (q (w 0x1ce04d83e10816 0x247423b84590391 0x26c16e80731252 0x24742ec850080e7) (w 0x48c49589291d12 0x3ba2067c09b03ea 0x1b6c7c140e184ae 0x1cc06780e10a96)) (q (w 0x26c0fa81cf05ba 0xbec393407380a6 0x33c0398056819f 0x14e02981f503d2) (w 0x5404d80cf05bd 0x7cc09185c300a6 0x48c2e18fd503ea 0x83200ac27503ba))) (q (q (w 0x15ba029c425082e 0x9d436d81c9195e 0x27c3d040739d6e 0x1cc13a86db013a) (w 0x2032039c015039e 0x1b6c067c87d03c2 0x7b442d407380e6 0x1ce03986db1fc6)) (q (w 0x73c2558caf0019 0x206c13a8c891412 0x3862e18073002a 0x73c46284ab1a51) (w 0x3840fb8c891412 0x542e180731036 0x24b464188c481c3 0x225c07e412d923a)))) (q (q (q (w 0x239c30989030026 0xa7c13088a10836 0x2f7c49b85f7051a 0x17646ff86ed1706) (w 0x9d404d8f0f1c6a 0x215204dc7a50446 0x73c04d800b039e 0x1c42a409b9036)) (q (w 0x206c09681ef0136 0x73c07085c3002a 0x3f62f28a4a8137 0x68c6578d630f41) (w 0x73c096809b04ea 0x170c00a881b01c2 0x4b61ea887c8137 0x3bf204cc0991691))) (q (q (w 0x38409682fb0806 0xbec23b809b04ea 0x26c0708275025a 0x23fc0f18868825f) (w 0x220c0f189328347 0x1fc1f481ae83bb 0x3d5c03b8efc83c3 0x375c1c481cf018a)) (q (w 0xa9c2e18a090132 0x2662e18a09069a 0x8ba0f4c29f17c5 0x73443741ed9766) (w 0x24ea0f9c0ed0206 0x255452b8fe9162a 0x1e840a98f890d9a 0x1d0452787c10752))))) (q (q (q (q (w 0x1e7c718429f861a 0x22944a48f891456 0x1e843a881cf03f2 0xea40e58ce916fe) (w 0x3dc0a9886f104a 0xd4c07681f30206 0x8cc146824f053e 0x7ce117830d0832)) (q (w 0x8cc0f984170c19 0x223c44581ed045e 0x7cc16a8aba83e7 0xaa20f9c34b045e) (w 0x27bc350429f982e 0x3bb4076853f06a6 0x255452b867d153a 0x93c3d086131456))) (q (q (w 0x393430687af0c1e 0xc3414f81f301aa 0x223c20c84170466 0x3d0414f41f3845e) (w 0x105c11981f311ce 0xa920f9c22f0832 0x7b47a082a91736 0x106420b823303e6)) (q (w 0x3d0413a41ed845e 0x8bc119841703e7 0x1b34119820c853f 0x8bc21284170d96) (w 0x8cc0f487ae841b 0xa7c0f6822f082e 0x46e2b1811a83d3 0x2c52117c54716cd)))) (q (q (q (w 0x7a43be424b8496 0x298c2d68c0483d3 0xaa61508e40854b 0xdd458b801513d1) (w 0x23dc4de88331312 0xc3e17b847685bb 0xb7448984b31d15 0xb7a16ec69d0246)) (q (w 0x110c56d86ab0bba 0x315a18ac19d013e 0x5dc04e8c730d8a 0xcae5f782a90902) (w 0xcac3d082630629 0xd7e3558c4a862b 0x7a21c4cf4d11ed 0x3b544d843d599ae))) (q (q (w 0x25e42c789be880f 0x10663908bda881b 0x10965088b070751 0x168222ac40711a1) (w 0x9fa22dcb13144a 0x22f44d286ef0f3e 0x1cac0dc427f8b1e 0x379c2e787ad096a)) (q (w 0xfea279c6ef0f3e 0x13cc3af87d519ea 0x994221860c89e7 0x43c01d833e89fb) (w 0x1406072805c867f 0x19da04cc2fb0131 0x3ada19ac341066a 0x237c2fd4341802a))))))))) (q (q (q (q (q (q (q (q (w 0x27e04f82748a17 0x14a62ac85f51589 0x1b742b7c6db1311 0x3b0a1a0c3410bb3) (w 0xfaa2eec40b1d46 0x184e2ba860d8a6a 0xf8420583051299 0x31ec09d8ea3049a)) (q (w 0x230a09dca9d0a46 0xc3449d858f02ca 0x240c0cb8bb312b2 0x3bbc40583bb07ca) (w 0x15a44aa813b0602 0x148c437893f18f6 0x12411d413b9ece 0x1ec11d4197821e))) (q (q (w 0x32424d843511be 0x159c05d8081017e 0x2e3c33a424d8086 0xa9c1268517060b) (w 0x2abc0cf8ced0ad2 0x51c0c9814f01ca 0x202c1f2831f032e 0xc047778043072e)) (q (w 0xd0436e813b0486 0x65e0e78f670106 0x19e40408a1b14c1 0x302c05f80c7048a) (w 0x604072813d0266 0x1fc45f40bf8816 0x67e20581ab072a 0x9161f083e3117d)))) (q (q (q (w 0x9140cf8fb7017d 0x1b7409d81970da2 0x73c1a08f670106 0x61403080be833f) (w 0x25cc0c2c07f0356 0x936752840b072a 0xe544c183e30309 0x67c126858f0bba)) (q (w 0x20c1a086dd0276 0x16240cb81cf1ece 0x6bc0a08f24830b 0x1e820cfc07f047a) (w 0x39409e80c9054e 0x3d240e0424d835e 0x64405d814901da 0x26ec1268081015e))) (q (q (w 0x67c6c68679195a 0x102c1ca83671ece 0x19240d440af82e2 0x6461a083950b6a) (w 0x2bc0c88a030479 0x20c36e813b02e2 0x6142c481971ece 0x2be1a081cf0816)) (q (w 0x117406382d90149 0x16d4324805d0a76 0x50409e81330cf2 0x20403f807701ca) (w 0xe5405781ab0422 0xd0436e813b0816 0x65c0e78f670106 0xac447440a58b12))))) (q (q (q (q (w 0x1a9435c836b06e6 0x1bc43e687dd0742 0x2cc437187c70fd2 0x136c36b830d1aee) (w 0x183c3038de2815f 0x1b5c6bb8b310d42 0x54c589874d13b6 0x88c2e280af0b06)) (q (w 0x19244c185991376 0x9146c68cad000a 0xf941f083e30962 0x16240c280a50776) (w 0x65c36e8f670106 0x1ebc36d8898814b 0x16d4002864904ea 0xf841f184b11b1a))) (q (q (w 0x9d2057c19707ca 0x102c1ca81970a96 0x31e1a081cf015e 0x175460582fd033d) (w 0x322099c23d0076 0x69417e813d1436 0x4cc02481710356 0x1b7409d80c700fe)) (q (w 0x102c7b380830682 0x135a057c1cf015e 0x31e0c085390a1e 0x2ec0a282f11935) (w 0x3632063c181018e 0x2fc5528fb71882 0x14e427b84d70da2 0xe6406380e50282)))) (q (q (q (w 0x3d9c20583950462 0x1b6c11e8e70817f 0xe5405f810f0092 0xd0436e813b0816) (w 0x65c0e78f670106 0x230c75040bf815e 0x2a92063c165061a 0x32b46c680c70dae)) (q (w 0x34e47528c2d048a 0xeec1f283e107c6 0x20c05280af017e 0x285a052c1971ece) (w 0x36342da84510b52 0xf4c65d8274815f 0x1b441e98395015e 0x4ec0528ebb0dae))) (q (q (w 0x3d9c04183410dba 0x29624b8197039e 0x2be0758eeb0a71 0x2fe36e81d70add) (w 0x36fc05f80a500ad 0x159c0878040814b 0x1b6c06785d88083 0x133413a40a5814a)) (q (w 0x31e21e805c817f 0x2a92067c47d0b6d 0x28c2075c233141a 0x1843d04133813e) (w 0x4cc36d88151462 0x2960e78341014a 0x3daa099ccaf04e9 0x72a08ac115013e)))))) (q (q (q (q (q (w 0x794423413b813e 0xbf209ecf0d0ff6 0x2947b98b0f0baa 0x296a0c2c115000e) (w 0x176c0e8843f021e 0x1c05281850b4a 0x19fc0604185822a 0x1c09a81918102)) (q (w 0x158c0e8819783b2 0x2940e781850bbe 0x1e2c109419f822a 0x2d7c23f41a98102) (w 0x67c01e8a190512 0x177c2b1855f03b2 0x2940e786d90daa 0x2ea0c2c185022a))) (q (q (w 0x2c3c00381cf0322 0x3dcc0c8ca090076 0x67e0528115030a 0x174002843f1479) (w 0x706003808100fe 0x704108cf250181 0xcfc0a4814f01ca 0x2824087803b033e)) (q (w 0x73c0c28f73161e 0x2f220c2c115014a 0x175413b419f839e 0x73c0cf8a090bbe) (w 0x67e08a8007014a 0x177c13b803f0421 0x73c0cf8f7303b2 0x67e08a8007014a)))) (q (q (q (w 0xfc23882e90cbd 0x16bc13b87f5087e 0x73c7b981d90bbe 0x61408a8007014a) (w 0x9dc0d08040807f 0x702020c0070bbe 0xcfc0a7814901ca 0x43c0208a090076)) (q (w 0x2940e7819f007e 0xec057403f822a 0xfc0e880dd021e 0xfe08a80a5039e) (w 0x642020cefb1309 0x29408a803f0ac6 0x3760d18908815f 0x73c7b98197007d))) (q (q (w 0x45405280af03a2 0x122432384ae8323 0x140d48e5313fa 0x7c5b982c5060e) (w 0x1b640c8803d1432 0x157c09a85f50102 0x7440ec86cf0ab2 0x61401f80af1ee6)) (q (w 0x1c00180a5039e 0x296c5044003822a 0x9408a80a503b2 0x156429d403d8042) (w 0xf401d8f730a62 0x1c05280250042 0x9d2010c003022a 0x17a430584671a7a))))) (q (q (q (q (w 0xbc01689b31d72 0x13b428982cd0de6 0x1b3c5d68f2509d6 0x131c26782770ab2) (w 0x76436a84cb0a62 0x1c05281cf03a2 0xaf2016c003022a 0xf616f82e10502)) (q (w 0xb436c85630e05 0xc401e8274805b 0xcfc0a78f250a76 0x43c5048021039e) (w 0x29408a802d1ee6 0xa046898274807f 0x7840d7833d000a 0xbc458781cf0282))) (q (q (w 0xa9c36f80bb094e 0xc0038a090aba 0x4547b9803f0ad2 0xc12057c0a5005a) (w 0x1427b8259035a 0x1b0c1ef83e9086a 0xa9c36f84a70326 0x51c07180071412)) (q (w 0x167b98b0f039e 0x1a643358c350081 0x51c07180050d92 0x840e7852f015e) (w 0x1194178810f161e 0x1b7c05d84a5010e 0x1c504855d054e 0x3dcc01f85690006)))) (q (q (q (w 0x1234052802d022a 0xfc2ae82a7021e 0x4540168a091ee6 0xe0018007014a) (w 0x2c3c0018d23066d 0xa9c2384005814a 0x26144c48615087a 0x2945048f73008a)) (q (w 0x4b404c82748043 0x294504834d0042 0xbf42d580bb0b4e 0x2c3c0028f73069a) (w 0x7744c74005814a 0xcdc2408f308043 0x1600280a50006 0xeb40d580e30fb5))) (q (q (w 0x2f4c31c402d80ee 0x177c26384cf0496 0x3414985630d9e 0x224c3b881df03b6) (w 0x169400180a5039e 0x21e36c89b2807f 0x1401f85a51802 0x140528796800b)) (q (w 0x79c59d8c7c800b 0x2d4402b85870b06 0x73c0e3810b0526 0x12b43c1403f814a) (w 0x7ac0f3800d0526 0x5dc0b68fc30f4a 0xfe00180a5007e 0xc0bb86d90f41))))))) (q (q (q (q (q (q (w 0x79c25681c68133 0x2be0e780030f4a 0x2bc5198ebf1e19 0x3afc3fd40af839e) (w 0x224c519829303ca 0xc05280af108e 0x16945d540af839e 0x3a436782c8822b)) (q (w 0x42c56840e98b4a 0x45411f80e90283 0x106c2758099015e 0x73c00180a5007e) (w 0x206c2568ad0807f 0x294452889303ea 0x266002803f0006 0x5040e78ebf16d9))) (q (q (w 0x1401f80a50132 0x24c28388a48133 0xe2c644810b038a 0x73c00180a50132) (w 0x30c204cc005007e 0x2640bb816d0a0e 0xc0528005007e 0x42c3c18c88800b)) (q (w 0x1eba01fc0a50716 0x109c63e40998006 0x18ca057c0a50216 0x1214001823303d2) (w 0x109c1fe40e98862 0x140748098822b 0x12a04cc03f113a 0x12e06080c50506)))) (q (q (q (w 0x12a074c1690a41 0x4a42dc8f3d0946 0x24c03b80e9008e 0xc0e7810b015e) (w 0x2940e78114815f 0x2640578783007e 0x73c219803f000a 0xc67c4099807e)) (q (w 0x294001851c815f 0x2db408581cf1d22 0xfe01f8099014a 0x1ffc14e81f11031) (w 0x29420d800b123a 0x4f414940998006 0x16fc287829d01d3 0x11b40064115814a))) (q (q (w 0x4a60e7800303e2 0xa7209ec0a51259 0x4f4094829309ae 0x1b642ef81150b5e) (w 0x4560e786cf026a 0x158c0b4807d0a51 0x1f478b889280fb 0x16c42ef85630526)) (q (w 0x1f600180a5039e 0x60a074c0a501d1 0x42c5fa81c700c2 0x4a60e780e981d2) (w 0x264094807d0229 0x53c36a839a80fb 0x12b42b18bf51bf2 0x8fc11d81f10526))))) (q (q (q (q (w 0x2940578893001a 0x360e780990006 0x175c56986d909a9 0x340b48d6100b2) (w 0x73c074807d039e 0x9d2006c03f000a 0x7a43d080599bfe 0x266006800300fb)) (q (w 0x20c05282b30171 0x340444e82930d9e 0x3404c8275039e 0x42c10440af807e) (w 0x264049803f015e 0x3ae44d9400d801a 0x144c16681a70f7a 0x140e78d0f09da))) (q (q (w 0xfe00680a503a2 0x24ac049c1db10f9 0x144c16687bd0c62 0x2940e881cf09da) (w 0x19c00680050a3e 0x2645488b848133 0x1f6c03c409980ce 0x6ac0d3834307da)) (q (w 0x74403b81cf0132 0xfc03d800d014a 0xa4c36785af00ee 0x133c00680a503a2) (w 0x2c09a85310996 0x18bc4d9403f898e 0x1bec1d682cd00ce 0x140e785af01ca)))) (q (q (q (w 0x1b3c2638531099e 0x2943cb800b007e 0xc26787a1001a 0x1e636c8e2c807f) (w 0xfe00680a5007e 0xcda04cc43109ed 0x17422f80e5075a 0x282458780030132)) (q (w 0x2be0528f730222 0xcdc7db80671521 0x1acc7988575015e 0xc2238417000a) (w 0xfc7b9811108ba 0x1b1a057c0a5001a 0x2e62ba84f70862 0x3a61f483e70011))) (q (q (w 0x2bc01080b91e61 0x11740018447000a 0x3401f8f730222 0x180c4e340af814a) (w 0x129479885751d72 0x44405785390176 0x29401f80051ee6 0xc2238417001a)) (q (w 0xa9c36f40af88ba 0x28247b9855d0ad2 0x307205cc0a5082e 0x1bc43ee887f1a4e) (w 0x19f433387c70fd2 0x14e42ba84db061a 0x293c43f41158786 0x3724097874110ea)))))) (q (q (q (q (q (w 0x14d407e8371061a 0x269c06e811501da 0x340108083000a 0x1b4c2684115814a) (w 0x4c47bf4129894a 0x3c441d6802d00c6 0x1ef436984d10946 0x1dc7b981cf1d72)) (q (w 0xcdc07e8a09161e 0x4542dd81290a6a 0x111c00280af0172 0xfc052845d0006) (w 0x2642684129801a 0x4a429c85750da6 0xc22381150b76 0x1405780b908ba))) (q (q (w 0x3cc4006803f014a 0x26600680a5007e 0x1b34057c12d1311 0x264006803f014a) (w 0x2e605280ae8133 0x157450482a7015d 0x294006803f1ee6 0x1c6c1dd8aa0822b)) (q (w 0xb6c3698181049e 0xbec04184ed0a1e 0x2acc2848165054e 0x14ec29b88751312) (w 0x9d409782a1012a 0x3dcc0e780411e62 0x26400289a701ba 0xcdc03b834d022a)))) (q (q (q (w 0xfc5048b0f0006 0x24a204cc0a5001a 0x4bc7984115814a 0x4a600680a51246) (w 0x45209ec12f1255 0xfe01f80990252 0x10204cc84d034d 0x10600680a50d82)) (q (w 0x3240608fb70059 0x18a4798402d80ee 0x1f343f486650bc2 0x14fc32e860f0d42) (w 0x20c18686df05f6 0x16ec010867d17b6 0x3cc208ac275014a 0x2e605280b90c7a))) (q (q (w 0x177c02386f50ed1 0x3400280a5039e 0x1042918c7b007e 0x50678182748253) (w 0x1b7c33e868b051a 0x60e0108a090b76 0x3740c186d31311 0x10142c48003066e)) (q (w 0x31ec002804711ba 0x4a458780410a46 0x78c0b2800d014a 0x8406e83c3134e) (w 0x1402388dd080a 0x2c3c020852318f6 0x60e052800d0252 0x60c43a812f10f5))))) (q (q (q (q (w 0x29400681290082 0x4f609e8922825f 0x1040528129025e 0xb40988538825f) (w 0xbec13a402d89ee 0x69c7db80c50307 0x1b34072802c830b 0xfc00281cf030a)) (q (w 0x2c3c001833700ee 0x29400681291412 0x3409480af025e 0x2e1c798402d814a) (w 0x73c0d3805f00ce 0xc19b80770082 0x340948a09161e 0xb6016812f014a))) (q (q (w 0x4c4064819904e9 0xcdc03b803f039e 0xb40718a090006 0x340528129161e) (w 0x324140814e815f 0x366c06240c98086 0x3a400487db0596 0x14ec21e805d0192)) (q (w 0x31ec01f81cf015e 0xcdc03b80410a46 0x38c0978a090006 0x4a4587802d01ca) (w 0x3962057c00d014a 0x114004805d058e 0x3edc06080c50086 0x38c07280af1f72)))) (q (q (q (w 0xcdc03b812f005a 0x31ec0948b0f1412 0xc05281cf0a46 0xb601f800d000a) (w 0x3ee40d78fb709fd 0x2be5048b0f039e 0x282409c81450229 0x14cc2ae805d0952)) (q (w 0x2c3c1a68567080a 0x31605285630ad2 0x11c062807b0181 0x10401f81cf015e) (w 0xcdc03b800501ba 0x158c5048b0f0006 0x16052800d005a 0x2824001807b066d))) (q (q (w 0x294006802d0ac6 0x2942ba8f3080f7 0x1dc02f84ae815f 0x45202fca09161e) (w 0x2bc05c805f0a66 0x4e409f814501d2 0x1403d80c10086 0xd3419b805d00ee)) (q (w 0x15a45878a0901ba 0xb42b1855d0ace 0x3400180a5039e 0x262002c041007e) (w 0x1b6402587a100c2 0x15642af85f50102 0x7440ec8129026a 0xfc0028f730906)))))))) (q (q (q (q (q (q (w 0xc05281cf001a 0x2d3c0328e64800b 0x253c17e8337008a 0xc0e781731092) (w 0xd345048b0f1ee6 0x6aa006c005014a 0x73c0b78077008e 0xc19b402d800a)) (q (w 0x1d9413a403f814a 0x9d2020ca09161e 0x104032804b9e5a 0xb41ed83d70012) (w 0x5bc1518a09001a 0x140528b0f007e 0x38c1eb81a4801b 0x2940068f30805b))) (q (q (w 0xcdc0b78296801b 0x2c3c002800307b6 0xc0c264403f814a 0xd340e780bb0336) (w 0x3dcc01f80090086 0x29458780051412 0x5bc3ef800c8083 0x3600280a5161e)) (q (w 0x24006811117b9 0x2947b98a09007e 0x5bc0168041039e 0x73c0028f73161e) (w 0xcdc0028f09014a 0xcda006c0a50006 0x2c3c504800d00ee 0x8fa006c003014a)))) (q (q (q (w 0x342b180031dda 0x8f436c8e70805b 0x158c001852318f6 0x8ea016c02d001a) (w 0xc291802d18f6 0x224a016c00d0ac6 0xa4c001877103b6 0xe052802d001a)) (q (w 0x2c2ac85f50131 0x144c298402d80ee 0x135a01fc5df034e 0xfe01f85a50b5e) (w 0x14dc13b843d1251 0x5bc03b802d007e 0x2c0ec8005039e 0x29409181d10006))) (q (q (w 0x6ec4254041801a 0xfc68780410bbe 0x7640b78077005a 0x140e7812303a2) (w 0x294001800b001a 0x177c0728530805b 0x1f7a020c00b075a 0x114060804700c6)) (q (w 0x44402085d704ee 0x1dc01f82d30a72 0x2c00281cf02de 0xe00685630006) (w 0x29401682930f2e 0x1e4006402d801a 0x38b2016c0a5005a 0xfe00686d9014a))))) (q (q (q (q (w 0xfc00180930525 0x1e5c00686d9005a 0xe002806d014a 0x7ec5f6889d00f9) (w 0x216464e8a6c800b 0x3cc446c8f2f03de 0x3639185c31256 0x1cfc612801906a5)) (q (w 0x152200cc1031396 0xc341a9402d8f3e 0x1061778274807f 0x9d2021c3d104e9) (w 0x339413a40458522 0x18e28a827480bf 0x19649180cd10d5 0x3724259802d0e89))) (q (q (w 0x1ed47ac402d9ada 0x24e196827480f7 0x1c5c28889db1c91 0x9d204ccb6302ca) (w 0xf6c10f40a589f6 0x12d42e840af8676 0x2e64f587b70372 0x278a060cfe104e9)) (q (w 0x93c1a840c589b6 0x3367c382748193 0x2bda074c3f311f1 0x1b9c3708239077e) (w 0x1c7411481b90202 0x5740b087a30ec2 0x1fdc26287cb0ba2 0x45644488ef1f0a)))) (q (q (q (w 0x40c48280b911fd 0x2e608180b88247 0x4a63db8777185d 0x3b2a097c9cd1fc1) (w 0x4bc27d41319762 0xfe081803e825f 0x241c48283dd1231 0xbbc10a413581aa)) (q (w 0x4fe01e8bda8273 0x5161e186510e29 0x1744225801d01b5 0x1e7c2958c9906a2) (w 0x213c2cc81610e7e 0x6f41c187570ebe 0x761b883c30d36 0x3b4205cc0b911e9))) (q (q (w 0x45447d414f8726 0x35447188e11506 0x22045aa8810822b 0x2e44954185922e) (w 0x3ea05cc29b0ac2 0x151c00e40fb8206 0x13141178d5a803b 0x65e02882508323)) (q (w 0x4fa0ccc3551251 0x285a09fc2610832 0x66e2f285750fc2 0x122c0cd89650889) (w 0x179413081bf1e82 0x27141e18b128337 0x2b7a0cfc93111f6 0x56468c81a181da)))))) (q (q (q (q (w 0x69607689c68347 0x69e13087f909c6 0xbec23b8403111d 0x1b3448c858f034e) (w 0x23420d4c9091222 0x271a0d5c98d0b22 0x12644b681ad8222 0x6ac4c788131006)) (q (w 0x256c43f41c182ca 0x2d8c38a8a4f1d02 0x103c1ea896c838b 0xfec1d483bf0616) (w 0xb641b3828d07ee 0x2e5c17d84031da2 0x7144c788bd0382 0x293c4ed87570f32))) (q (q (w 0x2d8c38a87171396 0x1b340d582610376 0x69413a81a902ca 0x23420d2c27504c2) (w 0x6940e0c9871cee 0x9d40d481650d9a 0x154c2a784f2834b 0x307c1e483cb02c6)) (q (w 0x19f42c78ad711a2 0x23841ac86cd1232 0x242c44688ff122e 0x9b40cb41639212) (w 0x1d7c3a283fb18d2 0x1a241df83bd04fe 0x23f4186837108b6 0x23442c788bd134a)))) (w 0x1a982ca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,222846737750257574251306500102),(1,1761313),(2,118208171581585),(4,98967590600843),(6,15704268833),(8,164713282907300581937537245383196120678425),(9,9150643533480057020530),(10,6509830169),(11,309515236545769524621889232925),(12,124824800856404757194203143),(14,1393961288191071237026515345867653634431639574),(16,9298167925029865488417),(19,1058469619772547207),(20,127006882013353),(22,19109620051043463112794928457277710358),(25,5111739213405217934749683587407904),(26,12215115830),(27,14564114486),(28,8523359635189951357043),(30,833264898855452814),(31,93695994163116321102151711),(32,16174686381),(33,106665581437101),(34,12550774955),(35,121510666362994),(36,869281600038428811),(37,129205167005838),(38,8671005642625087955083),(40,10884029392041627942946),(41,1117024664487215299),(42,1414163272303001611),(43,1277980),(44,132502560956561),(45,7626810007714493832351594782195768),(46,116561924391106),(47,102815948292238),(49,136904701427881),(50,5030619481231008661753662960197696),(52,9297947230505981272188),(54,14429937823),(55,37782916774043986778521632),(56,15089702383366206349318),(57,106112536551457),(60,1013415479879008289),(61,309514329630174497402702463008),(62,87420906324102),(65,12214255649),(67,1917153),(69,963203790936997240536834424849),(73,1117024664487215239),(75,55915217450096557952253966),(76,164715609056293214607369159134857245483030),(77,8671010151721199214625),(79,10671480967),(81,71032767692543465094471831),(82,86446866914381592246091807),(86,11806479223652350337056),(87,68613440133636077340803186),(88,9150449855604658192552),(89,1058472921126355058),(90,16107659378),(91,9150593972439249518625),(92,41210814507834819305415562130759540768),(93,977399330331181209),(94,8265006138415385100321),(95,106114953126023),(96,11806974655895244832800),(97,986406528108871734),(98,63774084003459423694667790),(99,8523364152535621886146),(100,1396207697464320022),(101,284745856294081232413839851546),(102,8523413693229826498733),(103,8080597252170094690443),(104,5111761479097403602662410678386702),(106,1753174),(107,846853145309220565352855535686),(108,34456525915544701768908806),(109,2028471242300489109506482273075206),(110,8265006138415519318049),(111,8671010148973494280327),(112,9664471073),(116,777461104978174314382530895921),(117,76171477094579490962587762),(119,69823841746828046554751146),(121,8855446079355061018655),(125,581898014015761143380039688215),(126,8671010161618616500338),(130,594267439663415662403123822624),(131,15939103901042480971832),(134,72544220187029472755916939),(138,2765597333179302000872799022407992398238187551),(141,68010084208624867069845638),(142,594269254159224484082668199984),(143,963870386017198219),(145,337597330710364013775281646195888340860959),(147,1135012671697158205),(148,299610809205206481662254506006),(149,71032915212461105579409543),(150,1080969474289180705),(151,4766829299326549916224033975959583),(152,614090803558139171936910303347),(153,87971601784967),(154,5111781306087596138159010994724922),(155,596756922371597863262438375559),(156,8892366574258851537069),(157,87971601760391),(158,1040454672110321697),(159,1040432130981806222),(160,132502560841867),(161,581898013425370781073156456587),(162,710615365687965782955581202463),(166,1116995523670302840),(167,9187518980838405824665),(172,981886983817388059),(175,127008760848519),(177,337600155522679152761164343636826282786847),(179,71032730817071915745009831),(190,837756402579759239),(192,544759510679549847462653173908),(193,16174686353),(194,41209840788751249626629652695998480398),(196,129208119910464),(197,127005875388566),(198,26599578129812475840028698),(199,792352656692724705340707766304),(200,36573585103523594035707921),(202,2040038),(203,6287794582066865758146215587151906),(204,1927667097238200351),(205,5111781311226158137380889341321330),(206,1044962121572802695),(207,6369300612286909530330409959120922),(208,4685689757390817272230452144586775),(209,3189321020522149922844035257187817832501739551),(210,337600155664735257820794738069644675121183),(211,38385231359614675237033864211793920031),(212,41874373565388964303941241516757090335),(213,5111781306087595714768413649002522),(214,7932937721842253373555),(221,15503646784),(222,299610809352780439751368302624),(223,8892371076209278574706),(224,623992510225402294126451613722),(225,6899870500373311791134),(226,38385170492563710125131252417641570326),(233,623996741871657931576532607090),(236,864778000075456545),(244,11476746374),(246,1040433779980714118),(249,127008761233591),(262,1139537710794489990),(263,16644579448),(267,75263749811297729922900116),(268,777500097263769103972054827067),(269,62478746290120709115673485226734583862),(271,6936818041063652671602),(276,11806461178465904492561),(277,2900067),(278,842273747042017394),(281,15234842758),(284,14905419600110310195234),(286,106664238858374),(287,106664775729286),(292,7932937721842857205875),(293,1013430325769355422),(296,11438305414780385902632),(297,8670811988390866919538),(301,8892371075658583056529),(307,581890458081810129848624210054),(308,788217356501565579),(313,7932888173449789522070),(314,174),(317,1053944579802652841),(318,1013429226861772953),(322,39881606739990145171234597069579829387),(323,614090803631881119930512515220),(325,777492843671939859775008243771),(327,163830185680906),(332,1080982120351064202),(333,10604134430),(335,1040432130713272454),(338,1139531115335729310),(339,1085484072456175761),(340,1062978719373975691),(347,1040432131049119801),(348,1035928528602734689),(349,873801143792427147),(351,4868318102952822983528620644098073),(352,1058470170803470504),(359,1085494515534733454),(360,37782326473739374294351901),(363,76171477279255118197964914),(366,343044507239899838570446477423284188536857),(373,1121515618656944322),(374,284745856257174233466464870422),(378,10588994101595125514272),(382,995415927595483293),(383,72845455256526777952116878),(391,1040437628539904135),(392,222104033484806),(393,102816485294234),(394,72544220187044318847295647),(395,69521499733057129358295071),(396,100617462112370),(397,102816485367922),(398,102816619585650),(400,106393220434204796455190560),(401,794823699591872109683300106262),(402,102266796662899),(404,596758131850837821648973348978),(405,8855495621701285437579),(406,9150666051479267565703),(407,47688082829932397421023843468236267546),(408,36574286156377732552253472),(409,41875712499089411993539923866178617458),(410,115461137539186),(411,8265006123021014974497),(422,1008913531800895521),(427,1135035759427559515),(428,9150449853955188408377),(431,131957033476273),(432,309521584070576445756839034909),(443,8265006132368273170465),(445,6863017558368784269427),(446,74962293205203111157743730),(448,623959260079304414858322509841),(449,19647258430245742634549270),(450,6826119560573819879577),(451,6369444191570174390306302847287351),(452,1080966177365057587),(453,1008911880117485601),(454,767580859659285786415587442710),(455,1072109273214080734491128037431),(467,1058470172011749515),(470,66496713050082214595928203),(490,7932924208295196319882),(492,1008889883777048600),(501,1058472919313989746),(504,1711502556964552764),(511,824246153520488512),(513,1058442681200550027),(515,1135033564565086301),(516,13873000950870357991480),(518,1135039062123225181),(519,7626485627222399406598216510439458),(520,11584848044704326213661),(521,4766938251352913992966193431134343),(522,8080642294216836841666),(524,1040432131384664214),(527,309521584070576447957808676896),(528,2535600816705977789725482202652727),(529,1805998431794724936),(530,52178486814857015110190098567072727066),(532,623994319813638566126239014941),(534,129205166882958),(535,11812520075),(546,117661167575174),(548,869297544567799922),(550,7933054826979316146311),(551,1085463728873414798),(552,98968060395688),(554,623991301077676815057850458138),(556,7158106903557298151558),(557,299616248522722925113529073690),(560,18136064199188913963876374),(561,8523382168583801094294),(564,1062978719843836079),(565,9298276030114432458866),(566,87971601817739),(567,69823546725023105737212018),(570,127007620407462),(571,1040428282691068039),(572,1040449172807958662),(579,1053962723422060682),(580,128657491845258),(581,127008761258150),(583,7158205998143471173793),(584,15385102504420222361626),(587,12953460881),(588,3579078226248215027729),(590,1058469620510441606),(591,129207784546474),(592,121510397894859),(597,788217356501590155),(607,10671497359),(617,1008913531800780833),(620,1117024664621359272),(622,8670987648018593210506),(623,517249969361716922252418954640481151582236),(625,436899743470370833),(626,113647550416927178166837304),(627,7505328435577908255056601729613842),(628,846853145309220564801958363154),(630,118211795902578),(631,120410819158130),(632,120410953375858),(634,71032915275520298402201714),(635,119860996235379),(636,8671010165468115255410),(638,1040455773166428295),(640,7527172408662136397973),(644,4888541082671279103404165731303564),(645,8671010166018608849031),(646,8486484176832727924851),(648,1349350269887736214376938461898709597021224982),(652,74961665934843113161072789),(653,72846451641947976141127794),(658,3579439765654531617179110517549393493321203744),(659,581898317464849823625718743178),(664,1013426478418247825),(673,14942407690241203429452),(674,15052993577442018517068),(678,842273747646120104),(685,7121294495597609738408),(688,1117021365481447511),(690,71032730844111107171762350),(693,76171477279255116050219122),(694,1040427732599824519),(696,127008761372807),(698,1058472920454709362),(699,1085494518957351078),(703,71032915280009052676038794),(712,9298276029017134923869),(713,124807925784691),(718,67964488909673283996701188193312374818),(720,11806461178467179749408),(729,986406526230118514),(730,98967590625448),(731,986399382491603098),(733,9150593972440189042721),(734,986407080079573106),(736,72845861093901949281116299),(739,542278793642921171429886263318),(740,8523368657782637453447),(741,1085466478256726161),(745,299616551934913576221182001177),(748,1581152),(753,1058442130840871051),(754,129208120270962),(755,68613440138143526198296711),(756,15436898419),(757,15705333875),(758,74962256293694519324524678),(763,810744151738220686),(764,8043744285425212391538),(765,1058472920454586482),(766,1049459124130234482),(768,542278794823679445675146977338),(770,792357796619945127609552519200),(772,842272098110136459),(774,71032915266511447329529970),(776,197919140020264),(777,8671010164369073160306),(781,7158183480145334214790),(782,1540347084392824919),(783,1117024664621220008),(784,12214255646),(785,1017933926738837618),(786,15771984011),(789,8080516178031825715357),(790,788217356501598353),(795,8633913992245169733770),(797,1080987070233821336),(799,1080969474289664033),(802,1058458625931321514),(804,98967590600871),(805,1135037413930401981),(806,1135039063399170220),(809,1080963976328306711),(813,65288156192370657376477319),(817,72844680538322124993282214),(821,134705409843314),(822,134705409581170),(823,9298276029012705771609),(824,124808731189362),(825,594258975005922024703289196575),(826,134155586650226),(827,134154512908402),(831,9731956871),(833,161631497936902),(834,9150301219222755262584),(835,36272091640008665385730100),(836,16926990841650492131721238),(837,37783211921946417352228890),(838,4543789635498434097596882393235481),(839,132501755133982),(840,1040449724912812182),(842,1013393482733314071),(843,1085466478256726191),(844,1117027411990839411),(845,96718677800160054364004384),(847,859166961513258265664530341919),(856,1121530463204868153),(858,6863013050369298194547),(859,309521584070535900715809177632),(863,36574286205931623916429337),(864,1884385),(881,13651153631026661179442),(882,14315123789751604543522),(883,1823976541990764550),(884,1841990940500246534),(885,76170997641370311213834382),(887,3514655),(888,3547451),(892,3481873),(900,11812520078),(901,869292046606909470),(903,14351832620417824284678),(904,106665178652806),(905,15772115115),(908,869290946021531787),(909,9150593972441799458873),(910,3547423),(911,30225064172449968842620944),(913,1917121),(914,1040428282691272873),(916,711654512695975969),(917,14351814606019314769930),(919,986384536400289931),(921,1135043461646295155),(922,37783396411920546150146077),(924,5111761487559958415186331512864782),(925,1022419930287661190),(926,8195009592078595277545054084071458),(927,3383607),(929,3449143),(931,3547447),(932,3383611),(933,2810171),(938,37783174906860529969782809),(944,3547457),(945,16107970684),(947,1135043461982617789),(949,1040450275608019079),(950,1824012830304206920),(951,1837523629186318408),(952,86870680715294),(953,3383631),(954,3481935),(956,3187027),(958,15436169350),(960,3383639),(962,131956496613490),(963,1085463728604979335),(964,309514329630138468605683499040),(966,299607786041985620508739362830),(967,5111761466098093585759997949902870),(968,4868318102952822942996223997763606),(969,5030631850959625595862055639048218),(970,1044962122311065775),(971,105563720744993),(973,1012721393541430119660534218762),(975,3514721),(976,16107257990),(979,136348703965304),(982,1747451636638908488),(985,571996609764109550677930729494),(987,13023797680638599102495),(988,1062978720179503218),(989,70730536237639808068935794),(990,1062974317032202355),(991,37783212025555599678210098),(992,3416435),(993,3449203),(994,490938543972614188),(996,14942425704640249831496),(997,436897544447148049),(1000,87971601760395),(1001,1121524412602171542),(1004,15053106169082507141192),(1007,842273197286178931),(1012,3383667),(1013,123323420671525002857349152),(1014,2535548817784198423395765091368994),(1017,981886975428763675),(1022,436899747496976413),(1024,1040432681274695703),(1025,871585959134110364018242494496),(1031,9150458859503632859270),(1036,83572145831960),(1037,1008911879848075288),(1041,1085473073916936225),(1043,1121523315976298665),(1050,26297162157928485549760538),(1054,1540279456911474769),(1055,309520072249075010235386822685),(1056,15089589791725382131718),(1060,990912328974418034),(1063,849264650346164774728439889952),(1065,842273747377578119),(1066,8892204429827315540113),(1073,72846525446946367144100034),(1074,1117015867252736089),(1078,12282290311),(1080,963870386419859479),(1090,29319845686869884500394006),(1093,100064820248630),(1095,102263843504186),(1097,105562378387520),(1102,87421711687819),(1106,123154564431968),(1115,916177787583101432530488442964),(1117,916151799441142539984130727986),(1119,1135006073687965820),(1124,8670843515785872228486),(1125,9187537021625127215218),(1127,777500097263769101223275757627),(1128,3579082731495297900570),(1129,65893393987035604224016527),(1130,8670983144970533838963),(1131,9298240006267967332527),(1133,1062978720179241074),(1135,981902925864427635),(1154,9150593984536695742522),(1162,29319698144460634224582678),(1167,1085496714558021798),(1175,9150296712870456139806),(1184,11806713413031996907552),(1192,1017933926604423282),(1198,1085496717511073962),(1200,1058472370967634059),(1202,1085494518957334663),(1204,842273746773524594),(1206,9298167937122211668057),(1217,1008905284121591904),(1221,8043753311868605218931),(1230,1058473471284658290),(1235,8265123235304366096417),(1238,8523233532200489115763),(1245,8338914727845095194738),(1248,824254950284402785),(1251,837770147146154099),(1253,3383583),(1255,1080983769818849307),(1256,8080642278820653785222),(1258,1117024664016846937),(1259,69823804974937088873193587),(1260,19647110820264355939172366),(1261,3449209),(1263,6899902034917157068915),(1266,3088737),(1268,36574286124865180886564896),(1272,2892091),(1273,19647258443765338347929626),(1278,1058448728514674830),(1279,846779546565165170),(1280,1080969474154668091),(1282,1040450275608043655),(1284,1008911880251637793),(1285,1044962120431952007),(1286,106664641511558),(1288,11437526296992653131814),(1290,11806479192865622130736),(1295,1085496714557874315),(1298,2629947),(1299,1445688469694595114),(1300,309514328670813196232205615135),(1302,19647258394216945615552526),(1303,37782916796570231252451357),(1307,824242854582894678),(1308,1134994526869438588),(1309,11585046203638290464813),(1315,8265006138415116664865),(1316,3383643),(1317,1017928976990388338),(1319,3416379),(1320,37781108803955435071840270),(1321,4612208486017445355549),(1322,29319845686888028321480733),(1323,138547727220860),(1324,6862904954082770862138),(1325,1013428126947156118),(1326,72538648572195291275821096),(1330,36574286156372784414244886),(1331,65894390138245978464043143),(1332,36574286084320138514333728),(1333,2629943),(1335,12654984380961251581974),(1336,16926990787607296603275286),(1339,26599578080272879938953242),(1340,9298240006267967611082),(1342,11611021451),(1345,9150593984536427307062),(1347,3416445),(1349,788217906391629963),(1350,8634062633022300176498),(1353,29319845722916825407553568),(1355,76171477238698530483658866),(1356,788217356300238987),(1359,1062978718233223343),(1361,309502843506551433487194472470),(1364,138555177115772),(1366,1085494517078286505),(1368,1044962120432017583),(1369,1040432130981970062),(1371,8671014676764995158130),(1372,1135035759427330109),(1373,15503745190),(1374,19647110820264355939139598),(1379,1040450275608092807),(1380,1135030266030686301),(1381,72846304000435343800713352),(1382,284755830743754298146871984154),(1384,986375740105891990),(1385,968361341596418201),(1387,37783211921949166198521888),(1388,3039543),(1391,4685689757393953241241532473016346),(1394,87421510336535),(1395,9298275992726473170974),(1396,455612715245090992391564951686),(1398,828762947891413043),(1399,8633913992245169840270),(1402,1116976274834137143),(1404,129205167079578),(1408,129207784136843),(1409,129207784038539),(1410,1139543212648317098),(1412,1035946125889290374),(1413,7084369466306188484638),(1414,1116999922856960055),(1415,1008911880251736097),(1417,11585073225236054728730),(1419,1135039055613829235),(1420,1040450275608289415),(1421,1116998272919207993),(1425,792729752423358603),(1428,118211594494102),(1430,1080969475833340048),(1439,1117019163707097185),(1440,1139534962686836850),(1442,842273747041992818),(1443,138555109695602),(1445,1040432681274515591),(1446,71032472544640484764606578),(1452,16926990841650492131688462),(1456,1121520564311597170),(1457,10551947470165694996502),(1458,134702725243050),(1461,10551803340134145040406),(1462,1008911879848984609),(1470,1139539913509396685),(1472,121510666264714),(1473,986376289995956366),(1477,26296202859679909463449626),(1478,29319698112917294823981078),(1479,16107987058),(1482,1085494518957400233),(1483,1585333595798052896),(1484,534846318737317434148089176200),(1486,1035930179346604093),(1488,8670987648570161209459),(1489,6863017558368448749683),(1490,10551929453568162258970),(1491,4612122915974116999197),(1497,107214867447922),(1499,11806479192865622130720),(1500,4021809071424283148322),(1502,1121523315976364201),(1503,6936818046562150465651),(1506,1085496717980950733),(1507,1558361475721683025),(1509,11806479192865622065184),(1510,6936818044912748806259),(1511,58035339135439730027274273),(1512,69823362077433436214272115),(1513,9298240006265819447430),(1514,1445724207648178236),(1515,11437373169657520209951),(1516,1058473471284396146),(1517,1040432681274695830),(1519,873794544507895942),(1520,1135036313881665675),(1523,873795096478564507),(1525,3874140543242767532066),(1529,130306826453197),(1531,129206173704365),(1533,118211594018951),(1536,1058466873409249419),(1538,986395533261389980),(1539,972895731106177177),(1541,53199119357155448965939336),(1542,1666456664415027250),(1544,11806461196059701379097),(1545,1040449725516931207),(1547,8670987639222433071242),(1549,1085494518957662409),(1550,14020088512500852293692),(1552,968370137890807943),(1553,1022573837773095336522956595222),(1554,10551929453568162258958),(1555,1040432130980929551),(1556,37781108803955435071840278),(1559,12987052816778589241376),(1561,896319142465953906),(1565,12618090910408166268998),(1566,309521584070535900715876286496),(1570,9334894774494520754291),(1572,824246703410585742),(1574,986405979695562867),(1576,116009685147786),(1584,544759813427198308464242081834),(1585,111829918476942290041921591),(1587,129204025663563),(1588,11437499272096421175334),(1592,1445686270402904102),(1594,12953501750),(1595,4612122915974116933661),(1596,76171182131347190535766170),(1597,14497112150),(1600,127008760782983),(1602,309514329630138468605683433504),(1604,1008911880117420065),(1605,106390084357094681826557981),(1607,15100985398),(1609,7158165463547801493642),(1610,777502511240898437642916806682),(1611,8080281956762583310425),(1615,1080966175754780699),(1616,12987070831177165439005),(1618,26296202859679909463449614),(1621,1085494515534741673),(1623,788217906391621767),(1625,1589834447854518322),(1626,711653962940539014),(1627,8043613682685285965914),(1628,8597025012095827361942),(1630,986406525491798130),(1636,873797845257543823),(1638,1040455773099180166),(1641,102816753819818),(1643,968374537145409671),(1648,1139539913509036205),(1655,9150566928848098377817),(1659,968370137823658119),(1662,1585320401054203921),(1666,1116971880478941265),(1670,15101067328),(1672,1040455770549117063),(1673,792729753027223687),(1675,788216805940387870),(1678,96768768532615),(1679,8892141388779454971934),(1680,1085496717980590253),(1682,129758144512139),(1683,9298167939323516395550),(1684,58034896422591360551436352),(1688,96768768655499),(1690,792729752825061391),(1693,1058472916629209118),(1701,1044962118284271751),(1703,1058448728514551943),(1704,1134986279256858705),(1706,6494042135150621548688),(1709,1288047087694561297),(1711,9150666051479267508390),(1714,986376289995956359),(1715,824246703410593945),(1716,8707921672960638042284),(1721,9298240006267967209642),(1725,66497856869815823421882521),(1727,16107708512),(1734,124806650757288),(1739,65893947393870761792094364),(1740,8670843516337842946223),(1752,103367622207080622914215958),(1753,8523220017004298854539),(1755,74962256293718161173700783),(1758,1040432681274720431),(1760,1040437628540108969),(1761,127004197142558),(1764,11437499272096421175318),(1765,8375664084311025746090),(1774,1080965627676819609),(1776,19647221500728248306376718),(1780,1008893188151312417),(1784,65288746582760457151651976),(1785,1135036313881682090),(1786,11585897383967863488556),(1787,10551803340134145040398),(1792,824246703410520199),(1793,123617129618052973334986786),(1799,1058470171944280203),(1800,788217906391629969),(1803,1040455773099180175),(1809,13651113095329869389874),(1810,3288653839),(1814,1080969474289565729),(1815,436896997509955606),(1816,871585959133831136440144814112),(1817,131951059804241),(1825,873799495061684358),(1831,981871590655615111),(1838,66196547657538609962229900),(1841,8264983604474263158880),(1843,986391134678147211),(1844,113643491624268673533354039),(1852,41210449345230768672792641907717226632),(1853,1139531116342124698),(1854,100615582834774),(1855,1008893188419747873),(1856,309512515282083774287235506198),(1858,9150593986187843231944),(1863,9150422813660022513722),(1866,9298275989428407902297),(1867,9298275991627162722397),(1868,2072806),(1869,1135039057962475613),(1881,287236849089221411937397956634),(1886,1080987070233772121),(1887,986376289995858059),(1892,1035947771532107803),(1895,594282250333222840224126910603),(1896,1040432681274704047),(1897,1085468127255675049),(1900,1134993977180651535),(1906,1414228700761129019),(1907,1117024664017354841),(1908,1884353),(1920,824246153520562329),(1922,11812552846),(1923,837748702038335546),(1924,12550758539),(1927,968370137823649937),(1930,74962256293718161173332102),(1932,309519768837001462063827255318),(1936,8670987616130876784779),(1937,12766200861172756529178),(1938,118761685377159),(1944,1053965470993203233),(1953,26297162157915291007500302),(1954,16174686377),(1959,7084369463005371957271),(1963,62870636662092568835793031),(1964,12987070831177367224352),(1971,1581239),(1977,1008911880251703329),(1978,16107659447),(1979,16711639223),(1982,131956428898385),(1984,9298167922280885215325),(1986,819734300642762767),(1991,7158187983745028841627),(1993,1040455772226838663),(1995,12987052816778924843040),(1996,1116971880478400527),(1999,1540340479806816278),(2000,788217356300263559),(2001,36574286124867380379582496),(2002,1139535512979595432),(2004,11843354666614263267366),(2005,36574286124865179275755537),(2006,3579082731497109848095),(2013,9150449851754554531870),(2014,1117024653345759287),(2015,1117024661869609017),(2019,623994324019852036692283367562),(2023,9150296712868308394014),(2025,1121523313090437255),(2030,15772180650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576960 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b40e8c3c308b5 0x6a60b281a9131e 0x24cc0eec58f11a1 0x6ac0d481df9246) (w 0x6940b181650d9a 0xb645e8838482c7 0xbec130825b1da2 0x12e425b8f42834b)) (q (w 0x20c081869f0af6 0x16ec2708165034a 0x3544118f7301ba 0x9d40d881630006) (w 0xf0c0d081c482c7 0x1b640b141a182ca 0x24440d089b882c7 0x9d40dd86cd0336))) (q (q (w 0x242409180d4838b 0xeb403b85088247 0x138c1be87f9012a 0x11c2ba85fb01da) (w 0x564008881f0246 0x163c46887fd02a6 0x23841ac86cd1232 0x242c44689171222)) (q (w 0x71413a89091206 0x77447e401182c6 0x1834525407791da 0x29c44b6824f0aea) (w 0x26944c785e50a22 0x40c2ba80d482b3 0x3a040ac41dd81da 0x77c1b8816503ba)))) (q (q (q (w 0x1b340d580770382 0x58c0e2801102ca 0x7a416c40118db2 0xbec1308d3108ee) (w 0x52c01d812080ef 0x38c2358e8502a2 0x2adc30b85f90026 0x3cc42f28d2103a6)) (q (w 0x1e5c00181cf1ee6 0x208c03b86cd0db2 0x9d40d881630022 0x33bc1bf8c3c8023) (w 0xb82009c97d1052 0x3b41508a2d0112 0x3b445ed8a0d05c6 0x24ec65b86b51b7a))) (q (q (w 0x61c0d140e384c2 0x15444e58a8709be 0x29a43ab87590aae 0x20a4009837f176e) (w 0x25fc33e83c301c6 0x25c413086cd123e 0x137a009c97d120e 0x2a1c3f980710fb2)) (q (w 0x3fc22d84570a06 0xcc45348ad70eb2 0x19f434d8f190786 0x23ac1b886cd12fe) (w 0x241c4b8889f0026 0x1b644d3401392fa 0x183407e40e38362 0x3541a88575049e))))) (q (q (q (q (w 0x7743ab801d0e7e 0xf0c47585a106e2 0x1b344b7897f0336 0x25f407180130166) (w 0x25c4483892112ee 0x4613a8011113e 0x2752009c1a104e9 0x9844068499035a)) (q (w 0x20347738498803b 0x38c00e827481c7 0x28c559401d9312 0xa644e340a3827e) (w 0x17ac13080a3012a 0x24546ee880081c7 0x3545e88ee70c76 0x6c4130813101c6))) (q (q (w 0x25e400e898904ea 0x297200ec0111226 0x1f2c4ec855305ce 0x144c0c040e3811a) (w 0x486105853909ee 0x1b240d783470d31 0x2ec2ae86410102 0x38c406820b0242)) (q (w 0x23442c4858b0b1a 0xefc1de80ed01aa 0x2e2c41983bb1402 0xafc22d89b30f22) (w 0x253447b8fbf0712 0x444de81650362 0x244c00889bd0352 0x444c48011003a)))) (q (q (q (w 0x244a00ec01112f2 0x4c3b140818022 0x20600e80110102 0x59447b81d10ec5) (w 0x4400e80811226 0x444bc8011137a 0x1e840868ece803b 0x9d413086b517a2)) (q (w 0x26cc1e18eb30106 0x20cc36789bf162e 0x273c4bc8e2d137a 0x440d889891226) (w 0xc0ed81e301aa 0x76008892d003a 0x20613a8b8f1b6d 0x29c4773824f0c25))) (q (q (w 0x26cc0ee80fd0132 0x262404088f71f7e 0x26f44bc8913129a 0x1e1400e8011139e) (w 0x9d2040c01d0022 0x17946db4099827e 0x38a086c27501c7 0x2622090c2611576)) (q (w 0x444d981e30166 0xa1a00ec081003a 0x17945ec848b0a02 0x44496408189f2) (w 0x9844e34011803a 0x13042cc85ce803b 0xbfc72e82a68167 0xb6203fc20b00fe)))))) (q (q (q (q (q (w 0x4fe3c38403053e 0x17420a5c2fb04c2 0x272c51b87991d1e 0x21140dc81911802) (w 0x13142c4859b01da 0x1fe40d3801d011a 0xbec09f4151922e 0x984366891902a2)) (q (w 0x4fe008890904ea 0x1d5c17182b707ed 0x356c1e189cb145a 0x5464088f99138a) (w 0x1e64088866f0ba1 0x356c0c889cb01aa 0x3b44c788131aa2 0x2e5c03887d882b3))) (q (q (w 0x173c3f88807036a 0x24404689cb0f3e 0x28b43ab875f096a 0x2f7a0b1c3c31796) (w 0x2ac41548089005e 0xb8c32c8655145a 0x5440ac83c31aaa 0x1b3400e8abb01da)) (q (w 0x4413a81b104c2 0x22da09fc14b027e 0x2b45dc414b8456 0x2a1c3ab86b90d76) (w 0x9d20a8c7151396 0x11cc300413f827e 0x1e7c21b85cf097a 0x1d7c3b5853b0ee6)))) (q (q (q (w 0x2af41fd80ed0eae 0x173c4f286a282b3 0x154c1e487ed17d6 0x1f243d8418193d2) (w 0xcc456b81918c22 0x56417282e70302 0x27a4091853f0aa6 0x242c00889190cfa)) (q (w 0xd644708917111a 0x1b3448484c5011a 0x1d20acc13f0ff2 0x2a405986f7055e) (w 0x1be43cf872b0742 0x1d743af81610e92 0x2f2c0c28a2d0eae 0xc342628de10786))) (q (q (w 0x23ec4088f99138a 0x173a03ac1b11172 0x1e7c3b780a9092a 0x154c2a780710df2) (w 0xe0407f875d0ebe 0xdc44ec8abd07f6 0x22f44d288131aa2 0x1ea40a540a991fa)) (q (w 0x1db411a877b0f36 0x17c43e284230ede 0x2cc5cb81610b2e 0x1e7c0db8c1d0d72) (w 0x1d7c4e587e9150e 0x19f45e587570eb2 0x58a054c0a90786 0x3e1476c81d10366))))) (q (q (q (q (w 0x15cc0d880750152 0x1cac04540758022 0xda43a886e50dde 0x22e17382e501d2) (w 0x2a614786e70e61 0x3c64514816381fe 0x6140b0815d0116 0x3e644e2830d05ca)) (q (w 0x268445c88fb1022 0x2b64128408b8362 0x295a0c0c72d0e7a 0x5843e5853f0ed6) (w 0x3fc0c086e7009e 0x2d6406a80ed01f2 0xdc417282e7194a 0x22f44d28813061a))) (q (q (w 0x3004445418591fa 0x14ec3b5843d05fa 0xde461e41a191ce 0x210c0d081151506) (w 0x5446ad8df701da 0xdc3fb82e505ce 0xf0c09f80111112 0x60208ac67d02b2)) (q (w 0x115c11382ad0f92 0x30f456b85ef04e2 0xc341b883311452 0x6141e1867d022a) (w 0x56436680750116 0x6cc78c4115827e 0x3e1476c837103a2 0x1d404581b1022a)))) (q (q (q (w 0x1d609f81590d9a 0x140c22b8a8709bd 0x2b5c198808b8eb2 0xc3434d8a51187a) (w 0x1c6c04683c30cfa 0x2634402898f11da 0x56436680751302 0x1d609f80110ae6)) (q (w 0x1eb43d487790295 0x2cc5cb854f0eda 0x1fa44ed879f0d4a 0x1d5c3ad875f0a46) (w 0x442b983fb0246 0x245c33e89091216 0x223c1538f56811b 0x4027846309d6))) (q (q (w 0x15cc09383cd0416 0x54c48c888d1206 0x154c13881908003 0x19f461e8ad70662) (w 0x5463ec85ce822b 0x6dc04784b50dd2 0x3c45cb881f0002 0x1e7407680f901fe)) (q (w 0x1a8c4ed8a650e2e 0x9d438f827104da 0xb8c446890b014e 0x45448c83cb0792) (w 0x246433e808d0246 0x23841ac89090d9a 0x4fc008890b122e 0x10ec25e400180ea))))))) (q (q (q (q (q (q (w 0x1b9c3e480910986 0x11cc334822b0f52 0x16242c1858509b6 0xac426187c4811b) (w 0x1aec03785cf0a0a 0xe84059808d1526 0x1dcc3f48a870f3e 0x54c0b0815d0e92)) (q (w 0x32c3ab87590ebe 0x1be1e1830d1796 0x1f7415a808d0d79 0x1d2438f87750f86) (w 0x3a41b4874f0e9a 0x54c1e1830d04de 0x58a046c15d02c2 0x2345148f19055a))) (q (q (w 0x1bc186816102ba 0x165c11584e6811b 0x1ba42e787ab0efe 0x23c04884b501f2) (w 0x1f0c0db81b5174a 0x1d443a686ef0f3e 0x26842b9808d033e 0x23ec18689c51172)) (q (w 0x1ea43bd814a811b 0x86c3e484230a8e 0x30740598b970b2e 0x1fa454389db0f3e) (w 0x1d5c3ac875b0ebe 0x542078c67d11de 0x52e04884b500e2 0x354541821b1f2d)))) (q (q (q (w 0x52c0dc80ed0342 0xe945cb81571086 0x1c74378879f13b6 0x1ae43f387e50fc6) (w 0x9bc38f82b5055a 0x3c40568bcb176e 0xdc47e83c30cfa 0xde2b988ef1112)) (q (w 0x2b660085270b6d 0x54c4ec8d351929 0x218434882fd015a 0x104412780ed01aa) (w 0x1d245088dc917ae 0xc341fd87570e7e 0x35ea078c95906e2 0x1fc2e788bf0b12))) (q (q (w 0x82c4ac8089096a 0x10f417e80ac80ff 0x1fc5ac80ed0a76 0x103c02d853f1d2a) (w 0x1cfc3cf87cd172e 0x9c41368c690e8a 0xefc1de871f04d6 0xdc418680a70776)) (q (w 0x54c4ac89a5117a 0x60203fc15710c2 0x6c13682ad0dce 0x1d245088dc90742) (w 0x1fc2d087570e7e 0xdc4186816102ba 0x2a203fc9a5117a 0x293c0db8c95011e))))) (q (q (q (q (w 0x31a43a287410dde 0x3e407f871f04da 0x116c34483bf077a 0x22f44d280f100fe) (w 0xc3413a82fb014e 0x1ba43ec407f86e2 0x89c07f85530bde 0xcc456b816102ba)) (q (w 0x7445148f19187a 0x1fc047c3c30cfa 0x23401b830d06e2 0x1d405380010d9a) (w 0x22a01bc011027e 0x30f41988ad702ae 0xf0c33e81d10d36 0x26344c788ed0e36))) (q (q (w 0x436680371302 0x60088573027e 0x1ad413a40379226 0x30043d0841301e6) (w 0xa940a98c9f0b5a 0x1d600080110362 0x30047218b4b1065 0x28041b3837f0b5a)) (q (w 0x272c3ab83f907f6 0x9844e380ed036a 0xa9401b807504ea 0x1d600080110362) (w 0xb646988d1d0419 0xb8c13a8261138e 0x1d600089bd00ea 0x3543b5844309c9)))) (q (q (q (w 0x98c6e48bd701da 0x1e8413a873f13b6 0x16b460087570eb6 0x1fe0d8811d07f6) (w 0x1f1c3a386831421 0x1eac396822b0cd2 0x1e8400780710dce 0x39ec2d68c0109b6)) (q (w 0x54c0b0815d193e 0x2032045c8b10362 0x14fc26c87cb1a26 0x98c221876b0c16) (w 0x3b42d68c010f42 0x1a2413a8a0101aa 0xb8c045845b1716 0xe2447b8fbf00fe))) (q (q (w 0x403a89bd0022 0x436f4037806e 0x60008989006e 0x238201bc19b04e9) (w 0x146c36680370246 0x244c48180010022 0x1fe366803680eb 0x254408080c505ad)) (q (w 0x22e2f281530e1e 0x2e9203fc00100fd 0x1d7c4e5879f0296 0x38bc5e58a2d0eae) (w 0x1a1c2ce408d8786 0x2cc13783690a8a 0x2a1c3ab879907ee 0x29e2a087151396)))))) (q (q (q (q (q (w 0x2a63bf878109d1 0x5740a580710f32 0x6e45d280910976 0xf0c0468915014e) (w 0x268445c88fb138a 0x151c48a408d9c5e 0x1fc07d808d014f 0x1b345a3851b01aa)) (q (w 0x1d400080110ae6 0x4090827480ff 0x29c4de408d80fe 0x2344dd80d501f6) (w 0x42f2801100fe 0x57403880a880ff 0xe0c3ab80910976 0x1c6c07d869b0f1a))) (q (q (w 0xf0c13a819b11da 0x1b3428d898f01aa 0x1d400080110ae6 0x1fc4c688a3127e) (w 0x27ca000c07f1312 0x2c042fe407582a6 0x188c1ad8a0d17b2 0x1fe2f285750bf6)) (q (w 0x93c3e387470719 0x14ec305866501da 0x159c60d843d0bc2 0x5c42382fd0c2a) (w 0x247436689330cfa 0x238c18689251122 0x1134449408d91fe 0x211c1468c0112ba)))) (q (q (q (w 0x24cc33e801718c2 0x2342c084eb0d9a 0x2494448891d0022 0x23fc471830d1262) (w 0x54c0c68b8c811b 0x3542a381030b8e 0x6ec4718065011a 0x248c49880110362)) (q (w 0x4dc449408d8002 0x4a2053c91d0176 0x29c06a85470206 0x12040dd88e300ca) (w 0x440d8808d08f6 0x19600089231262 0x12d43d6808b14ed 0x30bc05985970966))) (q (q (w 0x3ec71787b71f2e 0x3542a381bb11c6 0x194366851b1266 0x2494448891d0022) (w 0x4491893111fe 0x1b64000c001125a 0x26fc613868a80cb 0x6c413a873301a2)) (q (w 0x168c093805702ae 0x22e00885890b4a 0x9c11980671b65 0x22c2c282750262) (w 0x4400080651226 0x22e032891280cf 0x413a80270f41 0x44033848100ca))))) (q (q (q (q (w 0x55c22d88f6804f 0x168c033c057024e 0x2f4a046c0110b4a 0x3b434a8a5b0886) (w 0x323c60083710f1e 0x44000824b00ce 0x22c04686cf0362 0x9c03289bd0002)) (q (w 0x22e367800080cf 0x323c08183710f1d 0x19c06a89130116 0x40138065137a) (w 0x29e425082d6804f 0x35a2033c5e50b3e 0x122c6af83330482 0x305c5e9847b04ca))) (q (q (w 0x22e07185e500fe 0x1943678067074e 0x44000824b00fe 0x19601385e50362) (w 0x1e4a03fc4ef01f9 0x2360d88127193e 0x1d5c1f587811f3d 0x2f4c13a860504c6)) (q (w 0x136c033808d1802 0x1fc36c86cf05ae 0x17944dd80d501f6 0x44125802700ca) (w 0x2013c0010362 0x9d2000c0271a1a 0xc5048f73034a 0x78c4c480010362)))) (q (q (q (w 0x124c2a140278002 0x1ae435282ad0302 0x28541388c1d0742 0x8402d83c30cfa) (w 0x2a1c3ab87cd0d9a 0x1d0439f8989149e 0x20c38d830d17ae 0x16ec06e80d5004e)) (q (w 0x78c4c088a30006 0xcda010c0010362 0x267422082751c1e 0x15f43dc8a7910c6) (w 0xbf42d385ad05ae 0x9e2f28b0f069a 0x15ac4c185cb1815 0x320401d825b1be2))) (q (q (w 0x1104565405b8bca 0x16c03f805d054e 0x17943668329178a 0x2df4040405b8076) (w 0x1962f2808b04ca 0x314412e8b411cf1 0x2df427c80811732 0x1b7c03280fd0bca)) (q (w 0x3004452803b00b6 0x3dcc0e78011004e 0x6c45048b0f069a 0x84000800303c6) (w 0x40d880788043 0x352c0a440278042 0xa1c5e9803b0cb6 0x177c265853101ca)))))))) (q (q (q (q (q (q (q (w 0x20cc2d28c0104fa 0x76c0e78e2d0d9e 0x75412580570db2 0x400188d50362) (w 0x22a01dc0210022 0x159202dc24b0d9e 0x14c42ef84f5065a 0x1fc3678bd3004e)) (q (w 0x300400181cf00b6 0x92c02b85a50db2 0x6c400081d50042 0x8601d85e50022) (w 0x3432000c001027a 0x26f2000c0010042 0x33c20a40219f2e 0x18da013c1710b06))) (q (q (w 0x2daa01dcab300d6 0x166c56f832f01da 0x1f1202dc3c302ae 0x2cc5cb8597056a) (w 0x1e7c5e58c1d0d72 0x1f3c3ea8761150e 0x19633e83c30fae 0x151c5ed8e7d1061)) (q (w 0x1a8c350836706fe 0x17ac3ca860f00ca 0x26dc36689b90cfa 0x19613a89b31222) (w 0xdc4366808f1371 0x244403288f5061a 0x44d989b7130e 0x19600081b11e62)))) (q (q (q (w 0x2e5c3b7854f0fd5 0x19449540678166 0xc4401f40658002 0x58439f80190dce) (w 0xc341fc80cb0eae 0x1ae00089b68033 0x1e6146815308c1 0x16ca040c0011221)) (q (w 0x2aec08880eb02e2 0x1b3413d8335073a 0x13c460981bf04c2 0xbbc698408b84ea) (w 0x9ec19a80eb0012 0x9d40df82610d9a 0x304c00081b1180a 0x22c032801109e2))) (q (q (w 0x2603280110002 0x233a03bc07704e9 0x183c2c48ab10c3a 0x1e043cf81071f2e) (w 0x1d7c3b0867b0e92 0xf0c5db8a690eae 0x6fc36683671372 0x4008854704ea)) (q (w 0x2406a808100ca 0x26cc000898700d6 0x40d88f310002 0x1c407f81b88013) (w 0x3e4420408b8296 0x22c1c181b701fe 0x2e5c4ca88ad00ce 0x1d5c4e583c306e2))))) (q (q (q (q (w 0x26e434d875f0f3e 0x352045c0c30d9a 0x6c4040808b0172 0x1ac03280010022) (w 0x26cc00089870012 0x40d88f310002 0x461528b468013 0x21c00080091255)) (q (w 0x54c0e840098002 0x1ae12482b880cb 0x20639f87490849 0x21e36680091355) (w 0x151c06a806b11e5 0x9d456b841f06e2 0x26c41e189af0cfa 0x1ac18b408b921e))) (q (q (w 0x452035c275130a 0x22a4479806f06e2 0x101c03583c31322 0x26c44d789850116) (w 0x1ae0438009121e 0x21e00480871361 0xfda035c6d900d5 0x24487408d97aa)) (q (w 0x2403589aa811f 0xd8a035c0091252 0xc6401e40a79382 0x46412f8cd706c6) (w 0x29c4e0803c8153 0xf418c8364807b 0x32f4054403d9382 0xf601e8274814f)))) (q (q (q (w 0x2a62f985f10d71 0xc8a059c37111e5 0x1acc22a40b982a6 0x244ba8165010e) (w 0x1b644c240bb811e 0x244d580090176 0xae405383168177 0x16241f840a7930a)) (q (w 0x54c18588490cee 0x3162788383069e 0x14fc17e828b14d1 0x16f45948b0902fa) (w 0x4406280ed0b66 0xf0c0d884f10186 0x2a1c3ab87490e7e 0xe0a008cbb70eb2))) (q (q (w 0x35407d85470172 0x29c0598bb70022 0x2ec4d783c3130a 0x24035808f010e) (w 0x1b6400489a904ea 0x2449480091356 0x15e463386bc8023 0x78c360898480d7)) (q (w 0x2449480110012 0x22404b837a8013 0x355405182e3165a 0x98400e879501da) (w 0x17ac3ca40118362 0x2bb41d140118022 0x162417e8738810f 0x327c74d80d0811f)))))) (q (q (q (q (q (w 0x293c3578086812f 0x54c58c81b70e2a 0x9c05687a10532 0x18640d8808f012e) (w 0x9d2013caa90786 0x17fc01380890146 0x12045808c78804f 0x9e01384fd17a6)) (q (w 0x1e543d080950145 0x4613a80110492 0x1f4a02dc05b04e9 0x9945ec83eb005e) (w 0x120436586d317a6 0x17945de8b610582 0x23e0b880ce810f 0x25e204ac3911745))) (q (q (w 0x13ac06340979eb2 0x31d2051c5390a76 0x6c433940a79ece 0x151c10740ad8db6) (w 0x176406a80a7015a 0x383c19687a0814f 0x1b6c4d98b8f04ea 0x19c1158cb2815b)) (q (w 0xc3c3d040678f56 0x1ba43e5804f101a 0x26644df806700e2 0x1ccc07c80ff1162) (w 0x23dc18682750da2 0x13e4de80ad1ece 0x2a1c1e28a3b0d71 0x2d6438a8e03149e)))) (q (q (q (w 0x1c45c640b38372 0x19c0598091096a 0x13c4588999137e 0xc343688733137a) (w 0x13e0568f6711ee 0x28c3d0842b011d 0x19e2918c7b0ed6 0x19c024810f0f41)) (q (w 0x26fc4ea801700ae 0x13c29f88b11332 0x29c36885c3061a 0x3d9c47b81b1015a) (w 0x5e2ec86db1226 0x594368840d11a1 0x1b6c489801712f2 0x12620e8052802f))) (q (q (w 0x5e36d80171afd 0x5a027c7851311 0x165416840178dae 0x11dc20187a080a7) (w 0x26244d9807305ee 0x1b6c36e8275002e 0x360068986802f 0x5e36d80171355)) (q (w 0x3b241d2828d00d5 0x19e4ba890f173a 0x21f2035cb011e41 0xc5413a4071802e) (w 0x15c1b0883880e7 0xb743d08d65195e 0x35413a8ee7137a 0x244c13a80730e5e))))) (q (q (q (q (w 0x1b5c7b380710da2 0x3132047c9891dd2 0xd82048c1770902 0x1b6c04740a78a8e) (w 0x2b646f8a66811f 0x15c0a98aa300d1 0x1c6454580ed049e 0x9d43d087d10bc6)) (q (w 0x21f40568913061a 0x1a600b808f0da2 0x16442a38097137d 0x1ccc63140218042) (w 0x843cc87e912f2 0x1b4403480d5026a 0x1b6c4c486d7011e 0x136c6068b008043))) (q (q (w 0x1dc424085810b0a 0x86010872280d3 0x72a047c0170536 0x1ac5e9815f1902) (w 0x23c4d58b8f0da2 0x8639186db0042 0x84047c0170c41 0x3d9c04740219ece)) (q (w 0x2c0f48fdc811f 0x25340104097800e 0x281403440218db6 0xb61ba802c80d3) (w 0x27a41b083751071 0x1ccc02b89d5137a 0x80c36889130dae 0x1c41038f7d03fa)))) (q (q (q (w 0x19d2056c9890042 0x19ec46d86f11dca 0x32842e986350f46 0x27544de83c7145e) (w 0x244c41989bf1d36 0x26ac7be80570bca 0x21f4101820703fa 0x1b440568021002e)) (q (w 0x5e4d989890dae 0x20e44e280f70059 0x5e36d80168043 0x9d43978caf17a5) (w 0x2b61198f14805b 0x9d2059c29504e9 0x95413a40b984c6 0x30e50582748177))) (q (q (w 0x9d2062c2d904e9 0xb8413a40c785f2 0x33e13082748197 0x9d204ec09d04e9) (w 0x95c13a40d185aa 0x396179827481c7 0x9d2078c5e304e9 0x2ab413a40f38256)) (q (w 0x3ee54f827481f3 0x9d207fc5e704e9 0x277c13a410197be 0x4563928274821f) (w 0x9d208ccd1f04e9 0x137413a411d97ce 0x48e4fe82748243 0x9d2094c27b04e9))))))) (q (q (q (q (q (q (w 0x113c13a412b9926 0x4d668e82748263 0x9d209bccc904e9 0x156c13a413d9646) (w 0x5265a68274827f 0x9d20a5cdcb04e9 0x232c13a4151891e 0x566769827482af)) (q (w 0x9d20b0ca9904e9 0x383c13a4163943e 0x5de5f0827482cb 0x9d20bec5c104e9) (w 0x87c13a41818c36 0x6364138274830b 0x9d20c8c47704e9 0x67413a419b8b92))) (q (q (w 0x6861ea8274833b 0x9d20d1ce1104e9 0x182413a41a58bee 0x6a62348274834f) (w 0x9d20d5cce104e9 0x63c13a41ad9b32 0x6be7878274831f 0x9d20d8ccab04e9)) (q (w 0x3e3c13a41b39cce 0x7166de82748383 0x9d20e9c66304e9 0x3e4c13a41d59f42) (w 0x70e0e1827483b7 0x9d20efcd1704e9 0x94c13a41e18d2e 0x7ae688827483cb)))) (q (q (q (w 0x9d20f7c9d704e9 0x235c13a41f18576 0x80e375827483fb 0x9d2103c85304e9) (w 0x353c13a420992ca 0x83667b82748417 0x9d206fc0df04e9 0x53413a40ef81de)) (q (w 0x83e1c78274829b 0x9d20dfc1bf04e9 0x270413a4211923e 0x85625582748427) (w 0x9d210dc27304e9 0x4e413a421f870e 0x88e2bf82748273 0x9d2019c03304e9))) (q (q (w 0x15b413a404d809a 0x8be13482748457 0x9d2118c37704e9 0x1c2c13a423595de) (w 0x59e0b382748477 0x9d2120c2cf04e9 0x18b413a40af815e 0x92e1958274848b)) (q (w 0x9d2126cd2904e9 0xaa413a42539b82 0x95e3c3827484ab 0x9d212cc41904e9) (w 0x4bc13a425b850a 0x53e0a78274825f 0x9d212ecc2104e9 0x25413a401d803a))))) (q (q (q (q (w 0xee01d8274812b 0x9d212fcd5504e9 0x1cbc13a42498492 0x206040827484c3) (w 0x7a6003800b03d1 0x1a92001c00301a9 0x1c2107c20f0fae 0x3afc7e340718db6)) (q (w 0x12fc0c8810084c7 0x73c0708497027a 0x1b5c36d8049002e 0x1b6c4c480711dd2) (w 0x31c0624017811e 0x5e36e801680e3 0x349c56b84210005 0x23e44183c310e6))) (q (q (w 0x4f600b800910f1 0x7ec71989d50ba1 0xb8c09a81cb03f2 0x7ee3ab879907f6) (w 0x4cc132c2310201 0x9a60e781f507b2 0x98a135c0171251 0x3a644d842638402)) (q (w 0x22a400d80da84db 0x15437185990aa6 0x74435b8f1918d2 0x1cfc1b8830d0116) (w 0x2a43ab87e90e92 0xf0c34d8759150e 0x25c106837c84df 0x1df464b8ba684e3)))) (q (q (q (w 0x9c6138816d10ae 0x19c26280051011 0x19e13884070b9e 0x1eb43bc84b301ad) (w 0x1ec2cc859708a6 0x151c7cb8c2f1cd2 0x2a4137806701aa 0x292454389db0f3e)) (q (w 0x1d6c3af87490f02 0x1a6c1e187570eb2 0x26ac1a5804d04da 0x3a64135890f06e2) (w 0x134a033c985027a 0x2a613481e900b2 0x5c1a5826b009a 0x19e03389ab027a))) (q (q (w 0x35e0e781331149 0x19e4d780671309 0x19a0f4c2050059 0x5c49640678d82) (w 0x1fe452c8244840b 0x291c05e81f70266 0x73c00b890911fe 0x7e40998bd2817b)) (q (w 0xe2c25f8b8283ef 0xb60e7802d16da 0x309401f8e251795 0x1d2437787430eae) (w 0x215201fc7510e9a 0x3dc78c42698402 0x65403340f786de 0xfdc5358bd680cf)))))) (q (q (q (q (q (w 0x19c000887c84d7 0xd7c384426d802e 0x2b1c05c809f033a 0x932125c24b015a) (w 0x9be10a824d83f2 0x7e412e82150159 0x9441df805084e3 0x1d843a382291822)) (q (w 0x1e8c458880d1066 0x27a42e885f30d02 0x9c458d89d5137a 0xc341a580051efa) (w 0x56c22d40519312 0x26f402b83c102b7 0x92c496897900a2 0x19c00b891304da))) (q (q (w 0x1e840ea865280a3 0x30bc4f487991846 0x26244de83710a8e 0x21f40b682451efa) (w 0x19c000834b125a 0x54c57241d5802e 0x1e8422d82ed013e 0x26f41b88a0110b6)) (q (w 0x24b443e809103aa 0x19c000891301aa 0x2040fd41d5802e 0x2274122807d02a6) (w 0x26f41b88989097e 0xefc21c8bea80fb 0x16841fd8c3b1cd2 0x1a043b0878113b6)))) (q (q (q (w 0x27a43d187990f3a 0x22c403e8f7d185e 0x26244de83710a8e 0x7544bc887d061a) (w 0x448980d5125a 0x41203ec067002e 0x1f44c489bd0a8e 0x3540ea897909c2)) (q (w 0x1f4024805080fb 0x11b4056405180ce 0x1f602481ff04ba 0x15c4bc84291379) (w 0x92c367891300fa 0x144033804904da 0x7fc6b2849c80fb 0x16841468a268103))) (q (q (w 0x26f43d08a010456 0x41618680910102 0x75623681330f41 0x20cc3298a6f1b61) (w 0x7fc4de897903aa 0x56c42d41fb8696 0x7ec4de89791402 0x244c49681051f7a)) (q (w 0x14400b806704da 0x1e82028c07d01aa 0x1e02880070016 0xb8c1d08a2507e9) (w 0x2e0658709051a 0x1464408ae7011d 0x5c03ec09b1311 0x23e033800704da))))) (q (q (q (q (w 0x1b3c39986bf1065 0x11b40ea808112f2 0x79c4194081937a 0x416367805703d2) (w 0x1ccc4df8a5300ad 0x4144bc84e10d9e 0x23c489892d0102 0xc0e7801704da)) (q (w 0x1a2003c097000e 0x14fc49787e90b12 0xf0c35b875715ae 0x220c57380510d36) (w 0xd2c4408b0b0d9a 0x14643a830d10d6 0x1adc034c6cd1105 0x14406a40818a8e))) (q (q (w 0xd2c4408b0b0102 0x83a028c87510d6 0x1b344418ae70786 0xc50485470306) (w 0x2204585887500a2 0x37d2001c86b0696 0x1cb43988251046e 0x1b6400140518dce)) (q (w 0x5c033800110d2 0x4cc52c4003800e 0x3eaa040c1f915a6 0x143fc80811d1e) (w 0xd2c1ac89171212 0x9147834081802e 0x27a42c7890702da 0x20406a89051f46)))) (q (q (q (w 0xd2c1ac89171212 0x20fc4224081802e 0x246433e8081024e 0x245c47f83590d9a) (w 0x1c00b834b1212 0x37241268f4e8103 0x1f5c49087470122 0x151c7d186a50b1e)) (q (w 0xcc49980d50cfa 0x2c6a047c34b0d9a 0x24c41a5808f04de 0x24cc05380d4811f) (w 0x23c42386cd0066 0x5c03389311246 0x23e0018081000e 0x2b4c12e806514ad))) (q (q (w 0x50a032c1f9042a 0x295c51c82610c4a 0x8bc40c409182da 0x1adc78c855501da) (w 0xdc40b6820d0122 0x1d1c0cb409180ca 0xe043d182e505ce 0x204c4d288bd1006)) (q (w 0x1a044f441059d2a 0xdc474a8d51020a 0x1d7c3cf8802820b 0xc3404881050d36) (w 0x36c371409180ca 0x1d243f4849300aa 0x23456b855701ea 0x74435b8f190eae))))))))) (q (q (q (q (q (q (q (q (w 0x263c34d867d0786 0x24441588a31302 0xdc4186800500ca 0x8540998a56800b) (w 0x151c35b802103f2 0x149435b402186e2 0x354010898f0d36 0xdc418686cd000a)) (q (w 0x6c0698050800b 0x31a46e48055044a 0x116c3ab873f0e92 0x1436681270b42) (w 0xc34003801706e2 0x1604780030102 0x1fac0558125106d 0x1ba404484c503f2))) (q (q (w 0x34c0058811038e 0x6c171818302a6 0x87c02a819f049e 0x1d2437c879f18d2) (w 0x1d743af80ed0e7e 0xd2c5db8f190eae 0xf0c4d088b9061a 0x4cc3d3401b938a)) (q (w 0x6c57a81f9042a 0x60c682401b8d9a 0x1d243cf821f0b9e 0x2edc3ab875f0e7e) (w 0x173c4f880e88043 0x9a440884c514aa 0x271474b802115ea 0x6c42f83c10d9a)))) (q (q (q (w 0x23c00289a1131a 0xc00380170102 0x6e04d8922800b 0x1640d1819108b1) (w 0x2a406b8b6d0306 0x6e0e7846d0036 0x8664482690715 0x19c00b80050036)) (q (w 0x1a001c003000e 0xe04b80030db2 0xc240b08201023d 0x28341338b0100d6) (w 0x333407186491682 0x179436680930356 0x17944ea87b2800b 0x14d40858b1b01da))) (q (q (w 0x5c0008d3b01fa 0x19c00185750696 0x1b3c3668005137a 0x2ecc00b80011a76) (w 0x6001834b00ce 0x162f2820906f9 0x5dc00280930159 0x2ecc00080058bca)) (q (w 0x6001834b00ce 0x15c45e940038d96 0x1d2c2964007812e 0x136c1dd84370742) (w 0x85c1a48c8101e6 0x174073832517a6 0x25c30c86a90d5a 0x34405c81008037))))) (q (q (q (q (w 0x1aac00d40518c0e 0x25c001834b00a2 0xa3400080670da6 0x76c5e9401b861a) (w 0x15c00d82fd00a3 0x26fc04b81031852 0x43698913061a 0x3df200dc00300ce)) (q (w 0x32842e78ebd04c6 0xe842cd87510f3e 0x25c00b812700ae 0x20cc07b892c80ab) (w 0x6c43e805503ee 0x3541468097002e 0xc344df8989000e 0x19c00086d31226))) (q (q (w 0xb409640078006 0x6342da8989000e 0x35cc32686291a4a 0xc00080170da6) (w 0x7b2003c067012e 0x2e8463c8b010ae2 0x1c5e2847b093e 0x8ca003c00300ce)) (q (w 0x1d54419801b940a 0x244c039887d125a 0x1c00b8255137e 0x417580030c9a) (w 0x3a202cc067012e 0x57400c80659332 0xe84589836d044e 0xc340f1803f04d6)))) (q (q (q (w 0x8ac5e940198786 0x20cc0fb8055051a 0x6443e802d01ee 0x26fc489892d061a) (w 0xc00b82551312 0x6606a8067012e 0x1b4c001864d00b2 0x15a400d402d8002)) (q (w 0x24b443e87551066 0x5c03989bf1226 0x6400180670002 0x2b3200dc00704aa) (w 0x244c496830d0786 0x136c2c28153137e 0x5c00d8bf30952 0x11ec00385e10006))) (q (q (w 0x1e00086d3005a 0x3eb200dc0bd01b9 0x25e44c4887d081a 0x752016c0031226) (w 0x20cc02b803f83f2 0x31c2029c0f700a6 0xdbc00583f7049e 0x2e0d784bf1066)) (q (w 0x32143d186f100c9 0x2c7be85cf0f12 0x26244df840d0786 0x2e186803312f2) (w 0x25e42708053137d 0xc3400580d5125a 0x19c00b8913005a 0x78c43e400b8006)))))) (q (q (q (q (q (w 0xb603e82051312 0x1c03380170016 0x1ac2003c0010da6 0x97c33d8f190bfe) (w 0x28c3df8a7d01da 0x17845fb86450c6a 0x8f40b2848104aa 0x1d544198569140a)) (q (w 0x25c059807310fa 0x26fc49683c3061a 0x400180071226 0x138a019c01700ce) (w 0x8e4717871f0f92 0xdb4458899900de 0xc34081826b06d2 0x3df451740538786))) (q (q (w 0x6413180570c6a 0x20cc029887d007e 0x35407b80970556 0x24b44c489bf0066) (w 0x5c00180071226 0xe00086d30016 0xb2003c0170035 0xc005c067002e)) (q (w 0x436a80010da6 0x127c03c8c788007 0x14402e401988f6 0x5944df83c30032) (w 0x24b45d985e500fe 0x1b2c6e181dd1226 0xd2c03380030002 0x5145b14019802e)))) (q (q (q (w 0x640278979137e 0x43658017125a 0xc6e1891303ba 0x1d40e6401980ce) (w 0x7ac0af828d05c6 0xf0c5e9809f0456 0x5dc489892d137e 0x2ecc2f286cb002e)) (q (w 0xc1a580670002 0x436a800b0032 0x1b7a000c0010da6 0x44d94003802e) (w 0x3b406482348017 0x6e00089a88033 0x8c40e580190391 0x660e78001002e))) (q (q (w 0x2da016c6cd0015 0xdc457a8b0d04d2 0x6600580170032 0xce00b80011255) (w 0x181a01fc0011221 0x31a412789b70812 0x1d5c3ad873f13b6 0x42f5801b176e)) (q (w 0x13c1b889b6809f 0x401689b90002 0x2082027c03f0066 0x248c00a80e104d2) (w 0x26e200ac91d10d6 0x1242016c001005a 0x8c40e4874102a6 0xb41e1887b0032))))) (q (q (q (q (w 0x13c0e78007002a 0x5c004800b0002 0x24000887a800f 0x2f1c6034015802e) (w 0x163c7ac87890a7e 0x66085846f12ee 0x13e4db85551061 0x25dc33d85890431)) (q (w 0x13c03d8a690b9a 0x1d24524879f0032 0xdc434d87570ebe 0xf0c1a58987136e) (w 0x30bc26d883c8033 0x19ec3a4879f119e 0x1d7c2c4884f12ee 0x6f403d8a690eae))) (q (q (w 0x26dc2b083710d36 0x5400c80d5130e 0xcc01f802d0786 0x3400d80070002) (w 0x1b4c00586d90002 0x227442840018016 0x21f2003cb6d114a 0x1b2c005c0170012)) (q (w 0x23da001c003002b 0x9c00840198002 0x120412d4011802e 0xe4c7e98e4302e2) (w 0x216c008863b029e 0x2aec458899900b6 0x26ac00980cf12f2 0x26fc489887d1312)))) (q (q (q (w 0xc00c8095040a 0x24a2001c015002e 0x4600c80170312 0x26ac009808712f1) (w 0x444df891310fa 0xc04b80190dbe 0xe4d98017002a 0xc008c0010069)) (q (w 0x45c4e8821a8027 0x45c4e380cf0a1a 0x3c42f540158492 0x33c4d681ef0f42) (w 0xc00980151356 0x2d8470b81a48027 0x33c2f28157019a 0x27c04e8a0c8033))) (q (q (w 0x274200dc0990316 0x45c27885b31826 0x44c04f803c804f 0x26cc08689aa805b) (w 0x447b894d0026 0x6408b801a8067 0x23dc4a680131356 0x26cc01980030002)) (q (w 0x4e089813a8007 0x44c2f680f11365 0x2c00880cf0036 0xc36a800b9356) (w 0xc36a89ab0092 0x4b436a89888007 0x6600180170016 0x359c62480611c85))))))) (q (q (q (q (q (q (w 0x7d400340338726 0x206c1c5818707fe 0x1e0e78e010066 0x3c040b483930255) (w 0x5c0038c8916da 0x6436a80010106 0xe4a680030016 0x1c22003c21304ad)) (q (w 0x2204109818303be 0x400b800910ce 0x1b34001400b8006 0x1b6400588748033) (w 0x2e00180170012 0x1a2019c6d90005 0x1eec2b8403d976e 0x46469d842f141a))) (q (q (w 0x44412c818b003a 0x443380cf0006 0x97c4a08882807f 0x1e8c00e86cd0ec2) (w 0xfc06a8c2f0536 0x220436c8875098a 0x2c3f7886b10d2 0x2443380cf0006)) (q (w 0x7609e8001002e 0x5c435803d10d1 0x24bc67e403d8006 0xfc0198874807f) (w 0x3f3c01e875f0f3e 0x2c3f7886b003a 0xae2005c0170012 0xc411868f000e)))) (q (q (q (w 0x5c00488671102 0xa003c00b0002 0xc003882300ee 0x400b800910ce) (w 0x1e00186d30016 0x2b24494808b1309 0x26c405388568013 0x35448789af130a)) (q (w 0x44084801515a2 0x7615c88a48017 0x7e478081330d0a 0x2c0048109045e) (w 0x1a32004c011002e 0x26c441783c30cfa 0x5c494890f135e 0x640048011002a))) (q (q (w 0x3c44074009800e 0x2e0678007135a 0x2c2f5801503dd 0x2600480070022) (w 0x2e0008035000d 0x992004c0330011 0xc00b846d0db2 0x1c00080830026)) (q (w 0x5c0104011839e 0x4600880070006 0x1b4c00480030db2 0xb415c40098006) (w 0x2400589af130a 0x4e00186d9000e 0x4dc01d85c7130d 0x6c094839d01da))))) (q (q (q (q (w 0x5c0df80cf006e 0x219400186cd01aa 0x2c013816d1e02 0x5600380090026) (w 0x424407822104c1 0x5c03b801b0226 0x4c00a80070006 0x13c03d40158016)) (q (w 0x261c4dc89110212 0xdc00d836712ee 0x2436681bf0376 0x1c00580030026) (w 0x4400186d9002a 0xc36980030db2 0x10740f989448007 0xc00088e7082e))) (q (q (w 0x2001c39f0003 0x75c0e14007816a 0x2004c0010e52 0xc6c000400b8fbe) (w 0x4e1e780008023 0x200ac3d70001 0x5ec00040178e26 0x6e0b980008033)) (q (w 0x2010c1790001 0xec4000402782ea 0xce0b78000805b 0x201ac16b0001) (w 0xecc000403787a6 0xf61db80008077 0x201fc3b50001 0xee4000404987be)))) (q (q (q (w 0x14618e8000809f 0x2022c0450001 0xeac00040539e12 0x1661ed800080ab) (w 0x202dc3af0001 0x2d94000406192d2 0x19e07d800080cb 0x2034c0ff0001)) (q (w 0x484000406b821e 0x1ce091800080df 0x202fc05f0001 0x2a5c000407599a6) (w 0x1e62a6800080ef 0x203dcd970001 0x4fc000407d93fe 0x2064b0800080ff))) (q (q (w 0x2041c1490001 0x54400040878296 0xe00180d88117 0x2046ce630001) (w 0x604000408f979e 0x24e39d80008123 0x204ac1850001 0x2efc0004099968a)) (q (w 0x2765e680008137 0x2051caf90001 0x18ac00040a7834e 0x2ae7ba80008153) (w 0x2059c1a90001 0x12c00040b5835a 0x2de0c780008097 0x2021c0430001)))))) (q (q (q (q (q (w 0x3e9400040bd8366 0x3360e080008193 0x2068cf770001 0x3e0400040d383a6) (w 0x366619800081af 0x206dcc450001 0x234c00040c18182 0x3860f2800081bb)) (q (w 0x2073c4490001 0x232400040e99972 0x3ce0f8800081e3 0x207ac1fd0001) (w 0x81c00040f78406 0x3f6105800081f7 0x206fc0df0001 0xc4c00040ef81de))) (q (q (w 0x40e0a6800081ff 0x2082c7110001 0x88c00041098272 0x1b603680008217) (w 0x201cc0390001 0x2bc000410d82ce 0x43e1168000815f 0x2088c42d0001)) (q (w 0x4bc00040a5814a 0x60cc8000822f 0x47208cc0171351 0x17a4059800b0caa) (w 0x2c12059c1191356 0x2e94435411f8192 0x1d8438e83f911c6 0x1c6c08b89228243)))) (q (q (q (w 0x1e8c71888ed10ea 0x8fc04180d50242 0x60c7a2811f07de 0x6c06682e3018e) (w 0x13c05e83bb02a6 0x20407840838076 0x1144062811d0176 0x2cc041801103c2)) (q (w 0x20608c89ab0212 0x26a2041c37113b1 0x19fc07840818102 0x282400d817d0262) (w 0x5c36d8f73161e 0x654040800d1356 0x34c2f4810c8103 0x2ce00b80a30132))) (q (q (w 0x8fc07e886d06b9 0xec08f83ef00ea 0x6408e804100f2 0x5c0ac80a90166) (w 0x2044d589a91ece 0x7600e87a68103 0x51a054cb0100dd 0x1d600b80fd00ea)) (q (w 0x2ce054806b00dd 0x2ee0bf80fd0125 0x3c9429d803100e5 0x54c04481108063) (w 0x2ca066c1b50372 0x5dc03740b38bd2 0x8cc0b180a28213 0x14fc19080310ce2))))) (q (q (q (q (w 0x1e7c0668f5901da 0x3043ab875f1396 0x4242c7892906e2 0xc64ba89af0d9a) (w 0x35405286ef0001 0x1b344d880b30062 0x26ac43c86db11e6 0x26ac36989850102)) (q (w 0x19fc04980f08003 0x28240a0813100de 0x5c36d8001161e 0x64d489ab0102) (w 0x1bc0548b030221 0xdf2018c0810bd2 0x2a406486df02c6 0x38403e810f1c9e))) (q (q (w 0x20400b80310132 0x8fa018c0011ece 0xc44d4406f8066 0x2a000c00101a2) (w 0x44d48021002e 0xc405989a88063 0x3c404f81108063 0x2064d4807d809a)) (q (w 0x2da010c0010042 0x2e04364409986e2 0x19b46c6864317ee 0x296064803b0022) (w 0x26bc42b854718ed 0x3dc4c289b11252 0x8cc04f804b014a 0xd408e82e30152)))) (q (q (q (w 0x35400b804d00fa 0x84018800100da 0x27c0e640319352 0x26a2026cb3f0226) (w 0x7404f886d00e6 0x44c2804d004e 0x204000401d8062 0x2a43698b8e8003)) (q (w 0x4010801d0166 0x600e80d11352 0x3c1406582790349 0x19d200ec0ff00be) (w 0xfba010c0550ece 0x2e947c24031965a 0x8c039404d836e 0x1b04000401f803e))) (q (q (w 0x51c07281d88003 0x64c02c80871b1a 0x26ca011c1cf002a 0x1c005805f802e) (w 0x94c200807e80fb 0x248c3cc8c8a80ff 0x1e344e58933108e 0xd5c60e4081984a)) (q (w 0x1d6454389771372 0x41204fc92b0b42 0x1f4052c5eb0412 0x2ce00580170002) (w 0x2b9c41d859515ad 0x21ac7dd88731106 0x24ac58d826a816f 0x20d40a381550006)))))))) (q (q (q (q (q (w 0x30c21b802f004a 0x20404480690cb2 0x5c36686d90db6 0x87447a8057001e) (w 0x2c405783270686 0x21ec02286d90b6a 0x5c36d803f0776 0xe05c825701aa)) (q (w 0x3e120802b01f1 0x840078003136d 0x2a3426d84ef020a 0x1f400086cd090e) (w 0x2cc01f801700a6 0x214257805c8007 0x95c30a864f0cae 0x13b408280b9033a))) (q (q (w 0x400a83450cee 0x412010c053008a 0x84012c5b5001e 0x11403e8001008e) (w 0x14c24480b3007e 0x6f44c34021802e 0x2b2449588f5136e 0x11d4325865c808f)) (q (w 0x3e400784450856 0x16d407186171e8a 0x8406a8047002a 0x1b6c01f83bb0006) (w 0x1f400086cd0db2 0x252001c045002e 0x402a8a0d001e 0x34001402180a6)))) (q (q (q (w 0x2cc36c80170042 0x3ea42d0400380fa 0x1e5c127892b11ea 0xb2c02c80c511b6) (w 0x11440f0830b0206 0x3fc027801d0776 0x1b6c00181b1007a 0xe000807d0166)) (q (w 0x402f80170149 0x1a200ec007001b 0x82465e819d0cb2 0x261c2b087348043) (w 0x23d44db892b1372 0x41401080d5007b 0x5c001801b00ae 0x7436686d90db6))) (q (q (w 0xa6a010c001001a 0xd9c083871d036e 0x2245fd866b0692 0x66c034853f0a32) (w 0x16d430786150cb2 0x244104800f033a 0xb402d804502a6 0x7436c80170006)) (q (w 0x14c0bf8001001a 0xbd2007c0210006 0x25dc4dc89870ac2 0x2e412b8dc3009a) (w 0xc02d81530122 0x7436686d9002e 0x3540108001001a 0xf402b400d801e))))) (q (q (q (q (w 0x1b3400780d5001a 0x5c00e86db0db2 0x1b740048986801b 0x2822004c79700ae) (w 0x7436d86d904ae 0x3400480910172 0xc000801700b6 0x2f4c024809c801b)) (q (w 0x2007c033047e 0x760018019015a 0x1b4406d80290611 0xac06f8003023a) (w 0x400680b90196 0xa430f4021803a 0x3f405c86910186 0xc400980be8053))) (q (q (w 0x38c44c4402d8586 0x8ec02689cb0f32 0xb404e8b2d0dba 0xac010802901aa) (w 0x7406f80b90196 0x54c000801b023a 0x12a00ec00d0006 0x8608a80e5196a)) (q (w 0x26f44968fa90131 0x1cc127802991ee 0x32401d80dd0616 0x3c00e80a90da2) (w 0x4001800d0042 0x10c0098d8c805b 0x323c2d0892c8027 0x40c0db89cb0eae)))) (q (q (q (w 0x14f2018c0cb0112 0x10c427b898b0236 0x5fc16187bd0c9a 0x1b7c0188593023a) (w 0x8400980b702a6 0x3400780a90002 0xb400e83bb0006 0xc43c980d48063)) (q (w 0x54c1dd8013016e 0x84007801d0152 0xb40008003001a 0xfe44289888063) (w 0x3b429e8ae910e1 0x3df4564823b007e 0xa424b86dd0116 0x164c326843109ee))) (q (q (w 0xc2c0398067049e 0x37403d82470672 0x2d404e803b0136 0x3c010802d0062) (w 0x2a400681530002 0x272014c003003a 0xb63688049165a 0x23dc43e878d1259)) (q (w 0x388a018c3bb006e 0x1c544bc87330f82 0xec185887d036e 0x142c06a802d0062) (w 0x47406580890206 0xa406f80b91c9e 0xc0a98001003a 0xec9b3001a))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1884354),(1,1116999372430885018),(2,9298276035065321898098),(3,1966194),(4,128653464928289),(5,100066967896179),(6,1116999372430991518),(7,4868360195334482662327146865803379),(8,12148170866),(9,1022423780994556072),(10,12685058205),(11,1925291),(12,14698111115),(13,14698127515),(14,74962256127060783288705056),(15,15771705479),(16,71032915063826373816836230),(17,309008294469924660054943781560232906391585),(18,8892371081706635362475),(19,10671579275),(25,10537361547),(26,10671595675),(28,1040449173210783859),(29,12617924778),(30,623996741834732903935922331677),(32,16174686381),(33,13020700845),(34,1417387),(38,86444911365854993513177114),(40,12282388594),(41,1400971),(43,1277980),(47,1966251),(48,100616455241842),(49,136904701427881),(50,16443154602),(53,100065894031475),(54,1761439),(55,873797844049551494),(56,132504104550566),(58,71031070344374209823703175),(59,9298276030114432475250),(60,100617327837352),(63,127006546567338),(65,299601136580988802734108131342),(67,124806986301610),(70,1008892638596743264),(71,7084261378266736893985),(73,124805107114118),(74,103365368561778),(75,1925315),(76,96722736412649829991637024),(78,846776797584769139),(79,41875428490871995811045577890273353760),(81,15772041370),(83,12080898187),(84,129207784652955),(85,1966263),(92,15503515783),(93,71032767706040518738894986),(94,14698299531),(97,127558852591751),(98,11812552870),(99,16174817457),(101,11409866894),(103,15503646887),(104,2039991),(105,1085468127524110502),(106,1753174),(107,1135030261802688605),(108,109413688991858),(111,129208119599239),(115,106115020177522),(116,1049439330035351702),(117,76171477094579490962587762),(119,1040456320774717610),(121,13020422283),(122,138554573152482),(125,12282224775),(128,106662158483590),(129,16644169848),(133,1058472920655995018),(142,106664440447131),(154,11812397191),(177,132506922999947),(193,16174686353),(208,968374537145376906),(210,98967590600846),(216,132506654687401),(223,1085494516138827890),(226,127005942538418),(249,127008761233591),(264,132506923147430),(277,127005002817671),(286,106664238858374),(287,106664775729286),(297,127006546411689),(335,1040432130713272454),(552,98968060395688),(572,1040449172807958662),(587,12953460881),(645,8671010166018608849031),(699,1085494518957351078),(754,129208120270962),(757,15705333875),(799,1080969474289664033),(827,134154512908402),(831,9731956871),(910,3547423),(944,3547457),(1022,436899747496976413),(1041,1085473073916936225),(1117,916151799441142539984130727986),(1286,106664641511558),(1316,3383643),(1372,1135035759427330109),(1380,1135030266030686301),(1430,1080969475833340048),(1482,1085494518957400233),(1626,711653962940539014),(1638,1040455773099180166),(1734,124806650757288),(1780,1008893188151312417),(1785,1135036313881682090),(1831,981871590655615111),(1855,1008893188419747873),(1937,12766200861172756529178)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576960 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x30a014c0a10201 0x32c015802d8cb2 0x60c01480b90063 0x740018019023a) (w 0x5fa01bc001001a 0xdc054809302c6 0x21aa01fc003003a 0x1c7402688670132)) (q (w 0xc2c45d87c70ec2 0x363406a80150076 0x32c10881030a16 0x37c05c8e4f00e2) (w 0x2a42f086cd007e 0x6c40018153006e 0xfe000800d003a 0xa023c6cd0039))) (q (q (w 0x27a024c00d023a 0x23d449589b71572 0x40c04188f48097 0x2e4065892b0112) (w 0x21ec02580330052 0x12417180c70306 0x7401f8037008e 0x3400181530002)) (q (w 0xde047808c803b 0x39fc049801f00e9 0x125c19c86dd1bd2 0x21c009840b0076) (w 0x94c02180f51b1a 0x4e0e780010da2 0x7c59680230139 0x2a408e810b0176)))) (q (q (q (w 0x400d8033001e 0xc009863f0026 0x3e4d9801d001a 0x1b6c41181830239) (w 0x34001801d001e 0x1fc228803a801f 0x412980e70086 0x7600780068027)) (q (w 0x42f28df30239 0x1d5c5248f22803f 0x2f406b892b07f2 0x19dc1dd84db0052) (w 0x69400880650076 0xb8c0c18041196a 0x6c400981530092 0x74366801f0db2))) (q (q (w 0xc006800f0002 0x2e4018811c8023 0xdc00440238002 0x1b3400f80230022) (w 0x3c009801d0db2 0x2ac001c003001a 0xbc0d08ccc8013 0x181c0f9807901d2)) (q (w 0x11402985eb172a 0xc00480cf002e 0x21c2bb400d8002 0x3140698041038a) (w 0xc00480cf001a 0xb409a400d8002 0x3bc029829f01b2 0x1440df806100ee))))) (q (q (q (q (w 0x33c00486cd001a 0x2832001c0010006 0x264d980a300d6 0x27411e86d707dd) (w 0x36365801b0032 0x360068019047d 0x846c682c30239 0x436580f5013a)) (q (w 0x26cc001805f0012 0x25e43fe8988801f 0x1b5402b8ac910fa 0x34007806f0d96) (w 0x2602f80030012 0xc2459682c30139 0x19fc01580630dae 0x2405c80cb018a))) (q (q (w 0x1c000800300be 0xa004c0030da6 0x8f2001c00901a2 0x9c00080450456) (w 0x11400540098006 0xe4004806d0072 0x26000800300da 0x1140124007800e)) (q (w 0x3aa005c0070002 0x1b34053800b0456 0x2436980010006 0x1b6401e400b800e) (w 0x25400a800d80ae 0x2c03680d50486 0x1b3436986db000a 0x1c00180010012)))) (q (q (w 0x2c01a800c8017 0x1b3436986db000a 0x406a80070012 0x11e2002c00300da) (w 0x1406780fb01e6 0x6000800300da 0x8949012e 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h39 h55 h59 h73 h95 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u56 := (R u63 (R u55 (R u39 Z2814 39) 55) 63)
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have good : Claims4 f s2576960 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3907,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z808,(R u128 Z1647 128),Z2630⟩,⟨⟨Z288,Z3979,Z288,Z288⟩,(R u82 Z1007 82),Z1898,Z2969⟩,⟨⟨Z530,Z4051,Z530,Z530⟩,Z1225,(R u34 Z2126 34),Z3432⟩,⟨⟨(R Z667 u73 73),Z4133,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1414,(R (R Z2323 u111 111) u125 125),Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3925,(R u65 Z116 65),(R u65 Z116 65)⟩,Z829,(R u34 Z1723 34),Z2732⟩,⟨⟨(R Z348 u103 103),Z3998,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1065,(R u98 Z1938 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z564 u73 73),Z4069,(R Z564 u73 73),(R Z564 u73 73)⟩,(R Z1285 u73 73),Z2166,Z3489⟩,⟨⟨Z715,Z4149,Z715,Z715⟩,(R (R Z1469 u31 31) u61 61),Z2357,Z3763⟩⟩,⟨⟨⟨Z176,(R Z3943 u23 23),Z176,Z176⟩,(R u82 Z906 82),Z1782,Z2787⟩,⟨⟨Z401,(R Z4017 u23 23),Z401,Z401⟩,(R u82 Z1109 82),(R u39 Z2013 39),(R u128 Z3215 128)⟩,⟨⟨Z607,Z4090,Z607,Z607⟩,(R u82 Z1329 82),Z2224,Z3574⟩,⟨⟨Z761,Z4165,Z761,Z761⟩,Z1503,Z2381,Z3835⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3960,(R u65 Z231 65),(R u65 Z231 65)⟩,Z961,(R u98 Z1828 98),Z2922⟩,⟨⟨(R Z484 u2 2),Z4034,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1181 u95 95) u119 119),Z2076,Z3317⟩,⟨⟨Z632,Z4117,Z632,Z632⟩,(R (R Z1390 u95 95) u123 123),Z2255,Z3619⟩,⟨Z786,Z1538,Z2488,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3912 u51 51),(R u65 Z29 65),(R u65 Z29 65)⟩,Z812,(R u128 Z1652 128),(R Z2643 u119 119)⟩,⟨⟨Z300,Z3983,Z300,Z300⟩,(R u82 Z1012 82),(R Z1904 u103 103),Z2990⟩,⟨⟨Z544,Z4056,Z544,Z544⟩,Z1234,(R u34 Z2135 34),Z3445⟩,⟨⟨Z694,(R Z4137 u56 56),Z694,Z694⟩,Z1425,Z2329,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3930,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1732 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z377,(R Z4005 u51 51),Z377,Z377⟩,Z1075,(R u98 Z1948 98),(R u128 Z3108 128)⟩,⟨⟨Z584,(R Z4073 u51 51),Z584,Z584⟩,(R u18 Z1290 18),(R (R Z2193 u47 47) u59 59),Z3496⟩,⟨⟨Z720,(R (R Z4153 u51 51) u53 53),Z720,Z720⟩,(R (R Z1473 u31 31) u61 61),Z2363,Z3773⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3947,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z912 82),Z1799,Z2801⟩,⟨⟨Z405,(R Z4021 u23 23),Z405,Z405⟩,(R u82 Z1119 82),Z2053,(R Z3228 u125 125)⟩,⟨⟨Z613,(R Z4094 u53 53),Z613,Z613⟩,Z1337,Z2230,Z3589⟩,⟨(R (R Z774 u95 95) u111 111),Z1513,Z2453,Z3848⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3965,(R u65 Z238 65),(R u65 Z238 65)⟩,Z967,(R u98 Z1838 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4039,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R Z1205 u23 23) u56 56),Z2089,Z3327⟩,⟨⟨Z646,Z4121,Z646,Z646⟩,Z1395,Z2259,Z3635⟩,⟨Z790,Z1546,Z2538,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3916,(R u1 Z89 1),(R u1 Z89 1)⟩,Z817,(R u34 (R u1 Z1666 1) 34),(R (R Z2670 u51 51) u56 56)⟩,⟨⟨(R u39 Z318 39),Z3987,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1051,(R u34 Z1918 34),Z2998⟩,⟨⟨Z548,(R Z4060 u53 53),Z548,Z548⟩,Z1256,(R u98 Z2151 98),Z3458⟩,⟨⟨Z702,(R Z4141 u51 51),Z702,Z702⟩,Z1429,Z2333,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3935 u53 53),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),(R Z2751 u125 125)⟩,⟨⟨Z385,(R Z4009 u56 56),Z385,Z385⟩,(R u18 Z1083 18),(R u55 (R u39 Z1961 39) 55),(R Z3121 u123 123)⟩,⟨⟨Z593,Z4077,Z593,Z593⟩,(R u18 Z1303 18),Z2200,Z3524⟩,⟨⟨Z724,(R Z4157 u51 51),Z724,Z724⟩,Z1490,Z2370,Z3799⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3952,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z940 u23 23) u51 51),(R u34 Z1810 34),Z2898⟩,⟨⟨(R u1 Z415 1),(R Z4026 u23 23),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1156,(R Z2058 u103 103),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z617,Z4098,Z617,Z617⟩,(R (R Z1366 u31 31) u59 59),Z2239,Z3595⟩,⟨Z778,Z1528,(R (R Z2460 u47 47) u64 64),Z3860⟩⟩,⟨⟨⟨Z251,Z3970,Z251,Z251⟩,(R u18 Z983 18),Z1850,Z2958⟩,⟨⟨Z518,Z4043,Z518,Z518⟩,Z1213,Z2102,Z3339⟩,⟨⟨Z653,Z4125,Z653,Z653⟩,Z1401,Z2275,Z3672⟩,⟨Z794,Z1606,(R u34 (R u18 Z2560 18) 34),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3921,(R u1 Z100 1),(R u1 Z100 1)⟩,Z824,(R u98 (R u65 Z1692 65) 98),Z2681⟩,⟨⟨Z332,Z3992,Z332,Z332⟩,Z1058,Z1929,Z3015⟩,⟨⟨Z558,Z4064,Z558,Z558⟩,Z1265,(R u98 Z2158 98),Z3464⟩,⟨⟨Z711,(R Z4145 u56 56),Z711,Z711⟩,Z1439,Z2343,Z3758⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3939,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 (R Z900 u2 2) 18),(R u39 Z1751 39),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z396,Z4013,Z396,Z396⟩,(R u18 Z1094 18),(R u55 (R u39 Z1974 39) 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z600,Z4083,Z600,Z600⟩,(R u82 Z1322 82),(R (R Z2219 u111 111) u123 123),Z3559⟩,⟨⟨(R (R Z749 u31 31) u47 47),(R Z4161 u53 53),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R (R Z1499 u95 95) u125 125),Z2376,Z3817⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3956 u53 53),(R u65 Z221 65),(R u65 Z221 65)⟩,Z951,(R u34 Z1814 34),(R u128 Z2903 128)⟩,⟨⟨(R u1 Z423 1),(R (R Z4030 u23 23) u56 56),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1177 u95 95) u119 119),(R Z2062 u103 103),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z622,Z4102,Z622,Z622⟩,Z1375,Z2250,Z3615⟩,⟨Z782,Z1533,(R u128 Z2477 128),Z3866⟩⟩,⟨⟨⟨Z276,(R Z3975 u51 51),Z276,Z276⟩,(R u82 Z997 82),(R u39 Z1867 39),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z524,Z4047,Z524,Z524⟩,Z1217,Z2117,Z3395⟩,⟨⟨Z660,(R Z4129 u56 56),Z660,Z660⟩,Z1407,(R (R Z2300 u47 47) u61 61),Z3697⟩,⟨Z804,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3908,(R u65 Z24 65),(R u65 Z24 65)⟩,Z809,(R u128 Z1648 128),Z2636⟩,⟨⟨Z293,Z3980,Z293,Z293⟩,(R u82 Z1008 82),(R Z1899 u103 103),Z2977⟩,⟨⟨Z531,Z4052,Z531,Z531⟩,Z1227,(R u34 Z2128 34),Z3434⟩,⟨⟨(R Z669 u73 73),Z4134,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1421,(R (R Z2325 u111 111) u125 125),Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3926,(R u65 Z117 65),(R u65 Z117 65)⟩,Z830,(R u34 (R Z1729 u2 2) 34),Z2733⟩,⟨⟨(R Z349 u103 103),Z3999,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1069,(R u98 Z1942 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z565,Z4070,Z565,Z565⟩,(R Z1286 u73 73),Z2170,Z3491⟩,⟨⟨Z716,Z4150,Z716,Z716⟩,(R (R Z1470 u31 31) u61 61),Z2358,Z3764⟩⟩,⟨⟨⟨Z184,Z3944,Z184,Z184⟩,(R u82 Z907 82),Z1792,Z2788⟩,⟨⟨Z402,(R Z4018 u23 23),Z402,Z402⟩,(R u82 Z1113 82),(R u39 Z2016 39),(R u128 Z3216 128)⟩,⟨⟨Z609,(R Z4091 u51 51),Z609,Z609⟩,(R u82 Z1331 82),Z2226,Z3575⟩,⟨⟨(R Z771 u95 95),Z4166,(R Z771 u95 95),(R Z771 u95 95)⟩,Z1504,Z2435,Z3837⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3962,(R u65 Z232 65),(R u65 Z232 65)⟩,Z962,(R u98 Z1829 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z497,Z4035,Z497,Z497⟩,Z1182,Z2077,Z3318⟩,⟨⟨Z633,(R Z4118 u51 51),Z633,Z633⟩,(R (R Z1392 u95 95) u123 123),Z2256,Z3620⟩,⟨Z787,Z1540,(R (R Z2511 u51 51) u53 53),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3913 u53 53),(R u65 Z30 65),(R u65 Z30 65)⟩,Z814,(R Z1653 u95 95),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z305,Z3984,Z305,Z305⟩,Z1021,Z1905,Z2994⟩,⟨⟨Z545,Z4057,Z545,Z545⟩,Z1235,(R u34 Z2137 34),Z3451⟩,⟨⟨Z695,Z4138,Z695,Z695⟩,Z1426,Z2330,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z378,(R Z4006 u51 51),Z378,Z378⟩,Z1076,(R u98 Z1949 98),(R u128 Z3114 128)⟩,⟨⟨Z587,(R Z4074 u53 53),Z587,Z587⟩,(R u18 Z1297 18),(R (R Z2195 u47 47) u59 59),Z3498⟩,⟨⟨Z721,(R (R Z4154 u51 51) u56 56),Z721,Z721⟩,Z1478,Z2364,Z3774⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3948,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z914 82),(R u34 Z1800 34),Z2804⟩,⟨⟨(R u1 Z408 1),(R Z4023 u23 23),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1120 82),Z2055,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z614,(R Z4095 u56 56),Z614,Z614⟩,Z1341,Z2231,Z3591⟩,⟨(R (R Z775 u95 95) u111 111),Z1515,(R (R Z2456 u47 47) u64 64),Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3966,(R u65 Z239 65),(R u65 Z239 65)⟩,Z970,(R u98 Z1839 98),Z2946⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4040,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1210,Z2091,Z3328⟩,⟨⟨Z647,Z4122,Z647,Z647⟩,Z1398,Z2262,Z3637⟩,⟨Z791,Z1547,Z2539,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3917,(R u1 Z90 1),(R u1 Z90 1)⟩,Z818,(R u34 (R u1 Z1668 1) 34),Z2678⟩,⟨⟨Z328,Z3988,Z328,Z328⟩,Z1052,(R u34 Z1922 34),Z3001⟩,⟨⟨Z555,(R Z4061 u56 56),Z555,Z555⟩,Z1259,(R u98 Z2152 98),Z3460⟩,⟨⟨Z703,(R Z4142 u51 51),Z703,Z703⟩,Z1430,Z2337,Z3741⟩⟩,⟨⟨⟨Z139,(R Z3936 u56 56),Z139,Z139⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z386,(R Z4010 u56 56),Z386,Z386⟩,(R u18 Z1088 18),(R u55 (R u39 Z1964 39) 55),Z3177⟩,⟨⟨Z594,Z4078,Z594,Z594⟩,(R u18 Z1308 18),Z2205,Z3546⟩,⟨⟨Z735,(R (R Z4158 u53 53) u56 56),Z735,Z735⟩,(R (R Z1495 u95 95) u125 125),Z2371,Z3800⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3953,(R u1 Z205 1),(R u1 Z205 1)⟩,Z948,(R u34 Z1811 34),(R u128 Z2899 128)⟩,⟨⟨(R u1 Z417 1),(R Z4027 u23 23),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1161,(R Z2059 u103 103),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z618,Z4099,Z618,Z618⟩,(R (R Z1367 u31 31) u59 59),Z2240,Z3596⟩,⟨Z779,Z1529,(R Z2461 u64 64),Z3861⟩⟩,⟨⟨⟨Z261,Z3971,Z261,Z261⟩,(R u18 Z984 18),Z1852,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z519,(R Z4044 u51 51),Z519,Z519⟩,Z1214,(R Z2112 u73 73),Z3341⟩,⟨⟨Z654,Z4126,Z654,Z654⟩,Z1403,Z2276,Z3680⟩,⟨Z795,Z1617,(R u34 (R u18 Z2561 18) 34),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3922 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,Z826,(R u98 (R u65 Z1694 65) 98),Z2682⟩,⟨⟨Z334,Z3995,Z334,Z334⟩,Z1059,(R u98 Z1932 98),Z3017⟩,⟨⟨(R Z559 u73 73),Z4065,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1268,(R u98 Z2160 98),Z3465⟩,⟨⟨Z712,(R Z4146 u56 56),Z712,Z712⟩,Z1442,Z2345,Z3759⟩⟩,⟨⟨⟨Z172,Z3940,Z172,Z172⟩,(R u82 Z901 82),(R u39 Z1753 39),Z2781⟩,⟨⟨Z398,Z4014,Z398,Z398⟩,(R u18 Z1095 18),(R u55 (R u39 Z1977 39) 55),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z601,Z4084,Z601,Z601⟩,(R u82 Z1323 82),(R (R Z2221 u111 111) u123 123),Z3560⟩,⟨⟨(R (R Z750 u31 31) u47 47),(R Z4162 u56 56),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1500,Z2378,Z3823⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3957 u56 56),(R u65 Z225 65),(R u65 Z225 65)⟩,Z952,(R u34 Z1815 34),(R u128 Z2905 128)⟩,⟨⟨(R u1 Z424 1),(R Z4031 u23 23),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1178 u119 119),Z2064,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z628,Z4114,Z628,Z628⟩,Z1381,Z2252,Z3616⟩,⟨Z783,Z1534,(R u128 Z2478 128),Z3868⟩⟩,⟨⟨⟨Z281,(R Z3976 u53 53),Z281,Z281⟩,(R u82 Z998 82),Z1886,Z2965⟩,⟨⟨Z525,Z4048,Z525,Z525⟩,Z1218,(R u34 Z2119 34),Z3399⟩,⟨⟨Z664,Z4130,Z664,Z664⟩,Z1411,(R (R Z2302 u47 47) u61 61),Z3703⟩,⟨Z805,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,Z810,(R u128 Z1650 128),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R Z294 u66 66),(R Z3981 u23 23),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1009 82),(R Z1900 u103 103),Z2978⟩,⟨⟨Z532,Z4054,Z532,Z532⟩,Z1228,(R u34 Z2131 34),Z3437⟩,⟨⟨(R Z670 u73 73),(R Z4135 u51 51),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1423,(R (R Z2326 u111 111) u125 125),Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3927,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1730 98),Z2736⟩,⟨⟨(R Z352 u103 103),Z4000,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1070,(R u98 Z1943 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z574,Z4071,Z574,Z574⟩,(R Z1287 u73 73),Z2174,Z3493⟩,⟨⟨Z718,Z4151,Z718,Z718⟩,(R (R Z1471 u31 31) u61 61),Z2359,Z3765⟩⟩,⟨⟨⟨Z185,Z3945,Z185,Z185⟩,(R u82 Z909 82),(R Z1794 u103 103),Z2789⟩,⟨⟨Z403,(R Z4019 u23 23),Z403,Z403⟩,(R u82 Z1114 82),(R u39 Z2020 39),(R u128 Z3217 128)⟩,⟨⟨Z611,(R Z4092 u51 51),Z611,Z611⟩,(R u82 Z1332 82),Z2228,Z3578⟩,⟨⟨(R Z772 u111 111),Z4167,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1509,Z2448,Z3840⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3963 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,Z963,(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z498,Z4036,Z498,Z498⟩,Z1196,Z2083,Z3321⟩,⟨⟨Z634,(R Z4119 u53 53),Z634,Z634⟩,(R (R Z1393 u95 95) u123 123),Z2257,Z3632⟩,⟨Z788,Z1542,Z2525,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z3914 u56 56),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,Z815,Z1659,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u39 Z309 39),Z3985,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1023,(R u34 Z1916 34),Z2995⟩,⟨⟨Z546,Z4058,Z546,Z546⟩,Z1248,(R u98 Z2145 98),Z3452⟩,⟨⟨Z700,Z4139,Z700,Z700⟩,Z1427,Z2331,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3933,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),(R Z2749 u119 119)⟩,⟨⟨Z379,(R Z4007 u53 53),Z379,Z379⟩,(R u18 Z1077 18),(R u98 Z1950 98),(R u128 Z3115 128)⟩,⟨⟨Z588,(R Z4075 u56 56),Z588,Z588⟩,(R u18 Z1299 18),(R (R Z2196 u47 47) u59 59),Z3505⟩,⟨⟨Z722,(R Z4155 u51 51),Z722,Z722⟩,Z1479,Z2365,Z3794⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3950,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1802 34),Z2805⟩,⟨⟨(R u1 Z411 1),(R Z4024 u23 23),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1121 82),Z2056,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z615,(R Z4096 u56 56),Z615,Z615⟩,(R (R Z1363 u31 31) u59 59),Z2233,Z3593⟩,⟨(R (R Z776 u95 95) u111 111),Z1516,(R (R Z2458 u47 47) u64 64),Z3858⟩⟩,⟨⟨⟨Z244,Z3967,Z244,Z244⟩,(R u18 Z971 18),(R u98 Z1840 98),Z2947⟩,⟨⟨Z512,Z4041,Z512,Z512⟩,Z1211,Z2093,Z3333⟩,⟨⟨Z648,Z4123,Z648,Z648⟩,Z1399,Z2267,Z3639⟩,⟨Z792,Z1548,(R u34 (R u18 Z2551 18) 34),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3918,(R u1 Z91 1),(R u1 Z91 1)⟩,Z820,(R u34 (R u1 Z1669 1) 34),Z2679⟩,⟨⟨Z329,Z3990,Z329,Z329⟩,Z1053,(R u34 Z1923 34),Z3007⟩,⟨⟨Z556,Z4062,Z556,Z556⟩,Z1260,(R u98 Z2154 98),Z3462⟩,⟨⟨Z704,(R Z4143 u53 53),Z704,Z704⟩,Z1432,Z2339,Z3745⟩⟩,⟨⟨⟨Z158,Z3937,Z158,Z158⟩,(R u18 Z886 18),(R u98 (R Z1745 u66 66) 98),Z2753⟩,⟨⟨Z391,Z4011,Z391,Z391⟩,(R u18 Z1089 18),(R u55 (R u39 Z1968 39) 55),Z3196⟩,⟨⟨Z595,Z4081,Z595,Z595⟩,(R u82 Z1316 82),Z2211,Z3547⟩,⟨⟨(R (R Z747 u31 31) u47 47),(R Z4159 u53 53),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R (R Z1496 u95 95) u125 125),Z2374,Z3813⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3954,(R u1 Z211 1),(R u1 Z211 1)⟩,Z949,(R u34 Z1812 34),(R u128 Z2900 128)⟩,⟨⟨(R u1 Z420 1),(R (R Z4028 u23 23) u51 51),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1167,(R Z2060 u103 103),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z620,Z4100,Z620,Z620⟩,Z1369,Z2242,Z3613⟩,⟨Z780,Z1530,(R u128 Z2473 128),Z3863⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3972,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z985 18),(R u39 Z1854 39),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z520,(R Z4045 u53 53),Z520,Z520⟩,Z1215,(R Z2114 u73 73),Z3352⟩,⟨⟨Z658,(R Z4127 u51 51),Z658,Z658⟩,Z1404,(R (R Z2297 u47 47) u61 61),Z3684⟩,⟨Z796,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),(R Z3900 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3923,(R u1 Z104 1),(R u1 Z104 1)⟩,Z827,(R u98 (R u65 Z1695 65) 98),Z2696⟩,⟨⟨Z340,Z3996,Z340,Z340⟩,Z1063,(R u98 Z1936 98),Z3071⟩,⟨⟨(R Z560 u73 73),Z4066,(R Z560 u73 73),(R Z560 u73 73)⟩,Z1274,(R u98 Z2161 98),Z3467⟩,⟨⟨Z713,Z4147,Z713,Z713⟩,Z1446,Z2351,Z3760⟩⟩,⟨⟨⟨Z173,Z3941,Z173,Z173⟩,(R u82 Z902 82),Z1780,Z2782⟩,⟨⟨Z399,Z4015,Z399,Z399⟩,(R u82 Z1103 82),(R (R u39 Z1980 39) u47 47),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z605,Z4085,Z605,Z605⟩,(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3561⟩,⟨⟨Z751,(R Z4163 u56 56),Z751,Z751⟩,Z1501,Z2379,Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3958,(R u65 Z226 65),(R u65 Z226 65)⟩,Z953,(R u98 Z1826 98),(R Z2908 u119 119)⟩,⟨⟨(R u1 Z426 1),(R Z4032 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1179 u95 95) u119 119),Z2065,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z630,Z4115,Z630,Z630⟩,(R Z1388 u95 95),Z2253,Z3617⟩,⟨Z784,Z1535,(R u128 Z2480 128),Z3873⟩⟩,⟨⟨⟨Z282,(R Z3977 u56 56),Z282,Z282⟩,(R u82 Z999 82),Z1887,Z2966⟩,⟨⟨Z528,Z4049,Z528,Z528⟩,Z1222,(R u34 Z2122 34),Z3412⟩,⟨⟨(R Z665 u73 73),Z4131,(R Z665 u73 73),(R Z665 u73 73)⟩,Z1412,Z2307,Z3704⟩,⟨Z806,(R Z1632 u64 64),Z2623,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,Z811,(R u128 Z1651 128),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R Z296 u66 66),(R Z3982 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1011 82),(R Z1901 u103 103),Z2989⟩,⟨⟨Z543,Z4055,Z543,Z543⟩,Z1230,(R u34 Z2132 34),Z3439⟩,⟨⟨Z671,(R Z4136 u53 53),Z671,Z671⟩,Z1424,(R (R Z2328 u111 111) u125 125),Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3929,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1731 98),Z2745⟩,⟨⟨Z353,Z4004,Z353,Z353⟩,Z1074,(R u98 Z1944 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z581,Z4072,Z581,Z581⟩,Z1288,(R (R Z2191 u47 47) u59 59),Z3495⟩,⟨⟨Z719,Z4152,Z719,Z719⟩,(R Z1472 u61 61),Z2362,Z3769⟩⟩,⟨⟨⟨Z187,Z3946,Z187,Z187⟩,(R u82 Z910 82),(R Z1795 u103 103),Z2800⟩,⟨⟨Z404,(R Z4020 u23 23),Z404,Z404⟩,(R u82 Z1115 82),Z2052,(R u128 Z3218 128)⟩,⟨⟨Z612,(R Z4093 u53 53),Z612,Z612⟩,(R u82 Z1334 82),Z2229,Z3579⟩,⟨(R (R Z773 u95 95) u111 111),Z1510,Z2450,Z3841⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3964,(R u65 Z237 65),(R u65 Z237 65)⟩,Z964,(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z504,Z4037,Z504,Z504⟩,Z1199,Z2086,Z3325⟩,⟨⟨Z643,(R Z4120 u56 56),Z643,Z643⟩,Z1394,Z2258,Z3633⟩,⟨Z789,Z1545,Z2537,Z3879⟩⟩⟩,⟨⟨⟨⟨Z88,Z3915,Z88,Z88⟩,Z816,(R u34 (R u1 Z1663 1) 34),Z2647⟩,⟨⟨(R u39 Z315 39),Z3986,(R u39 Z315 39),(R u39 Z315 39)⟩,(R (R Z1046 u23 23) u53 53),(R u34 Z1917 34),Z2997⟩,⟨⟨Z547,(R Z4059 u51 51),Z547,Z547⟩,Z1251,(R u98 Z2148 98),Z3456⟩,⟨⟨Z701,Z4140,Z701,Z701⟩,Z1428,Z2332,Z3737⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3934 u51 51),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1737 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z380,(R Z4008 u53 53),Z380,Z380⟩,(R u18 Z1082 18),Z1955,Z3117⟩,⟨⟨Z590,Z4076,Z590,Z590⟩,(R u18 Z1302 18),Z2198,Z3521⟩,⟨⟨Z723,(R Z4156 u51 51),Z723,Z723⟩,Z1481,Z2368,Z3795⟩⟩,⟨⟨⟨Z194,Z3951,Z194,Z194⟩,Z917,(R u34 Z1803 34),(R u128 Z2896 128)⟩,⟨⟨(R u1 Z414 1),(R Z4025 u23 23),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1126,Z2057,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z616,Z4097,Z616,Z616⟩,(R (R Z1364 u31 31) u59 59),Z2235,Z3594⟩,⟨Z777,Z1527,(R (R Z2459 u47 47) u64 64),Z3859⟩⟩,⟨⟨⟨Z249,Z3968,Z249,Z249⟩,(R u18 Z981 18),(R u98 Z1841 98),Z2948⟩,⟨⟨Z513,Z4042,Z513,Z513⟩,Z1212,Z2096,Z3337⟩,⟨⟨Z652,Z4124,Z652,Z652⟩,Z1400,Z2270,Z3641⟩,⟨Z793,Z1552,(R u34 (R u18 Z2557 18) 34),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3919,(R u1 Z99 1),(R u1 Z99 1)⟩,Z821,(R u98 (R u65 Z1689 65) 98),Z2680⟩,⟨⟨Z331,Z3991,Z331,Z331⟩,Z1057,(R u34 Z1924 34),Z3012⟩,⟨⟨Z557,Z4063,Z557,Z557⟩,Z1262,(R u98 Z2157 98),Z3463⟩,⟨⟨Z707,(R Z4144 u53 53),Z707,Z707⟩,Z1437,Z2341,Z3756⟩⟩,⟨⟨⟨Z159,Z3938,Z159,Z159⟩,(R u18 Z890 18),Z1746,Z2773⟩,⟨⟨Z395,Z4012,Z395,Z395⟩,(R u18 Z1093 18),(R u55 (R u39 Z1970 39) 55),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z599,Z4082,Z599,Z599⟩,(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3553⟩,⟨⟨(R (R Z748 u31 31) u47 47),(R Z4160 u53 53),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R (R Z1497 u95 95) u125 125),Z2375,Z3816⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3955 u51 51),(R u1 Z212 1),(R u1 Z212 1)⟩,Z950,(R u34 Z1813 34),(R u128 Z2902 128)⟩,⟨⟨(R u1 Z421 1),(R (R Z4029 u23 23) u53 53),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1176 u95 95),(R Z2061 u103 103),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z621,Z4101,Z621,Z621⟩,Z1370,Z2243,Z3614⟩,⟨Z781,Z1532,(R u128 Z2475 128),Z3864⟩⟩,⟨⟨⟨Z275,Z3974,Z275,Z275⟩,(R u18 Z986 18),Z1861,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z522,(R Z4046 u56 56),Z522,Z522⟩,Z1216,(R Z2115 u73 73),Z3372⟩,⟨⟨Z659,(R Z4128 u53 53),Z659,Z659⟩,Z1406,(R (R Z2299 u47 47) u61 61),Z3688⟩,⟨Z797,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3924,(R u65 Z115 65),(R u65 Z115 65)⟩,Z828,(R u34 Z1719 34),Z2699⟩,⟨⟨Z343,Z3997,Z343,Z343⟩,Z1064,(R u98 Z1937 98),Z3087⟩,⟨⟨(R Z562 u73 73),Z4068,(R Z562 u73 73),(R Z562 u73 73)⟩,(R Z1282 u73 73),(R u98 Z2163 98),Z3488⟩,⟨⟨Z714,Z4148,Z714,Z714⟩,Z1447,Z2356,Z3762⟩⟩,⟨⟨⟨Z174,Z3942,Z174,Z174⟩,(R u82 Z903 82),Z1781,Z2783⟩,⟨⟨Z400,Z4016,Z400,Z400⟩,(R u82 Z1107 82),Z2011,(R u128 Z3214 128)⟩,⟨⟨Z606,Z4086,Z606,Z606⟩,(R u82 Z1328 82),Z2223,Z3572⟩,⟨⟨Z752,(R Z4164 u56 56),Z752,Z752⟩,Z1502,Z2380,Z3833⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3959,(R u65 Z227 65),(R u65 Z227 65)⟩,Z960,(R u98 Z1827 98),Z2912⟩,⟨⟨(R Z483 u2 2),(R Z4033 u23 23),(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1180 u95 95) u119 119),Z2067,(R u128 Z3316 128)⟩,⟨⟨Z631,Z4116,Z631,Z631⟩,(R (R Z1389 u95 95) u123 123),Z2254,Z3618⟩,⟨Z785,Z1536,(R Z2483 u111 111),Z3874⟩⟩,⟨⟨⟨Z287,Z3978,Z287,Z287⟩,(R u82 Z1000 82),Z1888,Z2968⟩,⟨⟨Z529,Z4050,Z529,Z529⟩,Z1224,(R u34 Z2125 34),Z3417⟩,⟨⟨(R Z666 u73 73),Z4132,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1413,Z2309,Z3706⟩,⟨Z807,(R u128 Z1645 128),Z2624,Z3905⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
