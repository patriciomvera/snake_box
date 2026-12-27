import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2546360 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16443220149) (lf 136905372803273) (lf 141838208024582)) (node (lf 3422740499) (lf 106115490054304) (lf 1693419988130267192) (lf 3422740499)) (node (lf 53328528793629) (lf 53331750412305) (lf 3359063) (lf 53328528793629)) (node (lf 4094009387) (lf 136904298930389) (lf 105563719991326) (lf 4094009387))) (node (node (lf 92918464454791) (lf 66524816023605) (lf 130857723052202) (lf 92918464454791)) (node (lf 100615985488007) (lf 127007486173319) (lf 1949918) (lf 100615985488007)) (node (lf 123708011454609) (lf 8265082710607389065360) (lf 3244397) (lf 123708011454609)) (node (lf 1360112928808026126) (lf 15101305045) (lf 136351656640566) (lf 1360112928808026126))) (node (node (lf 95118293082253) (lf 12617924778) (lf 16175194287) (lf 95118293082253)) (node (lf 1286173) (lf 15638012041) (lf 3227941) (lf 1286173)) (node (lf 127005338443943) (lf 16443482325) (lf 3383707) (lf 127005338443943)) (node (lf 132503030849709) (lf 1585320401323098192) (lf 131956831289446) (lf 132503030849709))) (node (node (lf 113809185431687) (lf 1548445) (lf 16443531443) (lf 113809185431687)) (node (lf 1288047087694594062) (lf 14832738445) (lf 3277117) (lf 1288047087694594062)) (node (lf 11879653513) (lf 999917878962176198) (lf 1572928) (lf 11879653513)) (node (lf 12282405043) (lf 1612345848116297798) (lf 12282405043) (lf 12282405043)))) (node (node (node (lf 9799024774) (lf 1396146674501730326) (lf 1117024664621465768) (lf 9799024774)) (node (lf 12013723795) (lf 1679561) (lf 136905574121656) (lf 12013723795)) (node (lf 35736342732817) (lf 132505178595529) (lf 3318163) (lf 35736342732817)) (node (lf 12684992683) (lf 1117015867454554312) (lf 126454441230366) (lf 12684992683))) (node (node (lf 1812062219) (lf 136902151184567) (lf 200118431744044) (lf 1812062219)) (node (lf 819742003734659206) (lf 1035945575462789254) (lf 3350935) (lf 819742003734659206)) (node (lf 1008911880453079184) (lf 8855446076609772716176) (lf 3482023) (lf 1008911880453079184)) (node (lf 1071953480082833550) (lf 15101304989) (lf 126456722931776) (lf 1071953480082833550))) (node (node (lf 1171471) (lf 11946770586) (lf 16040911023) (lf 1171471)) (node (lf 121506572230797) (lf 13893214411) (lf 3195179) (lf 121506572230797)) (node (lf 100617059360903) (lf 47834326425623) (lf 95667175669776) (lf 100617059360903)) (node (lf 106114751766673) (lf 123710025212121) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 7600770206283894702214) (lf 12953559213) (lf 16376414386) (lf 7600770206283894702214)) (node (lf 88521357615247) (lf 1504246261309063182) (lf 3506497) (lf 88521357615247)) (node (lf 15637749897) (lf 999917328870719638) (lf 1884262) (lf 15637749897)) (node (lf 1499315) (lf 131407143526567) (lf 1499315) (lf 1499315)))) (node (node (node (lf 13355786375) (lf 101167352135846) (lf 16040960227) (lf 13355786375)) (node (lf 14161436819) (lf 1630279) (lf 16443613373) (lf 14161436819)) (node (lf 106113677910173) (lf 132506252353741) (lf 3490145) (lf 106113677910173)) (node (lf 15906250925) (lf 680011) (lf 105564793733166) (lf 15906250925))) (node (node (lf 10403045515) (lf 864792845495992488) (lf 1941709) (lf 10403045515)) (node (lf 87421711769747) (lf 7047159881) (lf 3547567) (lf 87421711769747)) (node (lf 1482921) (lf 14430134419) (lf 3252619) (lf 1482921)) (node (lf 35737416622121) (lf 15101321431) (lf 123159127523406) (lf 35737416622121))) (node (node (lf 43433863536651) (lf 1423171020843745308) (lf 1657386792259289136) (lf 43433863536651)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 3506479) (lf 8117288054694580748428)) (node (lf 1035923583082487942) (lf 1540278906820018198) (lf 123154966773776) (lf 1035923583082487942)) (node (lf 132504104607913) (lf 123709890896033) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 82209907429036952849072140) (lf 1581121) (lf 204517015191604) (lf 82209907429036952849072140)) (node (lf 720663361889681550) (lf 8781650092566125297862) (lf 3227973) (lf 720663361889681550)) (node (lf 11745468587) (lf 66526426882121) (lf 100066027552796) (lf 11745468587)) (node (lf 4094074931) (lf 1071983720075411622) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 11208417415) (lf 1515577) (lf 16040878251) (lf 11208417415)) (node (lf 47832447049751) (lf 113812943986823) (lf 16376496316) (lf 47832447049751)) (node (lf 123708011454623) (lf 123709085524113) (lf 3424615) (lf 123708011454623)) (node (lf 1433647) (lf 1810525) (lf 113261912113206) (lf 1433647))) (node (node (lf 13624369291) (lf 1116998273120764072) (lf 15906480301) (lf 13624369291)) (node (lf 10537361547) (lf 14564335817) (lf 3473695) (lf 10537361547)) (node (lf 30239724199943) (lf 14832804051) (lf 3473785) (lf 30239724199943)) (node (lf 35737416572945) (lf 14967038111) (lf 131955757547606) (lf 35737416572945))) (node (node (lf 87420906365067) (lf 1581245) (lf 1085498367919390896) (lf 87420906365067)) (node (lf 8117414157133615890572) (lf 13758980237) (lf 3359031) (lf 8117414157133615890572)) (node (lf 11879653543) (lf 122610110881943) (lf 1277980) (lf 11879653543)) (node (lf 8855301943827497320616) (lf 1013431976446263456) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 7674638247921714299016) (lf 1441187618913386528) (lf 2007253) (lf 7674638247921714299016)) (node (lf 999886538786652302) (lf 8781650092566125265038) (lf 3359055) (lf 999886538786652302)) (node (lf 1433771) (lf 136903762043093) (lf 126454307012636) (lf 1433771)) (node (lf 12685058227) (lf 13282160193960348811304) (lf 12685058227) (lf 12685058227))))) (node (node (node (node (lf 1138823) (lf 1499191) (lf 136905372803241) (lf 1138823)) (node (lf 3422773267) (lf 106115489988768) (lf 1693419988130136120) (lf 3422773267)) (node (lf 35736342749201) (lf 62127843434513) (lf 3424599) (lf 35736342749201)) (node (lf 7315234859) (lf 136904298930377) (lf 113260301500446) (lf 7315234859))) (node (node (lf 110512261111943) (lf 106115288719541) (lf 129757540335786) (lf 110512261111943)) (node (lf 118208171532423) (lf 127008023044231) (lf 3162371) (lf 118208171532423)) (node (lf 864779649745649808) (lf 8855378520966094717072) (lf 3375473) (lf 864779649745649808)) (node (lf 97318524510375) (lf 123709890928797) (lf 113262583201856) (lf 97318524510375))) (node (node (lf 112711552966797) (lf 12617924762) (lf 1958119) (lf 112711552966797)) (node (lf 103914654638235) (lf 8560262142083443769480) (lf 3260709) (lf 103914654638235)) (node (lf 100616656707719) (lf 14832803989) (lf 1179664) (lf 100616656707719)) (node (lf 106114751783081) (lf 1585320401323098144) (lf 136354877866086) (lf 106114751783081))) (node (node (lf 113810124955787) (lf 106115557138589) (lf 16443400371) (lf 113810124955787)) (node (lf 1288047087694561294) (lf 1695823) (lf 3375425) (lf 1288047087694561294)) (node (lf 15637815465) (lf 999917878962176150) (lf 1687630) (lf 15637815465)) (node (lf 12282405043) (lf 1612345848116297766) (lf 12282405043) (lf 12282405043)))) (node (node (node (lf 9597689991) (lf 1396146124410372118) (lf 1080992019110232232) (lf 9597689991)) (node (lf 14161207443) (lf 1745097) (lf 136905573990584) (lf 14161207443)) (node (lf 53328528777233) (lf 132506252353743) (lf 3375457) (lf 53328528777233)) (node (lf 11611234445) (lf 761939) (lf 131951999451166) (lf 11611234445))) (node (node (lf 9597722763) (lf 136901614297257) (lf 1974509) (lf 9597722763)) (node (lf 963857191810515078) (lf 1035945575865442438) (lf 3449251) (lf 963857191810515078)) (node (lf 1008911880453062800) (lf 1728595) (lf 3506545) (lf 1008911880453062800)) (node (lf 1071952929991475342) (lf 14832803997) (lf 131954281152576) (lf 1071952929991475342))) (node (node (lf 25840603766799) (lf 1548349) (lf 1657386792527921232) (lf 25840603766799)) (node (lf 121506840682637) (lf 13893197963) (lf 3359023) (lf 121506840682637)) (node (lf 127005338427527) (lf 1540279456911474758) (lf 100065222246416) (lf 127005338427527)) (node (lf 132504104607917) (lf 123710025212113) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 7600842271574581174410) (lf 12953559197) (lf 16376283314) (lf 7600842271574581174410)) (node (lf 88521357582479) (lf 1504246261309030414) (lf 3522881) (lf 88521357582479)) (node (lf 8560118009301034123400) (lf 1777753) (lf 1966192) (lf 8560118009301034123400)) (node (lf 12282388627) (lf 1071984270166999238) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 10134610055) (lf 101167352135830) (lf 16040960171) (lf 10134610055)) (node (lf 116560313360530) (lf 56630687948871) (lf 16443482301) (lf 116560313360530)) (node (lf 123705863954589) (lf 123709085556881) (lf 3514795) (lf 123705863954589)) (node (lf 15906349229) (lf 679963) (lf 123156980039726) (lf 15906349229))) (node (node (lf 11476787339) (lf 1116998273120780468) (lf 1941677) (lf 11476787339)) (node (lf 87421711769739) (lf 14027399367) (lf 3522833) (lf 87421711769739)) (node (lf 1482925) (lf 117661972979858) (lf 3375481) (lf 1482925)) (node (lf 35737416622097) (lf 15101321423) (lf 126457662455886) (lf 35737416622097))) (node (node (lf 43432789794823) (lf 12953559221) (lf 132507057856689) (lf 43432789794823)) (node (lf 8117414157133615939732) (lf 14027432139) (lf 3522863) (lf 8117414157133615939732)) (node (lf 3288670247) (lf 122610110882003) (lf 126453501706256) (lf 3288670247)) (node (lf 132503030800529) (lf 1013431976714764496) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 114910844559501) (lf 35738222010417) (lf 2040053) (lf 114910844559501)) (node (lf 999887088878043286) (lf 8191291231262545068174) (lf 3293509) (lf 999887088878043286)) (node (lf 11611234443) (lf 66526963769429) (lf 105563585773596) (lf 11611234443)) (node (lf 7852171315) (lf 1908841) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 13355901063) (lf 35737953558581) (lf 15235375275) (lf 13355901063)) (node (lf 100615985488019) (lf 127008023060679) (lf 16376365244) (lf 100615985488019)) (node (lf 106113677893777) (lf 132505178546321) (lf 3457383) (lf 106113677893777)) (node (lf 1360113478899417126) (lf 6510321749) (lf 123157516910646) (lf 1360113478899417126))) (node (node (lf 13624500363) (lf 12685041835) (lf 1974511) (lf 13624500363)) (node (lf 10671579283) (lf 15638077641) (lf 3490079) (lf 10671579283)) (node (lf 56628540203047) (lf 16443416787) (lf 3539321) (lf 56628540203047)) (node (lf 62126769446929) (lf 14966972575) (lf 126458870415456) (lf 62126769446929))) (node (node (lf 96216999387275) (lf 1548469) (lf 1085498367650955440) (lf 96216999387275)) (node (lf 1302559) (lf 14832771277) (lf 3424567) (lf 1302559)) (node (lf 12416524455) (lf 122609976631495) (lf 1294366) (lf 12416524455)) (node (lf 8855234388183685070992) (lf 1013430876934635680) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 7674638256168252850316) (lf 1441187618644951072) (lf 2007221) (lf 7674638256168252850316)) (node (lf 1318945) (lf 1712209) (lf 3457359) (lf 1318945)) (node (lf 11745452171) (lf 123709622509769) (lf 131951865233436) (lf 11745452171)) (node (lf 16443154611) (lf 132506789404873) (lf 16443154611) (lf 16443154611))))) (node (node (node (node (lf 1204359) (lf 1396146674501828646) (lf 132506789159081) (lf 1204359)) (node (lf 12013707411) (lf 106115221553312) (lf 1693419987324829752) (lf 12013707411)) (node (lf 53328528793617) (lf 62128917192721) (lf 3539287) (lf 53328528793617)) (node (lf 4094042157) (lf 1008925627905638600) (lf 117658348077086) (lf 4094042157))) (node (node (lf 110512261177481) (lf 136901614297269) (lf 130857051963562) (lf 110512261177481)) (node (lf 118209782210711) (lf 963883583378350214) (lf 3285391) (lf 118209782210711)) (node (lf 1008894837821505680) (lf 8855446076609906966672) (lf 3441009) (lf 1008894837821505680)) (node (lf 1071953480082866342) (lf 15101305037) (lf 117660629778496) (lf 1071953480082866342))) (node (node (lf 918828891648401546) (lf 12617859226) (lf 1958095) (lf 918828891648401546)) (node (lf 121506840682651) (lf 1663051) (lf 3309861) (lf 121506840682651)) (node (lf 127005875314855) (lf 16443416725) (lf 85771570872336) (lf 127005875314855)) (node (lf 97318524493969) (lf 1585320401323032608) (lf 136355548954736) (lf 97318524493969))) (node (node (lf 113810124955783) (lf 12953559221) (lf 15235440819) (lf 113810124955783)) (node (lf 1288046537603203086) (lf 44535523139655) (lf 3440961) (lf 1288046537603203086)) (node (lf 12416524425) (lf 972895731106496662) (lf 1753174) (lf 12416524425)) (node (lf 1482931) (lf 1612345848116068390) (lf 1482931) (lf 1482931)))) (node (node (node (lf 10134560903) (lf 101717107957927) (lf 1117020816129196200) (lf 10134560903)) (node (lf 12013756563) (lf 1745101) (lf 136904768684216) (lf 12013756563)) (node (lf 53330676293661) (lf 123709085573265) (lf 3440993) (lf 53330676293661)) (node (lf 15906218155) (lf 761931) (lf 136350046027806) (lf 15906218155))) (node (node (lf 10403029131) (lf 136902151184565) (lf 16175177933) (lf 10403029131)) (node (lf 1269787) (lf 1646665) (lf 3482023) (lf 1269787)) (node (lf 160532187676712) (lf 14430150867) (lf 3539313) (lf 160532187676712)) (node (lf 1450033) (lf 14832738461) (lf 136352327729216) (lf 1450033))) (node (node (lf 43432789811215) (lf 35738221977629) (lf 1657386792527921200) (lf 43432789811215)) (node (lf 121508719763613) (lf 113263389532298) (lf 3440943) (lf 121508719763613)) (node (lf 127005875298439) (lf 1540279456911474710) (lf 105562780467216) (lf 127005875298439)) (node (lf 132503030833297) (lf 123710025212065) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 7600842271574581174406) (lf 12685058205) (lf 15168323762) (lf 7600842271574581174406)) (node (lf 122606352326807) (lf 1504245711217672206) (lf 3547567) (lf 122606352326807)) (node (lf 1400875) (lf 66526426882133) (lf 2031736) (lf 1400875)) (node (lf 1466515) (lf 1071984270166999206) (lf 1466515) (lf 1466515)))) (node (node (node (lf 11208351879) (lf 101167352037526) (lf 15906660555) (lf 11208351879)) (node (lf 1237015) (lf 12027736550504451858438) (lf 15906611389) (lf 1237015)) (node (lf 106113677910161) (lf 132505178579089) (lf 3539297) (lf 106113677910161)) (node (lf 15906218125) (lf 614427) (lf 131953073193006) (lf 15906218125))) (node (node (lf 13624270987) (lf 1116994424628740264) (lf 16175177933) (lf 13624270987)) (node (lf 10671595675) (lf 14564270279) (lf 3359007) (lf 10671595675)) (node (lf 12081004712) (lf 6241853525) (lf 3424633) (lf 12081004712)) (node (lf 62126769446959) (lf 15101321375) (lf 131955220676686) (lf 62126769446959))) (node (node (lf 43433863536647) (lf 12953559213) (lf 1085498367919587536) (lf 43433863536647)) (node (lf 8117414157133615939724) (lf 14832738507) (lf 3277107) (lf 8117414157133615939724)) (node (lf 3825541159) (lf 119311441748119) (lf 131951059927056) (lf 3825541159)) (node (lf 132504104607889) (lf 1013431976714764448) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 6493974569610265067656) (lf 1441187618913452080) (lf 16712114389) (lf 6493974569610265067656)) (node (lf 999887088878043278) (lf 8781587041621250719886) (lf 3342661) (lf 999887088878043278)) (node (lf 1417387) (lf 66526963769417) (lf 113260167282716) (lf 1417387)) (node (lf 4094107701) (lf 66528037642343) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 13356032135) (lf 35737953558569) (lf 130857723248842) (lf 13356032135)) (node (lf 118208171532435) (lf 118210990497927) (lf 15839494332) (lf 118208171532435)) (node (lf 123705863938193) (lf 132506252353681) (lf 3539303) (lf 123705863938193)) (node (lf 1360113478899417102) (lf 6510321741) (lf 126456051843126) (lf 1360113478899417102))) (node (node (lf 7453250302387237781643) (lf 12685041819) (lf 16175194343) (lf 7453250302387237781643)) (node (lf 10671579275) (lf 15638143177) (lf 3522847) (lf 10671579275)) (node (lf 100617059377319) (lf 14832836821) (lf 3187075) (lf 100617059377319)) (node (lf 106114751783085) (lf 1008928926440472734) (lf 131956428636256) (lf 106114751783085))) (node (node (lf 87420906365063) (lf 12684992669) (lf 1085497268139327664) (lf 87420906365063)) (node (lf 17044242358287) (lf 14027432077) (lf 3506487) (lf 17044242358287)) (node (lf 15637749927) (lf 122609976631447) (lf 1425454) (lf 15637749927)) (node (lf 1466419) (lf 1859683) (lf 1466419) (lf 1466419))) (node (node (lf 7674638256168252850312) (lf 106115557171361) (lf 16712114357) (lf 7674638256168252850312)) (node (lf 18144022470673) (lf 53331750412361) (lf 3490127) (lf 18144022470673)) (node (lf 1400971) (lf 136904298930391) (lf 136349911810076) (lf 1400971)) (node (lf 12685090997) (lf 132506789404841) (lf 12685090997) (lf 12685090997))))) (node (node (node (node (lf 1204363) (lf 1396146674501828630) (lf 136904835670185) (lf 1204363)) (node (lf 10403111059) (lf 178126521466952) (lf 136905574121688) (lf 10403111059)) (node (lf 53330676293663) (lf 132505178595533) (lf 3359067) (lf 53330676293663)) (node (lf 11879686315) (lf 1117012018962530504) (lf 123155906297886) (lf 11879686315))) (node (node (lf 109962438189190) (lf 106115288719529) (lf 1941613) (lf 109962438189190)) (node (lf 118209782145159) (lf 1035941177416278150) (lf 3293443) (lf 118209782145159)) (node (lf 1008911880453079196) (lf 8855446076609906933904) (lf 3457393) (lf 1008911880453079196)) (node (lf 1071953480082866318) (lf 123709890863261) (lf 123158187999296) (lf 1071953480082866318))) (node (node (lf 918828892453707914) (lf 103366039781530) (lf 1958063) (lf 918828892453707914)) (node (lf 103914386186381) (lf 5302214667) (lf 3326245) (lf 103914386186381)) (node (lf 127004935774343) (lf 1761367) (lf 86871082516496) (lf 127004935774343)) (node (lf 132503030849705) (lf 1585320401054597152) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 113811198697607) (lf 106115557073053) (lf 16376414418) (lf 113811198697607)) (node (lf 88521357615255) (lf 1504246261309063238) (lf 3473729) (lf 88521357615255)) (node (lf 15637881001) (lf 999917878962077846) (lf 1835104) (lf 15637881001)) (node (lf 12282388627) (lf 1612345298024710182) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 11208302727) (lf 828762948696850582) (lf 1117024664621220008) (lf 11208302727)) (node (lf 14161240211) (lf 14228750536) (lf 16443613405) (lf 14161240211)) (node (lf 53330676293649) (lf 132505178595473) (lf 3473761) (lf 53330676293649)) (node (lf 12685025453) (lf 761883) (lf 100067235512366) (lf 12685025453))) (node (node (lf 13624254603) (lf 136902151184553) (lf 16175177901) (lf 13624254603)) (node (lf 2080612379) (lf 7047094345) (lf 3514795) (lf 2080612379)) (node (lf 1417385) (lf 14295916691) (lf 3309941) (lf 1417385)) (node (lf 35737416622125) (lf 1008927826794610844) (lf 117661569302606) (lf 35737416622125))) (node (node (lf 43433863553039) (lf 35738221912093) (lf 1657386792527724592) (lf 43433863553039)) (node (lf 6936696433977169445004) (lf 1679437) (lf 3457327) (lf 6936696433977169445004)) (node (lf 819750800968704134) (lf 1540279456911376406) (lf 113259361976336) (lf 819750800968704134)) (node (lf 106114751733905) (lf 123710025179297) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 7600842271574514024582) (lf 12684992669) (lf 2007157) (lf 7600842271574514024582)) (node (lf 122606218076311) (lf 122609439694991) (lf 3178821) (lf 122606218076311)) (node (lf 163830185680906) (lf 66526963769431) (lf 86871887822876) (lf 163830185680906)) (node (lf 3825639475) (lf 1071984270166769830) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 13355835527) (lf 100617260679318) (lf 15906660523) (lf 13355835527)) (node (lf 30238650327047) (lf 118211393167559) (lf 16376496348) (lf 30238650327047)) (node (lf 123705863954577) (lf 132506252353737) (lf 3359079) (lf 123705863954577)) (node (lf 8707709976289488486540) (lf 1558296054108602394) (lf 105565330604086) (lf 8707709976289488486540))) (node (node (lf 11476885643) (lf 1116998273120780456) (lf 16175177901) (lf 11476885643)) (node (lf 10537361555) (lf 15638012103) (lf 3440927) (lf 10537361555)) (node (lf 1368103) (lf 14564368595) (lf 3449251) (lf 1368103)) (node (lf 62125695688721) (lf 14967038159) (lf 136353267253326) (lf 62125695688721))) (node (node (lf 43433863667727) (lf 12953559197) (lf 1085498367919587504) (lf 43433863667727)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 3309875) (lf 8117414155484147122316)) (node (lf 7046832169) (lf 122610110881991) (lf 136349106503696) (lf 7046832169)) (node (lf 7084346957107568115856) (lf 1013431976714698912) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 7674566190327676371080) (lf 1441187618913452064) (lf 16712114357) (lf 7674566190327676371080)) (node (lf 999887088878010510) (lf 8781650092566125297806) (lf 3211591) (lf 999887088878010510)) (node (lf 11745452171) (lf 123709622509781) (lf 123155772080156) (lf 11745452171)) (node (lf 12416622771) (lf 66527500755017) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 7305658333200028598407) (lf 66524816023607) (lf 130857723248810) (lf 7305658333200028598407)) (node (lf 118209782145171) (lf 118211393151111) (lf 1958111) (lf 118209782145171)) (node (lf 123708011454621) (lf 8855446076609906966728) (lf 3211625) (lf 123708011454621)) (node (lf 1360113478899384334) (lf 6510321693) (lf 131953610063926) (lf 1360113478899384334))) (node (node (lf 42333143965709) (lf 12013887643) (lf 16175194319) (lf 42333143965709)) (node (lf 711654513434574986) (lf 14564270217) (lf 3195173) (lf 711654513434574986)) (node (lf 96218610196615) (lf 16443449557) (lf 3219847) (lf 96218610196615)) (node (lf 97318524526737) (lf 1843297) (lf 136354475212896) (lf 97318524526737))) (node (node (lf 96216999387271) (lf 1548461) (lf 16443531475) (lf 96216999387271)) (node (lf 1288047087694594070) (lf 15906611405) (lf 3522871) (lf 1288047087694594070)) (node (lf 12416589993) (lf 122609976533143) (lf 1490998) (lf 12416589993)) (node (lf 168228769128466) (lf 1892579) (lf 168228769128466) (lf 168228769128466))) (node (node (lf 7674638256168252833928) (lf 106115490054320) (lf 1693419988130267224) (lf 7674638256168252833928)) (node (lf 35736342749213) (lf 62128917192783) (lf 3539279) (lf 35736342749213)) (node (lf 1417261) (lf 136903762043081) (lf 100066161770526) (lf 1417261)) (node (lf 16443187381) (lf 128108608430249) (lf 16443187381) (lf 16443187381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16460db81bb0b21 0x16442a481b50a99 0x164615c828e8a93 0x145a2e3c54908a1) (w 0x172627185178a82 0x138c25ac5410969 0x16ec1fa85be8b97 0x173e1fa85688b9b)) (q (w 0x90a2e8c54109c5 0x12b429c45d3810e 0x13aa28dc51b0902 0x12bc27444eb8962) (w 0x14d22eac4bb04f6 0x176627285d78a6e 0x177613d85db8902 0x177e29a85370a49))) (q (q (w 0x132a2f0c3df07d5 0x14dc28645e38a82 0x120c1e385358a6a 0x22400980088bcb) (w 0x17a625a850a8bcf 0x14ca2f5c5410a65 0x56c10945ed8a2e 0x7ac00445ef842e)) (q (w 0x132e2e884ca8be3 0xf8a2e8c5eb09b1 0x574207451b8a36 0x17ae00982f8881f) (w 0x148225ec4b10979 0x10a426085218a62 0x148427844c1825a 0x6aa214c2870852)))) (q (q (q (w 0x4ec0cd44f182f2 0x14c62f185228a43 0x17ce07080ad0489 0x15ea2fac1b504f5) (w 0x14a425c45f7873e 0xfd42e345f9899e 0x41c08185508b8f 0x17f60f680088bf7)) (q (w 0x8122ffc0a501f1 0xd42104601843e 0x17e40704603834e 0x6240c684988c0b) (w 0x1294261812c8c0f 0x182e21584548c13 0x38a306c47308d5 0x90a307c2790b96))) (q (q (w 0x144c288461184c2 0x13ea30ac4e90c27 0xc5c1ec44fb8a52 0x13f628984fc8a53) (w 0x99409a461789a2 0xa040c781d10c33 0x12ac26d461b850a 0x136e2f483c48957)) (q (w 0x187605b80b90011 0x362283c5410a0d 0x12a427a461f84d6 0xa3a254c4c7050e) (w 0x133a263c3a50742 0x139c0cf84cf895a 0x13662a084d889eb 0x12ec10484af09b9))))) (q (q (q (q (w 0x140e29b850289bb 0x188e1a78621896e 0x12da280c5410a01 0x12c429646258956) (w 0x12c4269462788a2 0x18a6280850a8963 0x16fa315c4af0975 0x18b62cd85a7043e)) (q (w 0x1342317c1c30269 0x12be25d819f095e 0x130c0ef84a509a9 0x12ee239848a894b) (w 0x95413f81870481 0x12fe25f812c8987 0x135612180370481 0x142a318c0330491))) (q (q (w 0x9e2319c19f0bc6 0x2ec00446358c2a 0x5e40d24637817a 0x18ee0bc84208c73) (w 0x107a31ec0370011 0x13d413c463f87be 0x13e62a084f88c83 0x190e17585418a16)) (q (w 0x12e2322c317098d 0x1926175864789f6 0x192e13481cb0505 0x186c1138223026a) (w 0x19361fa83e48c37 0x38a327c5d501c5 0x1032328c19f0bf2 0x194e22c84570576)))) (q (q (q (w 0x195612981e10481 0x195e15c82bd08b5 0x108232cc4ad0a4d 0xca232dc1890326) (w 0x8ca194c28b051a 0x8d2119c2370262 0x113211bc12f0266 0x79c12145318a62)) (q (w 0x197e0af81d68cbb 0x22330c0650011 0x90a331c0a3013a 0x4d2332c1f703fa) (w 0x57c09a4667830e 0x6a40d581710cd3 0x128e29e84a28cd7 0x9e229ec4e304f1))) (q (q (w 0x22336c19d0996 0x15b2337c0a10136 0xc241474671843e 0x19d604380088ce7) (w 0x3da1f3c13b07cd 0xe4212406580ca 0xaec1904677806e 0x109233cc45708b2)) (q (w 0x107a33dc033006a 0x12b4273467d8856 0x19fe0bc81a6895b 0x9ec256c4ad0a4d) (w 0x1a0621584968a4f 0x672341c21f0b01 0x97c09a45318a62 0x63c0d3468584b6)))))) (q (q (q (q (q (w 0x5640d346878312 0xfee1fd84548d13 0xf4a345c13b0409 0x96424d430b8616) (w 0x16540d985548d1b 0x1a460cc81b50d1f 0xa9a347c5490d1d 0x1a4e1b48363056a)) (q (w 0x1a561bd829706cd 0xa3a28cc5370a31 0xa5c1784537867a 0x11640b1840c8d2f) (w 0xdec147469988aa 0xe0c147469b86ee 0x1a7e09782388d3b 0x102a350c339051d))) (q (q (w 0x1a8e243848b02ce 0x134a352c1630919 0x56c0a844d38c4e 0x85c353c2130c4f) (w 0xa140fe82828d53 0x4c6098813303b6 0xa1c00084a309dd 0xa040af82348947)) (q (w 0xc5c14744ef8506 0x1aae13380d8862f 0x85a356c3dd08d1 0xb6c1ea46af83d2) (w 0xa24146838707b2 0x1ace18c828e8d63 0x91235ac1e90491 0x12a409646b784aa)))) (q (q (q (w 0xf5c15c83d48953 0x1aee19f84968d73 0x3d235ec13b0ad1 0xa3a35fc059022e) (w 0x18d41e146c1804a 0x1b0e18283c68c6b 0x4d2289c5130a55 0xd04233452b82b6)) (q (w 0xc400a80088d8b 0x101c1bf84868d8f 0x121c0b3848a880f 0xda415a83628d93) (w 0x7cc252812c8d97 0xb6c1708078894b 0x18fe221863e8d9b 0x1b3e06f86210699))) (q (q (w 0x1b4604f80a70011 0x1b4e06f85e90785 0xf5a36ac1e908d9 0x38a36bc1210626) (w 0x4d236cc2070c4a 0x47419146db8326 0xa3414583d307aa 0x19a623b86688dbb)) (q (w 0xc5a34ec3810d39 0x80412043178622 0x17a41e346df83f6 0x1562370c0e10bd3) (w 0x9a371c54301fa 0x2e03f807b0016 0x1442013c6890355 0x7a423445118a26))))) (q (q (q (q (w 0xf1c2a082e68a27 0x1a26312820685cf 0x37a372c22f0269 0x188c06f45e98bd2) (w 0x1b9e0be86b48c47 0xd92374c26b0501 0x89c09a46eb854e 0x1bbe0be85fc8ddb)) (q (w 0x137a2efc5df0895 0x6c1b144df89da 0x5c17846f186c2 0xa9c1b042f785ee) (w 0xbdc15446f38de2 0xbfc22742a985e2 0x84c00c815085e3 0x26406f41518422))) (q (q (w 0xaa622282a885ef 0x14ba37ac22b0269 0xa1c23884f30a12 0xf861fa83e088e3) (w 0xfac1f6801d0549 0xfac20783f08a5f 0x1bde2398496881f 0xa1a37cc15d0815)) (q (w 0xe24379428789e6 0xba42a083c489e7 0x10ec34c46fb809a 0x107401d82cc8dfb) (w 0xe8424b46ff883e 0x73409a470188f2 0x131c24b470383a6 0xc2e1d9830a8e0b)))) (q (q (q (w 0xbaa383c04d01c1 0x6410847098522 0x1924070470b8426 0x9c43474649809a) (w 0x1a561d886948d1f 0x1b7235fc3b50d7d 0x129c00043a38746 0x4b6262812c8003)) (q (w 0x1322253c4ed0965 0x14fc25f44b38a7e 0x62848000897f 0xdc41b68509050d) (w 0xbec18985c6850f 0xdc600b82a686db 0x1aa2262c2df08b1 0x2fa264c0050116))) (q (q (w 0x113a276c243006e 0x4d2284c279095a 0x426b453f83a2 0x135e05782f68003) (w 0x1b122e3c4350d31 0xcec23646c58672 0x191c070433b88d2 0x1b7621e84a08c8f)) (q (w 0x342386c0b50485 0x34605980f50056 0xcca387c2670505 0x24419947118116) (w 0xc4c08e83d68e27 0x176424243a7874e 0x6b41f9871584f6 0xba238bc45908aa))))))) (q (q (q (q (q (q (w 0x13418186478c8e 0x1ab60ee86ac8e33 0x1c6e0f5809b0425 0x1b9238ec2590939) (w 0x1cc14146e5845a 0x4d2039c25701aa 0x98424d471f8392 0x1c8e21586fe8e43)) (q (w 0xfe625f851f07f1 0x76a25fc05d01ed 0x147e1428281031e 0xecc222c4450941) (w 0x1c9e0fe81348e4b 0x1ca613d84ad08a1 0x1272048c0910991 0x5c1b444c98402))) (q (q (w 0x1cb616a841c8e57 0x11ec09a472f8dfe 0xeac1d6828e8e63 0x1cd614683888e67) (w 0x115235dc33d0d75 0x115a39bc2b70566 0x178239cc4590576 0xf7c20e45e18886)) (q (w 0x119a39ec4430e77 0x11a239fc479065a 0x10ec305474188f6 0xcfc15a83888c17) (w 0x1d0e04f846b06d2 0x1d161f882b707d9 0x1bfa3a3c2590489 0x1cee1ef873b05aa)))) (q (q (q (w 0x1cd23a4c2a306cd 0x1cdc1b047358512 0xae415e860a8e6f 0x10ec21587370573) (w 0x117e22f84988e6f 0x5f43a5c0b90489 0x117e22f86fe8e9b 0xf5a3a7c08d0425)) (q (w 0xa4c1a54751862e 0x1d560ba82448ea7 0x14aa3abc2b90a51 0x7a4108475983fa) (w 0x1d7614e83668eb7 0x1c223afc4430941 0x1c2607c83670092 0xdfe1bf8379051d))) (q (q (w 0x14be1f582b50a5d 0x16423b0c43b0941 0x1bca2c8c33d05b6 0x10b422a46a18d42) (w 0x1d96218828e8ec7 0x1d9e219825f0939 0x11f43b4c25b0935 0x197632e80088ed7)) (q (w 0x4d23b6c1e7042d 0x61c0eb476f88fa 0x1dc618b860a83af 0x1d8a0f0c1e10269) (w 0x1b2409a4763862e 0x1dd60c9849a8ee7 0x1dde144828d0709 0x11aa3bcc1e90485))))) (q (q (q (q (w 0xeba3bdc47703ca 0x11cc37b849904c2 0x1dfe21b84988efb 0x1c4e233871308d1) (w 0x5423c0c25504fd 0xc054478383d2 0x102e0b1840a8f0b 0x17ae14f85eb06cd)) (q (w 0xf0a3c3c4330931 0x9a430c45358a6a 0x1e2614583ae8c33 0x37a3c5c09901c5) (w 0xd8a3c6c34d0726 0x19ca3c7c331013e 0xc2434b4307860e 0x1a5e19883628ce7))) (q (q (w 0xaa614482c90551 0x10ac15c86bb051d 0x1e4e0f682488f23 0x1b0c3cac51108a1) (w 0xcc41b046c3860a 0x17f41214797852e 0x1e6e04d80f28f33 0xf641eb8383098d)) (q (w 0x1e7623d849a8707 0x14fa3cfc47b0931 0x10dc372453f8396 0x1e8e0e7871e8f43) (w 0x108a3d2c3dd07c5 0xf7c20747a788c2 0x18b63168480881f 0x15c23d4c0a301f1)))) (q (q (q (w 0x9223d5c39f04c2 0xf7c21247ad82f2 0x163e33f858e8f5f 0x67233fc17d0491) (w 0xdcc25447b18996 0x6bc0d8812c8953 0xcfc19b8466825b 0x1ece02f81a8867f)) (q (w 0x1ed613182670269 0xcfa3dbc1790489 0xcdc19947b987be 0x1ef60a081348f77) (w 0x1c423dfc14107d9 0x79412047c1866e 0x107c16b82cc8f87 0x150417447c5884a))) (q (q (w 0x1c3e0e4870e8a83 0xa023e3c1ed0485 0xfd438a426384c6 0x17b41f24715836a) (w 0xb0400545ed890a 0x692005c07f02d2 0x23412041418282 0x2bc07042c1848a)) (q (w 0x1f2e213844e8f93 0x1f3609781c10ca5 0xc82269c4d3033d 0x63409a47cf85a6) (w 0xfc40ae814e8fa3 0x17342de414f87d6 0x1f5614d814e8fa7 0x1f5e0ed815f0501)))))) (q (q (q (q (q (w 0xfba3ecc09d01e5 0xb7c1d747db857a 0x66a3eec49b0932 0x72c3c044cb8996) (w 0xaf415b83668fbf 0x1f8e027819e8fc3 0x1b240fe827d0461 0x118c24c427d8916)) (q (w 0x1f9612282430826 0xfc23f3c29b06cd 0x4ec2dd47e98036 0x1fb621c849c8fd7) (w 0x108a3f7c40108a9 0x125c24c82d50476 0xdfc38947f18862 0xcfc23984690fe2))) (q (q (w 0x10cc12f84988fe3 0x122c36481f7026a 0x1fc623984690fe2 0xb5e20f82d70849) (w 0x14c2324c3030c91 0x15c2a34531836a 0x12c2a747f3809e 0xbaa3f9c7f30b06)) (q (w 0x1fac2cd47f58526 0xbfc2a083c68fd7 0x1fde04c834c8a83 0x169c2c081050a99) (w 0x1fee22285628ff3 0x1b62345c68b0ab9 0x6d42d147fd8132 0x112e225844d05fe)))) (q (q (q (w 0x1ffe2d180570b01 0x1b1e0d386c70349 0x192400c2550269 0x2f412240658776) (w 0x91416086c69007 0x201e22081a4900b 0x90a29ac5350905 0xa92404c2490312)) (q (w 0xf7c1f8480b8e8a 0x16a414985a4901b 0x20461ef83ec901f 0x692409c1fd0481) (w 0xf8a40ac15f02b6 0xce419948178a2e 0x1dd63ba84969033 0x1f3240dc08d042d))) (q (q (w 0x107a220c4370882 0x7dc40947cd8866 0xc0418285b49027 0x10be2178652903b) (w 0xba222dc31708b5 0x10ac22b481f89f2 0x2c605887d89043 0x1f661dc80bb0fb1)) (q (w 0x912411c4470f89 0x209605e80f50066 0x179e07a85e70485 0x199a413c4730931) (w 0xa4c2cc482982be 0x1f416e80469057 0x20942f342dd80ea 0x209612982808bcf))))) (q (q (q (q (w 0x902416c1791025 0x5e4411482f84b6 0x13c622384f09047 0xa12418c1791029) (w 0x9641414833845e 0x94c4168280906b 0xd8c37880a8905b 0x1ece09f87b28de3)) (q (w 0x6a2189c3130d65 0xeba359c0130032 0xd0439982db098e 0x122c15e86f8906f) (w 0xa2419346f98912 0xa341904325864a 0x1b7c01b82428643 0xf12193c1fb0402))) (q (q (w 0xfd4226483985fe 0x9fa41ec1b51077 0xcec147483f84b2 0x10ac26486809083) (w 0xfee21e83fa8993 0x20de24c88370939 0x116422e843d0819 0x210e117883e887b)) (q (w 0xa3a422c31707a5 0x9b424d48478636 0xaf415a85e084db 0x185e30b819e9093) (w 0xbd2425c3990939 0x156a179c2f3093e 0xdbc2b342f5876a 0x89c142436f8ada)))) (q (q (q (w 0x1e6a427c1c3109b 0x159240dc09b1036 0xadc379436f86de 0x1a1c09a42b786c2) (w 0x1e060de878090a3 0x180a429c4470941 0x18dc2ff460382f6 0x18de22484a08bff)) (q (w 0x17ec2a3810f0b0d 0x215634d83d88bf7 0xf1a42bc0570b31 0xd543e0485985fe) (w 0x18ee223863a86ab 0x19ca2fdc5fb0ff1 0x11240a04673876e 0x1f0621d88208283))) (q (q (w 0x180a2f5c3b70bd5 0x4bc2174603888e 0x1d8e21d8762885f 0x1b2384c3b90e11) (w 0x19ca035c06b0006 0xedc3cb406d887e 0x10be21d842e8ce7 0x1ca2ffc3b90bfd)) (q (w 0x110c39d40738236 0x103e221840e8e77 0x9fa395c0130e55 0xa4c1f24797846e) (w 0x1fe616982cc87cb 0x1bd2410c0130429 0x4842a346f5844a 0x216e17f83030b0e)))))))) (q (q (q (q (q (q (q (w 0x1d3e04d874f0f35 0xf62059c0b301e9 0x1e6e35883d70a6e 0x1ba2362c6c50e25) (w 0x44413146e98222 0x154418185b084c7 0x202e40583f090bb 0x2a242fc087017d)) (q (w 0x2dc0044861810e 0x2196215871c90c7 0x1272433c3b10941 0x6341204869886e) (w 0x21ae0ac875a831b 0x68c13f47838f06 0x13820d1c2530caa 0xe405f44e18c12))) (q (q (w 0x1202304c2c1048a 0x111c402465587ea 0x17c0d5486d82f2 0x7240e781e090df) (w 0x21ce0f4824090e3 0x84a43ac1e90e15 0x21de00c814303c2 0x161a261c4c30269)) (q (w 0xad429b48798786 0x21ca29bc36306d2 0x21f612a887b82ea 0xbca410c0151041) (w 0x21c10942998532 0x2206223842490ff 0x220e27884470cf5 0x151a410c8210011)))) (q (q (q (w 0x5144054885836e 0x22261498582910f 0x90a445c3b70941 0x13d413a488d84b6) (w 0x16cc09d859884eb 0x223e0e8827e89eb 0x9fc24c84530911 0x9fc0e5888f0ede)) (q (w 0x11cc24444538c32 0x74420187c08edf 0x1e863d0845388a6 0x19f2447c2590481) (w 0x1b94229467d8876 0x224612c849888a7 0x1e842298269104d 0x1e8604c856488a7))) (q (q (w 0x112085c10b0a85 0x11606c80d3005a 0x150a3d0c7a10abd 0x12bc3e448938096) (w 0x168409d85c2895f 0x225e02b82ec912b 0x20f244cc0990411 0x6aa293c1b50a4e)) (q (w 0x11bc356483d82b2 0x1464240860107c6 0x1d0228cc5d70956 0x5d43e646ad83ca) (w 0x226e0da82788f9b 0x80419385d30011 0x7fc10882130032 0x15c2d841fb83f6))))) (q (q (q (q (w 0x1a442a485aa864f 0x1a460af81d88a93 0x1ec03b816103b1 0x7840d1821083b3) (w 0x9fc3c081c3026a 0x90410681a48347 0x22760f4846a841b 0xa0a44fc08906c5)) (q (w 0x4cc34f48a18392 0x179e2f380f28d3f 0x4d2451c0910665 0xb4421448a5838a) (w 0x5ee0bd81a685a3 0x10a612184d50ce9 0xcee236833b0665 0x19d623b822d0915))) (q (q (w 0x113c1e284271095 0x139c27486590c26 0x116e200845a9097 0xe063a8838107a9) (w 0x82a3a8c4730935 0xf0206ec1a101ba 0x8b4140437586ea 0x1ed63da8135114f)) (q (w 0x1fc23f1c13b0fc5 0x11e424d48a987be 0x10ac21d84589157 0x22be26383d4915b) (w 0x202a458c5f90339 0x644210480b87be 0xc5442348b3830e 0x7fc0fe8498908f)))) (q (q (q (w 0x84c19c8710916b 0x1c460f1847b08d6 0x12ec3b782bd0815 0x1d4415e87328817) (w 0x1d0245bc4bb0ede 0x101414748b983c6 0x4dc04a82149177 0x40ef48bd81c6)) (q (w 0x5de0bb874a8003 0x77e07185f90341 0x9ea000c0830001 0xbda041c21d0372) (w 0x9420dcc0990d12 0xe2c367421d89c2 0xf9e14983e684a3 0x1fc2270c17910dd))) (q (q (w 0xbfc2aa446588ca 0x1b4a2fcc81d0a9e 0x3141214689815e 0xaf41c246d3819a) (w 0x1d2e2458489067a 0x6fe0b881bf034d 0x157a40ec8570afd 0x19c42b048578ce2)) (q (w 0x1e863d0855a8ce3 0x6a2437c05701c5 0x1c4a45fc1c5027a 0x11cc3b9471388e6) (w 0x230616584208ee7 0x23020c6c25f0319 0x1262460c49f02fa 0x1a22461c25b03f6)))))) (q (q (q (q (q (w 0x97c3aa4689873e 0x6cc027866c8eab 0x21a612f8868918b 0x231e2ab821f0a95) (w 0x232613c82770366 0x20e2178c1b505e1 0x20e2288c2f10a22 0x15ea3cac2ff0f2a)) (q (w 0x18542fa48cb815e 0x55410e48cd9072 0xeba0c0c1f50302 0x21a41a08459062a) (w 0x73424f877f086e 0x233e1cc83c4862b 0x1fd2468c4bd0f91 0x1f3a30bc13b0c2e))) (q (q (w 0x10ac21088ad0e72 0x86410a47cf893e 0x1fd60cf827b026e 0x1e32128c38f04a1) (w 0x145428584bd0a02 0x1e3412883c28f1b 0x234e43a800884a3 0x2fa0b9c1730489)) (q (w 0x5ca46ac003000a 0x1d342fe417384ba 0xeb43f648d78486 0xf7c44347ed84de) (w 0xb342104887893e 0x127c3f681750866 0x105c12048d9876e 0x59c0ad83ec91b7)))) (q (q (q (w 0x127c3e248dd893e 0x126c20b86c48f8b 0xbf41ba46c58932 0xdd609d83e485fb) (w 0xf962cc821f0b6d 0x1e9246fc10d0ae9 0x9842b947a587e6 0x238e0ee820a91c3)) (q (w 0x1bbc16b48e58482 0x23a6080857291cf 0x199a475c39f0ae5 0x136c3e448ed82c6) (w 0x22142c548ef873e 0x7e41008468910b 0x11ec388849a91e3 0x233e467849c8e23))) (q (q (w 0x2fa479c1590429 0x126a47ac24309aa 0x41c2b048f78e96 0x23ee083855a91f3) (w 0xefc114847311ed 0x14aa114c26b076e 0x1b1410b821308f6 0x2540f4887310fa)) (q (w 0x15941b7826b04a2 0x156c1db8229077e 0x41438f85428453 0x14ae43e813484a3) (w 0xa0c140815f0446 0x8a6135822901f6 0x90c26a885f0425 0x9fc140812510e2))))) (q (q (q (q (w 0x88c113852a8e3f 0xefc12c871f10e3 0x4042ac42298452 0x754092471f8ab6) (w 0x15820eac28104fe 0xa4c2e042298452 0x192c18a812491fb 0x15c17f88ee862b)) (q (w 0x23fe2ac856b0ac6 0x88c1df8135062a 0x88c1138801044e 0xefc0ea88fe862b) (w 0x74445641d5862a 0x23bc17d82ff0ad6 0x18642ac856300ae 0x75638f855b03aa))) (q (q (w 0x19e218ac11b1141 0x1fb418a84370396 0x67a18ac26b093e 0x186625884bd117a) (w 0xc540c885f9119d 0x150a18ac26b077e 0x19e61e285630602 0x4d433c83990991)) (q (w 0x145418a819903b6 0x9ac13f82810236 0x12743e5856a862b 0x7442fc83c50732) (w 0x186428a852d062a 0x9fc08d81ad0fe6 0x75413588710502 0x88c1138250862b)))) (q (q (q (w 0xc5407d82810506 0x15842ad81d504d6 0x13c2a141d58452 0x88c13287108453) (w 0x23ca128c3b90a56 0x89c140827f01da 0x1562076c25104b2 0x214049410b8216)) (q (w 0x754076856084a3 0x73c08d883281db 0xc5602b87c883ab 0x158c295c2ff0ad5) (w 0x4142ad452d878a 0x2d412246198a86 0x3541a180928e23 0x106436a40cf819e))) (q (q (w 0xd0e00986ae81ab 0x207a387c11b0e1d 0x15d23f6c50b0602 0x20062fb82ff0d12) (w 0x1be23c3c2690f0d 0x56413f46f988e6 0x234a0a8c21102a2 0x1b5409a8091044e)) (q (w 0xdc43e84191172 0x96443981e90486 0x8540ac81e0903f 0x76a450c83f0426) (w 0x6dc22841db8322 0x1b0a182c3f5060a 0x18140ce48b9836e 0xfa43a084c28c0b))))))) (q (q (q (q (q (q (w 0x12840f4875b0f06 0x3b40cc886b107e 0x130e438883f04e2 0x1d062ab804f0b6d) (w 0x1eba2a4c1990a91 0x2e40b947af8886 0x22604485d282e7 0x116a0b9c17311b1)) (q (w 0x111c270445b8516 0x174e080868889c3 0xc82080c10111dd 0x104c25043218516) (w 0x1b0e1fa86c28d13 0x2132182c3050ad1 0x88c412484d839e 0x207e40f84a0904b))) (q (q (w 0x2082376c6ed1141 0x3cc07b80310e9e 0x130c2b34821814a 0x21ae44485888987) (w 0xc8e35883230f35 0x156a358c0a100c9 0x111c31c46e38dc6 0x111c20f4871827a)) (q (w 0x17040db85529113 0x130e261855c9143 0x4d240fc853103d 0x1b0c2a348bd8f0e) (w 0xa12361c58d0b0e 0x1d7c40f48cf8386 0x10a62148212903f 0x1d0a02dc05b02f5)))) (q (q (q (w 0x5ee198878f03d6 0x1d0e47c88fb0b01 0x1aa246cc6350ac1 0x189c40d48ef83d2) (w 0x27c35446278e9e 0x1a9c3b646a983ce 0x1d3e40f85608d4f 0x15a41fa88b90a85)) (q (w 0xaa440085828edb 0x26c09381d9008e 0x26e17d83bf012a 0x1a4411c816500f9) (w 0x26c07c820f024e 0xf1c09b82fb05fe 0x1242f186130336 0x18d433684e309d2))) (q (q (w 0x92c130876d04f2 0x2234121817502da 0x240f386a90492 0x6d41df881f0dce) (w 0x156203ec55d0e9e 0x23ba04dc55b0ba6 0x2f405c809b012a 0x2404388ee8137)) (q (w 0x14f203ec07d0136 0x37c43984b50496 0x156c37380ad006e 0xdbc0da8095014a) (w 0x1aa400488ef077e 0x15741df807d06de 0x2d42f3407d8e9e 0x156405cc2610137))))) (q (q (q (q (w 0x1f407d810d0e86 0x19b203ec74f103e 0x924121816d0496 0x1f603e856a83b3) (w 0x1602107c4cb04f1 0xcb423542a991d2 0x146e1ee851a8997 0x15ba03ec85300f9)) (q (w 0x41e154810d020e 0x1562154c2610cb9 0x1f42b6453d821a 0x179e15982a680fb) (w 0x1a9a02dc44700b5 0x171c147465d83ce 0x19b620281348b8f 0xb0a353c80f0b45))) (q (q (w 0x112354c4050d82 0x23c23640458252 0x43c2a14129811a 0x1b0600e8366821f) (w 0x1b9e14484310e09 0xbe2265c4790995 0xcc423642f9806a 0x18c20f5c1eb0e0b)) (q (w 0x18c62ff81e9017a 0x1802212c6090849 0x4242a1474f8276 0x12fe05184be8edb) (w 0x1d3e2cf874f0b81 0x1a5a400c7d90011 0x1db42ac409d813a 0x16563a785948d2f)))) (q (q (q (w 0x1db6239827d0ea1 0x1afa40dc2b306c1 0x19c42cb48b9817a 0x5c009836691d3) (w 0x40c07f8544802f 0x186630c85668a8b 0x98a479c7430acd 0x1fb41e24263845a)) (q (w 0x159a3f6c301009e 0x744419410f821e 0x85c02f85f091f3 0xc0426d870680bf) (w 0x131616d84c489b7 0x17c616d82df0df9 0x131616a88b30989 0x20ca47fc1030a85))) (q (q (w 0x1562352c22f0d4a 0xc641ec483381fe 0x15dc07f85869203 0x37a07fc1070b4e) (w 0xee42ad410789ba 0x10ac21d87388aef 0xb7c39f83ae8e73 0x171a39dc73b07be)) (q (w 0xa243c445c78876 0x160c17f858a8f13 0x1d76053875c9207 0x8c425084111169) (w 0x112a482c0a50fe2 0x53a225c5f5095a 0xa6c3a283670032 0x24023a2c44307be)))))) (q (q (q (q (q (w 0x1cdc14749018242 0x117e215843b08be 0x162c1f0c3e10b11 0x72c39847378b1a) (w 0x10ac39c849903a2 0x131a0e5c26b0e66 0x237c2d1426b86f6 0x1e2439d85f08e63)) (q (w 0x241e42b827a91bf 0x14ac39849098ac2 0x156a1e0c3c30782 0x150a295c5611066) (w 0x156408480091172 0x3dc02e86968e63 0x1f641d887310146 0x17c434d86a08147))) (q (q (w 0x1b0447746a18762 0xc0c39446c18d5e 0x20ce3e485588e63 0x1902318c6310011) (w 0xc0437d48b98276 0x1bee44f86f08603 0x1aba3ccc1770f31 0x218a44fc14d014e)) (q (w 0x242e4398779006e 0x243612b81110135 0x1e6213ac85704e9 0xfc23ccc17710c6) (w 0x52e22482a30296 0x1e52431c89f1215 0x414180489f836a 0x24361dc890c8603)))) (q (q (q (w 0x16623d4c0b50f51 0x92206ec4f501ba 0x1bec236490f8bfa 0x6b412588049223) (w 0xb5431d491384ee 0x138c483491585be 0x146610f8518922f 0x246619c833d0de5)) (q (w 0x672102c6bd0409 0xe24360491b8fe6 0xce41a0889c923b 0x240668088923f) (w 0x2d43d480f501f2 0x170409d859e819b 0x1312490c1b50f53 0x21243a244c58876))) (q (q (w 0x4141ca84da8e8b 0xec436e41058602 0xe5626e886e8603 0x137618c811707b1) (w 0x1b7602681bb0c9d 0x14404083730945 0x8241fb83c300aa 0x1464309819f0c02)) (q (w 0x139427485e309b2 0x87c09d827b09c6 0x17402c890e80a3 0x1d14147405581d2) (w 0x1cfc1d883a50c6e 0x1dc2074c3df0e76 0x117c12d825f0cda 0xe841d283b10d42))))) (q (q (q (q (w 0xfde28c84e486e7 0xfd42cc84f50bea 0xbec22844a38b66 0x146407d852507b2) (w 0xfd40da84f50946 0x16642da85b304d6 0xec42d185b707ca 0x17043f1855489eb)) (q (w 0x5bc25984f68c6f 0x60c09c82c7052a 0x67c17482eb033a 0x154c181804f089e) (w 0x5be1fa85188273 0x4ec0b78741033d 0x13e432c86370272 0x138c27284e70bc6))) (q (q (w 0x1374338868f04f6 0xab42ae83b1068e 0xc542c4429586f6 0x4ec0b742c78af2) (w 0x138c27284b5058e 0x12ba0b7c21f0bea 0x15f42c6889500ae 0xa542b581b502de)) (q (w 0x157427a84c70aba 0x3a41b983b110a6 0xc0c02784d282df 0x16ac2a68549052b) (w 0x5be0b78560858f 0x137442b87310a95 0x12d448b43158762 0xc542bf80570f92)))) (q (q (q (w 0x131c13583f5036a 0x15c42ce85970b3e 0x157427a816f0b42 0x3a41b983b110a6) (w 0x28e07d80a282df 0x28c2b781090a8d 0x9ac1ec83130a8a 0x28e07d83a10762)) (q (w 0xc4c2cb813b058d 0x16ac13583f507b2 0x3ec05185a90b5a 0xe842ae84f502de) (w 0xec442980e906e6 0xf9425185b48147 0x934254416f8b6e 0x143413b83c305fa))) (q (q (w 0x5c366424d89ca 0x461b382a70022 0x441b584a50905 0x1d3c10480950102) (w 0x6bc12685d70956 0x1440d685490362 0x17042de821f0276 0xb3c1cc85c50af6)) (q (w 0x4ec28c401182de 0x16ec2e684e500a3 0x20610f88cd0bea 0x2042df86711199) (w 0x5bc3c483990022 0x167c1fa889e8023 0x16840d8c59b0b3a 0x157446f816f0022))))))))) (q (q (q (q (q (q (q (q (w 0xe6448c8853075e 0x46051878901d2 0xb34017803500e9 0x1f04210812702d2) (w 0x132c38181350476 0xebc190825b04be 0x10ac46f86fd106e 0xbe1dc849f0f12)) (q (w 0xd92104c91304f5 0x4dc04a84f106e2 0x138c26c8601040e 0x9360bc821f0412) (w 0x155c0df88a5034d 0x2bc08084db0092 0x17142c685bf05fe 0x7740f2824d0afa))) (q (q (w 0xebc19c84cb067a 0x1e241cc8179122a 0x16fa0dfc3b9093e 0x19c42b58081119a) (w 0x6fe1cc81bf0aba 0x12402b81ad0b1d 0xbfc1fa81010f2a 0x166c2ce859f0afe)) (q (w 0xbc0df85a10ae2 0x4424f83b90ac6 0x4605180e90732 0x28c008853d0acd) (w 0x1cac06640118ac2 0x1d3425086ef0fca 0x98405a82450486 0x206040856a805f)))) (q (q (q (w 0x15c31940a38732 0x22542c681b51072 0x6c2066c5c50b7e 0x5bc01780cd0146) (w 0x117c429855d0e8a 0xea41d583ad0732 0xbe00882610e66 0x98407d809b11e5)) (q (w 0x158400883a9005e 0x26e47d8566805f 0x12d430980e110f1 0xdac48384e309d2) (w 0x17ec0d582c30092 0x5640b18161064a 0x2b40f28135038a 0x90414e842b035a))) (q (q (w 0x1e6431d8805048a 0x4d2051c26102f2 0xf7c2f086ad07fe 0x178c48d416f8536) (w 0x241c09a84e303a6 0x10840d6847b02da 0x127c21587390932 0x20604080cc8357)) (q (w 0x2042cd88cd0b3d 0x26c42b85630356 0xb34051855d02de 0xeb41cc874d02e6) (w 0x1ccc1dc849f0752 0x15840088261005e 0xbe09884ee8023 0x13b444740818232))))) (q (q (q (q (w 0x1184448409b84b2 0x28e20c8411111e 0x4ec1fa885b09a5 0x16342c4858b110a) (w 0x18dc09d8138819b 0x86441f81ad033e 0x196426784fb040a 0x38425b84b90956)) (q (w 0x19242a540cd819a 0xa44066857f0b3e 0x23540ee80a906ce 0xcc43f2809b015a) (w 0x1b8c2b1891109de 0x1ab43b08259068e 0x15743f984a10146 0xab4480808110a6))) (q (q (w 0x3a412c84c704d6 0x206008876110a6 0x159c29685f90c85 0x158c114811501f6) (w 0x1f9407383670522 0x13bc1c481150de6 0x26a066c76104b2 0x334279833108c6)) (q (w 0x20439f87890fba 0x214c2ae80a30d5a 0x128412c839901d2 0x19e43e940818022) (w 0x12d42eb850b08fe 0x77c4378895096e 0xdac23780950ab6 0x5b437d84670a6e)))) (q (q (q (w 0x90c3f285630fe6 0x3ec062811b0e8e 0x28c2ae86ad09de 0x243422188530ec2) (w 0x128404083ad0752 0x20600882590732 0x28e21588370df9 0x235419880890dd5)) (q (w 0x132c121809b0712 0xc7c03c40cd84b2 0xb4210803105be 0x9643a38609017e) (w 0x105c44840798f12 0xb7c20e413188c2 0x4e639f83af05aa 0x1e8c41f816500f1))) (q (q (w 0x11840988125117a 0x3340f281ed09de 0x4e43c483b904b2 0x3a4051849f0762) (w 0xec400882590f12 0x79431740798102 0x9640bc888f100a 0x1ab420b88b4819b)) (q (w 0x1b4c14084ef024b 0x7a09cc259111e 0xd4c1ae82c302ba 0x4c437f848f08ce) (w 0x46c3a3832500d6 0x13bc14e8023018a 0x4e40f285fd026a 0x1ccc1d683b90762)))))) (q (q (q (q (q (w 0x33412c874d0396 0x20424f807902e6 0x57c20540118022 0x105c46a82468047) (w 0x9f448288270152 0x1f8419884650706 0x121c36482b70576 0x11cc1be84c70976)) (q (w 0x1e600887f101d2 0x42c31a87950b55 0xdac2b185490ace 0x1fc02a86cc8103) (w 0xfcc0b4808100ab 0x4c617082db0732 0x16ec09d810f0c81 0x4e62a4859b0b4e))) (q (q (w 0x12409c810b11b1 0xdac235835501ee 0x1a2a0b4c12b0a92 0x14542cb85a909be) (w 0x4e408583c10c6a 0x77411e80f50092 0x15742a4812b02d2 0x59402a836b0496)) (q (w 0x1064098876f0432 0xe643b084a10046 0xb6c12588530aba 0x4d436483af05c2) (w 0x24643ee825b04be 0x1fc403c80e90f12 0x115202ac01108e6 0x202095c43b0806)))) (q (q (q (w 0x1602005c3f30016 0x18d428a857311a2 0x15243f981390782 0x2c3b7816500fe) (w 0x3fc093812b0046 0x4d4364836b00aa 0x96c12f82db05c2 0x1f741d7824b092a)) (q (w 0x157403c87891232 0x3a4239839910a6 0xd4c306400b8022 0x108409a823b0d92) (w 0x125412d825f05aa 0x127c23987dd075e 0x97c3bf40558762 0x1dec36486a3026a))) (q (q (w 0x1e2402a8339067a 0x11cc074800b0762 0x8b445e400b8022 0xb7c1bf84bb0d92) (w 0x44239800b1122 0x105c40981348017 0x22dc20387f10866 0x1df4130873308e6)) (q (w 0x2c1d683ab0752 0x1d7431e400b8022 0x131c135877910e6 0x460f585130926) (w 0xde3bc803710e5 0x37c02ac5cb1135 0x1e62d185830b6a 0xfd41cb82e508a1))))) (q (q (q (q (w 0x21bc2c685890e6e 0x12d428385170cb2 0x6d444d84e309ce 0xcac03c85610ad6) (w 0x25444e855d0a56 0x92c24980ad0c62 0x1ad43c7875d0d82 0x1064263826b10e6)) (q (w 0x219c3af885307ba 0x2c3b083990022 0x1e6052891c8023 0x15c040c24b0c1d) (w 0x16f42c38037036a 0x29c03e80090b4e 0xe242b186c1012a 0xde03c855d02f6))) (q (q (w 0xda03ec25f10f5 0xebc48a807901fe 0x247c00887890e76 0x162a008c00b0ec2) (w 0x152430285890d86 0xdac03a85fb0fe6 0x1b04348800f002a 0x21d40b6855d0d5e)) (q (w 0x2d406280c9014e 0x1de44858873015a 0xea4130885310c6 0x2c03e87610022) (w 0x1abc0a188ee801f 0x230c0be81350da2 0xb7c16a89150842 0x1f448f873b075e)))) (q (q (q (w 0x461d8849f0016 0x1abc0a181250471 0x242c43980a710ea 0x2c007801104c2) (w 0x209405386ec801f 0x207c00886d31216 0x3c0f4825910fa 0xd54109400f8016)) (q (w 0x227403e86f50976 0x2c007847303d2 0x78440982128017 0x205410a400f826a) (w 0x3e24f800f027a 0x1232008c66b0ab9 0x10040c884870cd2 0x1b2201bc45b0fde))) (q (q (w 0x18841a8407588ea 0x131c34e803680f3 0xe841d2843b062e 0x16643fe8582806f) (w 0x182444040a78b5e 0x4dc32840c982f2 0x496425827a81d3 0x12c095c8b101c5)) (q (w 0xc00380aa8263 0x1404886928273 0x13ac25887f48123 0x5be05e867e82d3) (w 0x67c13d818104f1 0x12e425a84cf09c6 0x6d402b80e10c0a 0x12dc255889882e7))))))) (q (q (q (q (q (q (w 0x4d40f0882e82f7 0x6ae0a484f08303 0x6c60f380870491 0x1de410981890eb1) (w 0x6260f486af0d6a 0x322076c0ed0b4d 0xecc1da882302ee 0x5de30e88d68193)) (q (w 0x420dfc07901c9 0x4624f804900ae 0xc443b183fd0b8d 0x1dc20e5c289051a) (w 0x2bc47041e19176 0x7ae0fe849a83cf 0xb320fec47d0916 0x215c474422985aa))) (q (q (w 0x45c26e88ae845b 0x9ae29488ae849b 0x48a13ec0ad01c1 0x10ac41b42ad839a) (w 0x42c08785a6856f 0x107416986fe8577 0x11f4409848a858f 0x9361da824c85a7)) (q (w 0x20d216dc3b30ac5 0xe411442df8242 0x127c45987670eaa 0xb961f285a285c3) (w 0x1ef205bc0b70675 0xd4441868711e2 0xf7c3d787c50192 0x3260bc83b3093e)))) (q (q (q (w 0xbf60f4887f11a5 0x13f4072834905d9 0x8040fc846a81cb 0x127c3b380cc83f3) (w 0x55401f84c0819b 0x1c422781f5049e 0x148c2fa8279033e 0x13e427584b1094e)) (q (w 0x1ec201fc10909fe 0x1c60da85f500ae 0x822084c191104d 0x12620aac179088e) (w 0xfe20fac25b0dbe 0xcf41c2415782ae 0x6b41f985dc8403 0x22d2104c45908aa))) (q (q (w 0x8dc3ef424f8856 0xce40478332846f 0x138c1ee88168623 0xf7c1598840862b) (w 0x20a414042b38bc2 0xf7c3e243218506 0x10cc3d387868673 0x66e0da819a868f)) (q (w 0x6f40b882550419 0xbc20b8c49f0f02 0xc7a106c89b095a 0x58c30542558746) (w 0x44c35c42f1915a 0xc4c3eb8282863f 0x9a1a4c3a107a2 0x1c42013c179088e))))) (q (q (q (q (w 0x5b4302435184c2 0xd560ec8241015a 0x2b4125805501c1 0x1560da81d906aa) (w 0x200a0ecc2610e19 0x1e43c5435582fa 0x152448d40798132 0x17e442e85bc86e3)) (q (w 0xe5e130852a86e7 0x22221d1c3b70155 0x1c2c21443c182f2 0xfe612c83e583d2) (w 0x89c11181710269 0x2a0b8c3f90986 0xbaa111c49f1116 0x56428f42eb8606))) (q (q (w 0x5c440f43f9850a 0x5c416d881e82e3 0x17ec337806487fb 0x1aba032c0fb0006) (w 0xd0a00dc01d0036 0x22c06a4015802a 0xfa447740d58362 0x85c0c48129088e)) (q (w 0x3560f4800501aa 0x1fa094c5db0be9 0x15c02a407f824e 0x6cc02588b8842f) (w 0x50c115875a8097 0xd0e2fa855c8367 0x119a04ec3b90139 0x110c40843e988e6)))) (q (q (q (w 0x10061dc882087ff 0x1efa18fc3b5063d 0x1432e44038892 0x114600286268853) (w 0x215222dc2890be1 0x63c084445f8762 0x12e081804a8213 0x112a232c28b0d51)) (q (w 0xa2c12a444b84e2 0x5e422381a684ab 0xa2e1dd83a2834f 0x1c8a081c1030db9) (w 0xc6c23243a38876 0x24604f80908637 0x11aa04fc28d04a9 0x964121868d0622))) (q (q (w 0x111e035801e84ab 0x55a232c6830afd 0x120c13b82b103e2 0x6d42eb84e30902) (w 0x1ff425b84b5035e 0x26402b886f0c9e 0x6be342849a82af 0x7c40c281530439)) (q (w 0x12d4271827704f6 0x2640dc810705ee 0x84404a80e8820f 0xf3438e40e98426) (w 0x5420a9c81f02e2 0x54612c81e90346 0x221c1ef87e90429 0x4d41138151028a)))))) (q (q (q (q (q (w 0xec424f83fd05c6 0x54c219881f02e2 0x54e132879c82a3 0x5c440f83cd02a2) (w 0x1624435864c82a3 0x5c62c2858d0b16 0x33a0c2c1510c35 0xfe43ad402b8056)) (q (w 0x4d4113884d109e 0x6140a8882510fa 0x19643e58420819f 0x181425c82c502da) (w 0x6dc18180e10e32 0x616067856082a3 0x9a0d1c71f0acd 0x11520f8c8230cf6))) (q (q (w 0x10b4163845911da 0x34c295421585ae 0x19dc122422781f6 0x13ba163c49f0f8a) (w 0x1d0c38f83f984ae 0x127c47343fd81f6 0xa3c0f887d488fb 0x127c3e6847d026a)) (q (w 0x11f60f4873f076e 0x50620181630281 0x1040c586190be5 0x3ec070404184ba) (w 0x10406b80d9015a 0x1c7c419404184ba 0x5b419c40418082 0x10425c84cf0342)))) (q (q (q (w 0xc111856300ae 0x159c0f6873f0126 0xfc409b8147026a 0x52c2ae849f0546) (w 0xedc1dc83b108fa 0x1272020c3b90ab6 0x4d406bc25f031a 0xd6c1f583f102ba)) (q (w 0x88c24f804108da 0x3660d981348083 0x52e19881ed08d9 0x1a6002800700d1) (w 0x21604980850e09 0x20c5c0af0ae1 0x1b6c37b400183de 0x1734316418d8ea2))) (q (q (w 0x16320f6c5bd0b7e 0x87c2e241ef88ca 0x163219cc59f0b56 0x16da1f5c5890caa) (w 0xe8a1f8c5b30caa 0xd4c3644215842a 0x88c23983e9031a 0x83429385b2831b)) (q (w 0x138c26c859487d3 0x15b42b0827707d2 0x7c42ae822d0ace 0x7741db849f042a) (w 0x1040c6851308d2 0x3fc1258497084e 0x1a341dc849b04c2 0x1b1a1f4c3b10446))))) (q (q (q (q (w 0x92405f8031107a 0x17dc03883f08807 0x13a42eb86130a5a 0x191a234c27709ca) (w 0x1ffc2d581e705fe 0x107416284690b46 0x92c2488567042a 0x11a607f822d08de)) (q (w 0x1244234816d083d 0x15dc0f8855d11ea 0xec41dc849f0136 0x1040c6814b076e) (w 0x158c038856a8137 0x159a234c22d0ac2 0x7c42ae447d87fa 0xc6c022448188d2))) (q (q (w 0x1160978435051e 0x11423e84810ab5 0x984120816d093a 0x173c2ef8654808b) (w 0x17e42b5856d0ad2 0x5640b084468637 0xc6c2b341618386 0x8640b387c1084e)) (q (w 0x13bc08d816104fe 0x127426a8009008a 0x127c042809b04c2 0x1cfc11183b10772) (w 0x6340a583b70082 0x118c237835b06ba 0xfa423185ef07d2 0x1c74119404586ba)))) (q (q (q (w 0x5860be82c68137 0x5842fe829d0ec9 0x11b40b0c3b70e7e 0x166a1adc4670922) (w 0x156c3f9831b0db2 0x3ec04a885f0236 0x1b6408085708637 0xd74008856286bb)) (q (w 0xc9403985770ace 0x10c414782c305f6 0x88c1d883b90636 0x86402083b70e7e) (w 0x3ec2ae8095084e 0x8540c6823309de 0x7741db849f0d66 0x124436a846f08da))) (q (q (w 0x2a41ad836508ce 0xd9436a814b0772 0xd6c1b2878506b6 0x56c0b381650136) (w 0x52c11183b902be 0x4602286d5031a 0x127c11d8491083d 0x16c403885bc80e7)) (q (w 0x112c2b5409b8b0e 0x8fc11385610136 0x109c10a82c702da 0x15741f98073093a) (w 0x20fc0d4816b045a 0xedc11183b1093e 0x440c6846d08ce 0x4c00c873f010a)))))))) (q (q (q (q (q (q (q (w 0x11436a80a9001a 0x15aa008c3b90296 0x158417d809b024a 0x8fc14782270586) (w 0x854163843102da 0x2141db83b1093e 0xee42ae81ad0e7e 0x6341168223093a)) (q (w 0xc9416187648027 0x127400981d1039e 0xedc39f82230762 0x1b54054800d06be) (w 0x11b400881630296 0x11b403983b9008a 0x127c0f8804508ce 0x58424e400d876e))) (q (q (w 0x119c23680730446 0x36022800d06ca 0xd4c236807308cd 0x127c0f84011801a) (w 0x11a42ad4013876e 0x382022c55d044e 0x12f426f82ff01ba 0x14d429d85f70962)) (q (w 0x159c2b684830bca 0x124035811b0aee 0x3ec10c815b003e 0x8fc02284ef04fe) (w 0x195c163816d0dde 0xd641b583b7093e 0x119c23781dd06ae 0x88c00880410daa)))) (q (q (q (w 0xee41a9846d0aba 0x4c1c482bf010a 0x341d8818d0e7e 0x89c27189088083) (w 0x1ac0ce81cf0bc6 0x1bbc11f801f0092 0x6b42ae82c702da 0xe2415f804102b2)) (q (w 0x1b540088013010a 0xd4c1ac835708da 0x88c1d883b9001a 0x360c683b70e7e) (w 0x88c00687670269 0x108416c82cc801b 0x6ba008c195005a 0x4e006822308c2))) (q (q (w 0x4d4009822301ad 0x1d440c986f68027 0x22fc368805e803f 0xb6009849f027a) (w 0x1060e2849f0f65 0x4c0e2849f0c71 0x161c2a0858a808b 0xbfc2ba405f8b06)) (q (w 0xf1c1e185f7073e 0x12d42eb850b03da 0xdac02f80e1096e 0xb3414482a706ca) (w 0x11bc248863b058a 0x11ac07f80ad10be 0x17f402482610f26 0x1f040d3886d02f2))))) (q (q (q (q (w 0x1140ad815d0ede 0xf7c1dc83b1076e 0x1040048331005a 0x4c0e2805b001a) (w 0x1061bc8074805b 0x7bc2c683f50e51 0x101c3b240458b02 0x10623986f70082)) (q (w 0x240c2c581bb008a 0x161c2c085890a8e 0xf7c0098223076e 0xec41dc85fb001a) (w 0x4c111804080b7 0xfd41fb82768083 0x155c2a988c7026e 0x6b40dd81a50a96))) (q (q (w 0xe34323405f8a12 0x134082838f00d7 0x17c2de85b50aaa 0x134035810480bf) (w 0x169c2d1854d03ce 0x109c20b824b00be 0x17e1ef84970936 0x118420b84910481)) (q (w 0x9dc2ec865480d7 0x155c2a98555118e 0xfc41c7870680e7 0x184c0f683c5045a) (w 0x139427484b50bae 0x1d60dd827909c6 0x16d408282610bed 0x92c03980750b7a)))) (q (q (q (w 0x41413088ea80e7 0x1cc2d385a30a9a 0x17c237806b093a 0x88c1db849f0082) (w 0xee42fd800d07be 0x16e016805b0762 0x4f4438815f0eb5 0xedc1b9805b00bf)) (q (w 0xb61d8802d0026 0x1f0202dc179100d 0xb40e3805b02ba 0x12c2a7402d8026) (w 0x12e2cc85b30b46 0x152c2ab80510aa5 0x14613b88c509ca 0x12e116804b0ac2))) (q (q (w 0x12c2c180510b01 0x8b447987cf02da 0x12c42382f08097 0x28c340824b08f2) (w 0xedc3e083f3080a 0x341ef80130446 0xee4016855d0762 0x5740b3875a8097)) (q (w 0x12e009804b0f82 0x1460af83df0f05 0x158413a86bd0abd 0x144215849d0496) (w 0x12c0d681d30fe6 0xf7c0098223076e 0xee4016855d001a 0x58c22a40138082)))))) (q (q (q (q (q (w 0x161a025c49f08b2 0x6d40224051864e 0x1162c489030b16 0x1584028856300ae) (w 0x1142c3405191e6 0x4041c78172808b 0x15ac02dc2ff119a 0x14402285670ac6)) (q (w 0xedc020822d0ac2 0x23cc2ae800d07be 0x4c1dc83b1005a 0x11602b805a8083) (w 0x11410c81e901d1 0x158c02b856b036a 0x3b41dc88f3076e 0x10400985670762))) (q (q (w 0x156c016855d0762 0x15c2da40138772 0x118446d402d8b16 0x88c346871d04b2) (w 0x1da2006c013001a 0x36006822308f6 0x7aa009c47b04d9 0x8a420e404183fe)) (q (w 0x127c39783da808b 0xdec1e9405187b2 0xca4199405b8d32 0x1ce47e85b480d7) (w 0x1d62ce80990b11 0x216047808d0c19 0xd2c3fb882b00e9 0x2361a5886b069a)))) (q (q (q (w 0xbfc2d9883b0b6d 0x18a43a9409b889e 0x2942ad40a390b2 0x1b206bc2190426) (w 0x10fc14b830705f2 0x37643a88ee80db 0x942074c259072d 0x34e0698243068a)) (q (w 0xc34189831d013d 0x27e1d3845f0d36 0x185a076c0cf0abd 0x150a07fc04f036e) (w 0x1b1412041018626 0x23d2082c25b03ca 0xd411440898112 0xa0c08484ee824b))) (q (q (w 0x426067813304d2 0x56e0ff81f704a9 0xec41e682650502 0x1a9412c84ee82bf) (w 0x4240af80cf026a 0x65a0afc3cd0792 0x1d540ba82e10022 0x97c1d9849f0866)) (q (w 0x1b220b0c1350023 0x22c357416588e6 0x5ae44e81450666 0x22447a83df0851) (w 0xed4247849300a2 0xf341e583a90766 0x1460b0805f0792 0x14444e816b1145))))) (q (q (q (q (w 0x5841d083b100be 0x5541a1405183d2 0x10820aac5610ad6 0x9c0bc8495024a) (w 0x13a40aa41258f6e 0x4942ae416b845a 0x18ac06f886f015a 0xb6c02887a102d6)) (q (w 0xbd40b0816505e2 0xf2c1d883b3093e 0xed40af852b0792 0x11ec08240518752) (w 0x392028c0510762 0xc5c02540e58c56 0x41634e81648097 0x1ffc2a688bf0ab9))) (q (q (w 0xfe2092c0490b2e 0x10c4082415f819e 0x782082c0510dee 0x4d20b0c42b0e02) (w 0x416028876b020a 0x9403b83cf0585 0x1c1c09240258632 0x96c0b0813480ef)) (q (w 0xa3421a804a824b 0x12e12d8135024a 0xfba092c01b0549 0x5160a2875b02ce) (w 0x157443783eb0b15 0x12d42eb86b502f2 0x4e427184e510be 0x5ae04a821904ee)))) (q (q (q (w 0x12d428b886f02e1 0x4b4143862282e7 0x162c11080731196 0x9e444d85c50b72) (w 0x15740b984e304ee 0x5ac1088137027a 0x17bc04a8125028a 0xecc1da849f03d2)) (q (w 0xb3c14482db0762 0x414116827680e7 0x922096c2590496 0x5e42fe804904fa) (w 0x56409f8603034e 0x2640c580e0827b 0x15740b98057027f 0x12d428b8171027a))) (q (q (w 0xb6c09b812d09c6 0x125c23780730aca 0xed4028825b026a 0xec4082824b04c2) (w 0x21ba09ec04b0766 0x4fe02b8565027e 0x5ae13b889b0671 0x162c23286550b11)) (q (w 0x12d42eb813f0b1a 0x5c60b584e309ca 0x69420181c500d1 0x13c41e0817908c2) (w 0x127c09e81710aba 0x11bc03982db0766 0x4d412c804b092e 0x9841da805104b6))))))) (q (q (q (q (q (q (w 0x1a61d881050496 0x138c25a813f0ab5 0x3242ae813d82d6 0x11bc16d807300d2) (w 0x4d412c804b092e 0x92c130805104b6 0x1a61da83b1020a 0x1ce1c8839301c9)) (q (w 0x964130852b00d1 0xed42954069876a 0x135c03b80e081cb 0xe440df40778b02) (w 0x25440787ff112e 0x17c2f781450aba 0xecc24f81e9024a 0xed42c083b10b4a))) (q (q (w 0xbb41c88078824b 0xa4420786a6828b 0x1ffc013855c82d7 0x165c0b581450092) (w 0x1dc25c84fb024a 0x16040f3857301ca 0xecc24f80690b4a 0x4d413081050762)) (q (w 0xb6c1da825904b6 0x1a621882890096 0x22c35a88d50155 0x144c2f7889d082e) (w 0x1de1d883b503d2 0x15c2072c86b07c1 0x1632092c7c90f16 0x145c092858b01ca)))) (q (q (q (w 0x138c09640e5896a 0x9c1ee804901ca 0x4f42ae80c903e2 0x159416d83b3093e) (w 0x964025849100ee 0x9841da825b026a 0x14ac1d881050496 0x1de1da825904c2)) (q (w 0x942ad82170aa9 0x21d400d801502ce 0x15740b68171118a 0x235402387ad0492) (w 0xb6c1da83b10006 0x138c2f183708193 0x8640b38277004a 0x1a3a092c3b50766))) (q (q (w 0x4dc0ae820f004a 0x1bc0b681250eb6 0x2ac09c81b1008e 0xecc02f85ef0aba) (w 0x392012c3b50762 0x157427180270092 0x1594116817104ee 0xaac16d83b5004a)) (q (w 0x11841d983b10192 0xa3c37f83dd07be 0x125c380846f0a56 0x4141d9849f00ee) (w 0x96c09a82610496 0x12c1da825900a2 0x9642b0402580d2 0x73c16f4025804a))))) (q (q (q (q (w 0x41408f815e804f 0x144012849b08f6 0x2bc07e81508097 0x17e2a585710b3e) (w 0x1a644784610849 0x4ec13f88dd1141 0x26409581df035a 0x156c067849f00be)) (q (w 0x5b420b832101f6 0x3342ae87f300d2 0x9c16d804b10ca 0xec41d9849f0aca) (w 0x126c23d8135093a 0x9e1da8051004a 0x12e0f480890bdd 0x17142cf813b02ad))) (q (q (w 0x6740d08273036a 0x4f409f84b9099e 0x156c02b804b0aca 0xb6c1da83b10a56) (w 0x41c1c980788097 0xa4c02b83390b3e 0xfd404c85a080bf 0x17c0da85310256)) (q (w 0x740bb405f80ae 0xfcc03a85e107da 0x127c0da85310256 0xce40ab859e803b) (w 0x30402f801d0b8a 0x1cc046401d80ae 0xbec1ed836b0a5e 0x178c2818523089e)))) (q (q (q (w 0x6741f984cd09a2 0x3ec2b581b50a62 0xecc24f8057003a 0xec42b282db076a) (w 0x157402584170ab6 0x1584215816d02f2 0xed423d8135004e 0x1274213849b08de)) (q (w 0x760288105004a 0x740f480b70ef1 0x5e420b855d0096 0x11bc08283b102da) (w 0x158424d847b026a 0x9424e842b004e 0x1184163401d80a2 0x126c1d9801d0482))) (q (q (w 0x460088051004a 0x1c9a00ec1310ab5 0x963a884bb02ca 0x1582013c3ab1155) (w 0x12e2ac8567021a 0x2032028c60b0b55 0xfd4028405f8886 0x7c012405187e6)) (q (w 0x10ac39683a2804b 0x94c3e140698876 0x4d4011884280e7 0x1a743a5407580e6) (w 0x158203bc4730976 0x2124147407991fe 0x1ac447940898f72 0x6aa046c0cf01f6)))))) (q (q (q (q (q (w 0x33c032406780ce 0x1e603c855a80cb 0x2be0a682a100bd 0x1abc35a825d10bd) (w 0x89409a817510f6 0x2de0d980030eb6 0x2fc09a825d10f5 0xc43a8189044a)) (q (w 0x2dc00c81b3000a 0x1a3c00e8542816f 0x15740b6841708ae 0x21cc13080be803b) (w 0x17bc04a801d0d6a 0xcec24f80030472 0x1a7c32f800503d2 0x7643a80cf016e))) (q (q (w 0x227422b806b05e5 0x204c0fd84170836 0x1a7c19d865f003a 0x5443a81e90036) (w 0x19c05b849f019e 0x11141dd83b300ca 0xa6200ec005030a 0x10243298309082a)) (q (w 0x59c32f833b081a 0x21d40f4801d0d3e 0x19c05780b7002a 0x33c222849f0776) (w 0x106c14c401d800a 0x103420488130612 0x1ea032c1670472 0x2fc06180c70d22)))) (q (q (q (w 0x105435a887308aa 0xc06782f30836 0x6c43a8061000a 0xb8c3fd83bb093e) (w 0x16fc38a85bc8037 0x1454275815480cf 0xc3c2b48067078e 0xdbc032801b05f6)) (q (w 0x86434f833b011a 0x1fec43a81e90766 0x1840028185019e 0x2bc171855d003a) (w 0x6c0a484e08037 0x5d4120401b803a 0xeec40480bf04ba 0x7a43fd8003000a))) (q (q (w 0x6cc43a8225026a 0x1fea00dc01b05c6 0x76171801b076e 0x186047808b0311) (w 0x1960f486d50676 0x17bc04781f910a1 0x6c412488730852 0xb2c17780090836)) (q (w 0x1941ef849f003a 0x7a417187fb001a 0x5e432d824080cf 0x7fc21485ef026a) (w 0x7a424f82fd010e 0x1c006806507be 0x15642e9856680d7 0xaa4239836f0ab6))))) (q (q (q (q (w 0x22740358189012a 0x19c1d983bb003a 0x1c17187fb001a 0x3c477406180c2) (w 0x23040be81930516 0xf7c030800909aa 0x1fec0f4800d00ca 0x2162007c01d05c6)) (q (w 0x128200ec5f50c2a 0x206c3794061801a 0x44402186aa80cf 0x1ae08880b28087) (w 0x21ca03dc3b90161 0x47404f408784c2 0x23645383208117 0x23e4568739056d))) (q (q (w 0x3d204fc4431015 0x1c942b1402b8056 0x14941b683d6815f 0x4ec38a851901f6) (w 0x15b41fa855f045a 0x19641b640b18ac2 0x121407d853907ae 0x1b9a05bc3f50e2a)) (q (w 0x2fe29d847f08de 0x156a061c24b0939 0xf5c200831311fe 0x13ac061827901f6) (w 0x2c405b8219017e 0x10c4429855d036a 0xddc34d836b0762 0x2c1be856d07ea)))) (q (q (w 0x2c62b080af05c6 0x150c09d81b70529 0x214c36b855f0aba 0xec400580b1019e) (w 0xfd405782e30d36 0x2be2b4837d0ada 0xc5c22d842d00b5 0xec4057856b0876)) (w 0x16e1bb869b06fa 0x16e02d83b10ebd 0xf4c422832d00cd 0x33c3b10616))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,256733218118647814),(5,14832820430),(6,1827031),(7,1695927),(8,1843423),(9,14765432989),(10,12282093703),(11,999917878961627271),(13,117661637206151),(14,279803768576604373966018437152),(15,16711909549),(17,1121528264047075497),(18,16711909592),(19,14295728285),(21,4503160451873007694020214525149323),(22,8855364983772758269967),(23,614090802156015483349516943504),(27,136905372737757),(31,6794887015853102773185244702056462),(32,14765465781),(33,66498484113164672034906260),(34,8781713152857452691594),(37,123158188490785),(40,7674710292319129362496),(42,53801368229771473083162638),(45,15101272279),(47,15503769766),(48,1949911),(50,15168356535),(51,8892366595152122937559),(52,132506319560910),(53,8191223650876835086475),(54,72845971954540616827347083),(56,279798327561762288056119066655),(57,12953493674),(58,9187559539074716237994),(59,1121517817613091000),(60,105563720646689),(61,968361891486474387),(62,1499309),(63,4543774792309250200229201235247240),(64,57124143269711187126960142),(65,11806208971389213605905),(66,16711377043),(67,12282314909),(68,15503925452),(69,1013431976378736785),(70,1121502422705201312),(71,16174776496),(72,69521425950597086451187859),(77,911198830801286066893874798640),(78,118761685508243),(79,1040449175492542598),(81,279805582297415733729571758112),(83,4340945741489597362302450498011150),(89,8191075032089131860107),(92,122056529404061),(103,1581239),(104,67103500276667713489895563),(105,74054823865564165884321946),(106,16040517779),(107,968374537144442910),(108,1121496924610199687),(110,1035929081647317142),(116,12684869665),(118,1581110),(127,279805581928444819058503049233),(128,123709286916112),(129,34155069282441684479819793),(132,12953428128),(133,85771571437601),(135,123154966519841),(148,299616552525263421529146122272),(160,1040455770481967273),(165,15168364691),(167,71939609680754869359984774),(169,14765531317),(173,117660697698485),(175,1116998822540869789),(176,132506252312745),(178,16711876777),(180,1072111387911702669827462397966),(183,11946680459),(187,12617752710),(189,10588822942266880737311),(192,100616858058920),(196,12282183830),(205,11142342363015744405542),(209,123155906789409),(215,16376365224),(220,26296202859679909463449626),(229,1117025213840203945),(234,1121502421430018193),(235,7084346957107501006992),(236,11946680477),(237,8855504605810728960144),(239,14206428078128464511811598),(246,7626800101776549316084055187292256),(250,15839174826),(254,136903963377845),(256,1008927827130237128),(258,11438017184404234190895),(260,4888650045273050160979254972973088),(262,279807093454649707523289243680),(266,1085498367248285876),(270,274748167525040156),(278,136352328237113),(283,1117025211692531885),(294,123709554942097),(295,16174751925),(298,134154781466802),(305,1121502422235340957),(309,1085491220154351776),(342,72844864978737964850069660),(345,1044962121170387122),(348,16175014089),(349,1008911880117420065),(352,12617859219),(360,490943492311810092),(361,136903694655658),(363,130857051988138),(366,435806883542358030672054009992),(370,9150512907648506642489),(371,29319698112943136233275424),(373,12322933991431280402446),(379,10551929453568162258970),(384,132506655138007),(386,111229661451817474295455761),(387,132505379938511),(392,121510397894811),(393,123709286916241),(394,1445780281935847462),(395,132506252378321),(399,1013430875927601309),(401,5030631860934739919246071394730128),(415,15168381141),(419,909833239614824618),(420,594279229088738093859889070252),(424,11409809565),(426,12617769099),(439,136354475982937),(441,1080987069696835665),(442,108202698242195238399959087),(447,136903762043084),(448,9187564039927511089312),(449,1121520017173250208),(458,195611453197918226425913270294),(498,12617973943),(499,108202661326189092844003375),(508,9150454355355659141277),(509,1085497268072218825),(510,9150404814658769526817),(511,15571148966),(517,1121528264047132849),(535,1117025214175510701),(542,74962293209714411527602344),(544,1117025214175502509),(546,1818831),(552,69521425806464304645660819),(553,16712081601),(568,526967340991578164),(597,3449143),(602,3383583),(605,16711876792),(606,3547423),(607,8191322730618527293575),(610,132505983885485),(611,15101305032),(612,16175038645),(613,14430150834),(617,34155991687194967395319822),(620,3383607),(623,3547447),(629,3547457),(631,9150454358654328406176),(640,3383639),(648,279807093454708262015361998880),(651,3383655),(652,127243907094936548807204902),(653,68611004897670781668360230),(656,11142297321521979711530),(661,105563720744993),(662,12987588805058301231136),(671,132504104632497),(676,1080969473349263407),(712,14832836817),(740,2941249),(742,9150621011627119288416),(743,126451958292585),(744,3088695),(745,436897544447172630),(746,1292568830941724704),(747,3449209),(753,3383599),(755,1035942827086372998),(756,29319698112917294823981078),(757,8781623074816718921863),(758,36573843430029008950460454),(759,100617260703894),(762,11806425149669892284448),(765,1008911880251637793),(766,12013617286),(767,968374535870070918),(771,16375980203),(772,914334089859023004),(773,16175136976),(774,16711827634),(775,19647258394216945615552526),(776,11946664090),(777,3514721),(780,123155906691105),(783,8117436675131752743052),(786,2547999),(799,15839584426),(802,132506252452049),(805,132504104575136),(807,19647110820264355939139598),(808,14508844000472858901004302),(809,74962293218737005958398120),(812,3481969),(816,932332543839166602),(817,118208171532426),(818,12416622746),(819,98967926169768),(823,100615985488010),(824,136352327213111),(825,972895730905194643),(826,136903694753973),(830,16175087786),(834,1548456),(836,15906619563),(838,16376365249),(842,1013428127551529110),(843,85771571175457),(845,123709622509772),(846,136904298930380),(850,1121515067424448672),(854,1851573),(855,12282282134),(858,12282314906),(859,106114483306650),(860,1013431976714641568),(861,15839469781),(862,126447528566823),(863,1013397337668722827),(866,134154781425835),(868,136905573990569),(869,999917328870744214),(871,26599578134303431016529942),(876,16926990841650492131688462),(880,29319698112917294823981070),(881,86871888756769),(882,136902151184556),(883,16376406221),(884,106115221414045),(888,67103352950441142543171730),(891,16712040668),(892,1121528264047132839),(893,67103352950441142543343774),(896,15839535317),(900,827009236169709322316370542671),(903,106114483200145),(905,136904366014676),(907,4888650045273050160963861810184224),(909,101167351980179),(910,15839494337),(911,86871888371745),(912,16376365213),(914,1843407),(916,34155991687204313848217632),(922,136354476007629),(926,15839584458),(927,15168364757),(931,12953403546),(932,8523395679932774531207),(933,9187577550176570228920),(936,16711909564),(939,1085491220154228896),(941,12349530278),(943,1892574),(944,1974494),(949,16711909557),(950,1121517267991314593),(951,16712007864),(953,136903694647468),(954,16376365229),(955,123159866687693),(957,16711827637),(963,16376144045),(964,123160135016604),(965,10551929453568162258958),(966,13023797680637055590422),(968,16175014092),(971,9150454358654328373421),(973,74961702850856957110714528),(975,15839232181),(976,117659959279639),(978,1612416774937829414),(980,8855473083357954695207),(981,851280391641473078),(983,15503802538),(986,9187347838004714799261),(989,119311374639250),(995,12617728147),(998,15973761197),(1000,130304208887976),(1004,118208238706835),(1005,8781690629910171271334),(1006,1099001468609331356),(1007,132504104665261),(1011,8523395679932774949014),(1013,8486511180284925698087),(1014,29319845682389375690997777),(1016,2040034),(1017,927828394320977935),(1020,114912791191690),(1021,1818702),(1024,968361891486318726),(1033,12416622762),(1034,1071958427885191337),(1036,121510397894802),(1038,7600878300365559554063),(1043,16712040636),(1046,106115020218528),(1048,130854300278953),(1052,12987016787981905813536),(1055,12953518256),(1058,8892344075504718643412),(1065,1818799),(1072,819742004003135622),(1076,16175038637),(1078,12617908399),(1079,10551893420373096783894),(1081,12617965738),(1083,828762948294205575),(1094,12148162714),(1095,12953469098),(1097,79167991570447),(1098,9150620988537844391975),(1100,11437373169657520111647),(1101,11806425149670160719904),(1104,8855473062466562695215),(1108,2040039),(1111,1013431976446197920),(1113,130855441146029),(1114,15839207605),(1116,255035295351214087569393582094),(1124,792356585258722879859044245536),(1127,869295894897696928),(1129,101167351873674),(1130,86871888846983),(1134,1040455773703315625),(1137,1396214294466838550),(1138,11437828095892047314966),(1143,1035928531287326854),(1145,123158188507169),(1147,9187577550176100253880),(1148,1121528811319795872),(1149,86867928686625),(1152,8302034751047320739985),(1157,103366375219334),(1168,72544035498842526474166311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546360,get4 s2546360 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546360 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x17ac339806d0011 0xe841e8800b087e 0x9ac1808067098e 0x214a033c05b0762) (w 0xfc175406d8762 0xa7c2b18303009e 0xd9c2b081b50522 0x16c033856b0762)) (q (w 0x2d42ac806d0aba 0x2be33180bb0012 0x2204ec05b0139 0x2bc07c809d002e) (w 0x276331805b0762 0x150c08b84bf1001 0x238a04ec3b1013a 0x67c26682490956))) (q (q (w 0x1ebc2af85690276 0xd40198095014a 0xec407a80f30092 0x1584036855d036a) (w 0x27405e80670ad6 0x15a412588b8815f 0x157c2b087af048a 0x3ec058c561036a)) (q (w 0x5a427f8708816f 0xcc2b18303016e 0x12401a80eb00c6 0x3ec05e8561036a) (w 0xd61d884448067 0x15ac058804f0ac6 0xfc17440b180ce 0xb2c2b18303009e)))) (q (q (q (w 0x15840da80b1058a 0x5f42ac80670ad6 0x3ec08980330bfe 0x2f435f8543015e) (w 0x1b42ae809d0006 0xce033856b00b6 0x3ec29583a907a9 0x13e392800a807f)) (q (w 0x25426581030201 0x19c2b583630df6 0xf4c019855b0ac2 0x8b401a85630762) (w 0xd602d804f004a 0xfd421882b30ad1 0x1ca424e846307e6 0x48c0dd82610e42))) (q (q (w 0xd419683130a86 0xcc01f8561045a 0x15ac1e982fb07aa 0x942b683b100ce) (w 0x127201ac05b009e 0x48c13080870826 0x12840f484cb0626 0xf541e98033006a)) (q (w 0xce1d8804f00b6 0x13418181b709a5 0x158c2ae813b07ea 0x1d7c39288530ad2) (w 0xcc067855f0762 0xd62b680670ad6 0xec40908901115d 0xd2201fc03300b6))))) (q (q (q (q (w 0x96408484ef105a 0x156c08c83d507b2 0xec401f8543006a 0xcc067806700b6) (w 0x4241698134806b 0xfe12c808d0d4a 0x912026c0cf0ed9 0x2a446a86750fa2)) (q (w 0x209c0b286730d2a 0x131c12c80cf0016 0xfc08f8119009a 0xd601a803300b6) (w 0x10ac15c86bb070d 0x13605a80f0807f 0x34c230848f0089 0x9841a886c503ca))) (q (q (w 0xeec1dc849f03b2 0x23ec077800301f6 0x13413885670096 0x3ec087804b00ba) (w 0x116138856711f6 0x114025826102ed 0x3ec05c404584e2 0x9c4025856711f6)) (q (w 0x2f407a4045808a 0x1f6425f800900b2 0x1362b380fb0e3e 0x13e0ea870f0f69) (w 0x1ca02cc25910d9 0x70c0de813502f2 0x11cc3cb405980b2 0x9640678607030e)))) (q (q (q (w 0x1d440ed879680b7 0x4bc12c80cf0e3a 0x314304834680bb 0x904084812100ba) (w 0x16412c805b0d6e 0x1b6229823680cf 0x422033c0cf00ce 0x108a033c0670232)) (q (w 0x11e423083af05aa 0x64402e8499018a 0x16441f87df0392 0x90435b810900ce) (w 0x1e1a02dc25900b6 0x4bc02d823508e6 0x1d202dc0cf0266 0x209c45487f1082e))) (q (q (w 0x176229805b04b2 0x15442de80ff0b61 0xdcc2c985bb0b36 0xbe067802e80cf) (w 0x1ce44986bd0ca1 0x4ec25582191131 0x6b445084b704fe 0x156c449807301c6)) (q (w 0x15743d0855f00e7 0x159401780fb0232 0x33c02e805904b2 0x5b425588e4805f) (w 0x4ec07181df096e 0x3b42b4889300eb 0x1642ae80fb04b2 0x156c06781190f42)))))) (q (q (q (q (q (w 0x93c27740878232 0x33c01780870502 0x204a017c05d04b2 0xa0427788b50d12) (w 0x33c008802f0242 0x13ba017c05d04b2 0x964067828102b6 0x79412a408780ba)) (q (w 0x1e341e1408d88f6 0x6e204ec55b0ace 0x73c13f8219071e 0x2742af855b00e6) (w 0x3ec1b7825903ba 0x16c0468135010e 0x1642ae87a1005e 0x1ce067856500ba))) (q (q (w 0x12d4285838b0785 0x90c05680df0d9e 0x9643d0855b00e6 0x159c04380fb06de) (w 0x33c2b2805d005e 0x1cc1dd844480e7 0x15b41828542813b 0xf1c28786590ad6)) (q (w 0x1cc08a809d06e6 0x3ec1b7855d0ace 0x164017805d010e 0x23429f808e805f) (w 0xffa017c02f04b2 0x237441f815902c6 0x23409a875f07be 0x8da017c02f00b6)))) (q (q (q (w 0x1bda02cc453019e 0x22a4205405b8016 0x10e4118807680e7 0x4d434281af0932) (w 0x158203bc00d00ba 0x13c30c4087808a 0x13e1df80fb0e3e 0x1482046c0cf09dd)) (q (w 0x184c1e3409d8306 0x2c617f82e6815f 0x21a05ac11f07f1 0x2de07d80110c96) (w 0x4bc099866706a1 0x192c15d85fb011e 0x73404740b981f6 0xaf41ec40b98172))) (q (q (w 0xa3a05ec43d08ba 0x11e405c8757074a 0x3ec21b849d0932 0xc5c05e40b9816e) (w 0x3ec21b812f0e02 0x9bc134818f0096 0xe0a025c0b70172 0x2de07d83810c8a)) (q (w 0x2e60258453010d 0x12c05c8011016d 0x9bc21b88268097 0x1fe401c8246816f) (w 0x158410f8209060e 0x86c10e40398876 0x13ac464808304f6 0x11541f983e30a3a))))) (q (q (q (q (w 0x22543f685b7060e 0x16b42e185bf0aae 0x18fc1ee84610072 0x199c162855d0cfa) (w 0x22cc0d681cd0382 0x4cc101843b011e 0x304025817f025e 0xea41cc8027016e)) (q (w 0x9bc24c846f093a 0x1b201cc059086e 0x13141d740598406 0x1274036c4990682) (w 0x20e01c843704be 0x82201bc037003d 0x146a05bc21f0876 0x4ec21d87cd00a2))) (q (q (w 0x11bc05b80518b52 0x11042ae825f0932 0x12c43484c707f6 0xdc21b8701062e) (w 0xdc33880590106 0x182a05bc0590106 0x145c21d87cd0f4a 0x2254338827709c6)) (q (w 0x157405b85ad0b86 0x131c18b83fb0882 0x21a401b84370e02 0x80c02580590106) (w 0x11bc02885ac806f 0x131c1fd84410aba 0x127424c8341062e 0x10dc01b824b104e)))) (q (q (q (w 0xc5433e405180b2 0xfcc2e1889504f6 0x182c10481ad0cce 0x4bc099843b085e) (w 0x11bc0258051086e 0x131c1fd84410aba 0x127424c8341062e 0x10dc01b824b104e)) (q (w 0x209c02c86710406 0x1b421b80370496 0xdc1258039093a 0x11140054037886e) (w 0xad43ed4039801a 0x1361dc804c8097 0x6d427386590899 0x87c13b40519136))) (q (q (w 0xa4c1fa85ec80b3 0xe6441c406d8276 0x18e031806a8107 0x4cc11288770eb5) (w 0x6b4125808e80d7 0x87c13d8059011f 0x1f340a0813480b3 0xf7c22481790d5a)) (q (w 0x1ae03580d8816f 0x128205cc3310011 0x38205ec4430022 0xa400040bf8baa) (w 0xbdc3c5820b1132 0x20c2000c4bd09be 0x8bc4674029893e 0x19c12b810a8183))))))) (q (q (q (q (q (q (w 0x18641c283bb0096 0x12e0678565093e 0x12c1da82570dc5 0x5640b1848908ea) (w 0xa140e782810182 0x3ec11788f90d4a 0x44043404b801a 0x1cc41f404b8096)) (q (w 0x1c4a033c453045e 0x812039c00d067e 0x30613b84e309b2 0x3042cd87ab0785) (w 0x158413b84e90c26 0x86411588150aba 0xdac033804b093e 0x3400887770112))) (q (q (w 0x92c03986bb082e 0x18340ee833d0ea2 0x15aa060c165066e 0x12c2b083f300a2) (w 0x1d44125842700ce 0x6942ae876f067a 0x8c24f80c10df2 0x443bb87910112)) (q (w 0x1cc35d8417001a 0x77430640c182ca 0x13641a682070656 0xf9c2b140c38a02) (w 0x30c3d083bb0ad2 0x157c28b800d0aca 0x15ac2b085f509c6 0xa42ae40c387ba)))) (q (q (q (w 0x1dbc10c822b0186 0x2240608385057a 0xdac3bb80730f22 0x44025800d02ca) (w 0xe44058402980ce 0x5bc469404b8146 0x11c2033c71b03d2 0x1f9a039c39d0736)) (q (w 0x226006828f0112 0x341b187490171 0x110c16b803b0e6a 0x10c439e82c900b6) (w 0xf7c39f8089017a 0x11ac18880408077 0x16e23d81e30426 0x1a610a80690991))) (q (q (w 0x226103862501bd 0xec00c82a300bd 0x28e2e884828033 0x1ca058c0d50941) (w 0x12141e181f3055e 0x12d42eb850b0906 0x37c2f48089096e 0x2261d6861e80e7)) (q (w 0x1ae205cc0bb0f8d 0x4413540bb8022 0x22e1d8808a8183 0x1b12026c04d0345) (w 0x1c01540c3801a 0xae04a8080800f 0x3407b80b30cc5 0x2c009408181f6))))) (q (q (q (q (w 0x33c006844507fa 0x42a027c04f0e3e 0x1a026c3bf009a 0x4d400482670062) (w 0x20403d86a5002e 0x13413180fb001a 0x18c3304007809e 0xa040638088802f)) (q (w 0x10c33186e501e6 0xde41bf809301a2 0x5c0058263000e 0x34026807b0102) (w 0x57a003c04f01f6 0x2c00386e90082 0x13403d8081002e 0x1e07d800d009e))) (q (q (w 0x1e00380350acd 0x1e0038035010d 0x5e00686cb051d 0x1bda018c47508d5) (w 0x11cc1b740358862 0x1dd409a4041801a 0x21ca021c6c903fa 0x1dea026c2250fa2)) (q (w 0x13403b86650622 0x13600686850932 0xdac24586c90086 0x44006836f0082) (w 0x10e130890a8083 0x6242f7805b0471 0x33c0b7866f00ce 0x10a027c00d03d2)))) (q (q (q (w 0x11bc051401b8036 0x9140ee80c3040e 0x8b403980ad0c22 0x15b4130801b0abe) (w 0x1042e98559001a 0x6c00787a08037 0x342b38045077a 0x3e008855b0ac2)) (q (w 0x2dc2ae401b809e 0xf7c034856b003a 0x1142b38041093e 0xeec2b18561076a) (w 0x10e00d822d001e 0x1c5c27482fb015d 0x12c2b5842b00b2 0x127c02185690526))) (q (q (w 0x342b2856d0082 0x15841da80450ace 0x157c00783bb0ac6 0xba007c01b045a) (w 0x1d2a007c00f001a 0x11cc00f801b809a 0x1daa00fc00f001a 0x3c23b800d0036)) (q (w 0x7c09a800f0052 0x36008800f0052 0x214a007c17b0f15 0x343b04011801a) (w 0x7e006875e8037 0x582014c09701c5 0x2ec3cd40418396 0xea4045811d0626)))))) (q (q (q (q (q (w 0x342504043801a 0xa60298028808b 0xd601a837f0049 0xd9c1b083310151) (w 0x4c05a404b801a 0x1112009c0cf0752 0x341b4404d801a 0x14e00683d2809f)) (q (w 0x1bc202cc00d01ed 0x34422405b801a 0x19e006832280c7 0x242034c00d08a1) (w 0x343fd4073801a 0x3600680b080ef 0x53a037c19900dd 0x442ae407b8332))) (q (q (w 0x2060cc88ee8023 0x75a034c19900d1 0x66403940898332 0x22e0cc80dc80e7) (w 0xd2048c0070ac9 0x20c37b40358016 0x83427484270c26 0x109c28840839136)) (q (w 0x92c3a888270732 0x162c2c180838106 0xc7a049c5810b0e 0x3ec34b80670752) (w 0xcbc0184067800e 0x1eec40c80248063 0x28e00e8562812f 0x602057c061005d)))) (q (q (q (w 0x79444640b184be 0x401482e48167 0x604c84df1132 0xa621581f50269) (w 0x23e327808f04ed 0xb7204cc417048d 0x1dcc0118385057e 0x1f7412d825f0d0a)) (q (w 0x26424c40b588e6 0x1bc01880b504c2 0xd400880090bfa 0xc623987f11152) (w 0x29c2cd80830b3d 0x17f401e80490db2 0x105420b824703ba 0x23dc24c80cb0432))) (q (q (w 0x11cc09382610e42 0x1e843f880110126 0xf601a88f30ac2 0x1bdc3b987890401) (w 0x914208825f04c2 0xc40be80450166 0xc601e87f1006a 0x183c10c824b11ed)) (q (w 0x11cc3f985490c9e 0xf600888f30126 0x17d411e821911ed 0x138c04b856b0c1a) (w 0x2b404280df096a 0x4404984730062 0x1e844798561007a 0x1b642af4031806a))))) (q (q (q (q (w 0x23dc10c856300ae 0x1e84008809308e6 0x12630681dd11e6 0x11c37b859100fd) (w 0x8402287770822 0x98434287730046 0x1fc43bd804904be 0xd43d08561007a)) (q (w 0x25c01880031152 0xe01a8031000a 0xd403580ab0101 0x4400f807d001a) (w 0x105c1888246800b 0x8c424c81e50ef6 0x12ec0b280250d0a 0x1e42006c7f108e6))) (q (q (w 0xd400680030eee 0x1b9c34e4003800a 0xd400680030043 0x1ea001c473000a) (w 0x4422183df0536 0x8e04d81ec800b 0x139427385d70cb2 0x142b081b50bea)) (q (w 0x11e42138431051e 0x4424d849d08de 0x2a2002c56b045a 0x961ef803b0296) (w 0x6d4028809b0b99 0x11bc2e781288063 0x15b40188427092e 0x2c00280318496)))) (q (q (q (w 0x15842fa84e70cb2 0xc116856b004a 0x8a002c01111e6 0x126c24e846f084e) (w 0x13942eb81b50062 0x15842fa84e70cb2 0x2c00888f3045a 0x15ac00180050032)) (q (w 0x440e80e2800b 0xa441a78505097a 0x156c04f807b026e 0x1594008844307be) (w 0x167c3d4800e8003 0x158c00e858b005a 0x23cc11685610ace 0x21bc24285b6801f))) (q (q (w 0x141428084bd0a66 0x17c1f98291069e 0x1f3409a814707fe 0xf7c2ad80010d5a) (w 0x1e841b7800f0886 0x8b400880050aca 0x182000c8f30006 0x138c04740058876)) (q (w 0x158c4378057096a 0x143d085610ab6 0x8b400888f30002 0x179c02540018006) (w 0xcc000400580a6 0xe54490864e801f 0x156c2b1855f00ae 0x10a00cc22d0ac2)))))))) (q (q (q (q (q (w 0x14ac03c80e9004e 0xea415681348047 0x194c06080630f3e 0x10401f87010d0a) (w 0x8c00c843b0856 0x405e800f0f42 0x1ad2000c0030022 0x1c405f816d015a)) (q (w 0x6d403b855b00ae 0x15c015400f8022 0x8642ad808b07ca 0x1dc00881b5001e) (w 0x3e47985610ad6 0x7a402b80550ad5 0x15842ad801100ee 0x6c00f800f0046))) (q (q (w 0xeba000c0030002 0x1ddc35d86f706a2 0x1fc400684110832 0xe0008035008a) (w 0x173c168809d0b41 0x1ca42b483350562 0x14b417f801d0136 0x196427185e3036a)) (q (w 0x17d4274861309ce 0x16fc2e68518801f 0x442cd87eb0b76 0x6400785628033) (w 0x1c2fa84e5003e 0x8b42b080110ad6 0x28c2b5400f8006 0x3c1b78567010e)))) (q (q (q (w 0x442b08003045a 0x3e01980038036 0x3c23980210019 0x17241ba400d8006) (w 0x15ac2b483f50bea 0x6600885630ada 0xa4329824d0111 0x10ac020803f006e)) (q (w 0x6400ec43b0022 0x158405e800f0aca 0x34000822d0006 0x158c0368568801f) (w 0x9342b5856d06d6 0x2442b0800100ce 0x7411680030022 0x40078007017a))) (q (q (w 0xe2af800d0006 0x6042f1816d0335 0x17d409b814309c6 0x1cc2b580090d5e) (w 0x36c00880a501ae 0x7c03e81e902de 0x21cc0a180b0801b 0x19405084190d5e)) (q (w 0x7a40b7800d0012 0x1584000804501aa 0x5402c400d8006 0x7c03480090cde) (w 0x3ec0f4801102de 0x4001801b001a 0x1d42dd4001809a 0x156c3f983730dc2))))) (q (q (q (w 0x25443088d50236 0x118c02d801706d6 0x1d1c44782c1015a 0x10c42098479011a) (w 0x2c38e868d02a6 0xd400d82590022 0x33c0578443005e 0x4067855f0002)) (q (w 0x1d1c46a80048007 0x1c7421884130d36 0xd406780130016 0x401780af0886) (w 0x2001c04d0006 0x118c027400580ba 0x223c004829d01ce 0x11e4046828f0e8e))) (q (q (w 0x1a340a984310826 0xe405c849d06aa 0x1400080af04b2 0xe000802f0006) (w 0x40018007005d 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h12 h61 h76 h95 h109 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u45 := (R (R (R Z3930 u12 12) u76 76) u109 109)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u53 := (R u63 (R u61 (R u45 Z3138 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have u93 := (R (R (R Z3924 u12 12) u29 29) u76 76)
  have u117 := (R (R (R Z3935 u12 12) u53 53) u76 76)
  have u121 := (R (R (R Z3937 u12 12) u57 57) u76 76)
  have u126 := (R (R (R Z3939 u12 12) u62 62) u76 76)
  have good : Claims4 f s2546360 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1332 82),Z2690,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z420 1),(R (R Z1655 u95 95) u128 128),(R (R Z3093 u59 59) u64 64),(R u1 Z420 1)⟩,⟨Z781,Z2020,Z3716,Z781⟩,⟨(R u18 Z1081 18),Z2261,Z3966,(R u18 Z1081 18)⟩⟩,⟨⟨Z173,Z1407,(R (R u117 Z2750 117) u125 125),Z173⟩,⟨Z555,Z1791,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z555⟩,⟨Z823,Z2059,Z3813,Z823⟩,⟨(R (R Z1155 u31 31) u55 55),(R u126 Z2367 126),Z4048,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z287,(R (R (R u93 Z1495 93) u95 95) u125 125),(R u127 Z2841 127),Z287⟩,⟨Z671,(R u98 Z1841 98),Z3491,Z671⟩,⟨Z950,(R u98 Z2160 98),Z3881,Z950⟩,⟨Z1212,(R (R Z2456 u47 47) u64 64),Z4154,Z1212⟩⟩,⟨⟨Z333,(R u126 (R u93 Z1536 93) 126),(R u121 Z2947 121),Z333⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1949 98),Z3602,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1008 82),(R Z2217 u123 123),(R (R Z3925 u12 12) u76 76),(R u82 Z1008 82)⟩,⟨(R u93 Z1262 93),(R (R Z2615 u55 55) u59 59),(R u93 Z1262 93),(R u93 Z1262 93)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1366 u31 31) u59 59),(R Z2695 u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),(R (R Z3119 u123 123) u128 128),(R u65 Z446 65)⟩,⟨Z791,Z2043,Z3756,Z791⟩,⟨(R u82 Z1107 82),(R Z2275 u76 76),Z3975,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1427,(R (R (R Z2778 u50 50) u53 53) u62 62),(R u1 Z205 1)⟩,⟨(R Z559 u76 76),(R Z1796 u97 97),Z3328,(R Z559 u76 76)⟩,⟨(R Z828 u76 76),Z2063,Z3830,(R Z828 u76 76)⟩,⟨(R Z1180 u95 95),(R u126 Z2371 126),Z4073,(R Z1180 u95 95)⟩⟩,⟨⟨Z300,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u127 Z2850 127),Z300⟩,⟨Z706,(R u117 Z1881 117),Z3519,Z706⟩,⟨Z960,Z2185,Z3900,Z960⟩,⟨Z1222,Z2462,Z1222,Z1222⟩⟩,⟨⟨Z348,(R u126 Z1541 126),(R (R (R u121 Z2960 121) u123 123) u125 125),Z348⟩,⟨Z752,(R (R Z1982 u47 47) u55 55),Z3618,Z752⟩,⟨(R u82 Z1012 82),(R Z2222 u123 123),(R (R Z3934 u12 12) u76 76),(R u82 Z1012 82)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z2633,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1389 u95 95) u123 123),(R u117 Z2727 117),(R u65 Z118 65)⟩,⟨(R u65 Z452 65),Z1746,(R u126 Z3221 126),(R u65 Z452 65)⟩,⟨Z806,Z2051,Z3762,Z806⟩,⟨(R u82 Z1115 82),(R u61 (R u45 Z2293 45) 61),Z4019,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1441 u76 76),(R u126 (R u117 Z2787 117) 126),(R u65 Z231 65)⟩,⟨Z645,(R u34 Z1813 34),Z3339,Z645⟩,⟨(R u82 Z907 82),(R u121 Z2106 121),Z3854,(R u82 Z907 82)⟩,⟨Z1187,(R u127 Z2414 127),Z4105,Z1187⟩⟩,⟨⟨Z316,(R (R Z1525 u29 29) u62 62),(R (R Z2884 u55 55) u64 64),Z316⟩,⟨Z719,(R u34 Z1922 34),Z3542,Z719⟩,⟨(R Z966 u81 81),(R (R Z2196 u47 47) u59 59),Z3909,(R Z966 u81 81)⟩,⟨Z1226,Z2476,Z1226,Z1226⟩⟩,⟨⟨Z377,Z1606,(R (R (R Z2990 u50 50) u57 57) u62 62),Z377⟩,⟨(R Z771 u95 95),Z2005,Z3635,(R Z771 u95 95)⟩,⟨(R u93 Z1051 93),Z2231,Z3944,(R u93 Z1051 93)⟩,⟨(R u18 Z1293 18),(R Z2646 u123 123),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1394,(R u117 Z2739 117),(R u65 Z128 65)⟩,⟨Z531,Z1779,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z531⟩,⟨Z813,Z2055,Z3787,Z813⟩,⟨Z1129,Z2329,Z4038,Z1129⟩⟩,⟨⟨(R u65 Z238 65),(R Z1446 u76 76),(R u126 Z2799 126),(R u65 Z238 65)⟩,⟨(R u93 Z652 93),(R u98 Z1836 98),Z3464,(R u93 Z652 93)⟩,⟨Z934,(R u98 Z2148 98),Z3862,Z934⟩,⟨Z1199,(R u127 Z2427 127),Z4120,Z1199⟩⟩,⟨⟨Z328,(R u126 (R u93 Z1530 93) 126),(R Z2909 u128 128),Z328⟩,⟨Z723,(R u98 Z1938 98),Z3572,Z723⟩,⟨(R u82 Z997 82),Z2203,(R (R Z3918 u12 12) u76 76),(R u82 Z997 82)⟩,⟨Z1230,(R Z2486 u128 128),Z1230,Z1230⟩⟩,⟨⟨Z402,(R (R Z1630 u31 31) u64 64),(R u126 (R u121 Z2997 121) 126),Z402⟩,⟨(R Z776 u95 95),Z2009,Z3680,(R Z776 u95 95)⟩,⟨(R u117 (R u93 Z1064 93) 117),Z2252,Z3955,(R u117 (R u93 Z1064 93) 117)⟩,⟨(R u82 Z1319 82),(R Z2670 u50 50),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1341,Z2691,(R u65 Z24 65)⟩,⟨(R u1 Z423 1),(R (R Z1656 u95 95) u128 128),(R (R Z3094 u59 59) u64 64),(R u1 Z423 1)⟩,⟨Z785,Z2021,Z3719,Z785⟩,⟨(R u18 Z1083 18),Z2266,Z3969,(R u18 Z1083 18)⟩⟩,⟨⟨Z177,Z1421,(R (R u117 Z2751 117) u125 125),Z177⟩,⟨Z556,Z1792,Z3317,Z556⟩,⟨(R Z824 u76 76),Z2060,Z3826,(R Z824 u76 76)⟩,⟨Z1156,Z2368,Z4067,Z1156⟩⟩,⟨⟨Z293,(R (R (R u93 Z1496 93) u95 95) u125 125),(R u127 (R u117 Z2843 117) 127),Z293⟩,⟨Z700,Z1850,Z3493,Z700⟩,⟨Z951,(R u98 Z2161 98),(R (R Z3895 u12 12) u76 76),Z951⟩,⟨Z1213,(R (R Z2458 u47 47) u64 64),Z4156,Z1213⟩⟩,⟨⟨Z341,Z1538,(R u121 Z2948 121),Z341⟩,⟨(R (R Z749 u31 31) u47 47),Z1958,Z3614,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),(R Z2219 u123 123),(R (R Z3928 u12 12) u76 76),(R u82 Z1009 82)⟩,⟨(R u121 Z1265 121),(R (R Z2616 u55 55) u59 59),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1367 u31 31) u59 59),(R Z2696 u114 114),(R u65 Z115 65)⟩,⟨(R u65 Z447 65),(R u98 Z1736 98),(R (R Z3120 u123 123) u128 128),(R u65 Z447 65)⟩,⟨Z792,Z2045,Z3758,Z792⟩,⟨(R u82 Z1108 82),(R u61 (R u45 Z2282 45) 61),Z3977,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1429,(R u126 (R u117 Z2781 117) 126),(R u65 Z221 65)⟩,⟨(R Z560 u76 76),(R Z1798 u97 97),Z3333,(R Z560 u76 76)⟩,⟨(R Z829 u76 76),Z2064,Z3831,(R Z829 u76 76)⟩,⟨(R Z1181 u95 95),(R u126 Z2374 126),Z4075,(R Z1181 u95 95)⟩⟩,⟨⟨Z308,Z1500,(R (R Z2880 u55 55) u64 64),Z308⟩,⟨Z712,(R u117 Z1894 117),Z3536,Z712⟩,⟨Z962,(R (R Z2191 u47 47) u59 59),Z3901,Z962⟩,⟨Z1223,Z2463,Z1223,Z1223⟩⟩,⟨⟨Z350,(R u126 Z1542 126),(R (R (R u121 Z2961 121) u123 123) u125 125),Z350⟩,⟨Z755,(R (R Z1983 u47 47) u55 55),Z3619,Z755⟩,⟨Z1021,Z2223,(R (R Z3936 u12 12) u76 76),Z1021⟩,⟨(R u121 Z1277 121),(R Z2641 u123 123),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1390 u95 95) u123 123),(R u117 Z2730 117),(R u65 Z125 65)⟩,⟨(R (R Z509 u66 66) u76 76),Z1763,(R u126 Z3222 126),(R (R Z509 u66 66) u76 76)⟩,⟨Z807,Z2052,Z3763,Z807⟩,⟨(R u82 Z1120 82),(R u61 (R u45 Z2295 45) 61),Z4025,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1443 u76 76),(R u126 (R u117 Z2788 117) 126),(R u65 Z232 65)⟩,⟨Z646,(R u98 Z1826 98),Z3399,Z646⟩,⟨(R u82 Z910 82),(R (R Z2112 u97 97) u109 109),Z3858,(R u82 Z910 82)⟩,⟨Z1190,(R u127 Z2416 127),Z4108,Z1190⟩⟩,⟨⟨Z318,(R u93 Z1527 93),Z2898,Z318⟩,⟨Z720,(R u98 Z1932 98),Z3543,Z720⟩,⟨(R u18 Z971 18),Z2197,Z3912,(R u18 Z971 18)⟩,⟨Z1227,(R Z2482 u128 128),Z1227,Z1227⟩⟩,⟨⟨Z395,Z1617,(R u126 (R u121 Z2992 121) 126),Z395⟩,⟨(R Z773 u95 95),Z2006,Z3639,(R Z773 u95 95)⟩,⟨(R u93 Z1057 93),Z2235,Z3946,(R u93 Z1057 93)⟩,⟨(R u18 Z1297 18),Z2647,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1395,(R u117 Z2745 117),(R u65 Z129 65)⟩,⟨Z550,Z1780,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z550⟩,⟨Z817,Z2056,Z3789,Z817⟩,⟨(R (R Z1151 u31 31) u55 55),(R u45 Z2330 45),Z4041,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R u93 Z1478 93),(R u127 (R u117 Z2834 117) 127),(R u65 Z239 65)⟩,⟨(R u93 Z656 93),(R u98 Z1837 98),Z3465,(R u93 Z656 93)⟩,⟨Z935,(R u98 Z2151 98),Z3864,Z935⟩,⟨Z1202,(R u127 Z2428 127),Z4135,Z1202⟩⟩,⟨⟨Z329,(R u126 (R u93 Z1533 93) 126),(R Z2910 u128 128),Z329⟩,⟨Z724,(R u98 Z1942 98),Z3575,Z724⟩,⟨(R u82 Z998 82),Z2207,(R (R Z3919 u12 12) u76 76),(R u82 Z998 82)⟩,⟨Z1231,(R Z2487 u128 128),Z1231,Z1231⟩⟩,⟨⟨Z403,(R (R Z1631 u31 31) u64 64),(R u126 (R u121 Z2998 121) 126),Z403⟩,⟨Z777,Z2011,Z3684,Z777⟩,⟨(R u117 Z1065 117),Z2254,Z3957,(R u117 Z1065 117)⟩,⟨(R u82 Z1323 82),Z2679,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1363 u31 31) u59 59),Z2692,(R u65 Z25 65)⟩,⟨(R u65 Z440 65),(R (R Z1657 u95 95) u128 128),(R (R Z3096 u59 59) u64 64),(R u65 Z440 65)⟩,⟨Z786,Z2031,Z3724,Z786⟩,⟨(R u18 Z1087 18),(R Z2271 u76 76),Z3970,(R u18 Z1087 18)⟩⟩,⟨⟨Z186,Z1424,(R (R u117 Z2752 117) u125 125),Z186⟩,⟨Z557,(R Z1794 u97 97),Z3324,Z557⟩,⟨(R Z825 u76 76),Z2061,Z3828,(R Z825 u76 76)⟩,⟨(R Z1177 u95 95),(R u126 Z2369 126),Z4068,(R Z1177 u95 95)⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R u93 Z1497 93) u95 95) u125 125),(R u127 (R u117 Z2846 117) 127),(R Z296 u66 66)⟩,⟨Z701,Z1852,Z3495,Z701⟩,⟨Z952,(R u98 Z2163 98),Z3896,Z952⟩,⟨Z1214,(R (R Z2459 u47 47) u64 64),Z4163,Z1214⟩⟩,⟨⟨Z344,(R u126 Z1539 126),(R u121 Z2958 121),Z344⟩,⟨(R (R Z750 u31 31) u47 47),Z1959,Z3616,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1010 82),(R Z2220 u123 123),(R (R Z3929 u12 12) u76 76),(R u82 Z1010 82)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z2619 u55 55) u59 59),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1369,(R Z2697 u114 114),(R u65 Z116 65)⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),(R (R Z3122 u123 123) u128 128),(R u65 Z449 65)⟩,⟨Z793,Z2046,Z3760,Z793⟩,⟨(R u82 Z1109 82),(R u61 (R u45 Z2284 45) 61),Z3979,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1433,(R u117 Z2782 117),(R u65 Z225 65)⟩,⟨Z618,Z1799,Z3335,Z618⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u121 Z2093 121),Z3832,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,(R u126 Z2375 126),Z4077,Z1182⟩⟩,⟨⟨Z309,Z1512,(R (R Z2881 u55 55) u64 64),Z309⟩,⟨Z713,(R (R Z1900 u97 97) u109 109),Z3539,Z713⟩,⟨Z963,(R (R Z2193 u47 47) u59 59),Z3903,Z963⟩,⟨Z1224,Z2465,Z1224,Z1224⟩⟩,⟨⟨Z351,(R u126 Z1545 126),(R (R (R u121 Z2964 121) u123 123) u125 125),Z351⟩,⟨Z757,(R (R Z1984 u47 47) u55 55),Z3620,Z757⟩,⟨Z1023,Z2226,(R (R Z3938 u12 12) u76 76),Z1023⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z2642 u123 123),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),(R u117 Z2732 117),(R u65 Z126 65)⟩,⟨Z512,(R Z1770 u33 33),(R u126 Z3223 126),Z512⟩,⟨Z811,Z2053,Z3764,Z811⟩,⟨(R u82 Z1121 82),(R u61 (R u45 Z2296 45) 61),Z4030,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1444 u76 76),(R u126 Z2793 126),(R u65 Z233 65)⟩,⟨(R u93 Z647 93),(R u98 Z1827 98),Z3460,(R u93 Z647 93)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2128 34),Z3860,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1191,(R u127 Z2418 127),Z4110,Z1191⟩⟩,⟨⟨Z319,(R u93 Z1528 93),(R Z2906 u128 128),Z319⟩,⟨Z721,(R u98 Z1936 98),Z3559,Z721⟩,⟨(R u18 Z972 18),Z2200,Z3914,(R u18 Z972 18)⟩,⟨Z1228,(R Z2484 u128 128),Z1228,Z1228⟩⟩,⟨⟨Z400,(R (R Z1628 u31 31) u64 64),(R u121 Z2994 121),Z400⟩,⟨(R Z774 u95 95),Z2007,Z3641,(R Z774 u95 95)⟩,⟨(R u117 (R u93 Z1058 93) 117),Z2240,Z3949,(R u117 (R u93 Z1058 93) 117)⟩,⟨(R u18 Z1299 18),Z2652,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1399,(R (R u117 Z2747 117) u125 125),(R u65 Z130 65)⟩,⟨Z551,Z1781,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z551⟩,⟨Z818,Z2057,Z3792,Z818⟩,⟨(R (R Z1153 u31 31) u55 55),(R u45 Z2331 45),Z4044,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z244,(R u93 Z1479 93),(R u127 Z2837 127),Z244⟩,⟨(R u93 Z658 93),(R u98 Z1839 98),Z3467,(R u93 Z658 93)⟩,⟨Z948,(R u98 Z2154 98),Z3866,Z948⟩,⟨Z1210,(R Z2430 u109 109),Z4137,Z1210⟩⟩,⟨⟨Z331,(R u93 Z1534 93),(R Z2911 u128 128),Z331⟩,⟨Z735,(R u98 Z1944 98),Z3578,Z735⟩,⟨(R u82 Z1000 82),Z2209,(R (R Z3922 u12 12) u76 76),(R u82 Z1000 82)⟩,⟨Z1235,Z2488,Z1235,Z1235⟩⟩,⟨⟨Z404,Z1644,(R u126 Z3004 126),Z404⟩,⟨Z779,Z2016,Z3686,Z779⟩,⟨(R u117 (R u93 Z1069 93) 117),Z2255,Z3959,(R u117 (R u93 Z1069 93) 117)⟩,⟨(R u82 Z1325 82),Z2680,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1364 u31 31) u59 59),Z2693,(R u65 Z28 65)⟩,⟨(R u65 Z443 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3118 u123 123) u128 128),(R u65 Z443 65)⟩,⟨Z787,Z2040,Z3733,Z787⟩,⟨(R u82 Z1103 82),(R Z2273 u76 76),Z3972,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1425,Z2753,(R (R Z191 u66 66) u76 76)⟩,⟨Z558,(R Z1795 u97 97),Z3325,Z558⟩,⟨(R Z826 u76 76),Z2062,Z3829,(R Z826 u76 76)⟩,⟨(R Z1179 u95 95),Z2370,Z4070,(R Z1179 u95 95)⟩⟩,⟨⟨(R Z298 u66 66),(R (R u93 Z1498 93) u125 125),(R u127 (R u117 Z2847 117) 127),(R Z298 u66 66)⟩,⟨Z705,(R u45 Z1867 45),Z3496,Z705⟩,⟨Z953,Z2170,Z3897,Z953⟩,⟨Z1215,(R (R Z2460 u47 47) u64 64),Z1215,Z1215⟩⟩,⟨⟨Z345,Z1540,(R (R (R u121 Z2959 121) u123 123) u125 125),Z345⟩,⟨Z751,(R (R Z1979 u47 47) u55 55),Z3617,Z751⟩,⟨(R u82 Z1011 82),(R Z2221 u123 123),(R (R Z3931 u12 12) u76 76),(R u82 Z1011 82)⟩,⟨(R u93 Z1273 93),(R (R Z2620 u55 55) u59 59),(R u93 Z1273 93),(R u93 Z1273 93)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1388 u95 95),(R Z2699 u114 114),(R u65 Z117 65)⟩,⟨(R u65 Z450 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u126 Z3220 126),(R u65 Z450 65)⟩,⟨Z797,Z2047,Z3761,Z797⟩,⟨(R u82 Z1113 82),(R u61 (R u45 Z2286 45) 61),Z4017,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1438,(R u117 Z2783 117),(R u65 Z227 65)⟩,⟨(R u45 Z622 45),(R u34 Z1811 34),Z3337,(R u45 Z622 45)⟩,⟨(R u82 Z906 82),(R u121 Z2100 121),Z3848,(R u82 Z906 82)⟩,⟨Z1184,(R Z2377 u109 109),Z4103,Z1184⟩⟩,⟨⟨Z310,Z1514,(R (R Z2883 u55 55) u64 64),Z310⟩,⟨Z718,Z1905,Z3540,Z718⟩,⟨(R Z964 u81 81),(R (R Z2195 u47 47) u59 59),Z3906,(R Z964 u81 81)⟩,⟨Z1225,Z2468,Z1225,Z1225⟩⟩,⟨⟨Z352,(R u126 Z1546 126),Z2965,Z352⟩,⟨Z763,Z1999,Z3632,Z763⟩,⟨(R (R (R Z1048 u17 17) u29 29) u53 53),Z2229,Z3940,(R (R (R Z1048 u17 17) u29 29) u53 53)⟩,⟨(R u18 Z1290 18),(R Z2645 u123 123),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1393 u95 95) u123 123),(R u117 Z2733 117),(R u65 Z127 65)⟩,⟨Z529,Z1777,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z529⟩,⟨Z812,Z2054,Z3784,Z812⟩,⟨Z1126,(R (R u45 Z2298 45) u47 47),Z4035,Z1126⟩⟩,⟨⟨(R u65 Z237 65),(R Z1445 u76 76),(R u126 Z2794 126),(R u65 Z237 65)⟩,⟨(R u93 Z650 93),(R u98 Z1828 98),Z3463,(R u93 Z650 93)⟩,⟨Z917,(R u98 Z2145 98),Z3861,Z917⟩,⟨Z1192,(R u127 Z2425 127),Z4112,Z1192⟩⟩,⟨⟨Z320,(R u93 Z1529 93),(R Z2907 u128 128),Z320⟩,⟨Z722,(R u98 Z1937 98),Z3560,Z722⟩,⟨(R u18 Z983 18),Z2201,Z3916,(R u18 Z983 18)⟩,⟨Z1229,(R Z2485 u128 128),Z1229,Z1229⟩⟩,⟨⟨Z401,(R (R Z1629 u31 31) u64 64),(R u121 Z2995 121),Z401⟩,⟨(R Z775 u95 95),Z2008,Z3644,(R Z775 u95 95)⟩,⟨(R u93 Z1063 93),Z2250,Z3952,(R u93 Z1063 93)⟩,⟨(R u82 Z1316 82),Z2655,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z139,Z1401,(R (R u117 Z2748 117) u125 125),Z139⟩,⟨Z554,Z1790,(R u127 Z3260 127),Z554⟩,⟨Z819,Z2058,Z3794,Z819⟩,⟨(R (R Z1154 u31 31) u55 55),(R u45 Z2333 45),Z4046,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z262,(R u93 Z1490 93),(R u127 Z2840 127),Z262⟩,⟨(R Z666 u109 109),(R u98 Z1840 98),Z3489,(R Z666 u109 109)⟩,⟨Z949,(R u98 Z2157 98),Z3868,Z949⟩,⟨Z1211,Z2435,Z4139,Z1211⟩⟩,⟨⟨Z332,(R u126 (R u93 Z1535 93) 126),(R u121 Z2946 121),Z332⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1948 98),Z3579,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1007 82),Z2214,(R (R Z3923 u12 12) u76 76),(R u82 Z1007 82)⟩,⟨(R (R (R Z1260 u17 17) u29 29) u57 57),(R u121 (R u117 Z2525 117) 121),(R (R (R Z1260 u17 17) u29 29) u57 57),(R (R (R Z1260 u17 17) u29 29) u57 57)⟩⟩,⟨⟨Z405,(R (R Z1654 u95 95) u128 128),(R (R Z3092 u59 59) u64 64),Z405⟩,⟨Z780,Z2019,Z3688,Z780⟩,⟨Z1076,Z2257,Z3964,Z1076⟩,⟨(R u82 Z1329 82),Z2683,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
