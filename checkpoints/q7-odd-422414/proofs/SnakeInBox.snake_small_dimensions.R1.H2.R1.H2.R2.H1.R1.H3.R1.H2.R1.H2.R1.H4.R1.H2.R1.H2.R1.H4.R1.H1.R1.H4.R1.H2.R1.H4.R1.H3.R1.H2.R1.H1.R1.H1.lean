import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2563516 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906349229) (lf 194620672491619) (lf 141838208024582)) (node (lf 96217938911371) (lf 499771) (lf 206715166064696) (lf 96217938911371)) (node (lf 101715094462601) (lf 120410416439435) (lf 3244381) (lf 101715094462601)) (node (lf 87421510402190) (lf 48934106587159) (lf 1785946) (lf 87421510402190))) (node (node (lf 13355835527) (lf 401449) (lf 860263) (lf 13355835527)) (node (lf 114910844559501) (lf 4228358193) (lf 3514795) (lf 114910844559501)) (node (lf 32437673615371) (lf 15906480269) (lf 3375473) (lf 32437673615371)) (node (lf 10805813393) (lf 14564384981) (lf 10805813393) (lf 10805813393))) (node (node (lf 2885902347) (lf 4094107701) (lf 892973) (lf 2885902347)) (node (lf 14161207443) (lf 12027664488512367419398) (lf 3359023) (lf 14161207443)) (node (lf 120409073901723) (lf 14027448525) (lf 3359103) (lf 120409073901723)) (node (lf 3825606697) (lf 120960977617050) (lf 3825606697) (lf 3825606697))) (node (node (lf 918828892453707914) (lf 3825541145) (lf 134156727894194) (lf 918828892453707914)) (node (lf 47830836371463) (lf 14564270279) (lf 3178821) (lf 47830836371463)) (node (lf 121508719730837) (lf 133605361344659) (lf 86871887822876) (lf 121508719730837)) (node (lf 10994736874783114616842) (lf 995415378645057692) (lf 10994736874783114616842) (lf 10994736874783114616842)))) (node (node (node (lf 9799024774) (lf 11142112670088899674126) (lf 16242229475) (lf 9799024774)) (node (lf 113810124955783) (lf 499741) (lf 208914994659388) (lf 113810124955783)) (node (lf 6789122479188201341064) (lf 1053955576194228362) (lf 3260771) (lf 6789122479188201341064)) (node (lf 2214846489) (lf 12617996332616565440534) (lf 113262180548666) (lf 2214846489))) (node (node (lf 7305658333200028598407) (lf 97318457409704) (lf 15638003880) (lf 7305658333200028598407)) (node (lf 7674638256168252850316) (lf 1441185969646010400) (lf 3424537) (lf 7674638256168252850316)) (node (lf 87421711769739) (lf 12322848423588720623630) (lf 3391859) (lf 87421711769739)) (node (lf 1482921) (lf 14564368537) (lf 1482921) (lf 1482921))) (node (node (lf 10403045515) (lf 12416622771) (lf 7315726385) (lf 10403045515)) (node (lf 7748434236364146507923) (lf 127008023060679) (lf 3277107) (lf 7748434236364146507923)) (node (lf 8043618172539944263826) (lf 14027432081) (lf 3473791) (lf 8043618172539944263826)) (node (lf 11342766217) (lf 6241869909) (lf 11342766217) (lf 11342766217))) (node (node (lf 43433863553039) (lf 12416614568) (lf 2007157) (lf 43433863553039)) (node (lf 118208171548823) (lf 15638077641) (lf 3342661) (lf 118208171548823)) (node (lf 8117414157133615939732) (lf 1744981) (lf 128653330300956) (lf 8117414157133615939732)) (node (lf 102816082649227) (lf 6376054863) (lf 102816082649227) (lf 102816082649227)))) (node (node (node (lf 4764917767) (lf 96768768688270) (lf 1612345848116297798) (lf 4764917767)) (node (lf 1187857) (lf 103916332548252) (lf 3162371) (lf 1187857)) (node (lf 7969822190145161576584) (lf 14027432139) (lf 3424615) (lf 7969822190145161576584)) (node (lf 2214830097) (lf 118761685827734) (lf 133053390143546) (lf 2214830097))) (node (node (lf 84122371432583) (lf 63225878437907) (lf 1630361895557480490) (lf 84122371432583)) (node (lf 5570207763) (lf 178126521466952) (lf 3490079) (lf 5570207763)) (node (lf 120407060603027) (lf 114363102478534) (lf 3424633) (lf 120407060603027)) (node (lf 56628003266567) (lf 12765570287955625001034) (lf 56628003266567) (lf 56628003266567))) (node (node (lf 13624369291) (lf 12685090997) (lf 202317119488048) (lf 13624369291)) (node (lf 86321931657363) (lf 127008023044231) (lf 3350935) (lf 86321931657363)) (node (lf 85837127663781805736280084) (lf 63228026216531) (lf 85771570872336) (lf 85837127663781805736280084)) (node (lf 15637815465) (lf 12839352759550854397980) (lf 15637815465) (lf 15637815465))) (node (node (lf 96216999387275) (lf 103916399583387) (lf 134706483601589) (lf 96216999387275)) (node (lf 711652314142883974) (lf 1663051) (lf 3490127) (lf 711652314142883974)) (node (lf 86441664369572614550798358) (lf 16443416787) (lf 113260301500446) (lf 86441664369572614550798358)) (node (lf 3288703019) (lf 1810641) (lf 3288703019) (lf 3288703019)))) (node (node (node (lf 11208302727) (lf 3288719377) (lf 127558852821158) (lf 11208302727)) (node (lf 114908697059469) (lf 516143) (lf 3293443) (lf 114908697059469)) (node (lf 50029859676187) (lf 14832771277) (lf 3391851) (lf 50029859676187)) (node (lf 10805829785) (lf 5973401673) (lf 10805829785) (lf 10805829785))) (node (node (lf 900812294115631238) (lf 133602810945683) (lf 129207784521898) (lf 900812294115631238)) (node (lf 10403094675) (lf 14228750536) (lf 3309861) (lf 10403094675)) (node (lf 102815008776339) (lf 1712209) (lf 3375485) (lf 102815008776339)) (node (lf 95668787273862) (lf 121510733439179) (lf 95668787273862) (lf 95668787273862))) (node (node (lf 86321394720907) (lf 9002857885867424759956) (lf 1666395641519685682) (lf 86321394720907)) (node (lf 954862087519248530) (lf 1646665) (lf 3473729) (lf 954862087519248530)) (node (lf 121506572230805) (lf 120410819158163) (lf 113259361976336) (lf 121506572230805)) (node (lf 32438747504683) (lf 121510733455517) (lf 32438747504683) (lf 32438747504683))) (node (node (lf 113809185431687) (lf 103366643761306) (lf 7047159865) (lf 113809185431687)) (node (lf 84628054252200188107210772) (lf 113813212455051) (lf 3359067) (lf 84628054252200188107210772)) (node (lf 720663361889681550) (lf 16443482325) (lf 1425454) (lf 720663361889681550)) (node (lf 15906218155) (lf 1712289) (lf 15906218155) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 15906218125) (lf 194621209362531) (lf 1138823)) (node (lf 113810124955787) (lf 4094124061) (lf 7852630077) (lf 113810124955787)) (node (lf 119307280507017) (lf 129206509461643) (lf 3318163) (lf 119307280507017)) (node (lf 1318945) (lf 47834326425623) (lf 1884262) (lf 1318945))) (node (node (lf 11208417415) (lf 401425) (lf 7047274569) (lf 11208417415)) (node (lf 114910844559497) (lf 4094107697) (lf 3547567) (lf 114910844559497)) (node (lf 50029859659787) (lf 8707854109071898132620) (lf 3457393) (lf 50029859659787)) (node (lf 10805780625) (lf 119311441764505) (lf 10805780625) (lf 10805780625))) (node (node (lf 5033517067) (lf 3825639445) (lf 130307900154029) (lf 5033517067)) (node (lf 12013756563) (lf 118211393167559) (lf 3457327) (lf 12013756563)) (node (lf 120409073868947) (lf 114912858316945) (lf 3383707) (lf 120409073868947)) (node (lf 7046897705) (lf 120960977551514) (lf 7046897705) (lf 7046897705))) (node (node (lf 1171471) (lf 466985) (lf 134156727763122) (lf 1171471)) (node (lf 87421443301523) (lf 15638012103) (lf 3195205) (lf 87421443301523)) (node (lf 121508719730829) (lf 981902380739747986) (lf 1277980) (lf 121508719730829)) (node (lf 102816082665643) (lf 6376087639) (lf 102816082665643) (lf 102816082665643)))) (node (node (node (lf 1105927) (lf 11142112670088899641358) (lf 16242262243) (lf 1105927)) (node (lf 113811198697607) (lf 103916399665309) (lf 208914457788476) (lf 113811198697607)) (node (lf 7969714099905612644488) (lf 1053962173263995018) (lf 3309923) (lf 7969714099905612644488)) (node (lf 2214846481) (lf 119311441748167) (lf 119859250413626) (lf 2214846481))) (node (node (lf 1122313) (lf 97318323159184) (lf 1630362445917470794) (lf 1122313)) (node (lf 7674638256168252850312) (lf 1441185969645944864) (lf 3522845) (lf 7674638256168252850312)) (node (lf 102815008792731) (lf 12322848423588720590862) (lf 3424627) (lf 102815008792731)) (node (lf 1482925) (lf 14564270233) (lf 1482925) (lf 1482925))) (node (node (lf 11476787339) (lf 12685058227) (lf 202317388120144) (lf 11476787339)) (node (lf 15944596496403) (lf 127008023109831) (lf 3391797) (lf 15944596496403)) (node (lf 8043618172539944263818) (lf 14027399313) (lf 3506559) (lf 8043618172539944263818)) (node (lf 15637749927) (lf 6241869901) (lf 15637749927) (lf 15637749927))) (node (node (lf 43432789794823) (lf 1531963) (lf 958579) (lf 43432789794823)) (node (lf 118207768879239) (lf 15638143177) (lf 3211591) (lf 118207768879239)) (node (lf 8117414157133615890572) (lf 7852499029) (lf 95668115193886) (lf 8117414157133615890572)) (node (lf 129205167055019) (lf 6376054815) (lf 129205167055019) (lf 129205167055019)))) (node (node (node (lf 4765048839) (lf 96768768655502) (lf 1612345848116297766) (lf 4765048839)) (node (lf 82209907429036952849072136) (lf 103916332482716) (lf 3187075) (lf 82209907429036952849072136)) (node (lf 7969822190145161560200) (lf 14832738507) (lf 3457383) (lf 7969822190145161560200)) (node (lf 2214797329) (lf 118211594469526) (lf 133055537627226) (lf 2214797329))) (node (node (lf 92919001391241) (lf 1378133375302656018) (lf 129758144512202) (lf 92919001391241)) (node (lf 1812127763) (lf 1679561) (lf 3522847) (lf 1812127763)) (node (lf 102814874558603) (lf 114363102478478) (lf 3449251) (lf 102814874558603)) (node (lf 96218610196615) (lf 12765570287955625000986) (lf 96218610196615) (lf 96218610196615))) (node (node (lf 13624500363) (lf 12416622741) (lf 1990771) (lf 13624500363)) (node (lf 99516339658901) (lf 963883583378350214) (lf 3375425) (lf 99516339658901)) (node (lf 85837127663781805736280076) (lf 120410953392339) (lf 86871082516496) (lf 85837127663781805736280076)) (node (lf 15637881001) (lf 14832853205) (lf 15637881001) (lf 15637881001))) (node (node (lf 113809185431691) (lf 102816351084699) (lf 16443408564) (lf 113809185431691)) (node (lf 963853893275631750) (lf 58829979639883) (lf 3539279) (lf 963853893275631750)) (node (lf 86441664369572614550798350) (lf 14295916693) (lf 119857371365406) (lf 86441664369572614550798350)) (node (lf 4094009387) (lf 1810593) (lf 4094009387) (lf 4094009387)))) (node (node (node (lf 13355786375) (lf 401455) (lf 127558852591782) (lf 13355786375)) (node (lf 97316511015049) (lf 516127) (lf 3326211) (lf 97316511015049)) (node (lf 50031738724379) (lf 14027432077) (lf 3457387) (lf 50031738724379)) (node (lf 10805829777) (lf 5973401625) (lf 10805829777) (lf 10805829777))) (node (node (lf 900812294652502150) (lf 133603213598867) (lf 1941613) (lf 900812294652502150)) (node (lf 12013707411) (lf 1630279) (lf 3326245) (lf 12013707411)) (node (lf 120407194820755) (lf 5436465229) (lf 3391869) (lf 120407194820755)) (node (lf 126455112851590) (lf 121510733373595) (lf 126455112851590) (lf 126455112851590))) (node (node (lf 95118293082253) (lf 1515577) (lf 1666395090623021106) (lf 95118293082253)) (node (lf 1237015) (lf 5973286983) (lf 3506497) (lf 1237015)) (node (lf 121506572230797) (lf 133605361377491) (lf 85772107743256) (lf 121506572230797)) (node (lf 58827831894059) (lf 121510733389981) (lf 58827831894059) (lf 58827831894059))) (node (node (lf 96217938927759) (lf 102816283967642) (lf 206715971502168) (lf 96217938927759)) (node (lf 84628054252200188107210760) (lf 129207314784459) (lf 3391835) (lf 84628054252200188107210760)) (node (lf 87971601793174) (lf 14832803989) (lf 1523770) (lf 87971601793174)) (node (lf 12685025453) (lf 120960776274080) (lf 12685025453) (lf 12685025453))))) (node (node (node (node (lf 1204359) (lf 1433647) (lf 133606435250403) (lf 1204359)) (node (lf 113811198697611) (lf 499765) (lf 208914994790492) (lf 113811198697611)) (node (lf 119307280490633) (lf 129207314768011) (lf 3514795) (lf 119307280490633)) (node (lf 18144022470673) (lf 12617996333166656897094) (lf 1917034) (lf 18144022470673))) (node (node (lf 13355901063) (lf 97318524526737) (lf 860233) (lf 13355901063)) (node (lf 6493974569610265067656) (lf 4094107681) (lf 3383707) (lf 6493974569610265067656)) (node (lf 50031738740763) (lf 1695823) (lf 3482023) (lf 50031738740763)) (node (lf 160532187676712) (lf 14564384969) (lf 160532187676712) (lf 160532187676712))) (node (node (lf 10403029131) (lf 7852204085) (lf 15906717868) (lf 10403029131)) (node (lf 14161240211) (lf 127007486189767) (lf 3522863) (lf 14161240211)) (node (lf 120409073868939) (lf 14027448521) (lf 3408255) (lf 120409073868939)) (node (lf 11879653543) (lf 120410617757850) (lf 11879653543) (lf 11879653543))) (node (node (lf 25840603766799) (lf 466969) (lf 1099011914909499570) (lf 25840603766799)) (node (lf 118207768879251) (lf 13490512009) (lf 3227973) (lf 118207768879251)) (node (lf 6936696433977169445004) (lf 1089988771796639890) (lf 102265050841116) (lf 6936696433977169445004)) (node (lf 129204361732267) (lf 6376087631) (lf 129204361732267) (lf 129204361732267)))) (node (node (node (lf 1543626759) (lf 97318524477583) (lf 1892455) (lf 1543626759)) (node (lf 113811198828687) (lf 103916399599773) (lf 778303) (lf 113811198828687)) (node (lf 7969822190145161576596) (lf 1053962173398212746) (lf 3342691) (lf 7969822190145161576596)) (node (lf 18143888220177) (lf 118761685926086) (lf 126456320278586) (lf 18143888220177))) (node (node (lf 13745036271623) (lf 1466419) (lf 1630362445917470762) (lf 13745036271623)) (node (lf 7674638256168252833928) (lf 1441185969377509408) (lf 3359007) (lf 7674638256168252833928)) (node (lf 120407194837147) (lf 114912858300615) (lf 3252619) (lf 120407194837147)) (node (lf 12081004712) (lf 1794139) (lf 12081004712) (lf 12081004712))) (node (node (lf 13624270987) (lf 12148170901) (lf 202317388120112) (lf 13624270987)) (node (lf 29139004497941) (lf 118211393151111) (lf 3359035) (lf 29139004497941)) (node (lf 8043618171440365453450) (lf 1728595) (lf 3539327) (lf 8043618171440365453450)) (node (lf 12416589993) (lf 6241869853) (lf 12416589993) (lf 12416589993))) (node (node (lf 43433863667727) (lf 11584834534455804051482) (lf 958549) (lf 43433863667727)) (node (lf 118208171532435) (lf 15638012041) (lf 3359055) (lf 118208171532435)) (node (lf 1302559) (lf 14564368595) (lf 1294366) (lf 1302559)) (node (lf 129205167022219) (lf 6375989279) (lf 129205167022219) (lf 129205167022219)))) (node (node (node (lf 9597689991) (lf 96218677297294) (lf 127008828350631) (lf 9597689991)) (node (lf 79724190736521) (lf 103915929829532) (lf 3260675) (lf 79724190736521)) (node (lf 1269787) (lf 15906480331) (lf 3506535) (lf 1269787)) (node (lf 10805829789) (lf 1777753) (lf 10805829789) (lf 10805829789))) (node (node (lf 110511187435657) (lf 1378164161628233746) (lf 129758144512170) (lf 110511187435657)) (node (lf 3422740499) (lf 1745097) (lf 3178789) (lf 3422740499)) (node (lf 120407060603019) (lf 114363102445710) (lf 3187075) (lf 120407060603019)) (node (lf 127005338443943) (lf 12765570287955624935450) (lf 127005338443943) (lf 127005338443943))) (node (node (lf 15944059559947) (lf 16443187381) (lf 64329148424243) (lf 15944059559947)) (node (lf 117108525703317) (lf 1035941177416278150) (lf 3408193) (lf 117108525703317)) (node (lf 86322065875085) (lf 118211795902611) (lf 95667175669776) (lf 86322065875085)) (node (lf 15637749897) (lf 14832853197) (lf 15637749897) (lf 15637749897))) (node (node (lf 87420906365063) (lf 103366643826858) (lf 7852597337) (lf 87420906365063)) (node (lf 963857191810515078) (lf 120410416455883) (lf 3408215) (lf 963857191810515078)) (node (lf 86441664369572614550765582) (lf 14832836821) (lf 126454441230366) (lf 86441664369572614550765582)) (node (lf 11879686315) (lf 1777873) (lf 11879686315) (lf 11879686315)))) (node (node (node (lf 10134610055) (lf 3288719377) (lf 127008761233574) (lf 10134610055)) (node (lf 114908697059465) (lf 4228341807) (lf 3350935) (lf 114908697059465)) (node (lf 32437673615379) (lf 15906611405) (lf 3539307) (lf 32437673615379)) (node (lf 88521223381137) (lf 5973385241) (lf 88521223381137) (lf 88521223381137))) (node (node (lf 1138699) (lf 133052988022930) (lf 893035) (lf 1138699)) (node (lf 10403111059) (lf 47834058006599) (lf 3162411) (lf 10403111059)) (node (lf 102815008776331) (lf 5436465225) (lf 3416479) (lf 102815008776331)) (node (lf 1384489) (lf 120410684874907) (lf 1384489) (lf 1384489))) (node (node (lf 112710479126669) (lf 3825639449) (lf 133605898215603) (lf 112710479126669)) (node (lf 47830836387863) (lf 7047028807) (lf 3522881) (lf 47830836387863)) (node (lf 121508719730843) (lf 120410953375891) (lf 86871619387416) (lf 121508719730843)) (node (lf 58827831861259) (lf 14832803997) (lf 58827831861259) (lf 58827831861259))) (node (node (lf 113810124972175) (lf 1548349) (lf 206715971502136) (lf 113810124972175)) (node (lf 101715094462613) (lf 120410282221707) (lf 3473755) (lf 101715094462613)) (node (lf 87971601793166) (lf 9003002018649834406036) (lf 1687630) (lf 87971601793166)) (node (lf 11879686285) (lf 1859683) (lf 11879686285) (lf 11879686285))))) (node (node (node (node (lf 1204363) (lf 26941189349391) (lf 15705358563) (lf 1204363)) (node (lf 96217938911367) (lf 499757) (lf 208914994790460) (lf 96217938911367)) (node (lf 119309428007061) (lf 981897982156300426) (lf 3162467) (lf 119309428007061)) (node (lf 2214846493) (lf 12617996333166656897046) (lf 1982578) (lf 2214846493))) (node (node (lf 13356032135) (lf 97318524493969) (lf 860201) (lf 13356032135)) (node (lf 7674566190327676371080) (lf 1441185969646010416) (lf 3457297) (lf 7674566190327676371080)) (node (lf 87421711769747) (lf 12322848423588720623686) (lf 3539313) (lf 87421711769747)) (node (lf 1417385) (lf 14564384921) (lf 1417385) (lf 1417385))) (node (node (lf 13624254603) (lf 93091568025198314593337364) (lf 15906472108) (lf 13624254603)) (node (lf 14161436819) (lf 113812943986823) (lf 3162419) (lf 14161436819)) (node (lf 8043492070650799079562) (lf 14027448465) (lf 3441023) (lf 8043492070650799079562)) (node (lf 12416524455) (lf 1810525) (lf 12416524455) (lf 12416524455))) (node (node (lf 43432789811215) (lf 3825541145) (lf 133605831098546) (lf 43432789811215)) (node (lf 87421443301511) (lf 14564335817) (lf 3293509) (lf 87421443301511)) (node (lf 8117288054694580748428) (lf 1089990970819895442) (lf 119857237147676) (lf 8117288054694580748428)) (node (lf 129205167038635) (lf 6376087583) (lf 129205167038635) (lf 129205167038635)))) (node (node (node (lf 2617434119) (lf 96768768688294) (lf 57731273482311) (lf 2617434119)) (node (lf 6420178585566483398790) (lf 103916332548268) (lf 25636356158) (lf 6420178585566483398790)) (node (lf 7969822186296669536392) (lf 1679437) (lf 3359079) (lf 7969822186296669536392)) (node (lf 2214830105) (lf 118761685926038) (lf 128655343566906) (lf 2214830105))) (node (node (lf 40133852274697) (lf 32439150206995) (lf 1630362445917274154) (lf 40133852274697)) (node (lf 1204243) (lf 1441184869865881632) (lf 3473695) (lf 1204243)) (node (lf 102814874558611) (lf 113813078204559) (lf 3375481) (lf 102814874558611)) (node (lf 1368103) (lf 50033349713947) (lf 1368103) (lf 1368103))) (node (node (lf 11476885643) (lf 16443154611) (lf 202317387923504) (lf 11476885643)) (node (lf 46731190542357) (lf 127007486173319) (lf 3522875) (lf 46731190542357)) (node (lf 1286173) (lf 63227757764691) (lf 83572547584016) (lf 1286173)) (node (lf 11879653513) (lf 6241755165) (lf 11879653513) (lf 11879653513))) (node (node (lf 87420906365067) (lf 11584834534455803985946) (lf 958517) (lf 87420906365067)) (node (lf 118208171532423) (lf 8560262142083443769480) (lf 3457359) (lf 118208171532423)) (node (lf 17044242358287) (lf 14832804051) (lf 102265185058846) (lf 17044242358287)) (node (lf 1053937981860438154) (lf 1810649) (lf 1053937981860438154) (lf 1053937981860438154)))) (node (node (node (lf 10134560903) (lf 1450033) (lf 127558852821190) (lf 10134560903)) (node (lf 97316511015053) (lf 516155) (lf 3285391) (lf 97316511015053)) (node (lf 32437673631771) (lf 13758980237) (lf 3359083) (lf 32437673631771)) (node (lf 88521357598865) (lf 5973401685) (lf 88521357598865) (lf 88521357598865))) (node (node (lf 110512261243017) (lf 133603213615283) (lf 129758144315562) (lf 110512261243017)) (node (lf 10134659219) (lf 1745101) (lf 3260709) (lf 10134659219)) (node (lf 120409073885339) (lf 113813011087502) (lf 3219847) (lf 120409073885339)) (node (lf 127005338427527) (lf 12765570287405265141786) (lf 127005338427527) (lf 127005338427527))) (node (node (lf 24740957921293) (lf 16443220149) (lf 1666395641519816786) (lf 24740957921293)) (node (lf 117110136316053) (lf 1035945575462789254) (lf 3440961) (lf 117110136316053)) (node (lf 103914386186389) (lf 133605361361107) (lf 1179664) (lf 103914386186389)) (node (lf 1400875) (lf 14832853149) (lf 1400875) (lf 1400875))) (node (node (lf 96216999387271) (lf 103366643826842) (lf 7852597305) (lf 96216999387271)) (node (lf 84626873552489231146975240) (lf 129206509478091) (lf 3490135) (lf 84626873552489231146975240)) (node (lf 88521357615247) (lf 16443449557) (lf 128653464518686) (lf 88521357615247)) (node (lf 12684992683) (lf 1777825) (lf 12684992683) (lf 12684992683)))) (node (node (node (lf 11208351879) (lf 401453) (lf 1908841) (lf 11208351879)) (node (lf 114908697043081) (lf 4228341791) (lf 3482023) (lf 114908697043081)) (node (lf 50029859659795) (lf 14832738445) (lf 3285391) (lf 50029859659795)) (node (lf 10805813401) (lf 5973286937) (lf 10805813401) (lf 10805813401))) (node (node (lf 2885804043) (lf 7852171315) (lf 893005) (lf 2885804043)) (node (lf 12013723795) (lf 56630687948871) (lf 3309867) (lf 12013723795)) (node (lf 120407194820747) (lf 5436465169) (lf 3539325) (lf 120407194820747)) (node (lf 3825541159) (lf 120960977617098) (lf 3825541159) (lf 3825541159))) (node (node (lf 918828891648401546) (lf 466997) (lf 134156727894226) (lf 918828891648401546)) (node (lf 47830836371475) (lf 14027399367) (lf 3547567) (lf 47830836371475)) (node (lf 121506572181645) (lf 133605092909203) (lf 1245208) (lf 121506572181645)) (node (lf 10994520702001000833034) (lf 14832738461) (lf 10994520702001000833034) (lf 10994520702001000833034))) (node (node (lf 113811198713999) (lf 4094124061) (lf 206715971371064) (lf 113811198713999)) (node (lf 119307280507029) (lf 129207314800843) (lf 3490139) (lf 119307280507029)) (node (lf 87971601760398) (lf 1761367) (lf 1753174) (lf 87971601760398)) (node (lf 15906250925) (lf 63229100089443) (lf 15906250925) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1556111821b0aa9 0xcca173c2e70571 0x11422cac33705be 0x150c25645978aaa) (w 0x134a2ccc4d3095b 0xd0c199459b8a86 0x13722cec07f0687 0x128426d44dd8946)) (q (w 0x14c226dc4b1055a 0x150c26045318a66 0x167e14c85788983 0x222d0c42108f5) (w 0x150424745a3803a 0x150c2a045a5894a 0x13362a184cc8b4f 0x14ba289c49f0a25))) (q (q (w 0x168424785a78b4e 0x16ae02585a28b53 0xcd22d6c1cb0851 0xc4417345af803a) (w 0x150c29042e7866a 0x12ca2d9c5410b63 0x7ac10a45b58946 0x130626085208b6f)) (q (w 0x15322a5c54b091d 0x12ce259848f0946 0x16e60bf80bd02f9 0x16ee154827f0acd) (w 0x5ca2dec2970af5 0xb9c19b45bf824a 0x165e210859685cf 0x11422e0c1db0411)))) (q (q (q (w 0x6dc20d447988f2 0x171611d80088b87 0x5fa2e3c3470669 0x14d426345c98336) (w 0x8d60d28235096a 0x11ca263c281054d 0x16c428745cb84aa 0x125c25b81a48a1f)) (q (w 0x140429684e4892f 0x5d21e8c3d10562 0x12de14d82ab0b32 0x5fa272c1e90011) (w 0x3a42bf450181d2 0x2340be452d82f6 0x173e04080088b9b 0x17462bc808d0af9))) (q (q (w 0xaaa2e7c5cf0af1 0x149427745d3852e 0x13c628284f089df 0x175629d853d09a9) (w 0x4cc00445d78556 0x150c27c45d9825e 0x222eec5390bb7 0x13a22efc1270252)) (q (w 0x178625d82b1093a 0xcc22f1c3450571 0xf542f145e58596 0x151e2a3848e8bc7) (w 0x5222f3c49f0985 0xae20a4c14b000e 0xf8c2c0414b8682 0xcdc2be45e98afe))))) (q (q (q (q (w 0x130c29285488bd7 0x128c26244c3891e 0x17b629e853a898b 0x12ea250c4a10961) (w 0xf0a24ec1a5093a 0x2040be44b18602 0x4e4071817a8103 0x4f409c80088977)) (q (w 0x17c60f584368bdf 0x13b22f9c4050869 0x14f427d45f58a86 0x12ba27ac4f509f7) (w 0x13404744af89de 0xefa047c3350662 0x166c2a045f78602 0xa242a0c48f0556))) (q (q (w 0xa6c14c856a8b37 0xa6c26d81748ad7 0xdec0ac80d889b7 0xffc2bb41598172) (w 0x93612680d88bf3 0xe3a2fdc1e90421 0x5d21d1c3a306aa 0x127c29144b38966)) (q (w 0x150e2a185168bfb 0x17fe14181db04dd 0x9d413c80c30479 0x14ae299852a8c03) (w 0x145a301c3110615 0x145e216844d0b62 0x18160d381ab04d1 0xf041e283130611)))) (q (q (q (w 0x18262ea82a88c0f 0x9da305c5430a71 0x1242306c24904a2 0x425a860f8a6a) (w 0x14f42944611834a 0x124c24880008a53 0x124e23584588923 0x133a309c0bd0011)) (q (w 0x133429c44a38946 0x13c0288438899f 0x185e21084808c2b 0x1362276c5b109d9) (w 0x75c10a449f893e 0x18660f582108b63 0x5ea24fc49f0a45 0x149428d45238182))) (q (q (w 0x7dc0fd82108a37 0x186e0e2821083ef 0x2228cc53d0a31 0x187e073861d81c6) (w 0x178a260c4c10411 0x10f424545e387a6 0xb0c1d082b88c43 0xe42311c393071e)) (q (w 0xf12312c3a50586 0x10f4227462786b6 0x144629985108c53 0xae2315c2cb066d) (w 0xf5415c462d8586 0x18c61ba82b88c5f 0xf02319c2c30661 0x6ac1154635817a)))))) (q (q (q (q (q (w 0xe841d282b88457 0x18e616683928c6f 0x8f231dc3f702f5 0x18f613d82790496) (w 0x18ba31fc36f0571 0xe6c23f464187a6 0x19161f9817c8c87 0x10ba196c32d0719)) (q (w 0xd140a546478a36 0x15f41f285808297 0x129429c848a8c93 0x430784e0894b) (w 0x32c017802d0562 0x63407c80fb019e 0x32e12b8472805f 0x692067c34b0571))) (q (q (w 0xf3424540f98bc2 0x66c0be40fb887a 0xde422f418d80de 0x12400f800889c3) (w 0x12ee0cc84ba8bc3 0x183e2bc80650aad 0x192e1e283130781 0x11fa326c4150811)) (q (w 0x169e235848f0b4e 0xec4327c4fb0a89 0x1441844651891e 0x13e2184c3c1077e) (w 0x10aa252c3b1094a 0xb9401d44f9887a 0xa7c0b8403b8036 0xea415c4653824a)))) (q (q (q (w 0x4641da46558756 0x95c13a465785e6 0x45c0b84659849e 0x186c10a465b853e) (w 0x14402483328c37 0xd0e17a83428cbb 0x197e21382210899 0x1512330c545091d)) (q (w 0x14ee247853b0a7a 0x35c0874545890a 0x13a627482b081af 0x122a331c539090d) (w 0x141427b45d58baa 0x1996251854c89ef 0x199e1c68025071d 0x19a619980210661))) (q (q (w 0xe32335c28304d9 0xb5a16ac66705aa 0x123a336c3310cd2 0x108420845b38b66) (w 0x106401382d28cdf 0xb3c20e4671882e 0x105c2d6841c8ce7 0x52c17b866c8b5b)) (q (w 0xf541df46758572 0x4941da467785f6 0x139e27382b08cf3 0x117c233824f08e5) (w 0x13fe28284fe8cf7 0x123a282c1450789 0x3541be46658cca 0x19f61d082d486fb))))) (q (q (q (q (w 0x10d42198053060d 0x1996332826c8cff 0x193e247864f0765 0xe32340c0bf0011) (w 0x6bc20946838596 0x1a1e03381728d0b 0x932344c2bb0655 0x3941d140bb8176)) (q (w 0xe8e1f38652849b 0x2263c297098d 0x126c00044998932 0x624a80008937) (w 0x69224ac4b50349 0x132c12341a58972 0xac627182b0848f 0x123a25ac54d091d))) (q (q (w 0x14f4123448f8a92 0x12a629984a8848f 0x12aa253c525094d 0x14d428344ab89be) (w 0x12f629a84bc8973 0x1422158c5370561 0x147c00044cb8a3e 0x126628184988003)) (q (w 0x126a26fc50309cd 0xa742ff449b89a2 0xe641cb84de89a3 0x137e08d866a872f) (w 0x113424382a308f9 0x16942fe85ed0a5e 0x134a151c48f0cc2 0x16cc22744e38b4a)))) (q (q (q (w 0x140e17a866c89cf 0x119a270c36f09c1 0x5ca1b8c46106e2 0xa1c24e44af895e) (w 0x14261e686568a0f 0x118a28fc0c706c5 0x12bc1944525869a 0x139a257c067067e)) (q (w 0x12840b844e7887a 0x137415445338a96 0x10f417984a48a6b 0x145627f8514894b) (w 0xeca29bc4dd055d 0x115624484df08aa 0xf3414485d70911 0x14f60c884df88d6))) (q (q (w 0xe420fcc1f9088d 0x1bc004454981b6 0x1d40bf454d80ea 0x14060cc85008bff) (w 0x3e6220843f01f1 0x6b2329c5b30895 0x4541e1465784a2 0x46c22a466b85e2)) (q (w 0x127c2284455879a 0x175c07d449f855a 0x9da07dc48d0512 0xe4a2ebc115045a) (w 0xbcc328466d8042 0x1a2e074838e8ca3 0x11f2346c4dd09e5 0x1a3e21384510382))))))) (q (q (q (q (q (q (w 0xd9a348c43d0909 0xd9e1c8838d0182 0x10ca349c0230371 0x7140d64695880a) (w 0x1a6606080088d2f 0x6e234dc2c90719 0x11ac34841b9838a 0x107417184188d3b)) (q (w 0x1a54189867e85c7 0xb441c8467f880a 0x1a8626982ac8d3f 0x7b4351c13304f1) (w 0x3ac07280088d4b 0xf0c06283648d4f 0xadc1ea82fb0cee 0x88413184c686cb))) (q (q (w 0xa0427185d28cef 0x98c11082a68d53 0x1224237846d01f2 0xb241b346ab8916) (w 0x2dc06c4367856a 0xae2356c1110226 0x7e21ecc3db07b2 0x7e62198439063a)) (q (w 0x8f21edc0ef0d3d 0x18c34440c7818e 0xf0211ec1810722 0xa042e941318262) (w 0x125425e81de8ba7 0x151c295845683bf 0x18263048488897b 0x1182344c3190571)))) (q (q (q (w 0x115228fc45f0a3e 0x16bc1c844558506 0x1cc00445af859a 0xf641e1469f80f2) (w 0x1ac623584888d5f 0xac400984eb0581 0x88424e40138826 0xc4c3184221843e)) (q (w 0x152c27f83b48563 0x13ae18183328583 0x1ace1b081430789 0x9ea35ac05102f9) (w 0xc4c31f46b78476 0x1ae626482328c7f 0x10c61fe81d70861 0x1a0a35dc3610261))) (q (q (w 0x1a0e16583910182 0x105c1c881cb0d25 0x1af616383348d27 0xe1235fc351070d) (w 0x171413b46c186a2 0xec427a83888d87 0x1b16251826e8713 0x10a2363c2d901f1)) (q (w 0x3e2364c2eb03a2 0x1202365c46f08da 0x16b2133c42704ce 0x8c34c45ad880a) (w 0x84c0db84068d33 0x84c2bc46cd83d6 0x1b4610b821b0d9f 0x1a5a369c41b0b05))))) (q (q (q (q (w 0x85410881f70496 0x16f40f4827904f6 0xd6c2c346978b3e 0x1b5e13c857a8dab) (w 0x173c10846d984fa 0x1b6e10b821b0af2 0x2414c85cf0d2d 0x1b76140857a8d2f)) (q (w 0x161234ac6950b0d 0x1b7e21d843d086e 0x1b6615585d30db1 0x113c19482f10dbd) (w 0x822370c5fd09de 0x179c37086e383ae 0xe9c1c846e1891e 0x15fc1f486e08dcb))) (q (q (w 0x15542ab833f0dca 0x842be85790b3e 0x18c044808700ea 0x1b822aac0e702fe) (w 0x15e410d859f067e 0x1b62370c3e90aae 0x1b6626e84c50dc6 0x21c03a86e10af9)) (q (w 0x1b82371c0630112 0x1b86048820500c6 0x64c0bd80e30abd 0x134c2e946e58306) (w 0x17a42d2857b0322 0x49c09d81390ac6 0xf141f985228dcf 0x105c2c145238786)))) (q (q (q (w 0x11341fe841f0842 0xcbc2c2843d0856 0x17a429182f105fe 0x1b6428e8527096a) (w 0xdfc03186e70dca 0x20c004821d0532 0x87637186e10afa 0x97c0ec84550469)) (q (w 0x824105826d037e 0x128c29c84ff054e 0x16942a584dd098a 0x4541f48299096a) (w 0x16042bd821b04fe 0x49c09d81390ac6 0x75c36b40af815e 0x10ae231858683b3))) (q (q (w 0x9f40ec445588d2 0x131415384c70412 0x157c13284b509ba 0x86c0cd817b01c6) (w 0x15f400483e9015e 0x8742ab807d00de 0x2be14c86e300c6 0x1b9c37284e30559)) (q (w 0x88c37341d98446 0x38e071819902f6 0x38c10ec2650abd 0x38e1f4837f03b2) (w 0x173a0ecc2890ac5 0x155c2e886e301c6 0x38e057857900f6 0x173c1cd84bb0abd)))))) (q (q (q (q (q (w 0x38c2de86e3015e 0x113c15e86ca86ff 0x17f4195826708fe 0x135c26c85f50a62) (w 0x5ea133c3e909a6 0x9dc2b180bf032a 0x99c157827d0512 0x157c19f822304ca)) (q (w 0x16f409c86e50976 0xaf60f5858484cf 0x1744031837f04cd 0x155c37185cf01c6) (w 0x2be057857900f6 0xd742c3853d0b01 0xe3c2ab856306be 0x5ec31d819b032a))) (q (q (w 0x115430440e381da 0x63c13284df04cf 0xa241e683a70abe 0x3142b18581071e) (w 0x38c093813b0186 0x15fc07682990436 0x107c369437f815e 0x13642fe84510b2e)) (q (w 0x99419f8193055a 0x842af857d0aae 0x15540448075003e 0x81402481770012) (w 0x22610d829906fe 0x15f436f833f089d 0xe420bbc083009a 0x81600e80210c76)))) (q (q (q (w 0x60c0c9852d0abd 0x12c0bb85270db2 0x814004818d0aae 0x18c14c821b0112) (w 0x2261bf80af0afe 0x13ca0bbc1eb04f5 0x8f414482650a6e 0x66424685630abe)) (q (w 0x18ec37280e3032a 0x21c2e780ed02f6 0xcfc11180af0afe 0x17442bc807b0aae) (w 0x17d419540e38112 0x6442e982bb09a6 0x158c324857b0726 0x49c09d8139018a))) (q (q (w 0x3b4111833f01c6 0x21c04685570b9e 0x2242bc85d100f6 0x1ee03180af0afe) (w 0x157c07485e90cc1 0x17b426e85d3031e 0xf3436f848b0a7e 0x158c2c085bd0502)) (q (w 0x13c028813f0af6 0x131a044c13d0252 0x15f413283e909c6 0x942bf807b0b8e) (w 0x24073855f01de 0x23605e85570112 0x158c2f4818f0b35 0x2342bd812b0282))))) (q (q (q (q (w 0x24073855f01de 0x17aa046c0bd0112 0x10ba057c2f105e6 0xed427e851b087a) (w 0x16042c280af079a 0x5040eb81eb0ac6 0x167c2de82150256 0x8c012808d091a)) (q (w 0x45403d80890012 0x13c36d4089817a 0x1ec36880230012 0xb9a044c089017a) (w 0x18e4166839106da 0x2be30c8578811b 0x15e421e82bd0dbd 0x155c04485c881c7))) (q (q (w 0x109c07c408980f6 0x3bc0464127884a 0xef436f844e8253 0xfdc2be8667067e) (w 0x1ec077817f011a 0x4ec00480890446 0x185c2c14205827e 0xcd4132839b059e)) (q (w 0x5fc0cc83f90abe 0x8f61f4857d00f6 0x15e417f84d10b09 0x8c0128215066e) (w 0x15fc1f4857d047a 0x4ec004807b040a 0x17f426b8531027e 0x133413781d709b2)))) (q (q (q (w 0x22411185d309a6 0x15ec13f81150b7a 0x12d409685630282 0x15ec2de85d309ba) (w 0x4b604482230282 0x11a436f827308c5 0x122424582f1069a 0x176c2f683b50766)) (q (w 0x14f426984d50b0e 0xf3411181150556 0x2c4308413b8512 0x90c131805500ae) (w 0xabc0a981510766 0x14e426e84ab0bb6 0x145420940558a7e 0x6bc2c183fd076a))) (q (q (w 0x8542f9843505e2 0x49c2c281eb0dbe 0x11bc21d843d0b0e 0x1224245846d08d6) (w 0x53409d859f00aa 0x1ec0a783cd0512 0x16040448223022a 0x2c0028003025a)) (q (w 0x15ec2de86a88017 0x88c00585630256 0x17542e9400b8112 0x13c028857b0dbe) (w 0xf340448223027a 0x156144812d0b02 0x157c29e826504cd 0x4e406281990b7a)))))))) (q (q (q (q (q (q (q (w 0x15400485b90186 0x177c2b183cd0512 0x1604044822300f6 0x4a42f44055825a) (w 0x4b402a800b0c92 0x6442b1400b80f6 0x64c2af80e70bbe 0x224005818302fe)) (q (w 0x11ac215400b80f6 0x11bc093405588d2 0x11fc240844f08da 0x135c26c85310bfa) (w 0x88c2be82af067e 0x158c144839b04ca 0xfe40ca8557066a 0x942bf855f0336))) (q (q (w 0x60c0c080ef01ce 0x15e03d800b02fa 0x30405f805508fd 0x6042bf80f30736) (w 0xabc26b853100ae 0x88c0cc855f04ca 0xa240c1819b0aae 0x2c0be81950ac6)) (q (w 0x10fc245405580f6 0x7b413d4089879e 0x8b424d822f0af6 0x33407b8247005a) (w 0x113c2288475024e 0xbc1cf839d09d2 0x36c31485850112 0x135c25484d50bda)))) (q (q (q (w 0x99415784d90bfa 0x155c11181990abe 0x158c14481830336 0x2401e817d032a) (w 0x2c0c0805501da 0x12d2016c05700f6 0xc042c2858101f6 0xcfc2be833309d6)) (q (w 0x3b40048697005a 0x88c15784dd00aa 0x158c2af828904ca 0xfe40ca81990aae) (w 0x5f40c181810336 0x2e02b807b0016 0xa34016c28b0359 0x97c14282a8805f))) (q (q (w 0x1560f58578807b 0x15e08f81230931 0x1ee1ef83dd0571 0x9ea044c2f70b39) (w 0x762058c2790496 0x8340dc40cd87be 0xdb422f40f3803e 0x1dc10940f786ee)) (q (w 0x47e0f5827881f7 0xd8a094c07f0af1 0x6ec10a412d86da 0x2c2b6413b8c36) (w 0x53601382148283 0x18ba0a8c2230aad 0x3141df415386ea 0x8e42c3419b8786))))) (q (q (q (q (w 0xedc27a83848373 0x10d418a8306840b 0x2fc2d5420d8872 0x5ec0be827704f2) (w 0x8be11d827682fb 0x29c05481cf0075 0x5fc01083908077 0x9e406182748473)) (q (w 0x13442678620847b 0x1a641c842438506 0x76c2604247871a 0x92c14a41db8c52) (w 0x1a22133c1fb04cb 0xabe1e283c306de 0x119a15ec6030669 0x93c23342cd86b6))) (q (q (w 0x1842127c35b08be 0x7a431e41f383e6 0xabe16f82ae85cf 0xccc16580530275) (w 0x3b40bd4375866a 0xcdc157833281db 0xdde2948458855f 0x10721bfc201088d)) (q (w 0x118a1cec01f0042 0xb8416b439f8182 0x10d418a8438877b 0x1a40368552862b) (w 0x15c4032855880d3 0xcfc228406980d2 0x10d41bf8278878b 0x126425f437f862a)))) (q (q (q (w 0x8442f0820e879f 0x109613c823d07ef 0xa6c2b6442783c6 0x11660f181ac88ab) (w 0x83a23fc25104e9 0x17fa240c1cd038e 0x7dc13c4197832e 0x92423f448d83c6)) (q (w 0x1274286840288ff 0x126617983288807 0x602076c13901d9 0xae2043c0ef010e) (w 0x11942c3413986aa 0xd5615f857c8303 0x294055831b00c1 0x8360f5820c8637))) (q (q (w 0x10e2232c4670b0d 0x11a4292449b83d6 0x120624081ac88d3 0x127615982b507c1) (w 0x15da254c23b0b0d 0x2c22a44ab887a 0xe3c33380f08977 0x12fe0db821281e3)) (q (w 0x33a260c1b301f5 0x8c10940cf8692 0x7fc21344cd803a 0x4d41e144278402) (w 0x14c21944cf860a 0x10842264433886a 0x135e17983b489a3 0x194a26fc1370781)))))) (q (q (q (q (q (w 0xbac21444e3887a 0xd1c03f833285d7 0xa440d5829289eb 0xa4e1a883888523) (w 0xa7614e811b0581 0x10a2160c39b0abd 0x2141ba42e985d2 0x7440e5821286eb)) (q (w 0xacc18585948397 0xe6e02380608713 0x44a286c1d7086d 0x1b42be451581a6) (w 0x54e1d281528a47 0x1afa292c3e70cf1 0x39c0cb452787c6 0x14a61f68686832f))) (q (q (w 0x16fa284c3e50a11 0xc1ba452d87ce 0xace159850286eb 0x812257c3ed095d) (w 0xa5c354420587c6 0xa7e14f852c852f 0xb9a281c3e30d81 0xf9432842e7800e)) (q (w 0xa4e1f182928a5b 0xf8e02883bb0615 0x104a298c01d0cd9 0x9ac2de441387fe) (w 0xc1e188830684d7 0xfda188c43d0859 0xb8c2144537809e 0x1774358453d8832)))) (q (q (q (w 0x155622e84088a7f 0x111a2acc0850011 0x109218ac435062a 0x2f40a3459783d6) (w 0x16ae05e82768b3b 0x51a2dec3df0c6d 0x16fe11e827900a2 0x11f2160c2c10afd)) (q (w 0xd6c22f45c98842 0x17461ad86668b9f 0x14122e9c1370785 0xb8431845dd860a) (w 0x16fa2efc38f0726 0x7fc21a45bf8776 0x14ec35845e1862a 0xecc23484888a77))) (q (q (w 0x152c2d284ff0a72 0x17a60a183f688d3 0x3e4093839908f5 0x49e23f848081f3) (w 0xcc21ccc6830011 0x17a1c6c38d0772 0x1160b58169008a 0x15fa02fc1190ac9)) (q (w 0x15b406ec55f01ba 0x161424c857c8773 0x192c2ef83c08903 0x9ac332449986b6) (w 0x17ce309838e8bd7 0x7b421c855504f5 0xaaa21cc505028a 0x1a041cf45058436))))) (q (q (q (q (w 0xc861908446873f 0x131a2aac5c10b09 0x73411444c78baa 0x29c0e782288b83) (w 0x2fc1c745d58152 0x180e15f832a8bff 0x84a304c33f09cd 0xa1428341b38366)) (q (w 0x11ac23784028a0f 0x18460db86728807 0x14f620c81cb0a79 0x77a2d8c5b10859) (w 0x10e27c842d0086 0x11320efc12f0011 0x17ea23ec47d0906 0x146c216448380e2))) (q (q (w 0x10e61828438885b 0x12d2090c1210921 0x88c1e245fb8d8a 0xace1a082b2878b) (w 0x125408ec11d0241 0x184e10d82968243 0x161a30bc1e90d45 0x22c109462f8b8a)) (q (w 0x12fe04584be8427 0x12da1fbc3f70af1 0x110c21b463180ca 0x18e624685788887) (w 0x8520f3c1e70885 0x86431844438116 0x18ee11b85868c63 0x78c31ec2250421)))) (q (q (q (w 0x148e291856c8c93 0x14ca2d9c5b308a1 0x8b42f54651824a 0x199602b81728ca7) (w 0x19b60018005028d 0x29a339c05d02cd 0x354089467980b2 0xbcc08c84ae8d07)) (q (w 0x3de07b867a895f 0xe42174c2e90669 0x10842d946878596 0x196c1d185668b67) (w 0x1a5e03786b48d13 0xc821f1c31307c5 0x9ac13642038406 0x9be135826e84db))) (q (q (w 0x16aa190c3e90c05 0x141cf43e9817e 0x76e13581da873f 0x18c22d5c26b054d) (w 0x61425746038316 0x12be1358554830b 0x9e22aac26b0bf5 0x101422f45bf8b7e)) (q (w 0xf961f284d688bf 0xbba263c281098d 0x7d40f742ef8576 0x135e19f832083df) (w 0x1ae2121c11b0485 0x66c00440018002 0x152615d85488337 0x9b22fdc35b077d))))))) (q (q (q (q (q (q (w 0xf34121426d822e 0x15bc2bb85610ae6 0x15be34d82b88487 0x1582318c12b02f9) (w 0x59234cc13d0266 0xd40534165833a 0x7760ee826e8d37 0x119a11ac1f10469)) (q (w 0xae2137c0c3018a 0x4e431146a38d7a 0xcb41df41398c4a 0xefa196c14b06a6) (w 0x8442bc42fd85fa 0xc0432e83c28c47 0xbf617e83088c4b 0xc261848305077d))) (q (q (w 0xfb62b683ed0af9 0x15b2354c2f50c6d 0xcc21f5c57f07d6 0xfb435483bf0716) (w 0x1aa6312819a8717 0x241ae86350271 0xd762f983c08273 0x16bc35482f50271)) (q (w 0xfac1c583ed0c4a 0xd0431b832c8273 0x4e61f583ed0272 0xcb62b683e70b01) (w 0x18b41c641398272 0xfb41e983d507de 0x178c1f6438b8272 0x4e61f5838b0272)))) (q (q (q (w 0x138433d863f03f1 0x4e609c832c83f3 0x4e2196c1910a9d 0x64c2a841398016) (w 0xcb42ad438b831e 0xe360fe8060865b 0x155a1eac2890c41 0x163a1f3c57d078a)) (q (w 0x158a1f5c56507aa 0x13542f6858507aa 0x5f62f7817c87db 0x8e226ac1e90275) (w 0x63211cc00901de 0x94c06c413d827a 0xcb206cc10b0222 0x741c8432d8716))) (q (q (w 0x19c2ab45f38042 0x61c2a846258afa 0x14e431045518316 0x159a310c3e50bb6) (w 0x156a316c573030e 0x194c23446358312 0xf82234c13904d6 0x19fc202831d09c2)) (q (w 0x129609c84a48ca7 0x46e141811b08d1 0x158a141c52d0b09 0x1ea08dc3c70236) (w 0x11bc23686770d8e 0x13741e3848b0912 0x9ac33085ed096a 0x46c234c2810272))))) (q (q (q (q (w 0x61c31a411b8b02 0x13e617984f888df 0x18d6164869305c5 0x8741564677880a) (w 0x1a4e08c85628cff 0x11bc2b1818f0ab9 0x19ec1fe84f888df 0x129429c834d0a86)) (q (w 0x163c2b2828907d6 0xfb415443eb8b12 0x150e06683ed843a 0x644004813d0a9d) (w 0x6341c5413d831e 0x4f42ad80090d32 0x1d4196413d82da 0x3b409e80ef02fe))) (q (q (w 0xfb413e817c81df 0x150a09ec3db0976 0x5b61f083c70976 0xfcc0b680ef08dd) (w 0x5b61e3811b07d6 0x14040bd85f30bdd 0x3a61d3819901d2 0x1a4c2be86210b09)) (q (w 0xf1c066817b8ada 0xfac0b683e101d2 0x15b20b6c3c70236 0xf520bec563030e) (w 0x163c2b284f90c16 0x7640bd418d8b12 0x4f609e80f082f7 0x3a609e80e902f5)))) (q (q (q (w 0x3a40be868b01dd 0xff405f818d07e6 0xe842ef82d508c6 0xadc1b7837909c2) (w 0x127408d83c702da 0x4f608d857a81d3 0x19fa0b6c36f0cf9 0x4e42cf84b509ba)) (q (w 0x5ee0c181990436 0x336066821d0551 0x1434104418d8ad6 0x6340d180690436) (w 0x60c25a84dd098a 0xc7418985f10ad6 0x17c42bc817b0272 0x4f41f0831d0626))) (q (q (w 0x1274074865302da 0x10dc0f6823882f7 0x137406640ed81da 0xe9c09c84bb096a) (w 0xc7418980ed019b 0x130c104418d87c2 0x17cc2ea80690436 0x79c0eb81ed0012)) (q (w 0xc6416a835f086e 0x15ac0bd8579063e 0xc74189813d0be2 0x1274329816d07c2) (w 0x334034c13901d2 0x5b41f0813d031a 0x5ec24e80e90ca6 0x3b41d380ee819b)))))) (q (q (q (q (q (w 0x11bc1d3806881db 0x4f40bd80cd01da 0x5b41f0831d0626 0x160424e80e90ca6) (w 0x33614c850480d3 0x3c2074c23708b1 0x185c36140ed8bfe 0x9e4074827681df)) (q (w 0x3c60db80fa81d3 0x13e4242865f0805 0x176c2fe851b0a72 0x12941d8828709fa) (w 0x3ee09c843d05e6 0xf741ef85bd0add 0x163c07d834d02db 0x3ee20683c70b12))) (q (q (w 0x5ee27e851b09f1 0x161409c82f30762 0xd341e383fd0afa 0x6d40178616831b) (w 0x1ec16482e3048e 0xfbc2b7818d07de 0x5b20c7c3df07ba 0x18d403d416d831a)) (q (w 0x5b60b6818f0b7a 0x3be30b81df01dd 0x46c034816d01f5 0x5b616885c281f7) (w 0x63616881b70839 0x134207dc0fb0b01 0xec427e85fd0542 0xbcc21e84a50a5a)))) (q (q (q (w 0xf1c2c4858f0b1a 0x654318418f8272 0x65422a8282832b 0xd340c783c70afa) (w 0x3ec20384e10cf6 0x12220cac11b00d2 0xb640de848b0d96 0x198403d81ad0bda)) (q (w 0x9f4145828d0976 0x63c0ca8139078e 0x101c270867b069a 0x3ee034811b01f6) (w 0x1602043c12b010d 0x171413d40fb81f6 0x20609580870102 0x9d4333845d0419))) (q (q (w 0x21e0f580ef0c2e 0x117407680370225 0xdfc13d81ad024e 0x5741458161051a) (w 0xae41f98081010e 0x1a41ee83df0c6e 0xde09e80fb03d6 0x10140fc85bd0ced)) (q (w 0x21e21083e68103 0xa940d886650349 0x1b423e820b04c6 0x1aac14382850842) (w 0x15f410d85830ada 0x15e403d82d9078e 0x152c25086610bda 0x1694297852109a6))))) (q (q (q (q (w 0xdc040848f0bce 0x2c09c806901f6 0xde2c080370b3e 0x1a62b081910aa5) (w 0x1a2036c1390c9d 0x16f41b340698aa2 0x4e40b8408180f6 0x3ee09c817481db)) (q (w 0x5ca08dc1390709 0x4e41da41278272 0x4f609c83b28257 0xe1a0aec1390761) (w 0x4e41db41718272 0x5d609c832882e7 0xc9a0c7c1390655 0x4e425b41918272))) (q (q (w 0x66609c84b2832b 0x166a0d8c13909b5 0x4e42d341df8272 0x7b609c865a83cf) (w 0xa8a0fcc1390b49 0x4e425a42378272 0x91e09c85468473 0x152a141c1390cc1)) (q (w 0x4e424742858272 0xa8609c85328517 0xa7214bc139052d 0x4e4271429d8272) (w 0xa9609c84bc8547 0x1202164c1390b51 0x4e42a242d18272 0xb8e09c853a85ab)))) (q (q (q (w 0x182218cc1390bd5 0x4e4273431d8272 0xc9e09c8612863f 0x1552194c1390a81) (w 0x4e4301432b8272 0xd9e09c8688865b 0x19421b7c1390b65 0x13fc14241398272)) (q (w 0xe1e00f81ba870b 0x17e07683a300bd 0x16d41c5c06701f5 0xe8e2a4818e8743) (w 0xcd2040c3d70101 0x45c09343b180e6 0x3c0df81f28767 0x82c10480b30082))) (q (q (w 0x16d426280fb024e 0x137415682ab0482 0x1062da8238801f 0x7e426e85390d55) (w 0x6fe13582810472 0xa0a0f9c0730cf1 0x8040b542098bda 0x14da100c4470406)) (q (w 0x4140564203800e 0x85c194420b82ce 0x9060b580a904fa 0x85421a864d0669) (w 0xcda1dac1eb00fe 0x5ec28442bd857a 0xede235864282f7 0x5ca036c35100d9))))))))) (q (q (q (q (q (q (q (q (w 0x83c2bc43d586a2 0x160c1ff858487b7 0xfb62db857887d7 0x1a821d0c3a109e5) (w 0x12bc2bd440383f2 0x1644149858a883b 0xd9c02f858a8527 0x19c416f841680bf)) (q (w 0xd9e2fe828a85bf 0x11e220bc223089d 0x116614584030bfa 0xa0a237c1e50c79) (w 0x14d411c437786ee 0x11f6323828a88f3 0x8a2240c3df0ce5 0x198a0d5c1a90356))) (q (q (w 0x83a242c43d03f2 0x110a107c211070e 0x13c41424387836e 0x11f6179847c8913) (w 0x16141a882f302e5 0x10720b9c5810afa 0xcec274441d898a 0x11ac16a433b867a)) (q (w 0x8741dc81b08917 0xcd417082b08363 0x115414142e18666 0x12960c381de891f) (w 0x9541cf81bf0525 0x242bf80db0c1a 0xb0c085851503e6 0xf5c16c8035058e)))) (q (q (q (w 0x19541fd83c700f6 0xbc40d680d30902 0x1fc19a82bb09ea 0x18405341f3868e) (w 0xc4c24e80350602 0x43412480c884ab 0x40434082588587 0x117c1da82910586)) (q (w 0xc2c004824d05ae 0x96603f83350036 0x1c086837501e9 0xd441c2815c8523) (w 0x118c2bf85870c5a 0x964148824906ea 0x6b41cd80a70036 0x18fc15c837906f6))) (q (q (w 0xb8412a84470c82 0x13d417883c70626 0x11541a3807f066a 0xa12124c1f30b9a) (w 0xdd608d82c389ee 0xd341a881b90191 0x414081800906ea 0x6b431680a70036)) (q (w 0x15fc1a182f9062e 0xfec1ca83a70caa 0x173422a81f30492 0x1fc19a82bb09ea) (w 0xf342b44103868e 0x195423f810c8373 0x1962044c08903d6 0x6e423184670862))))) (q (q (q (q (w 0x146c1a8812b0b0e 0xa14145820509fe 0xfec1ca83a70afe 0x2e4062808907c6) (w 0x5242ce81ad0186 0xbc422a81470c5a 0x1fc19a82bb09ea 0x6e61a3865d022a)) (q (w 0x5fe0bf81970c39 0xbd40cbc65507f5 0x140c2c041f38776 0x9262c382c3040b) (w 0x95c00480c508c6 0x29c0b5801b0496 0xe9c32a857f00ba 0xcd415d839507de))) (q (q (w 0x7cc22a865d00fe 0xd0e069834709ea 0xdd60ad869b00f5 0x6e40d6834307f6) (w 0x40c32e817f03e6 0x40e03f84f5068e 0x5242ce80b90111 0xf8c0d68375028e)) (q (w 0x197403f84f507f6 0x9040ec4089868e 0xc5c05381050652 0x13d4044865505c2) (w 0x1154081834700fe 0x2e60ef85628113 0xc5c05381050902 0xd1c03f84f50caa)))) (q (q (q (w 0x6e604484550206 0x16142bd843d098d 0xdec148825b0c1a 0x11c05380350572) (w 0xf1c044830b0006 0x13d41a383fb0626 0x89410b81b9035a 0x29a0efc22700fe)) (q (w 0x18fc1bc837b04b2 0x1fc12a83e10736 0x96c20141f38626 0x1ec01a85150483) (w 0x111c0ef84eb03e6 0x6e41fd8313035a 0xd1c03f84f50112 0x85c11382250206))) (q (q (w 0x954320408988aa 0xbd432a83fb07ae 0x1a5c0bf4103868e 0x1fc11281030112) (w 0x564322408989ea 0xc5c32a83fb0226 0x6a40e681cf014e 0x1f404483470452)) (q (w 0x1a5c2dc80088207 0x40c0fe80a70062 0x2e2081c34700fa 0x61c2b140b988aa) (w 0x5ac11e82430172 0x7d40fd8009020a 0xcd42ea80a70036 0x6e2bc8347042e)))))) (q (q (q (q (q (w 0x18c10b841d0471 0x120205cc23d08aa 0xa3c14a80d1025e 0x2432a80b903f6) (w 0x15e400d807903de 0xac417b83170356 0x40c04483ab0caa 0x7f403d80608037)) (q (w 0xc419a80a7058e 0x16aa030c34700f2 0x159203cc29304fe 0x2e62b085670a4a) (w 0x56622d815d0b25 0x11542c5862d0b75 0x140c14e859082bb 0x1e40ac838102ba))) (q (q (w 0x96c08080c9045a 0x91c29584f70292 0x13fc05c81f909a6 0xca203cc455050a) (w 0xa4c13f829d0c5a 0x2e403c810d01b6 0xff422a828509fe 0x7d40fd84350b7e)) (q (w 0xe342ea80a703fe 0x9342bf82d708be 0x18fc15c837906f6 0xf1c178821700f6) (w 0x15e41fd83130616 0x7f42e040798576 0xd406880a70226 0x2241978079093a)))) (q (q (q (w 0xc4c03080090206 0x1e61a3801b07f6 0x44c064c6050b81 0xdec06883e08203) (w 0x1e419a809b0202 0xfec18980610012 0x6e04483470036 0x2e4030c1190255)) (q (w 0xa0c26e84fb02ba 0x90c12d84550472 0x2e4030862c80f3 0xa0c2da84fb00be) (w 0x1e408680db0472 0x17540fd85bf0486 0xf1c1bd857908aa 0xd41fd807b0572))) (q (q (w 0xbe418180a70caa 0x6c0268053008e 0xbc404483470206 0x11e06486ac8037) (w 0xf4c32081ab006a 0xbd432a83fb07ae 0x6e04483470036 0x6ac1f783d3008d)) (q (w 0xccc039809b0336 0x6c04483470cd2 0xf5c039819a808f 0xd1c02386690666) (w 0x32408840478036 0x17e1f78101016e 0x10141ca84550491 0x8a422281c50832))))) (q (q (q (q (w 0x15fc1de832303fe 0xfec1d386550d92 0x25c15d800900be 0xcc403e80730136) (w 0x2241a386690666 0x15e200dc0470036 0x7142db4047842a 0x113202fc1eb0422)) (q (w 0x7ac21a40618956 0x106020829e80f3 0x19d203ec33f031d 0x161a044c14b0d7a) (w 0x8f42ac40978d6e 0x23a05bc443042a 0x1c1cf408f8762 0x3260d084808173))) (q (q (w 0xbf2080c26b0765 0x17dc18441038bee 0x6e0d1801a8257 0x4e20a4c42700f1) (w 0xa6c252413984d6 0x23e001808e82b3 0xdfa007c29b001d 0xe9c2e8415d83d6)) (q (w 0x66e04581b282ff 0x12fc0e8808b05d1 0x135a0d5c2cf0b86 0x19242bc41b98912) (w 0x7960f2820e83bf 0x7be1af823b08cd 0x154a0f9c22308b1 0xa242b241f58446)))) (q (q (q (w 0xafc08d41fd8502 0x199c182835c83ff 0x160a108c5fb06b6 0x19ba10ac11b06aa) (w 0xca2112c4d10a1e 0x13b4228422983ea 0x1612116c4210642 0x6162b18557030a)) (q (w 0x5d2121c38507c9 0xac177424985e6 0xf14049807d083e 0xcfc2fe84a709de) (w 0x94c085402b8446 0x47c2bc40938222 0x72e0e58578849b 0x8a2129c5970af1))) (q (q (w 0xcfc20b422988aa 0x96610d844e84ab 0xd4403685d706ed 0xcd4026839880db) (w 0x1042135c5af0bca 0x189c01b40138026 0xa4604585788507 0x5da149c35b0a61)) (q (w 0x62c2b6429b8b8a 0xd141fd429d8aae 0xf6409842b18756 0x39c0bc413186b2) (w 0xd9c228407580ea 0x864032800e81cf 0x5e61b6810a80cb 0xd1c0d1801b0155))))))) (q (q (q (q (q (q (w 0x19603282388433 0x13520bcc37302f1 0x15e2163c003010a 0x99408f42cf80ee) (w 0x86c31142e182ee 0x6a411542e9842e 0x89615f82248457 0x14f207bc0f70ccd)) (q (w 0x10a2177c39d036e 0xc520eac2ed03aa 0x44a0a4c1eb0292 0x67410542ed82be) (w 0x8c00e85b6833b 0xcdc02982bc8417 0x1214122847880a7 0x106a110c2210a0e))) (q (q (w 0x11e20e2c1d1038a 0x144c20841d188ee 0x91633d828b07fa 0x9aa17ac46b0909) (w 0x62c14b426b8596 0x82c2bc42cb8446 0x17f40e8844c8417 0xaac10484d9090e)) (q (w 0x19c1d1838a83a3 0xee02e803a8413 0x15fa166c2cd0b0d 0x94413442f98722) (w 0x17c24681ac85fb 0x8ba181c1eb0162 0x9bc23083710196 0x74c089423b8476)))) (q (q (q (w 0x15e20e9c1d50852 0x6242a741d582ee 0x62c2ae43058aa6 0xb420c9c3050326) (w 0xc82182c5810c4a 0x11ac15243098912 0x10fc16a430b86a2 0x11c42c342d58796)) (q (w 0xc5623085868627 0x102a18bc4050b0d 0x11742c3432188a6 0xcc61ab8586865f) (w 0x10221a1c3610b0d 0x19ec2c3435588a6 0xd66270858686af 0x161a1adc51f0b0d))) (q (q (w 0x114c1b2435d8d66 0xd862d6858686bf 0x161a1b2c6bb0b0d 0x114c173424f849e) (w 0x8be117858685cf 0x161a1b3c5d10b0d 0x12642c3436d8b9e 0x2e605c858686e3)) (q (w 0x161a137c26f0b0d 0x3bc2c34037806e 0x3a6074858681df 0x161a1b9c4530c01) (w 0xa0c2c342118422 0x7be0f785868507 0x161a0bfc17f0b0d 0x114c063429b8536))))) (q (q (q (q (w 0x3de07b8586818f 0x202149c2930b0d 0x9142c3408188a6 0x8ee11d8586848b) (w 0x65419680630d9d 0x7240e7804504fa 0x36c00b8039034e 0x62c06a810d0226)) (q (w 0x8bc2728278802f 0x12ec1e68242808b 0x65636a86068317 0x10b20e4c21d0805) (w 0x15f20e7c28b07fe 0x104a117c58508fa 0x112424342438842 0x2c2b6828902b2))) (q (q (w 0x14bc23d85390ac6 0xe5425d846b03f2 0x4740ee840082b3 0x12520eec4b90922) (w 0xa0424381dd0882 0x100414382f483bb 0x8cc26484cb092e 0x124c152840f03ba)) (q (w 0x91c29585390706 0x11ec0e182390946 0x97c23581f90a5e 0x37c070839503ce) (w 0x15ec140848481bf 0xd7c1a684df0b0a 0x15fc22a82050236 0xf4428382e28237)))) (q (q (q (w 0x149c0b8834f09d2 0xc3c08d82dd01be 0xeac32a857f00f6 0x15b40ac814f074e) (w 0x11ec0e1828509ee 0x79c23581f90a5e 0x79c10e839508aa 0x37e0058455072a)) (q (w 0x46e2b181870281 0x17432a82ed07f5 0x46c0c180a70283 0x33c1fa868282b3) (w 0x46c0c1815902e3 0x60c0b8811a82b3 0x2f4064865482e3 0x74089811b0012))) (q (q (w 0x3260ac81830212 0x3d40b380df0505 0x164039804d0092 0x74064800700de) (w 0x46c0c181130212 0x1b7417140c982b2 0xf1c0b0828304f2 0x12c026804907f6)) (q (w 0x7407f80f50012 0x15340b881830976 0x46c06480d10d3e 0x8942c1404b82b2) (w 0xd6c20d843b07fa 0xc8c16986af0afe 0xe9c1f784730d92 0x3cc06f86550756)))))) (q (q (q (q (q (w 0x13402480ad042e 0x3540b8800300b2 0x34434f857d01a6 0x4440ac811b0192) (w 0x912069c1830096 0x7fa079c4bb06c6 0x3cc325834d0586 0x106c2c182bf0842)) (q (w 0x12ec06f86550d92 0x2b207fc57f072a 0x5c408d81830282 0xb241b583d08213) (w 0xeb409b857b037e 0x108411680f3067a 0x3fc20d8583057e 0x3540a784bb0afe))) (q (q (w 0x37c10b839501a2 0x46c32a830f0d92 0x7c0108109074e 0x12c08880d30012) (w 0x324068869f0afa 0x46c0c1815900c6 0x314061842a8097 0x3260e686568187)) (q (w 0xf7c30280ad02d6 0xadc08d8183019e 0x34e32a804b020e 0x46c069805d0ca9) (w 0x55403a800881a7 0x60c30f810b01a2 0x1d608d805901a6 0x57c068c0cf07f5)))) (q (q (q (w 0x18342bd40f381aa 0x2ac0e681bf035a 0x4f207fc183003a 0xd4414081250a7e) (w 0xfa405c857f0af6 0x160407f800901ca 0xf1c0b1815b07ae 0x33c2e582d907f6)) (q (w 0x16c02c805d0572 0x60c08d80f30216 0x134c36882a68173 0x9f40d681f9038e) (w 0x2f41be816904ae 0x96c08d84bb0182 0x8b2060c1830216 0x15fc2bc85830a46))) (q (q (w 0x3ac26686d10836 0x30400480250046 0x26405083470afa 0xf740e983fb0672) (w 0x3cc08580b9056a 0x16402d80750ada 0x34c025811b0306 0x4cc2d180a48047)) (q (w 0x9440d6828f039a 0x18140b3816b017a 0x8c08d818307ba 0x2b2012c04b01fa) (w 0x33c0b286050192 0x46c0c18009017a 0x12c011802501fa 0x9f41e382e280b3))))) (q (q (q (q (w 0x3d40b281670506 0x1bc039804d0092 0x12ec00e8059000e 0x8c07e811b0306) (w 0x33c05340598096 0x8c0c1802500b2 0x9a40e680ac804b 0x24c011804b019e)) (q (w 0x60c012810b01aa 0x22011c11b01a6 0x5ac02480cb0186 0x41406f819d0752) (w 0x26c04a807b07f6 0xd408d8183013a 0x1612012c0230062 0xba421b852303b6))) (q (q (w 0x80c02780510af2 0x80408680bd0012 0xce41fa83470692 0x2c08d81830152) (w 0x2409a812c8097 0x95c125842b018a 0xfec0d680df074e 0xbf402580a303f6)) (q (w 0xc40ab802f0af6 0x1ec0c180250066 0x9608d8023006a 0x1ec06a810501a1) (w 0x27c0cb4033806a 0x12e01a807b00ba 0x12c0b5802502cd 0x46c0c1807b0066)))) (q (q (q (w 0xa72011c023006a 0x15b2011c0230016 0x8c2af800b0312 0x17c017811e8047) (w 0x8c1408478804b 0x1a1c1dc40358af6 0x1a3433f405181b6 0xd8419f822305a2)) (q (w 0x161202cc57d0046 0x15ec21d843d00f2 0x19416582370af2 0x12ec210856d0046) (w 0xcc088405b8016 0x10cc2bf86a7021a 0x10f40d28585072e 0x98c21d843f0882))) (q (q (w 0x155c10e803d046e 0x16842e4825b00b6 0x37c011846b0842 0x7e429784d306aa) (w 0x10a019c5830976 0x5242c283eb087a 0x15e4155857b050e 0xb2c156826104ba)) (q (w 0x157c2ab80650446 0x146c019819f0342 0x8c0fc828b09a6 0xd5400584bb0ada) (w 0x116c11f80008067 0x15c285840108ae 0x2cc0918011075e 0x1f4020824902ea)))))))) (q (q (q (q (q (q (q (w 0x155c312838b0a52 0x13c4250857d0046 0x10e123852b050a 0x441d780010925) (w 0x63c0ba80b30246 0x8c0cc8041024e 0xa1427884a10b02 0xcaa000c2470a56)) (q (w 0x17c40eb857b0502 0x16142378447086e 0xbe2008c2f105e6 0x440c883d50576) (w 0x4603180db02de 0x6942c2821f063d 0x15ec08a8057004a 0x15e400881390542))) (q (q (w 0x4031852300d6 0xd24235868f007a 0x15b401183390086 0x15f4019840d01be) (w 0x14bc29084d30b02 0xa1427f84f103f2 0x15ea000c00b0976 0x9f4140801180da)) (q (w 0x20423582e30afe 0x12ec0d083fb078e 0x962c0803301be 0x15f42ab833f0085) (w 0x10400080248083 0x2c25d856d0b02 0x7ca000c033081a 0x8742ab81e7067e)))) (q (q (q (w 0x8c1fd819f0342 0xf5c2be80df0976 0x19ac0ba40258002 0x8c2ab86250a52) (w 0x15f400584bb0ada 0x10627884a107ae 0xd4160835309bd 0x22021c21d03ce)) (q (w 0x15e1a9812b0cce 0x85c2bc80f10011 0xc842278259099e 0x15c2bf867101f2) (w 0xf402180d503a6 0xda4098846b0d1e 0x684067834b0692 0x134c290852f0082))) (q (q (w 0x12ec01181f9050a 0x41eb803301be 0x5a000c0250672 0xfe411181c90482) (w 0x2c25d856d0046 0x155c1a0814b01be 0x41a2807b068e 0x160413e8010802f)) (q (w 0xf1c1eb82e3037e 0x664028819f0562 0xb64162833500c6 0x2c25d856d0046) (w 0xcc06f826b0afe 0x46000801708d6 0x67c2af821d076d 0x14bc008807b07f6))))) (q (q (q (q (w 0x5c135857f03f2 0xcc06f84bb0002 0x12b42fa82088003 0x5e1eb80368023) (w 0x15e403f805d0151 0xa5c1938557042e 0x8c1fa86550596 0x960cf800b0ada)) (q (w 0x67c1a3846907f5 0xcc16585568067 0x15ec005856d004a 0x9410e8478804b) (w 0x15ec14084bb0046 0xcac0eb82e8804b 0x18c019c281052e 0x15b40118125053e))) (q (q (w 0x18da01bc57b0016 0x6841c983f50076 0x36c031836702fe 0x3b409380090aae) (w 0xf0408a81350a52 0x15b4011857f0daa 0xf5c1b2800b0976 0x87c090403b8002)) (q (w 0xa5c019826304be 0x8c031806b006a 0x15ec00584bb0ada 0x1252019c0250afa) (w 0xa5c131825f043e 0x49c070811d006a 0x160401d803301f6 0x12ec2b68023006e)))) (q (q (q (w 0x942be857b0016 0xce25d8284804b 0x9601280358942 0xc142c182bb06c1) (w 0x155c19f81b900fa 0xde312857d0afe 0x1b540ba83b90741 0xee2e984df05e2)) (q (w 0xe942c082bb00b1 0x4401d858300fa 0x134c00b84210bea 0x87433f81b1093e) (w 0x9400084bb0046 0x15b403383250446 0xc1a00bc33f0016 0x1a942c186950422))) (q (q (w 0x9f4210843b0b0a 0xaac1f382550c52 0x441fd84d30a42 0x12ec2b68023074e) (w 0x24400080250016 0x67c19f83250446 0xc5c16f4011802e 0xc240738583083e)) (q (w 0x41fd857f064a 0x67c19f856d00ce 0x4418e8585002e 0xee00584bb0446) (w 0xda01ec2fb0ba5 0x195401e828509e2 0xc742c2803b0756 0x9400084bb0022)))))) (q (q (q (q (q (w 0x15b419282230122 0xa2a008c0170016 0x1ec1f783f10056 0x15b401180670022) (w 0x522008c00b0976 0x10f40e84017862e 0x3bc13e80170b0a 0x9425d80230356)) (q (w 0x442be82230002 0x7e4290844c8057 0x2da01bc585087a 0x91c13e85110d0a) (w 0x5241fe80230652 0x19401b857903d6 0xee11180230842 0x160c01580650af1))) (q (q (w 0x8c008857d0076 0x9400584bb0ada 0x7440da86d08023 0x12ec011827d005e) (w 0xff42d8402b804a 0xee03b82ef036e 0x11dc2be833b0895 0x6f403f822108da)) (q (w 0xac1948479090a 0xec077827d005e 0x8c00b8585087a 0x14842c180110aae) (w 0x123c28c84bb03f2 0xae00080250016 0xd1c017c04b0151 0x18c291801b0432)))) (q (q (q (w 0x15e410d800f0cfe 0x7e411c84d30056 0x2c25d856d0046 0xae00885570342) (w 0x148c00d802f0431 0x3c33f833900c6 0x15b4011821b06de 0x8e400885570342)) (q (w 0x12ec01581f909a6 0x18ec0d6400f8016 0x9f40f5805f04ea 0x6e01182ab006e) (w 0xce427280190155 0x161420382a30476 0x85c17486d10c32 0x101a00dc6490036))) (q (q (w 0x18bc08a823b02ee 0x1c403b81270012 0x3c2bc801b00c6 0xa140fc84a109a6) (w 0x8c015840d0842 0x9400584bb0ada 0x442ab81a10002 0x9bc05f83708003)) (q (w 0x10f40e7400f859a 0x6e1eb84de8023 0xaba012c2130af1 0x4ec2bc402b8602) (w 0xde065842a805f 0x3a201dc27f04d9 0x1664154402d805a 0x17c0dd403d81da))))) (q (q (q (q (w 0x792020c5790b6e 0x89c2bc4043834e 0x1460fa84028097 0xa640fc84d30199) (w 0x104416d847a80af 0x3bc2bc40598846 0x17625d82aa80b7 0x3ea02fc4bb01d9)) (q (w 0x12ec09340658976 0x1ae25d81f880cf 0x91a036c4bb0471 0x12ec145406f8976) (w 0x1ce25d82a080e3 0x122a03ac4bb0651 0x12ec23e40778976 0x1ee25d818480f3))) (q (q (w 0xb5203ec4bb08f1 0x12ec185407f8976 0x24625d82f48103 0x8ba008c4bb0021) (w 0x12ec01e40938976 0x14625d8050807b 0x4ea04ac1170655 0xc043158003009e)) (q (w 0x54403a4099810a 0xc0404c82ae8137 0x87401e4099810a 0x1a4114817901ba) (w 0xfe401c83bf03fa 0x186c27a86410296 0xc0404283330b2a 0x51409a804f022a)))) (q (q (q (w 0xc003813f01ea 0xc0404282af0132 0xb9406c81b08073 0xfcc047856d0436) (w 0x1c00180f507de 0x8c03180390af2 0xf4c2f1864107ae 0x18cc01580830962)) (q (w 0xc0425886410bc6 0x12843078066800f 0x4fc2b6402b8066 0xd4033403d800e) (w 0xf41a3802a809f 0x45402483330046 0x1e1808039000e 0x232015c6d50781))) (q (q (w 0x189403340398116 0x1260d58578807b 0x15e2034c1e30af1 0xc0c2bc408385de) (w 0xb414680e8810b 0x5e00b8578805b 0x158a045c49b0af1 0xf3c0f0408d8002)) (q (w 0x25613f8094811f 0xfc0068231011d 0x40401d820703e2 0xcc250809503da) (w 0xa5c046806d0946 0x1ac29c8487087a 0x362bd828108d6 0x23201cc0390af1))))))) (q (q (q (q (q (q (w 0x8d201dc57b022e 0xcac039825f016a 0x1f40e0803b0632 0x342bd8281052e) (w 0x53409d400d8046 0x1ec2be403b866e 0x1ee0db8578807f 0x15e203ec1e90af1)) (q (w 0x7dc2bc408f836a 0x26630d8578812b 0x15e204ec6cd0af1 0x10942bc409f85ce) (w 0x28e10685788143 0x15e2052c1b30af1 0x110c2bc40a78bd2 0x2ae0c685788153))) (q (q (w 0x15e2056c0f10af1 0x5742bc40b382da 0x2de1078578816b 0x15e205cc3870af1) (w 0x120c2bc40bf8336 0x30e26085788183 0x15e2064c29b0af1 0x5242bc40cd858e)) (q (w 0x3461708578819f 0x15e2069c4e50af1 0x1142bc40d58c22 0xb60168578808b) (w 0x15e2021c0430af1 0xa44004403b8076 0x2c006856c81b3 0xaf41c482d6801b)))) (q (q (q (w 0xec1ae80d881bb 0x3402a80cd05fe 0x3417f808b06aa 0x4600885828117) (w 0x9ec04f80c70c0d 0x4206cc00d0162 0x32008c58503ae 0x15400640e18c76)) (q (w 0x396317800c80ab 0x32073c1450019 0x4dc00640e98286 0x3b6139800c81d7) (w 0x32077c1330019 0x9d400640f1825e 0x3d613c800c81e7 0x3207cc2770019))) (q (q (w 0x1a400640fb84f6 0x1f603e800c80d3 0x3207ec4a90019 0x196400640ff84e2) (w 0x27604e800c8203 0x3204bc0970019 0x27c0064105847a 0x286050800c813f)) (q (w 0x32051c0a30019 0x18e4006410787da 0x42e2ee800c8213 0x32071c0e30019) (w 0x29c006410d8872 0x44e0ef800c814f 0x3208bc5d90019 0xdcc006405b80b6))))) (q (q (q (q (w 0x476126800c8237 0x3208fc1d50019 0x94c00640b5816a 0x2be057800c8243) (w 0x32060c0c10019 0x324006412383de 0x336066800c8193 0x32067c0cf0019)) (q (w 0x82c00640d181a2 0x49e11d800c824b 0x32058c0b10019 0x11400640d381a6) (w 0x6e00d800c808b 0x3200bc0170019 0x104006402d805a 0x36042800c8083))) (q (q (w 0x26a042c0990359 0x424042412b8252 0x1192096c0b10213 0x4be06980e50686) (w 0x4c616680ed0329 0x22061c04b0185 0x3e36a800f01ee 0x3c23983590205)) (q (w 0x3e127836d0daa 0x18c167806700a1 0x115a028c06d0b6a 0xaf207bc3eb08d6) (w 0xa440128027804e 0x24413e80f4804b 0xa4408441038b0a 0x42604b80b10012)))) (q (q (q (w 0x4ce091803901a5 0x13e031804f0ad9 0x10209ac6150145 0x27c05140398072) (w 0x49408b40a3826a 0x18c00641258b3a 0x19602f8065022a 0x44a051c3550145)) (q (w 0x22c00841138252 0x14e41e386b0826b 0x31c09bc06b0782 0x2c408d80fb04fa) (w 0x14ac07b411b826a 0x154303806f069a 0x362037c11b013e 0x46c1aa806f016a))) (q (q (w 0x27e0a586a280df 0x2d61e983310781 0x4bc1598291013d 0x22c0848407001e) (w 0x322003c0b5000e 0x199c1ab84070216 0x2d436a802b02a6 0x33c197801a801f)) (q (w 0x7c1ed81fb01a2 0x47c08e810d0192 0x4ba00dc055001a 0x69c05b401f80fa) (w 0xf0c1eb829504ce 0x3ec058812d009a 0x7c04b8009008a 0x7e037801b080e)))))) (q (q (q (q (q (w 0x2d407c80cb0629 0xae037801b080e 0xf0c1e384750d21 0x10f4217844d05e2) (w 0x13dc28d8585042a 0xcc03885210a72 0x6b4052821700d6 0x181c1a6802b01c2)) (q (w 0x7c001806903ae 0x1c007857f0036 0x21c2c1400380de 0x3e167806b0a42) (w 0x1bc003801f0006 0xc007812c8007 0xe0378007003e 0x44003c355019d))) (q (q (w 0x4601380a8801f 0x6e003800f0205 0x7e2c080e30125 0x9e2c08001007d) (w 0x9f4091812b01b9 0x1f400d804501a6 0xae0018055080e 0x42b1828900b9)) (q (w 0x94022c217007f 0x1ac269807d0056 0x7a012c0550006 0x1f402a830d03ae) (w 0x1e200fc003004a 0x15dc2b885730956 0x43c0cf80ba804b 0x160408c808c8057)))) (q (q (q (w 0x13601984a100ce 0x10c02ec00104c9 0x1be00f80fb01ea 0x3ec037800104cd) (w 0x422037c01f01ea 0x14242be4079819a 0x160400085850ac6 0xcc27f8079010f)) (q (w 0x7c001806f0ada 0x178405340038036 0x90c2c2401b86aa 0x18c02381af0b06) (w 0x144c01984a100ce 0x1084030401f80e2 0x1ac290801f0aea 0x6c08a80a7042e))) (q (q (w 0x161200dc003001e 0x44017401f8122 0xf240094011819a 0x1a7403f80590102) (w 0x11ac2b985f90842 0x144c03385750aee 0x1c429785390942 0x18c192806b0066)) (q (w 0xc08a80070022 0x21a003c01b001e 0x28c007c03309fe 0x1e2b6801b000e) (w 0xbf417b865501ad 0xee400c8089035a 0x26401d8107012a 0x19c03180390082))))) (q (q (w 0x49402a811500ca 0xd404580cd0006 0x41400081468027 0x33400180550026) (w 0x372009c56d0116 0x19c03180010cda 0x2fa00dc0cd022a 0x60418981ad008a)) (w 0x34c148809f0662 0x101c07482cd0566 0x3b403684dd00d2 0xbe00180070026)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,157),(1,1035914786048950304),(3,1035914783431704608),(5,159),(6,129202952192046),(7,128657491869727),(8,70730646931628242743967790),(9,8671005656367841525792),(11,129208119345198),(13,389321912341924326373564623649312812040223),(15,15704416316),(17,33),(18,8634058124475138129950),(19,1053962173397729311),(21,534854176828931906082050326664),(22,756691059396722734),(23,69521315234084604042657824),(25,428),(27,954878582408495218),(30,10552465430852086784026),(31,21475229728),(33,1058472368081838126),(34,21476286496),(35,93469629595694),(36,127007485648942),(37,97318121644078),(38,119848915165198),(39,86871015424026),(40,47757846251599672440520730),(41,8634058125027579355278),(42,15771983918),(43,4026916896),(45,846763050601955374),(46,12685041836),(47,1288047087694594070),(51,1288047087694594062),(52,11611234350),(54,432),(57,17594266632214),(58,4026925088),(59,7718404188),(61,127004801294382),(62,11476754478),(65,127008760717358),(66,810742502336348206),(67,1558374128562061343),(71,127004935774254),(75,93468824330354),(77,9664167968),(78,8375614537016328380462),(80,103365905563694),(83,986385086827159598),(85,1040455773166034990),(86,1040428280677720110),(87,129204428587054),(88,12148097178),(89,1044962121572474926),(90,120410818691186),(91,1035924682728341550),(92,1040445324785672238),(96,96766755168302),(97,92918464438318),(99,116010557792371),(105,94018043166766),(106,1040455772629164078),(108,70730241049195083566309422),(111,1777779),(112,12148170866),(114,98415552807026),(115,14698111115),(116,14698111123),(117,14698127515),(119,10537361547),(120,10537361555),(121,12617924778),(122,12617859226),(124,12617924762),(125,11946770586),(126,12013690994),(127,12684976283),(128,16443154602),(131,129203757498414),(137,113811064496174),(139,10537361542),(142,129205233991726),(143,129204562903086),(144,129205234171950),(147,15167807602),(148,113809185431598),(149,932323741973987360),(150,93468824289326),(152,579424250775008486667003707506),(153,68312241840517384655224878),(155,986403777450762300),(185,104580717454789895864901658),(189,3948044634570407272477),(190,10604478497),(197,481935193209544730),(201,86871620321313),(226,127006882013353),(229,128104447197230),(236,1278013),(270,1245241),(277,12148154512),(311,124255217016946),(329,986406525491798130),(334,10604380193),(359,79724190687278),(373,15638143144),(392,199018786078762),(394,134155586650226),(397,435806883542358030672054009992),(400,15705333875),(407,124808731189362),(417,120410684416114),(435,986407080079450226),(476,117658348617751),(493,96768433111086),(507,792727003308638254),(592,3514655),(622,3547457),(639,3514715),(651,3984978662262573498410),(730,3547423),(739,113812742217870),(771,8634062630277010899082),(868,15638143153),(871,96768164479022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2563516,get4 s2563516 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2563516 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x1cc00d80db0265 0xcc2508407022a 0xc003802f0ada 0x137401f401b8026) (w 0x29c017c21700da 0xe600d8003006b 0x45401c804f0021 0x4600d80130006)) (q (w 0x2dc07881a90529 0x154021812107ee 0x41a009c003005e 0xc6a00cc0150032) (w 0xb3c1dc81a30062 0x11400dc03d00be 0x1b425084dd0ada 0x1a409880d30066))) (q (q (w 0x4c2038007022a 0x3a407380eb0022 0xe00180350006 0xc003c00f0ad9) (w 0x6b2001c0110026 0x4603480d30186 0xe00580230005 0x22009c1730afd)) (q (w 0x7a018c0e901ce 0xa2400f403584fa 0xe6000801f8ac6 0xd608f803501f1) (w 0xde05a8343006d 0x4ac367821700e9 0xec20a80528077 0x9f408f803b8256)))) (q (q (q (w 0xa7201ec0f9024e 0xa7201fc6cf0096 0xb4047803f0252 0x34c01b803d02fa) (w 0xc01a80f90092 0xde04180d2805b 0x1d404d82170159 0x21c1a18606807b)) (q (w 0xcc27f803d01a6 0x3e413e811f00fa 0xb401a856d0006 0xe2016c0fb0046) (w 0x9c012403580aa 0x20c008832f0c0e 0x39407080fd0092 0x75c02a807d006a))) (q (q (w 0x15b2008c02d0006 0x340318137009a 0x2c4063811d04fa 0x4aa006c02d0022) (w 0x4407a812d04fa 0xd606f838e804f 0x9c00880d9000d 0x26a003c023001a)) (q (w 0x24060800d84fa 0x25c00183db00f6 0x1c00880f503f6 0x4407a802d00ba) (w 0x4640c540078046 0x16142be85810ac6 0x3c400f40118ada 0xc8400180d501a6))))) (q (q (q (q (w 0xda00fc00700aa 0x1c190800301d2 0x31401a402780aa 0xc05580d3017a) (w 0x4c02a8321000e 0x7c01984ff004e 0x4e02a8007022a 0x158c02a82890075)) (q (w 0x34c02d80e904de 0x4c00380ff0092 0x72c175401f8006 0x9e1b382930166) (w 0x36c03380630051 0xa601980730942 0xc074802701a5 0x19c031809c804f))) (q (q (w 0x147428b85b5042e 0x15b42c28311087a 0x20c05983fd083e 0x1602016c05503ae) (w 0x16142b6857d02f6 0x16c137856307fa 0x454013802d01a6 0xc02a800701fe)) (q (w 0x6a009c013003e 0x3a4069856d005e 0x45403e806901d6 0x7c00980330942) (w 0x3c0124013800e 0x7c02a81d70026 0xc4003400f8046 0x84014856c8027)))) (q (q (q (w 0x4c03d8019008e 0x3c00381150006 0x66031804c8027 0x15b400c802f015d) (w 0x2e400440138026 0x39c04180088033 0xc84003800301d2 0x3bc00c40098026)) (q (w 0xf3403b401981e2 0x158c2c28581087a 0x3c00380030032 0x4200cc0090026) (w 0x5cc2bf80ab022e 0xc8400381150006 0x6401984ff0012 0x171a004c0230026))) (q (q (w 0x3840808315082a 0x44c0948047010a 0x4400680a08023 0xbc001800f0012) (w 0x15f40c58580801b 0x45c01885630b0a 0xc00b8007022a 0x142004c009001a)) (q (w 0xac088400d843a 0x7ec15a80f3001a 0x6b413486c90852 0x5411581c50836) (w 0x11c167801d0042 0x24002807b07ee 0xc0078007022a 0x9a43648110800b)))))) (q (w 0x64c11581c50836 0xb3c00e8021002a 0x45c1fb807b008e 0x140c1817d01e2) (w 0x2c0078003000e 0x15c00081d88007 0x230006 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  intro h27 h48 h55 h59 h61 h91 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u112 := (R (R (R Z4041 u27 27) u48 48) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have u32 := (R (R (R Z4035 u27 27) u91 91) u96 96)
  have u56 := (R (R (R Z4046 u27 27) u91 91) u120 120)
  have u60 := (R (R (R Z4048 u27 27) u91 91) u124 124)
  have u62 := (R (R (R Z4049 u27 27) u91 91) u126 126)
  have good : Claims4 f s2563516 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1120 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z340,(R u62 (R u32 Z1504 32) 62),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z340⟩,⟨Z599,Z1893,Z3745,Z599⟩,⟨(R (R Z776 u95 95) u111 111),Z2174,(R (R Z4040 u27 27) u91 91),(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z127 65),(R u56 (R u32 Z1200 32) 56),(R u60 (R u56 Z2652 56) 60),(R u65 Z127 65)⟩,⟨Z395,(R u32 Z1608 32),Z3337,Z395⟩,⟨Z632,(R u98 Z1950 98),Z3826,Z632⟩,⟨(R u112 Z818 112),(R u112 Z2250 112),(R u112 Z818 112),(R u112 Z818 112)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),(R u62 (R u56 Z2768 56) 62),(R u1 Z211 1)⟩,⟨(R u65 Z447 65),(R Z1768 u33 33),Z3536,(R u65 Z447 65)⟩,⟨Z660,(R u112 Z2039 112),Z3880,Z660⟩,⟨(R u18 Z981 18),(R (R Z2325 u111 111) u125 125),(R u18 Z981 18),(R u18 Z981 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1411 32),(R (R Z2960 u123 123) u125 125),(R Z298 u66 66)⟩,⟨Z530,(R u98 Z1827 98),Z3632,Z530⟩,⟨Z716,Z2109,Z3940,Z716⟩,⟨(R Z1046 u17 17),(R Z2380 u126 126),(R Z1046 u17 17),(R Z1046 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1153 u55 55),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z344,(R u62 (R u32 Z1516 32) 62),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z344⟩,⟨Z612,(R Z1901 u97 97),Z3771,Z612⟩,⟨(R u32 Z783 32),(R Z2196 u59 59),Z4053,(R u32 Z783 32)⟩⟩,⟨⟨Z139,(R (R Z1230 u96 96) u120 120),(R (R (R Z2699 u114 114) u120 120) u124 124),Z139⟩,⟨Z403,(R (R u32 Z1629 32) u64 64),Z3434,Z403⟩,⟨Z646,(R Z1982 u55 55),Z3835,Z646⟩,⟨(R u82 Z907 82),(R u112 Z2262 112),(R u82 Z907 82),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1316 82),(R u56 Z2872 56),(R u65 Z231 65)⟩,⟨Z455,Z1780,Z3559,Z455⟩,⟨Z667,(R u112 Z2052 112),Z3884,Z667⟩,⟨(R u82 Z999 82),(R u62 Z2335 62),(R u82 Z999 82),(R u82 Z999 82)⟩⟩,⟨⟨Z310,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2965,Z310⟩,⟨Z545,(R u98 Z1837 98),Z3641,Z545⟩,⟨Z720,Z2117,Z3956,Z720⟩,⟨Z1063,(R u63 Z2399 63),Z1063,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1179 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),(R u1 Z103 1)⟩,⟨Z353,(R (R Z1549 u96 96) u126 126),Z3317,Z353⟩,⟨Z616,(R u98 Z1932 98),Z3787,Z616⟩,⟨(R u32 Z791 32),(R (R Z2221 u111 111) u123 123),Z4062,(R u32 Z791 32)⟩⟩,⟨⟨Z172,Z1254,(R (R Z2726 u55 55) u61 61),Z172⟩,⟨(R u1 Z415 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3465,(R u1 Z415 1)⟩,⟨Z651,(R (R Z2005 u111 111) u119 119),Z3860,Z651⟩,⟨Z936,(R Z2297 u61 61),Z936,Z936⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1325 82),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u65 Z238 65)⟩,⟨Z486,Z1792,Z3613,Z486⟩,⟨Z694,Z2076,Z3896,Z694⟩,⟨(R u82 Z1009 82),(R Z2351 u48 48),(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩,⟨⟨Z329,Z1481,Z3001,Z329⟩,⟨(R Z559 u91 91),Z1852,Z3686,(R Z559 u91 91)⟩,⟨Z747,(R u98 Z2151 98),Z3969,Z747⟩,⟨(R u18 Z1077 18),(R u128 (R u112 Z2475 112) 128),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1190 32),(R (R Z2642 u119 119) u123 123),(R u65 Z117 65)⟩,⟨Z383,(R u63 (R u32 Z1562 32) 63),Z3325,Z383⟩,⟨Z622,(R u98 Z1942 98),Z3803,Z622⟩,⟨(R u112 Z810 112),(R u60 Z2231 60),(R u112 Z810 112),(R u112 Z810 112)⟩⟩,⟨⟨(R Z190 u66 66),Z1271,(R (R Z2752 u119 119) u125 125),(R Z190 u66 66)⟩,⟨(R u65 Z437 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3495,(R u65 Z437 65)⟩,⟨Z656,Z2011,Z3873,Z656⟩,⟨(R (R Z964 u81 81) u91 91),Z2307,(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩⟩,⟨⟨Z275,Z1337,(R (R Z2935 u59 59) u61 61),Z275⟩,⟨(R Z510 u66 66),Z1799,Z3617,(R Z510 u66 66)⟩,⟨Z704,Z2097,Z3906,Z704⟩,⟨Z1025,Z2362,Z1025,Z1025⟩⟩,⟨⟨Z333,(R (R Z1497 u95 95) u125 125),(R u60 Z3091 60),Z333⟩,⟨Z588,Z1882,Z3733,Z588⟩,⟨(R Z772 u111 111),(R u98 Z2160 98),(R (R Z4017 u27 27) u91 91),(R Z772 u111 111)⟩,⟨(R u82 Z1109 82),(R u128 (R u112 Z2481 112) 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1121 82),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u65 Z24 65)⟩,⟨Z341,(R u62 Z1510 62),(R u62 Z3195 62),Z341⟩,⟨Z600,Z1894,Z3756,Z600⟩,⟨Z777,Z2185,(R (R Z4044 u27 27) u91 91),Z777⟩⟩,⟨⟨(R u65 Z128 65),(R u56 (R u32 Z1202 32) 56),(R u60 Z2655 60),(R u65 Z128 65)⟩,⟨Z398,(R u32 Z1617 32),Z3339,Z398⟩,⟨Z633,Z1955,Z3829,Z633⟩,⟨(R u112 Z821 112),Z2253,(R u112 Z821 112),(R u112 Z821 112)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1302 18),Z2789,(R u1 Z213 1)⟩,⟨(R u65 Z449 65),Z1777,Z3540,(R u65 Z449 65)⟩,⟨Z663,Z2041,Z3881,Z663⟩,⟨(R u18 Z985 18),(R (R Z2326 u111 111) u125 125),(R u18 Z985 18),(R u18 Z985 18)⟩⟩,⟨⟨Z300,(R u60 (R u32 Z1412 32) 60),(R (R Z2961 u123 123) u125 125),Z300⟩,⟨Z539,(R u98 Z1828 98),Z3633,Z539⟩,⟨Z717,(R Z2112 u97 97),(R (R Z3944 u27 27) u91 91),Z717⟩,⟨Z1051,(R u63 Z2394 63),Z1051,Z1051⟩⟩⟩,⟨⟨⟨Z88,(R Z1154 u55 55),(R (R (R Z2539 u81 81) u97 97) u114 114),Z88⟩,⟨Z345,Z1532,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z345⟩,⟨Z613,(R Z1903 u97 97),Z3773,Z613⟩,⟨(R u32 Z785 32),Z2198,Z4055,(R u32 Z785 32)⟩⟩,⟨⟨Z141,(R (R Z1234 u96 96) u120 120),(R (R Z2721 u55 55) u61 61),Z141⟩,⟨Z404,(R (R u32 Z1630 32) u64 64),Z3458,Z404⟩,⟨Z647,(R Z1983 u55 55),Z3837,Z647⟩,⟨(R u82 Z910 82),(R u112 Z2267 112),(R u82 Z910 82),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u65 Z232 65)⟩,⟨Z460,Z1789,Z3564,Z460⟩,⟨Z668,(R u112 Z2055 112),Z3885,Z668⟩,⟨(R u82 Z1000 82),(R u62 Z2337 62),(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩,⟨⟨Z318,Z1447,(R u62 (R u60 Z2966 60) 62),Z318⟩,⟨Z547,(R u98 Z1839 98),Z3644,Z547⟩,⟨Z723,(R u34 Z2134 34),Z3963,Z723⟩,⟨Z1064,(R u63 Z2401 63),Z1064,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1180 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),(R u1 Z104 1)⟩,⟨Z378,(R (R Z1550 u96 96) u126 126),Z3318,Z378⟩,⟨Z617,(R u98 Z1936 98),Z3789,Z617⟩,⟨(R u32 Z794 32),(R (R Z2222 u111 111) u123 123),Z4130,(R u32 Z794 32)⟩⟩,⟨⟨Z184,(R (R Z1256 u17 17) u27 27),(R (R Z2747 u119 119) u125 125),Z184⟩,⟨(R u1 Z417 1),(R u98 Z1735 98),Z3467,(R u1 Z417 1)⟩,⟨Z652,(R (R Z2008 u111 111) u119 119),Z3861,Z652⟩,⟨Z949,(R Z2299 u61 61),Z949,Z949⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1328 82),Z2912,(R u65 Z239 65)⟩,⟨Z497,(R Z1794 u97 97),Z3614,Z497⟩,⟨Z695,Z2091,Z3897,Z695⟩,⟨(R u82 Z1011 82),(R u112 Z2356 112),(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩,⟨⟨Z330,Z1490,(R (R (R Z3017 u114 114) u124 124) u126 126),Z330⟩,⟨(R Z562 u91 91),Z1866,Z3688,(R Z562 u91 91)⟩,⟨Z748,(R u98 Z2152 98),Z3971,Z748⟩,⟨(R u18 Z1081 18),(R u128 (R u112 Z2477 112) 128),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u56 (R u32 Z1191 32) 56),(R (R Z2645 u119 119) u123 123),(R u65 Z118 65)⟩,⟨Z385,(R u63 (R u32 Z1563 32) 63),Z3327,Z385⟩,⟨Z628,(R u98 Z1944 98),Z3806,Z628⟩,⟨(R u112 Z812 112),(R u60 Z2233 60),(R u112 Z812 112),(R u112 Z812 112)⟩⟩,⟨⟨(R Z191 u66 66),Z1280,Z2753,(R Z191 u66 66)⟩,⟨(R u65 Z440 65),Z1746,Z3496,(R u65 Z440 65)⟩,⟨Z657,(R u56 Z2014 56),Z3874,Z657⟩,⟨(R (R Z967 u81 81) u91 91),Z2311,(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩⟩,⟨⟨Z287,Z1394,(R (R Z2938 u59 59) u61 61),Z287⟩,⟨Z512,(R u34 Z1801 34),Z3618,Z512⟩,⟨Z706,Z2102,Z3918,Z706⟩,⟨Z1038,Z2364,Z1038,Z1038⟩⟩,⟨⟨Z334,(R (R Z1499 u95 95) u125 125),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z334⟩,⟨Z590,Z1886,Z3735,Z590⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2161 98),(R (R Z4034 u27 27) u91 91),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R u112 (R Z2483 u111 111) 112),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1129,Z2525,(R u65 Z25 65)⟩,⟨Z342,(R u62 (R u32 Z1513 32) 62),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z342⟩,⟨Z606,Z1898,Z3763,Z606⟩,⟨Z779,(R Z2191 u59 59),(R (R Z4045 u27 27) u91 91),Z779⟩⟩,⟨⟨(R u65 Z129 65),Z1211,(R u60 (R u56 Z2664 56) 60),(R u65 Z129 65)⟩,⟨Z400,(R u32 Z1618 32),Z3341,Z400⟩,⟨Z634,Z1958,Z3830,Z634⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u112 Z2254 112),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1303 18),(R (R (R Z2801 u114 114) u120 120) u126 126),(R u65 Z225 65)⟩,⟨(R u65 Z450 65),Z1778,Z3543,(R u65 Z450 65)⟩,⟨Z664,(R u112 Z2042 112),Z3882,Z664⟩,⟨(R u82 Z997 82),(R (R Z2328 u111 111) u125 125),(R u82 Z997 82),(R u82 Z997 82)⟩⟩,⟨⟨Z308,(R u60 (R u32 Z1413 32) 60),(R Z2963 u125 125),Z308⟩,⟨Z542,(R u98 Z1829 98),Z3635,Z542⟩,⟨Z718,(R Z2114 u97 97),Z3945,Z718⟩,⟨Z1053,(R u63 Z2396 63),Z1053,Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1161,Z2594,(R u1 Z99 1)⟩,⟨Z346,Z1534,(R u63 Z3246 63),Z346⟩,⟨Z614,(R Z1904 u97 97),Z3774,Z614⟩,⟨Z788,(R (R Z2217 u111 111) u123 123),Z4059,Z788⟩⟩,⟨⟨Z146,Z1235,(R (R Z2722 u55 55) u61 61),Z146⟩,⟨Z405,(R (R u32 Z1631 32) u64 64),Z3460,Z405⟩,⟨Z648,Z1985,Z3854,Z648⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2276,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u65 Z233 65)⟩,⟨Z471,Z1790,Z3589,Z471⟩,⟨Z669,Z2064,Z3886,Z669⟩,⟨(R u82 Z1007 82),(R u62 Z2339 62),(R u82 Z1007 82),(R u82 Z1007 82)⟩⟩,⟨⟨Z320,(R Z1470 u61 61),(R u62 (R u60 Z2977 60) 62),Z320⟩,⟨Z551,(R u98 Z1841 98),Z3680,Z551⟩,⟨Z724,(R u98 Z2145 98),(R (R Z3964 u27 27) u91 91),Z724⟩,⟨Z1069,(R u63 Z2402 63),Z1069,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1181 u95 95) u119 119),Z2636,(R u65 Z115 65)⟩,⟨Z380,(R (R Z1552 u96 96) u126 126),Z3323,Z380⟩,⟨Z618,(R u98 Z1937 98),Z3791,Z618⟩,⟨(R u112 Z807 112),Z2223,(R u112 Z807 112),(R u112 Z807 112)⟩⟩,⟨⟨Z185,(R (R Z1259 u17 17) u27 27),(R (R Z2748 u119 119) u125 125),Z185⟩,⟨(R u1 Z420 1),(R u98 Z1736 98),Z3488,(R u1 Z420 1)⟩,⟨Z653,(R (R Z2009 u111 111) u119 119),Z3866,Z653⟩,⟨Z950,(R Z2300 u61 61),Z950,Z950⟩⟩,⟨⟨Z249,(R u82 Z1329 82),Z2922,Z249⟩,⟨Z498,(R Z1795 u97 97),Z3615,Z498⟩,⟨Z702,Z2094,Z3900,Z702⟩,⟨(R u82 Z1012 82),(R u112 Z2357 112),(R u82 Z1012 82),(R u82 Z1012 82)⟩⟩,⟨⟨Z331,(R (R Z1495 u95 95) u125 125),(R u60 Z3085 60),Z331⟩,⟨(R Z564 u91 91),Z1880,Z3718,(R Z564 u91 91)⟩,⟨Z749,(R u98 Z2154 98),Z3975,Z749⟩,⟨(R u82 Z1103 82),(R u128 (R u112 Z2478 112) 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u56 Z1192 56),(R (R Z2646 u119 119) u123 123),(R u65 Z125 65)⟩,⟨Z386,(R u63 Z1568 63),Z3328,Z386⟩,⟨Z630,(R u98 Z1948 98),Z3809,Z630⟩,⟨Z814,(R u60 Z2239 60),Z814,Z814⟩⟩,⟨⟨Z194,(R (R Z1285 u81 81) u91 91),(R u62 (R u56 Z2755 56) 62),Z194⟩,⟨(R u65 Z443 65),Z1751,Z3517,(R u65 Z443 65)⟩,⟨Z658,(R u56 Z2017 56),Z3875,Z658⟩,⟨Z970,Z2320,Z970,Z970⟩⟩,⟨⟨Z288,(R u32 Z1406 32),Z2958,Z288⟩,⟨Z519,(R u34 Z1802 34),Z3619,Z519⟩,⟨Z707,Z2103,Z3919,Z707⟩,⟨Z1043,(R u112 Z2368 112),Z1043,Z1043⟩⟩,⟨⟨Z335,Z1500,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z335⟩,⟨Z594,Z1887,Z3738,Z594⟩,⟨(R (R Z774 u95 95) u111 111),Z2166,(R (R Z4038 u27 27) u91 91),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2488,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1132,(R (R (R Z2537 u81 81) u97 97) u114 114),(R u65 Z28 65)⟩,⟨Z343,(R u62 (R u32 Z1515 32) 62),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z343⟩,⟨Z607,(R Z1900 u97 97),Z3765,Z607⟩,⟨(R u32 Z780 32),(R Z2193 u59 59),(R (R Z4047 u27 27) u91 91),(R u32 Z780 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1214,(R u60 (R u56 Z2665 56) 60),(R u65 Z130 65)⟩,⟨Z401,(R (R u32 Z1628 32) u64 64),Z3395,Z401⟩,⟨Z645,(R Z1979 u55 55),Z3832,Z645⟩,⟨(R u82 Z906 82),(R u112 Z2256 112),(R u82 Z906 82),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1311,(R (R (R Z2805 u114 114) u120 120) u126 126),(R u65 Z227 65)⟩,⟨(R u65 Z452 65),Z1779,Z3553,(R u65 Z452 65)⟩,⟨Z666,(R u112 Z2046 112),Z3883,Z666⟩,⟨(R u82 Z998 82),Z2329,(R u82 Z998 82),(R u82 Z998 82)⟩⟩,⟨⟨Z309,(R u60 Z1414 60),(R (R Z2964 u123 123) u125 125),Z309⟩,⟨Z543,(R u98 Z1836 98),Z3639,Z543⟩,⟨Z719,(R Z2115 u97 97),Z3951,Z719⟩,⟨Z1058,(R u63 Z2398 63),Z1058,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1177 u95 95) u119 119),Z2597,(R u1 Z102 1)⟩,⟨Z347,(R (R Z1548 u96 96) u126 126),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z347⟩,⟨Z615,Z1905,Z3784,Z615⟩,⟨(R u32 Z789 32),(R (R Z2219 u111 111) u123 123),Z4060,(R u32 Z789 32)⟩⟩,⟨⟨Z159,Z1241,(R (R Z2724 u55 55) u61 61),Z159⟩,⟨Z406,(R (R u32 Z1632 32) u64 64),Z3464,Z406⟩,⟨Z650,Z1997,Z3858,Z650⟩,⟨Z917,Z2294,Z917,Z917⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u65 Z237 65)⟩,⟨Z472,Z1791,Z3596,Z472⟩,⟨Z671,Z2067,Z3895,Z671⟩,⟨(R u82 Z1008 82),(R u62 Z2349 62),(R u82 Z1008 82),(R u82 Z1008 82)⟩⟩,⟨⟨Z328,(R Z1471 u61 61),(R u62 (R u60 Z2978 60) 62),Z328⟩,⟨Z556,Z1850,Z3684,Z556⟩,⟨Z735,(R u98 Z2148 98),Z3965,Z735⟩,⟨(R Z1072 u81 81),(R u128 (R u112 Z2473 112) 128),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1182,(R (R Z2641 u119 119) u123 123),(R u65 Z116 65)⟩,⟨Z382,(R u63 (R u32 Z1557 32) 63),Z3324,Z382⟩,⟨Z621,(R u98 Z1938 98),Z3801,Z621⟩,⟨Z808,(R u60 Z2226 60),Z808,Z808⟩⟩,⟨⟨Z187,Z1268,(R (R Z2750 u119 119) u125 125),Z187⟩,⟨(R u65 Z434 65),(R u98 Z1739 98),Z3493,(R u65 Z434 65)⟩,⟨Z654,(R (R Z2010 u111 111) u119 119),Z3868,Z654⟩,⟨Z962,(R Z2302 u61 61),Z962,Z962⟩⟩,⟨⟨Z261,(R u82 Z1332 82),(R (R Z2933 u59 59) u61 61),Z261⟩,⟨Z501,(R Z1796 u97 97),Z3616,Z501⟩,⟨Z703,Z2096,(R (R Z3901 u27 27) u91 91),Z703⟩,⟨Z1023,(R u112 Z2359 112),Z1023,Z1023⟩⟩,⟨⟨Z332,(R (R Z1496 u95 95) u125 125),(R u60 Z3086 60),Z332⟩,⟨Z586,Z1881,Z3722,Z586⟩,⟨Z752,(R u98 Z2157 98),Z3976,Z752⟩,⟨(R u82 Z1107 82),(R u128 (R u112 Z2480 112) 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u56 (R u32 Z1197 32) 56),Z2647,(R u65 Z126 65)⟩,⟨Z392,(R u63 Z1569 63),Z3335,Z392⟩,⟨Z631,(R u98 Z1949 98),Z3823,Z631⟩,⟨(R u112 Z816 112),(R u60 Z2243 60),(R u112 Z816 112),(R u112 Z816 112)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1297 18),(R u62 (R u56 Z2767 56) 62),(R u1 Z206 1)⟩,⟨(R u65 Z446 65),Z1763,Z3524,(R u65 Z446 65)⟩,⟨Z659,(R u56 Z2021 56),Z3879,Z659⟩,⟨(R u18 Z972 18),(R (R Z2323 u111 111) u125 125),(R u18 Z972 18),(R u18 Z972 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u60 (R u32 Z1407 32) 60),(R (R Z2959 u123 123) u125 125),(R Z296 u66 66)⟩,⟨Z525,(R u98 Z1826 98),Z3620,Z525⟩,⟨Z715,Z2106,(R (R Z3923 u27 27) u91 91),Z715⟩,⟨(R Z1044 u17 17),(R u112 Z2370 112),(R Z1044 u17 17),(R Z1044 u17 17)⟩⟩,⟨⟨Z336,(R u32 Z1503 32),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z336⟩,⟨Z595,Z1892,Z3739,Z595⟩,⟨(R (R Z775 u95 95) u111 111),Z2170,(R (R Z4039 u27 27) u91 91),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2499,(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
