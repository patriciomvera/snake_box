import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s932943 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 13825409102) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 11142112670088899674150) (lf 14295916693) (lf 3326245)) (node (lf 1812111379) (lf 1515701) (lf 53332555767837) (lf 3440987)) (node (lf 85837127663781805736280084) (lf 47834058006599) (lf 62129454243881) (lf 3539327)) (node (lf 11745435815) (lf 14832771277) (lf 134706416615636) (lf 126454441230366))) (node (node (node (lf 109961364504713) (lf 128657491050586) (lf 109961364504713) (lf 109961364504713)) (lf 62125695639569) (lf 103367511432038939215151126) (lf 3522863)) (node (lf 17044108140551) (lf 103916399648939) (lf 6376087631) (lf 3408231)) (node (lf 86441664369572064459407374) (lf 126458200129735) (lf 130307900334283) (lf 133050571571216)) (node (lf 12416589993) (lf 114363102445710) (lf 13872496543863466164280) (lf 16241279011))) (node (node (node (lf 11611021453) (lf 15705350250) (lf 11611021453) (lf 11611021453)) (lf 16308986035) (lf 66526426882121) (lf 3326271)) (node (lf 6789122479188201341064) (lf 12685107373) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 53328528793617) (lf 14564270217) (lf 62129722695761) (lf 128653061865496)) (node (lf 12550774955) (lf 114912791199888) (lf 3187075) (lf 12482797626))) (node (node (node (lf 113811198713999) (lf 15704490090) (lf 113811198713999) (lf 113811198713999)) (lf 12685058197) (lf 12765570287955624935450) (lf 3359055)) (node (lf 102815008792731) (lf 1450145) (lf 1892455) (lf 3506553)) (node (lf 417827) (lf 129207314800843) (lf 13651122102529593851954) (lf 126454307012636)) (node (lf 12684992683) (lf 133605361361107) (lf 3277077) (lf 786499)))) (node (node (node (node (lf 4764852231) (lf 14362124374) (lf 4764852231) (lf 4764852231)) (lf 97318524510375) (lf 16443482325) (lf 3326247)) (node (lf 5570256915) (lf 12416524441) (lf 68725718556701) (lf 3375457)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 66528037642281) (lf 9663963152)) (node (lf 126455515512999) (lf 15906480269) (lf 8121147479) (lf 10604183582))) (node (node (node (lf 1269901) (lf 14630748250) (lf 1269901) (lf 1269901)) (lf 11879702697) (lf 119311441748119) (lf 3309875)) (node (lf 47830836371463) (lf 103366643826858) (lf 6375989279) (lf 3539303)) (node (lf 720663361889681550) (lf 5973352521) (lf 1062978719843958954) (lf 86871619387416)) (node (lf 15637881001) (lf 53331750412361) (lf 68727329366109) (lf 113261375242286))) (node (node (node (lf 1171471) (lf 16242221170) (lf 1171471) (lf 1171471)) (lf 4094074931) (lf 66526426865689) (lf 3195205)) (node (lf 7969822190145161560200) (lf 12684992669) (lf 128658297356515) (lf 3359091)) (node (lf 53328528744465) (lf 50033081294923) (lf 1657386792527921232) (lf 10201563160)) (node (lf 129205167055019) (lf 50033618231379) (lf 3293443) (lf 12483035194))) (node (node (node (lf 113811198828687) (lf 16241328242) (lf 113811198828687) (lf 113811198828687)) (lf 12416606375) (lf 120960977617098) (lf 3490127)) (node (lf 120409073885339) (lf 680003) (lf 13208400238713586335782) (lf 3391869)) (node (lf 1417385) (lf 1679437) (lf 134156727894194) (lf 10469965852)) (node (lf 15906250925) (lf 133055538430163) (lf 3490077) (lf 917571)))) (node (node (node (node (lf 1122313) (lf 14362214486) (lf 1122313) (lf 1122313)) (lf 96768768688270) (lf 65426915254355) (lf 3326251)) (node (lf 46731190542357) (lf 34638710399027) (lf 121510733389981) (lf 3490145)) (node (lf 1302559) (lf 98531217785703672605851654) (lf 128108407095464) (lf 117657408552976)) (node (lf 3825606697) (lf 12322848423588720623630) (lf 66528440393833) (lf 13825064995))) (node (node (node (lf 1400975) (lf 15704342624) (lf 1400975) (lf 1400975)) (lf 797232803100295312) (lf 118761685926038) (lf 3309881)) (node (lf 14429708439) (lf 1548349) (lf 53332287299617) (lf 3441003)) (node (lf 87971601760398) (lf 14027399367) (lf 68726792478797) (lf 10201096216)) (node (lf 32438747504683) (lf 62128917192781) (lf 1711436585663037500) (lf 11677769774))) (node (node (node (lf 43432789811215) (lf 128658296356966) (lf 43432789811215) (lf 43432789811215)) (lf 7852204085) (lf 66526426767385) (lf 3342661)) (node (lf 50029859676187) (lf 4228243487) (lf 827491) (lf 3506547)) (node (lf 10805829785) (lf 12175328513094859710530) (lf 13577312604388730732592) (lf 102265050841116)) (node (lf 1417261) (lf 50033618214931) (lf 3482023) (lf 128655343566906))) (node (node (lf 97316510998665) (lf 12349489318) (lf 120410617757850) (lf 3342675)) (node (lf 14698373275) (lf 11953940565911115726914) (lf 127008828350631) (lf 3506557)) (node (lf 1876141) (lf 5167996941) (lf 2007157) (lf 102265185058846)) (node (lf 8707709976289488486540) (lf 7852433491) (lf 3440927) (lf 119860592590926)))) (node (node (node (node (lf 92919001391241) (lf 14630518874) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688749) (lf 65426781003799) (lf 3408175)) (node (lf 116560313417877) (lf 11584834534455804051498) (lf 6510338135) (lf 3195235)) (node (lf 17044242358287) (lf 127008023060679) (lf 1630362445917470794) (lf 15369109520)) (node (lf 11879653543) (lf 114912858267791) (lf 66528440295481) (lf 1876003))) (node (node (node (lf 1663147) (lf 1015904) (lf 1663147) (lf 1663147)) (lf 11289668610479358230546) (lf 53332287348821) (lf 3506491)) (node (lf 31337759301641) (lf 68723570810909) (lf 12986944728738332016672) (lf 3285391)) (node (lf 18144022470673) (lf 14564335817) (lf 130307900154029) (lf 10201333784)) (node (lf 10994736881380184383522) (lf 62128917192721) (lf 974911) (lf 11677859886))) (node (node (node (lf 10671497359) (lf 15436054630) (lf 10671497359) (lf 10671497359)) (lf 12148170901) (lf 1794139) (lf 3424585)) (node (lf 50029859659795) (lf 1548465) (lf 1876195) (lf 3408249)) (node (lf 10805780625) (lf 13893214411) (lf 64329148424243) (lf 119857237147676)) (node (lf 7315267629) (lf 102158438002440724053245970) (lf 3211529) (lf 12483264570))) (node (node (lf 7674638256168252850316) (lf 1515577) (lf 53332555816989) (lf 3473751)) (node (lf 51131384569883) (lf 1745101) (lf 127008761233574) (lf 3408255)) (node (lf 56628003282983) (lf 7315496973) (lf 68727597867093) (lf 119857371365406)) (node (lf 26941189316623) (lf 7852433429) (lf 3178789) (lf 126457662455886))))) (node (node (node (node (node (lf 1006706695) (lf 13825441870) (lf 1006706695) (lf 1006706695)) (lf 11142112670088899674126) (lf 14832836821) (lf 3162407)) (node (lf 1812127763) (lf 12416622745) (lf 68725987057741) (lf 3490139)) (node (lf 85837127663781805736280076) (lf 56630151028807) (lf 66527500755017) (lf 83572547584016)) (node (lf 127005338443943) (lf 15906513101) (lf 134705476960436) (lf 128653464518686))) (node (node (node (lf 109962438246537) (lf 14630649946) (lf 109962438246537) (lf 109962438246537)) (lf 11215841098488869093392) (lf 103367511432038939215052822) (lf 3211569)) (node (lf 47830836387863) (lf 103916399648923) (lf 6376087583) (lf 3424615)) (node (lf 88521357615255) (lf 1646665) (lf 129758144512202) (lf 9664659472)) (node (lf 11879653513) (lf 113813011087502) (lf 13872496543863466033208) (lf 983075))) (node (node (node (lf 11611119757) (lf 917605) (lf 11611119757) (lf 11611119757)) (lf 133053390684339) (lf 66526426882073) (lf 3350935)) (node (lf 7969822190145161576596) (lf 12685107357) (lf 106994141352965631956762658) (lf 3482023)) (node (lf 18143888220177) (lf 15638012041) (lf 62129722695729) (lf 10201464856)) (node (lf 129205167038635) (lf 114912791167120) (lf 3195139) (lf 113262180548666))) (node (node (node (lf 11745353871) (lf 16241279088) (lf 11745353871) (lf 11745353871)) (lf 16443220149) (lf 12765570287405265141786) (lf 3408207)) (node (lf 120407194837147) (lf 103366442483872) (lf 57731273482311) (lf 3187075)) (node (lf 811043) (lf 14698537163) (lf 134706483716275) (lf 128653330300956)) (node (lf 11611234445) (lf 133605361377491) (lf 3522841) (lf 1876035)))) (node (node (node (node (lf 2617434119) (lf 15369683030) (lf 2617434119) (lf 2617434119)) (lf 97318524477583) (lf 14832803989) (lf 3424553)) (node (lf 5570453523) (lf 12416622745) (lf 68725718491165) (lf 3408225)) (node (lf 8117414157133615939724) (lf 56630151012359) (lf 108807751456828358694338600) (lf 95667175669776)) (node (lf 1384489) (lf 1695823) (lf 7986896999) (lf 10604216350))) (node (node (node (lf 1400973) (lf 827488) (lf 1400973) (lf 1400973)) (lf 11879702673) (lf 119311441649815) (lf 3178809)) (node (lf 10671562903) (lf 103366643826842) (lf 53332555800657) (lf 3309929)) (node (lf 720663361889681550) (lf 7047094345) (lf 129207784521898) (lf 10200834072)) (node (lf 15637749897) (lf 62128917192783) (lf 68727329366077) (lf 117659421818926))) (node (node (node (lf 17043571204103) (lf 983141) (lf 17043571204103) (lf 17043571204103)) (lf 7852171315) (lf 66526963769417) (lf 3227973)) (node (lf 1269787) (lf 851282596235411612) (lf 133056343867619) (lf 3391859)) (node (lf 88521357631633) (lf 58829174317131) (lf 1657386792527921200) (lf 86871887822876)) (node (lf 15772016811) (lf 63227757764691) (lf 3326211) (lf 12483076154))) (node (node (node (lf 1187857) (lf 16241361010) (lf 1187857) (lf 1187857)) (lf 12416606359) (lf 990912328639266970) (lf 3539279)) (node (lf 12550660251) (lf 811075) (lf 13208400238713586106406) (lf 3416479)) (node (lf 1482921) (lf 5436448843) (lf 134156727763122) (lf 10469998620)) (node (lf 12684992653) (lf 1744981) (lf 3522845) (lf 16241279043)))) (node (node (node (node (lf 13745036271623) (lf 133055269191766) (lf 13745036271623) (lf 13745036271623)) (lf 96768768655502) (lf 48934106587159) (lf 3375405)) (node (lf 10182981059645553156114) (lf 34638710399019) (lf 121510666338508) (lf 3514795)) (node (lf 18144022454295) (lf 98531217821732469624815622) (lf 1925227) (lf 119856431841296)) (node (lf 7046832169) (lf 12322848423588720590862) (lf 66528440393817) (lf 14362001443))) (node (node (node (lf 1663119) (lf 917600) (lf 1663119) (lf 1663119)) (lf 1466419) (lf 118761685827734) (lf 3359035)) (node (lf 117658348617879) (lf 68723570860085) (lf 12986944728738600517712) (lf 3457387)) (node (lf 87421510402190) (lf 14564270279) (lf 68726792478765) (lf 113259898847256)) (node (lf 58827831877675) (lf 62128917192777) (lf 1711436585662906428) (lf 15369355310))) (node (node (node (lf 43433863553039) (lf 15435956326) (lf 43433863553039) (lf 43433863553039)) (lf 7852171285) (lf 119311441764505) (lf 3162439)) (node (lf 32437539397651) (lf 1432179320012783646) (lf 860261) (lf 3309941)) (node (lf 10805829777) (lf 12175328519691929477186) (lf 1990771) (lf 10469531676)) (node (lf 3288703019) (lf 63227757748243) (lf 3514795) (lf 12483166266))) (node (node (lf 6493974569610265067656) (lf 12349489302) (lf 1810525) (lf 3359063)) (node (lf 981886983952629915) (lf 1679561) (lf 127558852821190) (lf 3539325)) (node (lf 1876149) (lf 6241787981) (lf 68727597867123) (lf 10603749406)) (node (lf 1433647) (lf 6241853525) (lf 3473695) (lf 13825212494)))) (node (node (node (node (lf 110511187435657) (lf 14630559834) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688745) (lf 65426780905495) (lf 3440943)) (node (lf 1237015) (lf 11584834534455804051482) (lf 6510338127) (lf 3309923)) (node (lf 86441664369572614550798358) (lf 127008023109831) (lf 1630362445917470762) (lf 126453501706256)) (node (lf 12416524455) (lf 113813078204559) (lf 66528306077785) (lf 15435874339))) (node (node (node (lf 909820593553129612) (lf 15435874405) (lf 909820593553129612) (lf 909820593553129612)) (lf 11289920812058490978322) (lf 53332287348809) (lf 3522875)) (node (lf 84628054144109948558278664) (lf 68723570745373) (lf 12986944727638820388896) (lf 3375473)) (node (lf 53328528793629) (lf 15638077641) (lf 130307833233612) (lf 10201374744)) (node (lf 102816082665643) (lf 114912858316945) (lf 778303) (lf 133052584837166))) (node (node (node (lf 11745239183) (lf 15704391786) (lf 11745239183) (lf 11745239183)) (lf 16443154611) (lf 52232909905995) (lf 3490121)) (node (lf 50031738740763) (lf 1548449) (lf 1908965) (lf 3424633)) (node (lf 725166411895472272) (lf 129207314784459) (lf 13651122103080490647634) (lf 10469769244)) (node (lf 7315365933) (lf 102158438020455122562727954) (lf 3260685) (lf 13825065027))) (node (node (lf 7674638256168252850312) (lf 66524279119897) (lf 68725718605909) (lf 3490135)) (node (lf 51131384569869) (lf 1876173) (lf 1908841) (lf 3441023)) (node (lf 56628003266567) (lf 14027432139) (lf 68727597867061) (lf 10603986974)) (node (lf 34637904994319) (lf 14564368595) (lf 3195173) (lf 128656685744206))))) (node (node (node (node (node (lf 1543626759) (lf 119861129461846) (lf 1543626759) (lf 1543626759)) (lf 11142112670088899641358) (lf 16443449557) (lf 3211559)) (node (lf 5570224147) (lf 1515689) (lf 53332555702301) (lf 3244381)) (node (lf 6936696433977169445004) (lf 56630687899719) (lf 66527500754985) (lf 85771570872336)) (node (lf 15503532199) (lf 14027432077) (lf 8121147507) (lf 10604118046))) (node (node (node (lf 109962438312073) (lf 133055537627226) (lf 109962438312073) (lf 109962438312073)) (lf 11879702701) (lf 103367511432038389123694614) (lf 3326257)) (node (lf 47830433718279) (lf 103916399583387) (lf 6376054863) (lf 3457383)) (node (lf 88521357615247) (lf 5436416071) (lf 129758144512170) (lf 9664692240)) (node (lf 15637815465) (lf 1712209) (lf 13872496543862660726840) (lf 102266258800686))) (node (node (node (lf 95118293082253) (lf 1876080) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 66526963769429) (lf 3547567)) (node (lf 7969822186296669536392) (lf 103916399599773) (lf 106994141370980030466244642) (lf 3506545)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 62129722499121) (lf 133051108442136)) (node (lf 15772000427) (lf 114912656949392) (lf 3227907) (lf 117660227125306))) (node (node (node (lf 13892837519) (lf 983152) (lf 13892837519) (lf 13892837519)) (lf 16443154581) (lf 121510733439179) (lf 3440975)) (node (lf 12550643867) (lf 581699) (lf 65427989127207) (lf 3219847)) (node (lf 434221) (lf 15772278987) (lf 133605898215603) (lf 10469900316)) (node (lf 15906218155) (lf 119861130461395) (lf 3244315) (lf 15435874371)))) (node (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 96768768688294) (lf 16443416725) (lf 3162411)) (node (lf 1220629) (lf 12416524441) (lf 105180088500219139439820828) (lf 3440993)) (node (lf 8117414155484147122316) (lf 56630687883271) (lf 128108541542600) (lf 102264245534736)) (node (lf 3288670247) (lf 44535523106831) (lf 7986896983) (lf 11677319203))) (node (node (node (lf 1663117) (lf 1876064) (lf 1663117) (lf 1663117)) (lf 11879686289) (lf 118211661586583) (lf 3211577)) (node (lf 118208171548823) (lf 103366643761306) (lf 53332555800609) (lf 3359083)) (node (lf 87971601793174) (lf 7047159881) (lf 1941613) (lf 95667712540696)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 68727329235005) (lf 119858445107246))) (node (node (node (lf 43431850270727) (lf 1876088) (lf 43431850270727) (lf 43431850270727)) (lf 4094107701) (lf 53332287234073) (lf 3260741)) (node (lf 17044376608787) (lf 4228341807) (lf 133056612303075) (lf 3424627)) (node (lf 10805829789) (lf 58829979639883) (lf 1657386792527724592) (lf 10469269532)) (node (lf 15772115115) (lf 63227623530515) (lf 3350935) (lf 15369453626))) (node (node (node (lf 26939175854093) (lf 1015928) (lf 26939175854093) (lf 26939175854093)) (lf 12416508055) (lf 120960977617050) (lf 3162451)) (node (lf 14698143899) (lf 630857) (lf 13208400238163494748198) (lf 3441021)) (node (lf 1876137) (lf 6241755211) (lf 1099011914909499570) (lf 10603487262)) (node (lf 15906349229) (lf 5973385299) (lf 3359007) (lf 983107)))) (node (node (node (node (lf 40133852274697) (lf 14362280022) (lf 40133852274697) (lf 40133852274697)) (lf 96218677297294) (lf 48934106488855) (lf 3391789)) (node (lf 99516339658901) (lf 34638710399003) (lf 121510263619740) (lf 3539297)) (node (lf 18144022454287) (lf 118211393167559) (lf 59930565173323) (lf 9664462864)) (node (lf 7046897705) (lf 12322848423038629232654) (lf 66528440393785) (lf 14630469667))) (node (node (node (lf 1400987) (lf 16241279072) (lf 1400987) (lf 1400987)) (lf 63225878454323) (lf 118211594469526) (lf 3391803)) (node (lf 1253401) (lf 68723570860077) (lf 12986944728738600517664) (lf 3506539)) (node (lf 1318945) (lf 15638012103) (lf 68727060930637) (lf 117657945423896)) (node (lf 58827831894059) (lf 53331750363153) (lf 1711436585126035516) (lf 126455514972206))) (node (node (node (lf 25840603750407) (lf 133056342933606) (lf 25840603750407) (lf 25840603750407)) (lf 12416622771) (lf 119311441666201) (lf 3211591)) (node (lf 50031738724379) (lf 12685090977) (lf 893029) (lf 3252619)) (node (lf 10805813401) (lf 120410416455883) (lf 65428794531891) (lf 113260167282716)) (node (lf 4094009387) (lf 63228026183699) (lf 3547567) (lf 133053390143546))) (node (node (lf 7674566190327676371080) (lf 12349390998) (lf 53332555817037) (lf 3408215)) (node (lf 1286173) (lf 1745097) (lf 127558852821158) (lf 3359103)) (node (lf 125356406571176) (lf 5436448781) (lf 66528306159701) (lf 113260301500446)) (node (lf 26941189349415) (lf 5973385237) (lf 3490079) (lf 13825253454)))) (node (node (node (node (lf 110512261177481) (lf 15369715802) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688721) (lf 103367511432038939215151174) (lf 3457327)) (node (lf 17044108140563) (lf 11584834534455803985946) (lf 6510338079) (lf 3342691)) (node (lf 86441664369572614550798350) (lf 117661570236615) (lf 1630362445917274154) (lf 128652524994576)) (node (lf 11342766217) (lf 114363102478534) (lf 66528306077753) (lf 15704342563))) (node (node (node (lf 1207006483456327693) (lf 15436914790) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 12550840499) (lf 66526963769431) (lf 3244349)) (node (lf 84628054252200188107210772) (lf 11658617006051033448476) (lf 1859683) (lf 3408241)) (node (lf 18144022437905) (lf 14027399305) (lf 130307833233580) (lf 15369175064)) (node (lf 11745468587) (lf 114912858284177) (lf 210014640521278) (lf 11677925422))) (node (node (node (lf 13892722831) (lf 133056611369066) (lf 13892722831) (lf 13892722831)) (lf 12685090997) (lf 12765570287955625001034) (lf 3162443)) (node (lf 10404369013426366930962) (lf 1515697) (lf 1941733) (lf 3449251)) (node (lf 319523) (lf 14698520779) (lf 13651122103080490647602) (lf 10469810204)) (node (lf 90673421238059478307651596) (lf 120410953392339) (lf 3293453) (lf 14362001475))) (node (node (lf 7674638256168252833928) (lf 66524279021593) (lf 68725718605853) (lf 3359067)) (node (lf 85835946946058649289785356) (lf 125358554317000) (lf 66528037642343) (lf 3473791)) (node (lf 10846892702916925472774) (lf 14832738507) (lf 112434528969722038816768052) (lf 10604027934)) (node (lf 34637770743847) (lf 14832804051) (lf 3260709) (lf 13825343566))))) (node (node (node (node (node (lf 2617368583) (lf 14362083414) (lf 2617368583) (lf 2617368583)) (lf 11142112669538808283150) (lf 14564368533) (lf 3309863)) (node (lf 3422773267) (lf 1515673) (lf 68725987057693) (lf 3318163)) (node (lf 8117288054694580748428) (lf 56629748359175) (lf 66528037642313) (lf 86871082516496)) (node (lf 15503581351) (lf 15906611405) (lf 8121147495) (lf 133051511095326))) (node (node (node (lf 1171597) (lf 14630715482) (lf 1171597) (lf 1171597)) (lf 97318524526737) (lf 119311441748167) (lf 3162419)) (node (lf 47830836371475) (lf 102816351084699) (lf 6376054815) (lf 3506535)) (node (lf 88521357582479) (lf 7047028807) (lf 129758144315562) (lf 85772107743256)) (node (lf 12416524425) (lf 62127843434573) (lf 13872496542763149099064) (lf 11677491246))) (node (node (node (lf 112710479126669) (lf 16241279077) (lf 112710479126669) (lf 112710479126669)) (lf 3825639475) (lf 53332287332377) (lf 3178821)) (node (lf 7969822190145161576584) (lf 12685058205) (lf 133606435250403) (lf 3539313)) (node (lf 53328528777233) (lf 1663051) (lf 62129454063665) (lf 10201530392)) (node (lf 12550791339) (lf 1728595) (lf 3260675) (lf 119859250413626))) (node (node (node (lf 13892968591) (lf 1015920) (lf 13892968591) (lf 13892968591)) (lf 9002857885867424759956) (lf 121510733439131) (lf 3457359)) (node (lf 14698127515) (lf 614467) (lf 13208400238713586335814) (lf 3375485)) (node (lf 10773348927599370633250) (lf 15772377291) (lf 134156727894226) (lf 133051376877596)) (node (lf 11879686285) (lf 133055269994707) (lf 3391773) (lf 15704342595)))) (node (node (node (node (lf 4765048839) (lf 128657222615126) (lf 4765048839) (lf 4765048839)) (lf 792729753094504590) (lf 1761367) (lf 3244331)) (node (lf 15944596496403) (lf 1531963) (lf 121510733455517) (lf 3473761)) (node (lf 8117414157133615890572) (lf 98530627489893313900199942) (lf 128108541542568) (lf 113259361976336)) (node (lf 3825541159) (lf 12322848423588720623686) (lf 7986798679) (lf 12482723875))) (node (node (node (lf 1269903) (lf 15435874400) (lf 1269903) (lf 1269903)) (lf 11879653521) (lf 118761685926086) (lf 3277113)) (node (lf 14429659287) (lf 102816283967642) (lf 53332555735073) (lf 3391851)) (node (lf 87971601793166) (lf 99135754527527676485877768) (lf 68727060930667) (lf 102264782405656)) (node (lf 1400875) (lf 62127843434513) (lf 1711436585663037532) (lf 11677728814))) (node (node (node (lf 25840603766799) (lf 1876092) (lf 25840603766799) (lf 25840603766799)) (lf 3825639445) (lf 66526963769369) (lf 3293509)) (node (lf 32437673631771) (lf 4228341791) (lf 1876069) (lf 3473779)) (node (lf 88521357598865) (lf 12175256455500821782594) (lf 1657386792259289136) (lf 95667980976156)) (node (lf 1053944579064430763) (lf 63228026216531) (lf 3449251) (lf 126456320278586))) (node (node (lf 82209907429036952849072140) (lf 12013854871) (lf 120960977551514) (lf 3277139)) (node (lf 120409073901723) (lf 696393) (lf 128108608643271) (lf 3473789)) (node (lf 1482925) (lf 7315497035) (lf 133605831098546) (lf 95668115193886)) (node (lf 15906218125) (lf 6241820755) (lf 3408159) (lf 117661569302606)))) (node (node (node (node (lf 9740205143287027277830) (lf 14362312790) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1450033) (lf 65426915254295) (lf 3359023)) (node (lf 116560313385109) (lf 32439015923739) (lf 6510338139) (lf 3162467)) (node (lf 34636831121435) (lf 127007486189767) (lf 58830516477995) (lf 9664503824)) (node (lf 89464347826477860678582280) (lf 114912858300615) (lf 66528440295513) (lf 786467))) (node (node (node (lf 1663131) (lf 983136) (lf 1663131) (lf 1663131)) (lf 63225878437907) (lf 1777753) (lf 3473723)) (node (lf 31338296188951) (lf 68723570860061) (lf 12986944728738600452128) (lf 3539307)) (node (lf 18144022470681) (lf 13490512009) (lf 68727060930605) (lf 119856968712216)) (node (lf 10994520702001000833058) (lf 62127843385361) (lf 974943) (lf 128654538260526))) (node (node (node (lf 43433863667727) (lf 15436021862) (lf 43433863667727) (lf 43433863667727)) (lf 12685058227) (lf 119311240331416) (lf 3342663)) (node (lf 32437673615379) (lf 1548473) (lf 958565) (lf 3375481)) (node (lf 10805813393) (lf 129206509478091) (lf 64329148555347) (lf 117658213859356)) (node (lf 4094042157) (lf 102157552558725185994768402) (lf 3383707) (lf 12483231802))) (node (node (lf 7674638247921714299016) (lf 11946737814) (lf 68725987057755) (lf 3424599)) (node (lf 33537319477275) (lf 1876169) (lf 127558852591782) (lf 3383707)) (node (lf 1368103) (lf 7315628109) (lf 66528306159669) (lf 117658348077086)) (node (lf 26941189349391) (lf 7852499029) (lf 3522847) (lf 15369617486)))) (node (node (node (node (lf 92369178460297) (lf 126458467762266) (lf 92369178460297) (lf 92369178460297)) (lf 62125695672337) (lf 103366625961301253300994070) (lf 3506479)) (node (lf 47830433718291) (lf 11584834533905444192282) (lf 6376087639) (lf 3359079)) (node (lf 86441664369572614550765582) (lf 126457663258823) (lf 1630361895557480490) (lf 9664593936)) (node (lf 15637749927) (lf 114363102478478) (lf 13872496543863466164312) (lf 917539))) (node (node (node (lf 10537279629) (lf 15704342629) (lf 10537279629) (lf 10537279629)) (lf 16308936883) (lf 53332287348761) (lf 3211583)) (node (lf 84628054252200188107210760) (lf 12685107381) (lf 63229100089443) (lf 3441009)) (node (lf 53328528793625) (lf 15638143177) (lf 130307430383788) (lf 126454038577176)) (node (lf 129204361732267) (lf 114912791199944) (lf 3162371) (lf 11677958190))) (node (node (node (lf 113810124972175) (lf 15704457322) (lf 113810124972175) (lf 113810124972175)) (lf 16443187381) (lf 12765570287955625000986) (lf 3342667)) (node (lf 10671595675) (lf 1515681) (lf 2007269) (lf 3473785)) (node (lf 352291) (lf 15772262603) (lf 13651122103080490516530) (lf 15369207836)) (node (lf 11879686315) (lf 133605092925651) (lf 3522833) (lf 14630469699))) (node (node (lf 1543675923) (lf 1405154423310975000) (lf 68725987057749) (lf 3391835)) (node (lf 85837127537679366701088780) (lf 1630279) (lf 62129454243913) (lf 3506559)) (node (lf 10847144904496058220550) (lf 15906480331) (lf 112434676543674628493180980) (lf 15369224222)) (node (lf 25841409253391) (lf 16443416787) (lf 3309861) (lf 133054732320846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eba437c3e3085d 0xe3a438c715043a 0x139a439c3ab0936 0x13a243ac2e505d6) (w 0xbf243bc15d02c6 0xcc41cf48798672 0x161c273487b8746 0x21fe37b869e90fb)) (q (w 0x20da2f6c6f70bd9 0x1cfa440c82f09fa 0x221627e8883889e 0x2194419844f0e85) (w 0x22261dd839e910f 0x220e42b8883105d 0x1afa445c6dd0db5 0x153c446c6db0dba))) (q (q (w 0x224619c8456911f 0xbf2449c4c709e5 0x1bdc30b445588aa 0x225636e868c8c2f) (w 0x226625c88978db6 0x161c2cf489b8b46 0x17b4344489d89fa 0x16f2450c11f113f)) (q (w 0x1b5a451c5d70dea 0x1bdc34448a58dee 0x22a637b86f4914f 0x22b62de88ab8d12) (w 0x21fc36b48af8972 0x13f444e84e71163 0x1bdc31948b38b0e 0x1c6a45ac6890c67)))) (q (q (q (w 0x1c1a45bc8530772 0x174435248b98772 0x1b5a45ec4ed1177 0x22fe2de88a99152) (w 0x1442460c36108d1 0xdec43c48c3833e 0x231e37b86ba918b 0xef417e48c98dea)) (q (w 0x21ec19048cb8776 0x17542fb48cd8746 0x223e447889c919f 0x1aea468c24104e5) (w 0x90415448d38c2e 0x235e37f85bc91ab 0x17dc2de85d50e01 0x187436185f28bef))) (q (q (w 0x236e17f83a291b3 0x9ca46ec2ff0741 0x52425c48df8136 0x162440648e18772) (w 0x126440248e38b0e 0x163c40a48e5892e 0x2062473c8e310ae 0x23964728807093e)) (q (w 0x1eaa474c0db0239 0x11ba475c7bd0b12 0x12743bc48ed805e 0x128c3bd48ef892e) (w 0x80a477c8ef1032 0x1dbc3b888f1836a 0x201418d881e91e7 0x2094263881e91eb))))) (q (q (q (q (w 0x189a47bc5850b0e 0x8ec2fc86278dc6 0x2c4099423b82ce 0x10c4202856691f3) (w 0x97c2c148fb87be 0x15ec15985b084bf 0x86c284854a91fb 0xcc419c843291ff)) (q (w 0x240e463869e9203 0x14bc27e84eb0a92 0xcc29349058b0e 0x4c2484c211120f) (w 0xd843b1490b85be 0x192a486c7590eaa 0x123417886850daa 0x1a160c384f4891b))) (q (q (w 0x1a2a145c28b02e9 0x4b2487c6e90dd6 0x24463b787ab015a 0x1b9a489c0ab0259) (w 0x1a4c34849158bae 0x199e3618666922f 0x187c334c6930cd1 0x227c25b49198726)) (q (w 0x247637b867c9237 0x174c31c491f8d12 0x248e37586349243 0x248434149258bde) (w 0x39407387c69243 0x24a648e86e6924f 0xbc4495c5cd0ca1 0xc6c1ce492d8c02)))) (q (q (q (w 0x1bee37d85bc925f 0x1152145c28d0515 0x1943f8428d88a6 0x18762e8861c88ab) (w 0x1fba498c0650fe5 0x24ce498849900ca 0x24d624d84a5100d 0x185c37349339266)) (q (w 0x1fcc03487ae926f 0x1eac24c87ae9273 0x1dd425387ee9277 0x12a42528776927b) (w 0x125c414493d927a 0x8cc14d493f9072 0x250e36e86769283 0x19ca2f8c4230be2))) (q (q (w 0x162443649458dee 0x1bf24a4c817128f 0x1754310494b8d86 0x25360de82108c43) (w 0x108c4a7c9450d11 0x254e37586e892a3 0x20da2fac5d30be9 0x12da4aac8070b12)) (q (w 0x5d22e9c5d30d22 0x213c3df8957844a 0x256411487be92b3 0x256e405817492b3) (w 0x5d24aec64705e1 0x16243eb495f909e 0x16243c449618f8a 0x18024b2c77712c7)))))) (q (q (q (q (q (w 0x8522e6c1670b9a 0xd8c237460180ce 0x25a6031812e92cf 0x25ae25384990ef5) (w 0x25b615580350551 0x25be10286170d11 0x25c63e484990f89 0x25ce03280630f51)) (q (w 0x12ea4bac0690265 0x131c2924977921e 0x25ee24c84b692f3 0x1a244bec6f70cc1) (w 0x19fa4c0c39312ff 0x261633a89838dd6 0x261e27588bb0cf1 0x19c1d049898846))) (q (q (w 0xe84019839c9317 0x17c62f8811e931b 0x263e3b782cf0f49 0x263c16882cd0ee1) (w 0x21342c4880a931f 0x264e1b184689323 0x8524cac18709ed 0xf3c40f4997830e)) (q (w 0x9043b8499990aa 0x267627e84ea9337 0x153a4cfc7810f0a 0x1e1427e899f1206) (w 0x12743bb499f8f02 0x1e024d0c96b100e 0x1e0a4d1c82f093a 0x20c24d2c787097e)))) (q (q (q (w 0x269424e8835097e 0x26612c8098934f 0x26a63bf849d1059 0x267e3c48587133d) (w 0x26ae3ad80d11031 0x26b626c84df0acd 0x19c4d7c1c70421 0x81446c811e9363)) (q (w 0x33c3b049b385a2 0x47a4dac7cf0f02 0x8f415449b78bee 0xdec1e249b9857e) (w 0x17462e886c09377 0x26f601b85270999 0x26fe3d5843d0f79 0x1d6c41c847d1031))) (q (q (w 0x7840f685269383 0x13741c1853e9387 0xbd417c83c4938b 0x272637b86ac938f) (w 0x272e15b81b50539 0x1b324e6c8d30a95 0xc403946cd8dba 0x231c35649cf8056)) (q (w 0x274e37b86c893a3 0x27462a489d10a35 0x1b224eac9d30d75 0x1b5c2d24915922a) (w 0x16cc2e786ec93af 0xe941d045cf8db6 0x276e4a986d893b3 0x27763f984a11031))))) (q (q (q (q (w 0x17e44efc6e30b7d 0x1e224f0c1670002 0x1bac36549e38ae6 0x15744e986d68d97) (w 0x279e15885b093cb 0x24f1c9e30f15 0x12ea2dfc5c10b7e 0x1ab428d45c1889e)) (q (w 0x254c35e46ad8bae 0x23324f5c5b513d3 0x1bac30c49ed86c6 0x1ef24f8c63513df) (w 0x20e24f9c7d7036a 0x1fc24fac8030936 0x27764ee84970936 0x4ca2eac5d50c75))) (q (q (w 0x1364265463b8136 0x27de31986e68997 0x121c2d749f98536 0x27f601b852a93f7) (w 0x27fe0d7852d0a49 0x14aa500c3610745 0x1fba501c0310066 0xd84502c7f30932)) (q (w 0x153a503c93511ca 0x1982504c3b9043a 0x12743ba48c7918e 0x12a43bd4a0b8936) (w 0xd84505ca0b0fe6 0xee42a74a0d91de 0x284610e8200941f 0x284e01a8031025d)))) (q (q (q (w 0x281250ac0ed08e1 0x27341014a05926a 0x285e2dd87af10e2 0x59c33686e30bf1) (w 0x1ebc24e876e9433 0x20c424e87829437 0x1ace36186b2943b 0x6d428e4a1f8c6e)) (q (w 0x147450f829c9443 0x288e37586ae943f 0x80a512c5d50531 0x27bc3574a2791a6) (w 0x1f0c24d87c88d5f 0x24c424b845493df 0x207a22ac9dd0716 0x19b2514c82f092e))) (q (q (w 0x28ae323866d8dc6 0x191c32ec6e30cb9 0x1532516c2f1069e 0x14bc2da4a2f842e) (w 0x28ce4a286ba9463 0x153251ac3e308e1 0x1b743514a378a5e 0x27364e682048d47)) (q (w 0x4ba51cc31b0745 0xbf251dc211006a 0x24042188a3d8806 0x1a41cf4a3f8702) (w 0x229645286609483 0x290e202834105f9 0x156a522c23304ed 0x19d22ebc5d70d92))))))) (q (q (q (q (q (q (w 0x8cc15746c98dd6 0x18d43758662948f 0x29260e582148c6b 0x14bc10189370b69) (w 0xe8a525c5bb036a 0x66c0c44a4d80d2 0x1d2527c27704e6 0x16403c822f004a)) (q (w 0x44ef864694a3 0x5400989df85e2 0x2f405f8091011e 0x98c2c140138286) (w 0x294e058812c8123 0xaba52ac059025d 0xb041564a578482 0x24b6496816694b3))) (q (q (w 0x296e3d484a50f55 0x29763d5849f0f59 0x297e297847d0b69 0xbf2264c4d90991) (w 0x20c200ec16d003a 0x1eba530c7fb0936 0x12e2531c7a90936 0x1a4c3624a658772)) (q (w 0x29a6204856694cf 0x295a535c3e108da 0xd841ce4a57839a 0x29be115821094db) (w 0x46c538c89f0969 0x11a4065847314e7 0x11b253ac3e3146a 0x46a53bc47106fa)))) (q (q (q (w 0x15ba53cc4a70146 0x13c42654a7b8482 0x29fe37585ee94fb 0x22a62de88a90b45) (w 0x12d2540c5850ae6 0x260c37c4a83915a 0x11dc542c5bd08ba 0xcc427b4a87892e)) (q (w 0x249414e4a898676 0x11a2545c0cf14f2 0x2a3e2368a8d806e 0xeac1c8897f0965) (w 0x2a4e29785189523 0x69c54ac3370049 0x108c4a784b8834f 0x36c167811a952f))) (q (q (w 0x19fe53f867e9533 0x29fe06d84611532 0x2a6e1e883c913bd 0x2a761a680d108c1) (w 0x2a7e12d82630551 0x46a550c89f0971 0x2a961678aa3819e 0x13f422788990b49)) (q (w 0x2a9e012807c9133 0x1182554c31b0869 0xbc1cf4aab88ee 0x247c25a4aad806e) (w 0x190c32f4aaf88be 0xd4600083510b96 0x53e02f814f0261 0x2222533ca670d21))))) (q (q (q (q (w 0x9042b44ab186aa 0x13fc1d985489567 0x2ade071812e956b 0xe3a55cc0ad029d) (w 0x12d255dc4b912fe 0x29e233bc677112a 0x2a8408d4895919e 0x2afe1d58548957b)) (q (w 0x5143b780df0e9d 0x113c25a4ac1827e 0x1a241da84b89587 0x1bd423a86f705e2) (w 0x190c32885bd1506 0x2a405380010b96 0x163c3d8878d0f4e 0x54c09444758f6a))) (q (q (w 0x1314273412980b2 0x17dc54c4ac58d36 0x2b2637c85bc958f 0x2b1a565c4871505) (w 0x2b1e3b787a5131e 0x1be2566c4771505 0x16f4567c6e90dd6 0xbc2569c5af15a3)) (q (w 0x30c39646518ca2 0x9e456ac0b7026a 0x19d42d184b50846 0x1ba437586d90d16) (w 0x10343df84770b5e 0x108a56bc571080a 0x16bc04d86e90d92 0x15c43df847715ae)))) (q (q (q (w 0x12f445987b88d93 0x4fc5634ad794f6 0x1ebc56cc76f0946 0x2b5e3da858715ae) (w 0x1cb456b844f0f5d 0xbfc04d80af0162 0x15c4202842f0862 0x11dc3df4ad78f7a)) (q (w 0x19c41ec8aaf15b7 0x27400085cb0c86 0x1cb456c813f0142 0x1e343d3843108a6) (w 0x1ed42c3840f07d6 0x1e943b780db092e 0x2bc56c872c95bb 0x1ed42c38add0136))) (q (q (w 0xe7c0a983c495bb 0x2b7403280b10262 0x252c3524add85f2 0x13f443e894b8b7a) (w 0x2bc3964adf8f72 0x10dc227843115c3 0x15ac12087af15ba 0x2b5e2a987bd15ae)) (q (w 0x13f443e88b10b49 0xe8a56ec7b50f72 0x2b5c3d64ae380ca 0x12cc48785ae95af) (w 0x2b962b887bf08ee 0x1c2c0a08475158d 0x25cc02e876f131e 0xe2c1f5856b0482)))))) (q (q (q (q (q (w 0x2b943da87ab0b1e 0xe8c29683a5137e 0x29743d78321073a 0x2b6223ac7ad15ae) (w 0x1ef42c382410162 0x114c3d7856b0e5a 0x10d4217809b080a 0x229c25944538f6a)) (q (w 0x240c27349738dea 0x13f41d589038a92 0x19ee349867a94bb 0x2b1e2de8acf0b69) (w 0x159c25e8a5d0f71 0x12842c783090d92 0x1eac4df86c98a5a 0xc7c22987af0f7a))) (q (q (w 0x1ed43d684750f52 0x11d62ea870088a7 0x16d256bc5bd053e 0x2b6615b829b13ee) (w 0x8cc07887a5131e 0x39c3a780cb01da 0x2b9e44f811a95cb 0x10243df8ae50ad5)) (q (w 0x114c238846908e6 0xd9418f44538a5a 0xd943d44ae5885e 0x1ebc3de86c915d3) (w 0x1eba364c7ad0f6a 0x1eac3648aeb937e 0x159c2028ae506ce 0x1dba229c4530a42)))) (q (q (q (w 0x22743dc4521825a 0x1ba437586d90d93 0x1ef42b884770b5e 0x2b3c2d84aed8f7e) (w 0xadc14d4acf8b7a 0x2bc653384b295df 0x79429f4af38a92 0x2bde0c284f495eb)) (q (w 0x1bac33188730f71 0x14b423b85af0dd2 0x2bd429583470f5e 0x10bc17f831b0f52) (w 0x10142b887b305f2 0x114c26385670f7e 0x13cc1b2831c95eb 0x5a40f285110a56))) (q (q (w 0x2bd429f84c715f3 0x114c3d982f90f5a 0x2bd45468a6a95eb 0x114c26385670812) (w 0x2a3618f842e88a7 0x159c2b7825b0b05 0x10ba57dc7b315eb 0x297457982ff086e)) (q (w 0xc841ce4afd89fa 0x12dc44f811c95ff 0x1c2c06d83b90282 0x19402e876f131e) (w 0x1e9424b839f0092 0x1ef42c38afc9603 0x1ea41d584970f6a 0xc2452e87bc95fb))))) (q (q (q (q (w 0x1ea457e87ab0b1e 0x1ed43dc82411602 0x1c2a57ec4bd08ee 0x2c0e25983b900ba) (w 0x2c165808aad14ad 0xeac2a484fd0f79 0x1bac35e8b050f52 0x15ac2b885af0dd2)) (q (w 0xdfc2968afb15fa 0x11dc3da87b90706 0x1ecc22982fd0f7e 0x2bf645f889c95f7) (w 0x263a583c18904e1 0x2bec3d74b098482 0x2bec23487ac95f7 0x114c17e838706fe))) (q (q (w 0xeac5794afb8f66 0x2bd2585c477137e 0x114c57d8b0d898e 0x247c25b44538f66) (w 0x2c3e18f843295f7 0x10dc227872d015e 0x1ea41d58b0b15e6 0xe0c3df8477160a)) (q (w 0x1ef427e84970a5a 0x2c163da87b90f5e 0xc242a48a330839 0x26c56a4a338756) (w 0x169421084b904f2 0x1b0c36f86790d1e 0x2bfc1d285490d82 0x1eac4df8a330f52)))) (q (q (q (w 0xbf41ef840107f6 0x1ef42c384fd160a 0xf1c29687b30f72 0x1ebc24b87b508a6) (w 0x3dc084874e95ab 0x3de09a82b10196 0x26fc27e8a3315d1 0xf1c29687b90f7a)) (q (w 0xf7c3d5858f092e 0x114c3d9837f05fa 0x5043b74ae98f6a 0x2ba456a4b058e16) (w 0x2bfc3d44ad58f5e 0x1ef44df84fd1466 0x12641bf83830f72 0xf843d582fd0b1e))) (q (q (w 0x1ebc56a87ad07c6 0x114c1e3852d0f66 0x23242de4a338f6a 0x1a5c37186469193) (w 0x45c22f464785e2 0x1a2c33e85bd096e 0x1b9c37586f70df2 0x13f443e41178dd2)) (q (w 0x1a344a184208df3 0x2ba6142827095ab 0x2c2e295803508dd 0xf8417e837f070e) (w 0x192c1784b11898e 0x164414a85bc8c97 0x16d42d7845f0f4a 0x1bfc378867d039a)))))))) (q (q (q (q (q (q (q (w 0x1a4434486930dee 0x1ea41d58af30966 0x1ef41e383e5125e 0x131c295849708b2) (w 0x30a14ac7bf08ee 0x1a2c21684b7026a 0x1ba428886eb09e6 0x160c13285af02d6)) (q (w 0x16ba33ec57104be 0x164c374c54913d2 0x8fc0ba46ff8b2e 0x2bde2638af69627) (w 0x67c27c842d04e9 0x15a4589828b15ee 0x1cb43d483ab0cfa 0x10dc4df844f125e))) (q (q (w 0x14e43df8477052a 0x1ecc17e837f0706 0x28cc26384530a5a 0xa2e24b87bd0f72) (w 0x1bdc1d286890965 0x10740e686731602 0x2bdc0cf84f905fe 0x125c3dc87b31626)) (q (w 0x13ca14ac4c70a56 0x2c0627d867d863a 0x2c563d483ab15e6 0x14b458a83650529) (w 0x1eac24b87b9078e 0xffc2b489bf11d6 0x114c14583df15f2 0xa563d98a33098e)))) (q (q (q (w 0x41c34481350971 0xd401586f7074a 0x10740188673073e 0x2bdc0cf84f905fe) (w 0x2c4c1b284c70a56 0x1b0c33c841c95ef 0x152427c86c105fe 0x19f427d8511033e)) (q (w 0x1d3c57b87a90756 0x15a457c829508f2 0xff43d588eb137e 0xa2c1ef840107fe) (w 0x114c1e3852d0f66 0x125c3dc8a33098e 0x13cc46184f88517 0xa2c58887ac852b))) (q (q (w 0x1ebc3d98a3308a6 0x114e1af85288517 0x1b060d783470a4d 0x2b12461c0db053d) (w 0x2a6c2e484ff0d0e 0x108c1e880050002 0x19843398393083a 0x1a2434986f70d4e)) (q (w 0x12642c784b30d22 0x118227fc3ab0612 0x253c259466181b6 0x7344c746738846) (w 0x10d40578456929f 0xee43854a33885e 0x115c2598ab9158b 0x253c0588431086e))))) (q (q (q (q (w 0x1b0c34486fd0b7a 0x21f434f86a50dee 0x125c23b8a3305fe 0x1ebc3de84fd0b0e) (w 0xd5c29184bd0a4e 0x253e14587b305fa 0x253c3d6803514ed 0xbf414583570a4e)) (q (w 0x193c178494f8f66 0x21f434383030c9f 0x159c0b384bd0bfe 0x15c42bc857b0322) (w 0x1b1444e85a50a9e 0x1a4434986e10d4e 0x161c57984b30a6e 0x11a2519c3ab09fa))) (q (q (w 0x11cc23b87ad06b6 0x298c54684371466 0x1e9c3d7894f0f52 0xda43da87b10f1a) (w 0x1ef43dc87b305fa 0x2ae625185bc929f 0x15c457bc4bd0acd 0xbc4495860895f3)) (q (w 0xc14186818f02fa 0x169443e84e90af2 0x1a4c37086a7113a 0x2bfc1d284b30d22) (w 0x11dc51987a906ae 0x1ec43c687a7137e 0x1ef427e858706d2 0x1ebc3d5849f0f6a)))) (q (q (q (w 0x2bd425e87b905fa 0x28ca495c94f0f66 0x1ebc3d48a5b137e 0x11a4239838115fe) (w 0x253c49587ad06b6 0x1ed43d8878d0f4e 0x1ee43d982fd06d2 0x167a1b4c7bf0f7a)) (q (w 0x16a4259492b912e 0x25ce4b985bc929f 0x296e1c8897f096d 0x12e2515ca2b05e1) (w 0x1a4c3414b119302 0x2c4e07884708d07 0x1e9223ac4750b79 0x6bc06582a715ae))) (q (q (w 0x2c56119852708e2 0x1ee258bcae50a45 0x14d427f4afd95fa 0x161c56f44ff88ee) (w 0x161c57e4adf8f6a 0x229444e4afd8f6a 0x14d457948a590e6 0xd1c54d8a869633)) (q (w 0x12cc1d283b115fe 0xc3437a86f70d12 0x1ee456f85bd060a 0x161c3d8878d0f4e) (w 0x1bd623b87ab0f6a 0x1e9c4df84ff14b9 0x1ef42c387b10f1a 0x1ebc3dc87ab0612)))))) (q (q (q (q (q (w 0xf1254dc7b50aa6 0x2c6e57f83a300be 0x1cb258ec2ff06ca 0x2dc04d870b029e) (w 0x12cc25a84230772 0x1bdc36186890cf2 0x2b7443e869f0d4a 0x1ed43dc84fd0b0e)) (q (w 0x1bd45848b1d016f 0x26fc23b836905f2 0x144c54d87a90f5e 0x1eac2b58567097a) (w 0xe9457f414f8f7a 0x53e0a787be8d4b 0x1494361c0390a45 0x1ea427f87b88deb))) (q (q (w 0x144c3d8878d0f4e 0x2aac07b85b289ff 0x1a3434086ed096a 0x1b6c36440f788ee) (w 0xd1c35246818dba 0x11dc34680f70966 0x26fc57684ff0d02 0x103420487bf0f5e)) (q (w 0xda42a9814f0ae2 0x3de3d587b50f7a 0x2c5a0a7c4750535 0x1be43dc44ff8ac6) (w 0x1a4c35385638f6a 0x1cb422784b30d22 0xc41cf83a5015e 0x10bc17f8ae50a4e)))) (q (q (q (w 0x1ef41458a8d0862 0x1a062b384bd0f5e 0x13f451983ab1631 0x2b04094870a8d23) (w 0x2c434484b511c2 0x1ee42b1869f0dee 0xbfc1b28ae28253 0x4fc56641298252)) (q (w 0x1ea4094876f1612 0x1e343d387b90d22 0x1ed43de85870f62 0xa3439687af08ee) (w 0x15ac25e8681086e 0xda417c87b30ace 0x4a607b87af08ee 0x22cc340c44f15c1))) (q (q (w 0xbfc25e87b50f72 0x13fc218842f0ade 0x1ebc0948571080a 0x3dc3de83690516) (w 0x16a445940f78f7e 0x161c184869114ba 0x2dc17f8b1a8253 0xd842398b151612)) (q (w 0x1e9c09487a91182 0xbe414587b10f1a 0x12f42b587b50b0e 0x1eac3d789bf0ace) (w 0xda43de80f70f5a 0x1ee205bc7bf0f72 0xc243d789bf114a 0x11a446083470f52))))) (q (q (q (q (w 0xda405b85710812 0x3dc3d687b50f7a 0x230454640b78f56 0x13fe1b384688253) (w 0x1eb405b8a8d0806 0x2c52348c36901ee 0x11c415380ed131e 0xa2c34883610a4e)) (q (w 0x1eb43da87bd0b0e 0x4a2348c56b01ee 0x2dc34884050812 0x2de1b480f70f5a) (w 0x125c3d683611429 0x2dc53187af1436 0x3de453869e816f 0x11dc55c88ab096d))) (q (q (w 0xda618d842e8253 0x1a464bc84c70d85 0x13a205bc28b016e 0x14408e469f82ee) (w 0x160626f85808d4b 0x160a12fc4df04bd 0x136c287458389be 0x143626d850c8a1f)) (q (w 0x14fa288c4db0a21 0x137429d453f89ba 0x14f626e853c8a77 0x290a22ac45511dd) (w 0x102404846c389be 0x15fe26b857e8123 0xd4a189c2e50625 0xb9c1a7435385ce)))) (q (q (q (w 0x6e60af81b8869f 0x15f2285c4d30a15 0x58411c457d89ae 0x5f60ae817c8473) (w 0xf5a1edc2e907b5 0xba41ec43d785d2 0x6de0af81b687b3 0xc420bfc15d02fd)) (q (w 0xb94187431185ca 0x130e0b184c2861f 0x1312260c1630981 0x24cc4d044c582c6) (w 0x1b6e2518a988d93 0x2aaa37bc0631491 0x58411d48a5892e 0xb9e17383508477))) (q (q (w 0x2a5a1a8c98f11e5 0xb3c54548a78932 0x22ce24d8aba9157 0x19ca479c4971599) (w 0x127455e46738932 0x28ce24b8aae942b 0x4a24cfc99f0f01 0x4f436d4129893a)) (q (w 0x17262e480009487 0x22e5c5cb0001 0x171400045c38b86 0x62e380008b8b) (w 0x59a2e3c5f902cd 0x17f40b345f98bf6 0x59e2ff81668bf7 0x7720cbc60b032d))))))) (q (q (q (q (q (q (w 0x184c0ee45fd8c2a 0x17fe32082d283bb 0xbc2169c63f05a5 0x1934178460b8c92) (w 0x184e32d832e85e3 0x16f2197c659065d 0x1bf42de46158e02 0x179e37585e68b7b)) (q (w 0x65a2fec6eb0bf9 0x1b7419741978dba 0x17a634985e8865f 0x177a309c6930c25) (w 0x19142f145df8c8a 0x17ae32285ea8bc7 0x194a31fc6e30d2d 0x1b8c30146418dc6))) (q (q (w 0x1836371860c8c07 0x170a322c6e50d31 0x1b942fc45c38dca 0x182e372860a8bf3) (w 0x192a2e2c6d50b89 0x1ae42ed46498daa 0x635c80008bb7 0xbc22fdc6b90bf5)) (q (w 0x1a1c2ee42f18d72 0x172634385c88bbb 0x1822325c6870c9d 0x190c30846098c86) (w 0x189632186248c23 0x17fa2e5c6430b95 0xbac26145ff8c86 0x130617584c08987)))) (q (q (q (w 0x130a262c2eb0989 0x134426044c389a2 0x131626884c48983 0x242266c4d90999) (w 0xb344e5409189be 0x193624d8a908c87 0x26f2327c4a314fd 0x4dc4554653806a)) (q (w 0x196e2c388988cb3 0xa6a343c2ff0739 0x35457746939246 0x1a664fb85b08d2f) (w 0x24b235cc3291259 0x1532281c5030a0a 0x172431446d59192 0x1b761aa8afe8c53))) (q (q (w 0x29a2349c6930bdd 0xffc2b746e387fa 0x4743b746e58ad2 0x2a4c35985bc8dd7) (w 0x172a37ec7b70f72 0x1182380c0a9014e 0x11f406a85b51252 0x11f454e4899856e)) (q (w 0x26f61e38af69157 0x15aa4e5c5d10a99 0x98404b4a5d8b06 0x16c2130c1070216) (w 0x1ea2534c54d13d2 0x29fe1a3834d125e 0x15aa545c5711565 0x26c0954a91878e))))) (q (q (q (q (w 0x1ee42978ac68257 0x14bc36a4a978f6e 0x32c1e3846c8dab 0x17d408d4a998842) (w 0x254c2d94a9b91ae 0x13418583929557 0x2abe4a986a0809b 0x1082494c92908bd)) (q (w 0x117a4c2c45f130a 0x24a42d94ab98cfe 0x263a494c2b701aa 0x14542d74abb8162) (w 0x2af64a9845d0ab6 0x16cc34b855908bd 0x1524463838e8ab3 0x2b1e2968522918f))) (q (q (w 0x14ac566c1e50a7d 0x132c570c52315bb 0x2b8e2178369072e 0x141c28481d71259) (w 0x15242a685b111fa 0x237a572c6bb0dce 0x173c2d148df8466 0x1aae32586aa8b9f)) (q (w 0x2372576c36108dd 0x1ed2577c4230092 0x133437e8295097e 0x23041a383970f6e) (w 0x1ef42c287b308d2 0xf745474af78f76 0x2c262978ace95ff 0x24b2494c47d1251)))) (q (q (q (w 0x152258ac5370a6a 0x14bc2a448c99192 0x172c32b8310962f 0x2b861b08ae09633) (w 0x156623e80d50ab1 0x2c6e068847d08bd 0x19c418982ef07b1 0x2404485cb0cae)) (q (w 0xbbe439845d08c2 0xf62338c7b302e9 0xd3454243d99456 0x2a1600483129457) (w 0x2c761d5839110e6 0x2c7e27d817709e9 0x10c2590c3ab12e5 0x4543b74b23815a))) (q (q (w 0x11841c884b71646 0x260c3348917078e 0xd3456488d71456 0x148c1a3845c9457) (w 0x2c9605b84c7078e 0x172a593c58511ad 0x2ca600486570112 0x2c74439845d08c2)) (q (w 0x1edc283834d0c9a 0x1e9c296828b15e6 0x25e258ec3ab0f1a 0x19545424b2b835e) (w 0x12ac3058391071e 0x15cc5694b2d8896 0x14b414587bb0b0a 0x153c0c885a0965f)))))) (q (q (q (q (q (w 0x13f42604b318a12 0x924126855d0b42 0x192c34d8b3102ce 0x16bc2d985370a6a) (w 0x254c2e8844b088a 0x16f459086cd1116 0x16142b986fb1592 0x6340be4b338756)) (q (w 0x2b7c274830b166b 0x1a6c27e84c50a9e 0x182c32587b50c0a 0x112c2228349164a) (w 0x2a1c35189830ba2 0x1bec56485bd1642 0x2dc1e38b2f0756 0x11dc3dc8b330f76))) (q (q (w 0x1edc3d887a70f1a 0x2c9629785ae8693 0x254c23b85731666 0x1cb2597c5851592) (w 0x2cde227874f02aa 0x1e9c3d88b2f0f7d 0x10ba597c7bd0f1a 0x12f42ae4b3987d2)) (q (w 0x32c1e3845e9677 0x2cf63b789111646 0x157259fc1550e9d 0x2cbc3dc4b418982) (w 0x131c18c84f2965f 0x152427d84fd0f6a 0x16f451585d10f6e 0x2cd42a74b438756)))) (q (q (q (w 0x2b7c27e830b09d2 0x174437d86a30f6a 0x131c30287b90b7a 0x14d437a860b097a) (w 0x1edc1a48b430a5a 0xeac3d387b11456 0x1a443db430b8f72 0x1bfc3da852d0a5e)) (q (w 0xeac3df830b0b0e 0x111422584370f72 0x1cb459787bb137e 0xe3a185c7bd089e) (w 0x21cc5948391150a 0xd34326845d08c2 0xc6427d88930f6e 0x14b458e8af30646))) (q (q (w 0x1ed41d5878d0f4e 0xd34177864c8693 0x24741a486910f6e 0x162434487b512fa) (w 0x2c84259858711d6 0x1ef43c687a70756 0xbbe1858b2f0f76 0x1ee2185c5790b5d)) (q (w 0x131c29142ef85de 0x1694128857e8693 0x2bc219457f8b3e 0xbbe56d82ee8c9b) (w 0x1bfe1c980050b95 0x1074211808507b5 0x2dc19182f0810b 0x107404283c70cde))))) (q (q (q (q (w 0xf6e3dd87a70f62 0x11ba337c2331675 0x16c2515c12f0066 0x59c29b854d03ae) (w 0x1a6c260855d048e 0x2cc42cf85070c96 0x222c36685731502 0x174456489530df6)) (q (w 0x16a42cf4a858b7a 0xbfc4494adb8a92 0x144c54287bb07b6 0x250c3c687a70f62) (w 0xaf256fc7b50df6 0x16c4572824d03ae 0x6da15ec5731502 0x146c0e9816711fa))) (q (q (w 0x14bc2a682bd0986 0x1e9c3d88adf0f6e 0x254c51188a30f1a 0x1ee42de85d11592) (w 0x183c31e84fd0d36 0x142428386490c96 0x120c23f8adb09f6 0x222c3d387b1090e)) (q (w 0xeac2de85d10df6 0x23ac4df87bf0f72 0x74e17787bd0f56 0x15742ad808b07ad) (w 0x2b6e073846e8c1f 0x2a3a56fc2c702e9 0x2c762398ae587c6 0x1532594c3ab0f71)))) (q (q (q (w 0x1924297863d057a 0x1ee444e8507150a 0x1eec2b9859f1652 0x121c241847f163a) (w 0x1ef43c687a70f62 0x228c0e982ef0f5a 0x2b244a986fb1116 0xaf63df85bd0ba2)) (q (w 0xaf42c28ae50f75 0x1eb40e984730f7a 0xd1c56d42bd85de 0x103c3d387b1165a) (w 0x1d3c2418473088a 0xf1c27f463d890e 0x14dc0b382470abe 0x12fc2a485a10f6e))) (q (q (w 0x1ee4598863d09fa 0x222c33485d10c1e 0x1bec46b85bd0d9a 0x15cc325895d0cda) (w 0x1e343d387b10906 0x112c20784730f5a 0x10ca27fc4ab088a 0xdb428c463d85fe)) (q (w 0x13fc3df437786ee 0x1ef415e82ef03a6 0x74c57287bb0b0a 0xbbc3d687bd08e6) (w 0xaf659087b883a7 0x125227fc1d311d6 0xaf228cca3501ce 0x243c25a42bd83a6))))))))) (q (q (q (q (q (q (q (q (w 0x2da542c5b30c93 0x2b963d98b0d05ea 0x14bc2a485910b5d 0x17444a98ae50f6e) (w 0xeac259868f0d16 0x161c3da81d30f72 0xaf42c287bb07c6 0xbbc3d684ff0f7a)) (q (w 0xbd428c42bd8f7e 0xf8c05b836705e6 0x144c59987be89ff 0x1ef43c687a70f62) (w 0x14663dd87b903a6 0x1efc58ec5731649 0x1eec28c87b7164b 0x74c56489530f7a))) (q (q (w 0x39c51a45198f72 0x4ec1a3874f1653 0x2c8c17f876f10e6 0x12dc28c83e3085e) (w 0xeac46b8669122e 0x26fc21b81d30f72 0x113c39682ef0f5a 0x10c20e9c7bd057a)) (q (w 0x1eec057851987c6 0x113c39681d30b0a 0x1eb415e8437137e 0x11ba0e9c7bd05de) (w 0x31215ec0f106ce 0xd1c1c842ef8132 0x794179853e9647 0x131c1a4852b0516)))) (q (q (q (w 0x2cbe2b88568965b 0x2cce27c833509e9 0x46a56acad50969 0x3941564b359236) (w 0x13ca5a2c1cd1687 0x25025a3c4fb05fe 0x2d26236856b0196 0xab25a5c3090839)) (q (w 0x15225a6c2c10386 0x2d461d38b4f8a6a 0x2d4e17a83191671 0x2d5611983c70abd) (w 0x9c25abc4c10ab5 0x12f45974b598482 0x2ae655c811a965f 0x12da0e9c1d30f5d))) (q (q (w 0x120c3284b5b890e 0x124424782fc96bb 0x14ac1c38acc8923 0x5243854acd8a46) (w 0x2444097872d00b2 0x235a488c1350ede 0x1aac28545d38ba6 0xcb423f84830a17)) (q (w 0x153425b84b90326 0x235c2e889170a92 0x52c515432d8b7a 0x243c2da46ab81c6) (w 0x121c15b84b716bf 0x28ae0718a2a96c3 0x90a5b1c049025d 0x2d9613b827504aa))))) (q (q (q (q (w 0x11a2462c3fb1189 0x10e42594b67878e 0xe0443c4b6988fe 0xf9c23448798806) (w 0x2db61ae8ada96d7 0x2dbe09f80a3114d 0x6de2e3860d036d 0x183637d86cd0ab5)) (q (w 0x31a563c347158d 0x247c2304b718032 0xf3c5a54b73896a 0x191c2614b4b8b16) (w 0x2dde1c082fc96eb 0x131258bc3ab162d 0x9045834b798c8e 0x2df608c845e96f7))) (q (q (w 0x13145bfc63f0b8d 0x1a1e1a386869703 0x4ba2acc2b70ab1 0x11725c1c05f0296) (w 0x251448e841d0d0e 0x2b3417c8b6a8d0f 0x32c2904b6b95c2 0x108422f809b0226)) (q (w 0x148609a867b0d06 0x24425c2c31b09e5 0x2b06207813f1582 0x148646b85211505) (w 0x2e1e02480650dd5 0xc425c4c3cf0a41 0x172c173865705da 0x117422f800d0106)))) (q (q (q (w 0x1baa173c421083a 0xf1c23880cb01da 0xe7c17f8049083a 0xc6c32646eb873a) (w 0x2e2e45084b68c9b 0x2e3620483ff1181 0x12da5c7c05d073d 0x9c25c8c3b9028e)) (q (w 0xcc1d04b938466 0x1c2a5cac31b125e 0x2daa5cbc3b9171e 0x299c2a64b6b86c2) (w 0x2e6e1b2892e9733 0xe7a173c3cf05cd 0x2e761b2852b0062 0xf1c34484bd0bad))) (q (q (w 0x21e457b84b3052a 0xc6c49783a50672 0x1ea43d9843715fa 0x1eec2b9858503a6) (w 0x2e543d445d78f7a 0x16144b94af783a6 0x2ce402e89c692e7 0x10dc4b94b398636)) (q (w 0x74c3d487bd1672 0x1ebc3dd8af7074a 0x2ce41b28a389673 0x1ea259cc1d30f52) (w 0x132c0e98b9f973a 0x14b41b285229743 0x1aec5d083a50a92 0x1ed426584fd1146)))))) (q (q (q (q (q (w 0x1ef42c287b91672 0x2ce63dd81d30f52 0x175c4b986810865 0xc6c3de87bb0f5e) (w 0x2ce41b0892f074a 0x175e3df81d30f52 0x794340c9c51739 0x175c26585230a56)) (q (w 0x74c3d48b3906c2 0x2ce62c28b888baf 0x1ea43dd8b9712e5 0x2ab42374b8983a6) (w 0x1ee25d0c361172f 0x2ce43d683611712 0x1eac0e987a90f76 0x10745c388da9673))) (q (q (w 0x230423783c70196 0xe944b948db86c2 0x175c4df87bb1672 0x24ba2ebc7bd0f5e) (w 0x15cc2d9497386c6 0x2e1e19d82949673 0x1ee445186e71649 0x12d2592c7b70b0a)) (q (w 0x2c943de4897912e 0x19522ebc7bb0bae 0xf3c3434b258c16 0x8ee123823a8d0f) (w 0x2a1c02e8347073d 0x263418a80b7078e 0x2de18a80b69713 0x117654989bd08b9)))) (q (q (q (w 0x15f632586d30af9 0x28f24dec0090621 0xe9453f437d86fa 0x2e1c57b4a7f95e6) (w 0xc6c3d984c71126 0x117257bc1d30f52 0x16bc2b8859114fe 0x1a2c48e89c912a6)) (q (w 0xe8253fc52f0d12 0x29fc25983a51606 0xe944c64a7f8636 0x29fc45186890966) (w 0x1efc3dc8af70f6e 0xc6c3d785d70f7a 0x29d253fc1d30f52 0x1cb41b1876f1582))) (q (q (w 0x74c3d480af0162 0xe942594a758136 0xf8c53a8aa89583 0x175c3d78a7f0f5a) (w 0x148253ac1d30f52 0x23ac3d58ae5078e 0x108c054876e94ff 0xe7c2e582ff00be)) (q (w 0x194422e8347073a 0xec41d985710e16 0x12cc2d783a50772 0x1b9c33d86831446) (w 0x2b241e483d10d12 0x14bc29088a311ae 0x1e9c3d88a7f0f6e 0x1ea43df87b90f1a))))) (q (q (q (q (w 0x117647587ab03a6 0x1bf253fc3611659 0x18fc32e84c3069e 0xec41d9857912ba) (w 0x1a2437384b30b5e 0x29fc3db852f1146 0x29d4475845d0f5a 0x1ea43d387b109c2)) (q (w 0x1efc3dc855303a6 0x11763d785d70f7a 0x152c0eb81910445 0x18943db8a970a5e) (w 0xecc38586511712 0x16941d283b90762 0x1a2435d86d70966 0x1ec457e88a30af2))) (q (q (w 0x161c0e987a90f4e 0x18963dc87b509fa 0x13fe1f184ff1181 0x13242b3857115f9) (w 0x18943d683e309fe 0x1ef43df81d30f52 0x189622e87af0bae 0x59c2da81d70a95)) (q (w 0x13a4325818f162a 0x169425e83b10766 0x1b9c35185670966 0x15ec34486bb0dae) (w 0x1bec1e383c90ae2 0x1ec42908afd1146 0x13f42c3878d0f4e 0xf6a290c7b90f6a)))) (q (q (q (w 0xe941d8839d05fe 0x15e4344867b0966 0x1ee457e88a311ae 0x1eb41b087b50b0e) (w 0xf6e2a981d30f52 0x16940eb81910b99 0xec41d986510a96 0x15ec2bc86bb0dae)) (q (w 0x2bf44518a9715e6 0x14841ed87b70a5e 0x161c27e86250f56 0x1ec43df845d0f6a) (w 0x175c3d7878d0f4e 0xe7a1edc7bd0f72 0x1c2c02e845d86ca 0x10ba290c3a50772))) (q (q (w 0x232c5c440b7816e 0x50448846258f66 0x148425b86250e16 0xf1c1ef845f0196) (w 0x1eb446b8683016e 0x74c3d487ab09fe 0x10dc3dc85d70f5e 0x1ed205bc7bf07b6)) (q (w 0x152227fc5870c9a 0x228c2d786bb0b36 0x2bdc3db852f022e 0xda41e384ff0f72) (w 0x21bc3d68b95074a 0xc6c21980ad0ede 0x1cb421b81d30f52 0x2b63df89bf089e))))))) (q (q (q (q (q (q (w 0x13fc21e88ad016d 0x10dc4df844f0e5a 0xf6c3de81d30f52 0x47c59e40b78f5e) (w 0x21bc00680090f5a 0x56427582ff061e 0x182c0b38655031a 0x75c2bd870b0c96)) (q (w 0x16bc25883b90762 0x1a0c35185490a96 0x2a5c35d86e70bea 0x14bc45188d70df6) (w 0x1ec43df80b70f6e 0x10f4225878d0f4e 0x113c39684ff088a 0x74c3d48437137e))) (q (q (w 0xf6c05687b509fa 0x1ef43dc87af0bae 0x2b61ab8888801b 0xe8c05bc037025d) (w 0xf6e18a898c822f 0x1d3a27fc09b04e9 0xd1c1d14521829a 0x1896556812e8baf)) (q (w 0x12e2326c64b0da5 0x28b2369c54914ce 0x16f437e85d1156a 0x1e9c3d8858b097e) (w 0x1edc3dc852f03a6 0x108c4de89b69113 0x190438086fb1286 0x12ac1d9865112ba)))) (q (q (q (w 0x12e2320c48308fe 0xd8456d4701887a 0xcec5b682fc9197 0x1ed45c28aff172a) (w 0x1ecc46584cd1112 0x1d3c241847f08e6 0x1efc23b87ad090e 0x74c3d487af001a)) (q (w 0x190425c49118f76 0x343c687a70f62 0x228c34481d30f5e 0x16344658889137e) (w 0x1ea43dc89110f56 0x120c23f847303a6 0x121c3a784770f5a 0x1efc3dd87af001a))) (q (q (w 0x233c4a288da8c83 0x1ebc25c86950d12 0x342398ba1074a 0x264a46dc1d30f52) (w 0x10f419649bd878e 0x228c34483b914ca 0x1ec43dc88890a5e 0xcb62c687b70f4e)) (q (w 0x17c0a5812b0841 0xcb446b870b0cf6 0x1eb407181d30f52 0xf1c48887ab0b1a) (w 0x38c237836108da 0x74c3d487ad08e6 0x1d3c3dd86410ede 0x11dc23f8483090e))))) (q (q (q (q (w 0x26fc3d787bf001a 0x264a095c7af1222 0x74c3d4847307c6 0x1efc23b87ad0256) (w 0x1bf20a5c7af001a 0x138426186eb068e 0x19ec2fa81d30f52 0x52c475432d91ae)) (q (w 0xecc323832c8c83 0x228c34484b9074a 0x236c3d387b10f72 0x154c241847f0c82) (w 0x1eb4095814b0f56 0x343d787bf08ee 0x19b446e8084865b 0xecc385895d00ba))) (q (q (w 0x1e9c3d887b914ca 0x1ea42a9848308fe 0xe9446b867b03a6 0x4ac45186890972) (w 0x163c3df800d08ee 0x52c3d5832d0f6a 0x1ebc0a589bf0f5e 0x52e1fd83e88257)) (q (w 0xcb6279833f0529 0xbf2320c92b0971 0x299c2a746eb8706 0x236e1dc8a650dfb) (w 0x2ac417e836310f5 0x23763d983e100ba 0xb8a488c5850f79 0x26f420e492b8562)))) (q (q (q (w 0x152427d84f305fe 0x235c451867b0d76 0x25cc3dc87ab0a5e 0x4ac25784ad1222) (w 0x1eb42398ba10f6e 0x1ea43d7800d08ee 0x22243da49bd83a6 0x2e8426689bd1113)) (q (w 0x1eb4241847f08e6 0x1ea43d7800d08ee 0x10724dec7bb03a6 0xbfc1cb87ab16ce) (w 0x152427d84f3170a 0x235c451867b0d76 0x1edc266852f1222 0x12b423987b91196))) (q (q (w 0x4ac243874f095e 0x1ebc00684770f5a 0x26f43dd81d30f52 0x1ea446588890f7e) (w 0x120c23f847303a6 0x121c3a784770f5a 0x1eec3d7800d0f7e 0x22261b1839e895b)) (q (w 0x232e02e80651609 0x50438588dd1325 0x232c09a8ab70ede 0x121c3a784ad0256) (w 0x1efc23b87ad08e6 0x74c3d487af001a 0x4ae1e78420801b 0xa720e9c3cf0839)))))) (q (q (q (q (q (w 0x90c13944ad8baa 0x23760ab874e9197 0x24462438b5f0969 0xb4a4decaf10a9d) (w 0x2e6453242d38bf2 0x121c54249bf8772 0x121c0a38a84945b 0x223e27e888e94eb)) (q (w 0x156c2ae83cd0471 0x171c34e86270982 0x13a21e6cb150b9a 0x15cc2e74627897a) (w 0x15142594a7f8b72 0xcfc0d285108a8b 0x11b45aa82aa950b 0x2c5254bc5b901d2))) (q (q (w 0xf32558c57b0af2 0xae415b85090a0e 0x16bc2cf889d0576 0x16e42b985b3163a) (w 0x1a2c4a9868913a6 0x2d021e6c68d1116 0x257458a863f048e 0x11fc24185070a5e)) (q (w 0x168c2cf889d0b62 0x274c2dc85730b66 0x222c34589530d12 0x9f42d24ae58d1a) (w 0x153a57bc5b90a12 0x117a57ec3b30a0e 0xa043384aff81aa 0x2c1626382949607)))) (q (q (q (w 0x2cb62c1816f0a7d 0x2c4259ec24d02cd 0x10c421a843705fe 0x7241574b418936) (w 0x2d7e263852a96ab 0x2c525b3c2b70b69 0xe7a5b6c5070a12 0x35c2e54b8980ce)) (q (w 0x36606c85c8972b 0xab25ccc58b1145 0x11e45194ba381d2 0x10141fd8566974b) (w 0x17c605185f0974f 0xe825d4c88b0b3d 0xfec1f24bab80d2 0x25fe4bf8390975b))) (q (q (w 0x1a322bfc64d0afd 0x540a484b9065e 0x1e40d18a94802b 0x22c427541a380ea) (w 0xd0c553432f8b4a 0x2b72326c07d0356 0x16ba458c349098e 0x16e42e74add8b36)) (q (w 0x2ebe0c1820c8b9f 0x190a5d8c58d0255 0x128c08e4bb381aa 0xdbc2a44bb581a2) (w 0x1a9c33483a7071e 0x11c21c7c87f0d76 0x2684477842d005e 0xab21d3ca0b0736))))) (q (q (q (q (w 0x9dc12a824305ae 0xc40178a3504ea 0x282c1cd817711de 0x85212ac3a71342) (w 0xbc1d1439b82ee 0xe9e50589a10636 0x27e25dbc1470e95 0x27e62b585b50466)) (q (w 0x2b8e2938ae30a5a 0x286c0bb8217041d 0x174432184ed146e 0x1bbc4d3863310fe) (w 0x132451886e30dce 0x1dc415b8ae3143a 0xbfc1cc80f1006a 0x10bc3c5874b1346))) (q (q (w 0x102424880cb074e 0x11a423884730806 0x1e141d285b70b76 0x282c47782fd07ba) (w 0x282c1b189a91342 0x282c1dd83bd11de 0x190c4fb8a30841f 0x2e3c5054399856e)) (q (w 0x5dc102420f841e 0x282c1b1820e93ef 0xbc235420f91de 0xd8c1ce83a310f2) (w 0x23bc50589a915c7 0x28c25dcc9a1085e 0x23ba4bbc3b912ee 0xe041e24bbb88e2)))) (q (q (q (w 0x83c5dd8aad177b 0x26845058bb9062a 0xd8c4778a0b1326 0x15225ddca0b11de) (w 0x278c27e855b13aa 0x29125dfc5b70f12 0x18844fb4a4582ee 0xee42978bbe93ef)) (q (w 0xf8c3c389a70f0a 0x268450e8bbb078e 0x83c383877b11de 0xe0c5ce4bbb8f16) (w 0x26a418a82fd177f 0x283450585231342 0x2f044e28a6c9783 0x132c291852b03ca))) (q (q (w 0x282c4d083e307ba 0x10ba5e1ca0d11de 0x21e64608a6d10f2 0x132c29682b713f1) (w 0x3c429585270ee2 0xe0417e8b8d006a 0x11c406584730b76 0xc54248874b141a)) (q (w 0x282c46089a110f2 0x11c455689a911de 0x1e2c5dd8a0d1786 0x27e627088ef1416) (w 0x1532523ca470ac1 0x2b8c1b44bbb8a5a 0x149c35d8bba95c7 0x8142668bbb8c2e)))))))) (q (q (q (q (q (q (q (w 0x2f163c28b85043a 0x2f1e505836311dd 0xf741c384910929 0x133443c852708de) (w 0x24bc4d48a8909f2 0xc447783a7146a 0x268418d8bc70746 0x21e650589f90f02)) (q (w 0x2f125ddcbbb0409 0x11bc1c082fd0676 0xe8c024892f074a 0x26a42dd8a350636) (w 0x23bc1d3820f0e0e 0xe8c0338a1b0062 0x1e044d0831b178e 0x21e40bb8a0b13f2))) (q (q (w 0x83c1ee8ae2841f 0x26a44fc87810636 0x83e4778a0b1342 0x23bc1d3c31b15c5) (w 0x21e650589a11352 0x29dc23483811559 0x23bc50589f986aa 0x1f242968ad895c7)) (q (w 0x8cc01a80f10a4e 0x123c2b580cb0eb6 0x2e3451a883908e6 0x23bc2dd8a0d1182) (w 0x2ee418a8ae305fa 0x12744d489a11416 0x1b8c4c94ad9841e 0xbf456c84c9178b)))) (q (q (q (w 0x21e447789a915c6 0x26845058bb9062a 0x16cc15b875a95b3 0x1d6a571c473091e) (w 0x32c067846b091e 0x8d42828a1888d7 0xa6c273860f0366 0x175443f89d3053a)) (q (w 0x1d6c37986e7056e 0x16dc2dd848f15c6 0x20ac477845912d6 0xfac107849d0f2e) (w 0x11ac41b89930ae6 0xd8c41c8b130f92 0x268c4778a1d134e 0x282c5dc82ff10f2))) (q (q (w 0x83c24e8ad9106a 0x14ac01a84708367 0x132c47781b3141a 0xbf20d9c87915b2) (w 0x2ee418a81b313f2 0x282c47789a91342 0x13a40fa851a8367 0x174445d86b30a96)) (q (w 0x1884101446b8b6e 0x6d45134505835e 0x23b41d1460f946e 0x240a43cca0b11de) (w 0x12742db852f1102 0x269c41c89a3041e 0x268c2658bc1143a 0x20cc43c82ff0636))))) (q (q (q (q (w 0xf741f18a0b074a 0x127447789a10366 0x23bc5058b97041e 0x21e64778a0b06c6) (w 0x1f22476c05d1415 0x6bc0da86cf148e 0xf1c2db8a1708d6 0x287443c8467106a)) (q (w 0x83c24e8bc3134e 0x268447781b307c6 0x23b40248a1b1346 0x25ae438883288d7) (w 0x286c3548621040a 0x23b412a806709da 0xe741cf82ff0092 0x24bc4d18bc3134e))) (q (q (w 0x127450585b70b76 0x11944d083e3041e 0x95647781b310f2 0x83c24e88811065) (w 0x11ac29788388d53 0x20cc5e18a1d0d52 0xbf4505846510f6 0x26a41ee88790702)) (q (w 0x6cc12a820f093a 0x2eea235c9a111de 0x13cc54484cd02ee 0xc4235833b074a) (w 0x11941f185bb10f6 0x13c4198871062a 0xbf41de87151436 0x6cc1ee88790702)))) (q (q (q (w 0x9544d488ef1342 0x83e107849d1416 0xc5410780670745 0x119412a838105fa) (w 0x23bc0d983dd10f2 0x6ce4d489a11416 0x3b44ee420f80c6 0x83c47c82558366)) (q (w 0x842232c1b3140a 0x9bc157446b85c2 0x52e0a584328d53 0x11c423783fd16ed) (w 0x2904476c33110f3 0xd8c07688ef949a 0x2686232882d0366 0x11aa4d1c0ed0265))) (q (q (w 0x4cc235c131006a 0x10ca107c20f0366 0x83a462c3a1118a 0x2684472820f8162) (w 0x3b409749a18366 0xc7a4d4c1b3134f 0x27e621a84310666 0x15ba505c3e30add)) (q (w 0x96e1f1856704b6 0x23e2506c9e91461 0x61c13a4a1780c6 0x202c1b188ee9437) (w 0x4cc4d084990162 0x3b40d9846500d2 0x83c40244658366 0x268424c849708ca)))))) (q (q (q (q (q (w 0x19408b420f8366 0x2c422a8130822f 0x209a22ac8e50366 0x6d4100446589fa) (w 0x149c1c3849491df 0x28761c3853e9343 0x80c4f8c9f10531 0x6cc5298a04944f)) (q (w 0x1abc28e425584aa 0x291e18d84f88d5f 0x9560d9806504a9 0x23b61d188ed073d) (w 0x95612a89a908a9 0x232a22ac0b10261 0x2d940c4816b0336 0x1c4c10e88228337))) (q (q (w 0x187410081531353 0x9540d985bb0c6e 0x294e24b820f0f5a 0x6d45298643127d) (w 0x125c3d680cb1042 0x11944814a53841e 0x149c25e852d1046 0x9d2232c3a50a56)) (q (w 0x1194529817705be 0x2ab41d182ff11ea 0xdc01a840f0b6e 0x3ac3e380df0eb2) (w 0x6cc12a812301da 0xadc52f4465892e 0xa7c31986e71072 0x32c2dd8a4f0466)))) (q (q (q (w 0x20cc06f875b1032 0x1f243d781b509c2 0x48c07680eb08ca 0x16de0d9820f04aa) (w 0x9540d9815310e1 0x272c31b48f5841e 0x8cc29386970a5a 0x83c2dd893f149e)) (q (w 0xdc01a82550246 0x1f2406f875b1032 0x138447a81b301d6 0x16dc4188aad074a) (w 0x119441981b301da 0x3b401b8a391452 0x299c25d44658366 0x2c9418744bb946e))) (q (q (w 0x188410045b785ca 0x136c5c2883c927f 0x119447c49cb89b2 0x231455444658366) (w 0xe7a462c31b1472 0x13444f0435986b2 0x268c0d942eb85d6 0x1d92232c46513ba)) (q (w 0x126c3fe49e1856e 0x16ac14c4a299066 0x6cc058846494a7 0x1d5424d875a88cb) (w 0x9540d982b7029a 0x11bc1c3852894bf 0x7b429f435b86b6 0x27c64f882068a53))))) (q (q (q (q (w 0x1c3a544c5730b41 0x292a56cc7150936 0x298415689ef14be 0x1240a689a105b6) (w 0x16456c821d0062 0x11bc239820f14c6 0x95401989dd024a 0x13ec2a549a18366)) (q (w 0xf744d08a2893df 0x2774019812508e2 0x27d40d9825508ca 0x26862dd8a2687bb) (w 0xf6a4eec4570861 0xb7c13943db9202 0x119403283dc93eb 0x83c49d43dd8366))) (q (q (w 0x141434a420f87ba 0x20541c185c10a4e 0x281c1cf887b078a 0xadc2438a4b101e) (w 0x5340a887570e6a 0x95409a81b30b76 0x1ac24c83dd140a 0x205c1dc820f043a)) (q (w 0x119624c83dd12e2 0x14bc51b82b113d5 0x295c120880f0556 0x11bc23983fd07ce) (w 0x3bc40b83631626 0x239450281b308ca 0x83c10e849907ba 0x11961ee86c90772)))) (q (q (q (w 0x2814282ca0711d9 0x6cc077880b0b83 0x1c4249dc3dd11ca 0x6cc2328a2782a6) (w 0x119624c83dd04aa 0x2c4c1f383fd08dd 0x205c5068a369453 0xf9c12082ab0562)) (q (w 0x2c4c237847307fa 0x1c441dc80ef06c6 0x203c502825502a6 0x119402484991276) (w 0x24ee1ee88e50366 0x27aa506c21d144d 0x205c2978a37056e 0x28141b1846f08e6))) (q (q (w 0x283449d897111ca 0xee40a68757041e 0x126412a81530e22 0x203a49dc1b307ba) (w 0x2394502893b0a0a 0x1241ee84991016 0x6cc47280ed08ca 0x1704472446587ba)) (q (w 0xadc41c450587ba 0x9540d9814d0eb6 0x11cc23745c188ca 0x27ae5668b0a9277) (w 0x1baa364c3dd0d91 0x28141cf887b138e 0x1b24232882d07ba 0x6d44188a070a4e))))))) (q (q (q (q (q (w 0x54c10783dd035e 0x1bae23282550366 0x6cc12a812713e9 0x27d41b188ec93eb) (w 0x1864491829d0196 0x16ec4d082030466 0x20b410788e5140a 0x11942e083dd11ea)) (q (w 0x3b447649a18dd6 0x20b41ee88e5140a 0x268402481b308ca 0xa640bb8b929343) (w 0x27d631085d50402 0xb7c297851d0d6e 0x83c12a85bb1072 0xd1c37585c111ea))) (q (q (w 0x23944d083611062 0x170623283dd140a 0x2812375c9db0b61 0x25c40d980ef12ce) (w 0x26861ee88e50b82 0x124157826f0265 0x5dc1008205035e 0x2c4c1fe83e693b7)) (q (w 0x281e138824106c6 0x28c441886c90a09 0x254c239882d1072 0x268450389db0c32) (w 0x25c447280ef140a 0x119447a83dd0b82 0x83e2dd81b3041e 0xaac13789310265)))) (q (q (q (w 0x2684503820f0562 0x3bc2328a05126a 0x23942e089710366 0x24cc099420f87ba) (w 0x23940d980ef04d6 0xb54155446587ba 0x3bc12a820f08ca 0x23942e089710366)) (q (w 0x126441941b387ba 0x6ce0d983dd1022 0x5d2107c1770401 0x14bc2d8425583e2) (w 0xf7612b824285ab 0x11962e1860502fd 0x1572282c0df025d 0xdfc29545c1897e))) (q (q (w 0x15c383437f8a4a 0x13c38745c380a6 0xe4a2e1c5c30eea 0xeac38746c98612) (w 0x23d61d7854e91cb 0x26da369c3ab0da5 0x25fc25c493180ae 0x4bc3bb49338756)) (q (w 0x1dd40678754926b 0x33c3b249718f86 0x12d24bfc7d30f0a 0xeac1c849a1890e) (w 0x281603b85c293b7 0xab2153c2a713f9 0x14a61bf85250a52 0x14a2503ca250c29))))) (q (q (q (q (w 0x2bec23042a7854e 0x5d2506c5bb08f2 0x8a44ab4a259092 0x289e3e6817492af) (w 0x842525c43d1465 0xf3c5194a5f805e 0x298e52f82ac94c3 0xff623383fd07d1)) (q (w 0x1682233c77f02e9 0x26944f189e593ca 0x16e411982410f0e 0x1bac2d04ad98f12) (w 0x15a43c346eb8b72 0xac4375857113c6 0x1e2c2978ad90552 0x2b663c484fd0f06))) (q (q (w 0x1baa571c3091205 0x97a375c52f09fa 0x2832585c5690dca 0x2c9606a834d075a) (w 0x296a44bc8970b45 0x296e2dd83ad069a 0x13a25b2cb330639 0xf3c5254b7790fe)) (q (w 0x296e23c8a5a9497 0x2e5e1d683b90ff9 0x2ee623b84790ed5 0x12e25ddc0eb0f91) (w 0x23962dd8a6511ca 0x2f062dd821d137d 0x2f0e3a781450e59 0x2f1e39781450ea1)))) (q (q (w 0x2f263b4844f0e4d 0x2f2e413844f0e6d 0x2c40c38a4113f1 0x2c4017890a979b) (w 0x2c416f812c9217 0xeb4588490b9216 0x113c3eb4b118b76 0x5241dc865a979f)) (q (w 0x1ed43d787b917a3 0x2f4e3de872d0e16 0x2f562e6869d0985 0x27725ebc4771465) (w 0x277617982f907d2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(6,95663820357678),(9,381132868086438622484051445136945460723729),(10,2109610787560398836092710112403473),(14,954875282531164297),(38,100949106390483070995275783),(66,56831352566439494956843066013801676870),(72,16443482301),(76,116560246309013),(86,1058459725644046478),(91,111611168940174),(108,122407096840658888262115334),(123,2941281),(139,113812742340767),(148,309520676712101922135804739615),(149,846786654426053264943509856278),(165,8929206034605851328662),(167,35666779945773584255172634),(179,14905419600110310195234),(190,1324083581899038726),(191,1324114368224616454),(203,127243279689435022388150280),(205,1089997566144528534),(209,62871485144761566481203340),(211,109413823348873),(217,95),(219,247605539200129040543652315170),(220,1342130966965354539),(233,846786654426053264943509856326),(238,124523344187269095199424524),(263,11142585555746422120490),(284,1378133375302656018),(285,34458075464564892649193490),(298,584376614251204040031496110220),(301,1094498968963571893),(303,16443408569),(304,66498742218954119836795020),(325,8966185102140568354862),(326,1026940026482163865),(330,1040456873416392902),(339,1058470169796829354),(350,129207382007995),(361,2028396958341460053294926044348446),(362,14020088509751939129404),(371,258939178969842576031926158982698634018405186378678306),(373,29922832695026113986052102),(375,534854176828931903333271257224),(376,14794739153262386675778),(389,14020088512500382531669),(391,12027664488512367419398),(392,12027736546106405347334),(393,12027736550504451858438),(406,1040456873416532166),(407,299617156656127344562657493030),(420,1094504467595583690),(423,1486237360290627659),(424,747772005199160331514836926478),(425,1486246157188956235),(428,114363102503054),(429,8670987648569556943002),(436,1040450275608510671),(443,1630361895557636173),(446,1026942225639629000),(447,129207784546474),(455,108505261742999670383812678),(460,309519165923766777377276010522),(461,96218677100583),(467,8523422703179806687439),(486,3936251688831021646868733900778557884997058589),(491,12470404365078758055954),(492,2312442308819152052944432278290450),(493,118211393167510),(494,133053592060083),(510,133055739748507),(553,1062978719843983530),(554,118208238706830),(558,129206576603278),(562,30830043550556201469231110),(563,810742502202261534),(565,788217356367347854),(570,173181000990782),(582,2028478672963555933725056765018140),(584,1026942225773822109),(598,15975159623998677270554),(605,2535581007247682056356713288040480),(608,194620672491619),(609,194621209362531),(610,194621209395299),(612,15705358563),(613,16242229475),(614,16242262243),(639,12349390871),(641,20106703344301110340738612848971055138),(642,87971601817742),(645,2434149150677748508063339809095720),(646,15638249672),(647,15638249640),(648,15638003880),(652,1094495120471548054),(656,783714856519188508),(660,1058470169796755610),(669,15906717900),(670,15906717868),(671,15906472108),(674,871543943833138935718927335473),(684,63145348290970495287153816260730904605),(689,108207347141476079723135022),(702,2434178864865468816033824912195636),(703,4192708897484716978948441061965146411800002626),(704,16443654356),(705,16443408564),(731,247614002861602096447494873094),(734,233104384704574),(735,1751936541212688390),(736,111829992268435379989569586),(737,927828394320977935),(738,1787965338231652358),(739,14315123789751604543522),(740,1823994135250616326),(741,1842008533760098310),(742,15089887040847405711394),(743,309521584107447415906389950520),(744,3481969),(745,35666890770370808183767072),(746,3547451),(747,113812742193227),(749,3285261),(750,3318029),(751,3547409),(753,3547417),(755,3416349),(756,3514653),(757,3547421),(758,3383583),(760,19608019702233996015977962838052511758),(762,3514655),(763,157787838201918),(764,14499591230488700059682),(765,14794739135668052885538),(766,126034501461787381667807244),(767,1842006886103498782),(768,113811198918822),(769,3186983),(772,3350823),(773,14499591248083033849922),(774,35667591841224500796080190),(775,2535581007247054731934273276076046),(776,3350827),(777,129661131472797063147208712),(778,237502431215678),(779,3383599),(782,3481903),(784,3547439),(786,936862532685258894),(787,13208891138769618264102),(788,1382641371768307718),(793,3383611),(794,2744635),(797,87421510336535),(798,118761685434439),(799,3187043),(800,2454463750953809599534918059819040),(801,94905289007684416478355482),(802,3219811),(803,13097638698481107927106),(804,14056855885013754511392),(805,14942313105852063088706),(806,70427603630808318149271692),(807,27808651491856696322809878),(808,15052993570294320398402),(809,1090000867498418331),(812,26296350451642499535708185),(813,2454451367624149564049094705676313),(814,3187019),(816,104575551798932479471476767),(819,3481935),(820,3514703),(822,3187027),(823,13651613030074691780723),(824,810743601982406702),(825,292183169117072673797571133462),(827,12654903335411828588576),(829,3514711),(830,8560329705974331457736),(831,2842911),(832,1067482319471370412),(833,3514715),(834,127558852821167),(835,68625614536136685305107811785943744599),(840,133606502392039),(841,10588710354475488264218),(843,94905288935628472513347613),(844,1418702609883955260),(847,13208620922791976034402),(849,3449191),(850,708130115142863265445177409553),(852,842266600015085719),(853,990912325216346257),(854,1860046026913366058),(855,1364650067902414890),(857,3481963),(860,16617155289764583561958767352223170594),(864,129758143275051),(865,134704738697353),(868,100949106390486919353589774),(869,3416435),(870,3449203),(873,279807093712985205293313548320),(874,309520677302469797786337919024),(877,10551947470165694996502),(878,69521315265630145689002184),(881,133605831188693),(882,133605831123122),(884,37783212016548400826384464),(885,2535600817008984079946625629782072),(890,15839617250),(891,129204361674911),(892,13208413754460270772294),(893,230905361449022),(894,1589832797848731696),(895,67963555842068352477073370509482319890),(896,106389936675054051826204704),(1079,1094495120471548102),(1080,783705507583754289),(1081,12322934001327489499206),(1082,1612353544764842051),(1083,1612353544764842019),(1084,8412701700842472407194),(1085,113813011112078),(1086,13208413749512468447302),(1087,3383655),(1088,126451421356128),(1089,126454038577241),(1090,69518842983037269615321177),(1091,10201464921),(1092,120410483581070),(1093,3449209),(1094,3088753),(1095,36574286196931021798768688),(1096,119311240405144),(1097,1094503917638443206),(1098,130869429985993204787527705),(1099,2454463750953551331605987732160544),(1100,37782916783065480691146781),(1101,2454463750953551331603788172034080),(1102,13872496542763753201752),(1103,2892063),(1104,106691171848117653227094030),(1105,227057070751806),(1106,12765709902292852490266),(1107,292183168969494213759305252886),(1108,36574359997413167716614200),(1109,856692290065372727563801321501),(1110,194071721918526),(1111,35666890770368609160511520),(1112,1094503917571113162),(1113,29319698112943136233275424),(1114,2892091),(1115,1035907085978312785),(1116,5829819707767476854814),(1117,3481959),(1118,15680263944040574664742),(1119,207265861451838),(1120,1058466873409683663),(1121,94904034426425421198606367),(1122,8523422700980246069390),(1123,279807093712971686797246021702),(1124,35667481129238159682043966),(1125,1089973376754548886),(1126,1035945575932575886),(1127,3547423),(1128,133603213639830),(1129,3023151),(1130,133603280773290),(1131,235303407960126),(1132,2482463),(1133,279805884528897659532103385105),(1134,783714855579664412),(1135,12348448791),(1136,106389641527148872540037137),(1137,126458199482487),(1138,871572052649789120249944596512),(1139,15436791927),(1140,708130115585585138057680773134),(1141,117659422089262),(1142,8412701699742960402574),(1143,91277847263391892245962790),(1144,91277847263391892245962766),(1145,37783285731457754703839264),(1146,13577312602188029493265),(1147,8670992151613790937178),(1148,118208171557006),(1149,1094498968695120022),(1150,14020088512500382261301),(1151,13577348635934796931113),(1152,118211527385238),(1153,292188005410719009064314601542),(1154,309521583996834513706021339174),(1155,129758144053391),(1156,1062978716488294570),(1157,14429921439),(1158,7490080713748104462364),(1159,3121505),(1160,309517654397566400759662379037),(1161,87971601793177),(1162,3121523),(1163,3514721),(1164,11179150291018728390670),(1165,10588867999156358742048),(1166,3383643),(1167,2892123),(1168,2842939),(1169,3416379),(1170,2580767),(1171,86322065391674),(1172,37783211930970660580843549),(1173,101166882226237),(1174,2028448957264014187371642338213922),(1175,1040449725382910154),(1176,292182261942975501325476028438),(1177,279803768798005842944968622094),(1178,7895927124159992872990),(1179,3121455),(1180,716150962276384814),(1181,120410080493661),(1182,117661569892447),(1183,15975159617400802197542),(1184,11585361456711785209882),(1185,3449175),(1186,3383639),(1187,8322474071),(1188,14362312823),(1189,197370256801854),(1190,96768768712846),(1191,871547570905799729630734385232),(1192,106692057435979169445494806),(1193,3416445),(1194,14362271840),(1195,125356406612143),(1196,98967925784622),(1197,963869287847886934),(1198,14315123807345938333762),(1199,98967590600828),(1200,117660227395642),(1201,86869405261854),(1202,117658348347422),(1203,120960977592474),(1204,96218006151322),(1205,95667176079409),(1206,12617998514),(1207,13023680565607273906190),(1208,7600896314770914394139),(1209,1040451924875935951),(1210,932341340804694166),(1211,2535581007247682056356711945732113),(1212,1094504467595583658),(1213,12986944727638753280032),(1214,3383631),(1215,837756402579406875),(1216,13023824698389683552270),(1217,3416411),(1218,2393557093766934316439944311291926),(1219,12654997916502299557926),(1220,2393581855892376708450113976320022),(1221,114363102445743),(1222,13960339654),(1223,102266259619903),(1224,15369683063),(1225,120960977617103),(1226,127558852591791),(1227,127005338452110),(1228,8929260079443331440723),(1229,1094473126345392158),(1230,108203325499062034197168166),(1231,69519064159294926082064414),(1232,106390084249006641569333277),(1233,120407194779790),(1234,8929278060856559296542),(1235,120407261962382),(1236,981863889644167215),(1237,981870487116439579),(1238,16309330130),(1239,102816149790862),(1240,113812004274351),(1241,232747236229651964539936358414),(1242,8486340030308973068315),(1243,35666779945758189213106190),(1244,12550840490),(1245,114912589840528),(1246,279805884528897661733811388464),(1247,279807093454717274161278091281),(1248,119857237196893),(1249,129206173802669),(1250,15906513068),(1251,14295900304),(1252,3383659),(1253,125908511481958),(1254,279807093712827554014836342798),(1255,792727553399988360),(1256,34156139382775536759210026),(1257,3383667),(1258,3039601),(1259,15200662117169748443192),(1260,113812742193233),(1261,100949475338883040650280974),(1262,8929206034605448298646),(1263,247613398103517356855681761286),(1264,702630268863225915),(1265,86869271273502),(1266,299617157098903254325187248178),(1267,1711471770639171692),(1268,3121521),(1269,129207784661194),(1270,1035948325181448334),(1271,1657452763561164848),(1272,153522700935622380045549748238),(1273,837765196256469035),(1274,1072111686896508104561119322154),(1275,15975632503058324643854),(1276,1035946125889749142),(1277,14020088509751603503133),(1278,129207784259739),(1279,129207783759915),(1280,1058466322848465038),(1281,15772434575),(1282,4219251282054298898613384639799311),(1283,35666779945773584255172650),(1284,13577312602189237444625),(1285,1094498968963571890),(1286,240187873635572358946872336410),(1287,13577312602189237452817),(1288,91278068624314179288088593),(1289,11476926623),(1290,240186966941153587736965496854),(1291,118209245339802),(1292,12507342870528068485154),(1293,127005942472854),(1294,15906611372),(1295,267427389981714209783853432858),(1296,13355929156954310008879),(1297,3416427),(1298,1089970077414260850),(1299,837768498281513018),(1300,8929210537655118815386),(1301,990912325283471517),(1302,309520072249205630018011791389),(1303,1657421977235587152),(1304,14020088508102268911676),(1305,29319845736440270149648410),(1306,1094495120404332698),(1307,13577366650333239574576),(1308,1040449725315760270),(1309,792729752423358606),(1310,1026942225639637192),(1311,8412710711340798976150),(1312,936862535503962271),(1313,86441553675596823252877329),(1314,10066747431),(1315,1040455773166624934),(1316,129204361674894),(1317,299616249703458678613349761050),(1318,932356186829086879),(1319,126455783997590),(1320,62871522038253562660790412),(1321,777464127920110809494598336554),(1322,87971601793169),(1323,133606434889882),(1324,102815948423322),(1325,2170458015464327364676516808105998),(1326,1094491271777910962),(1327,96768768688283),(1328,284755528881373903497283764250),(1329,846779546095444138),(1330,106389641527148872540094481),(1331,3023201),(1332,37783212016548399215509552),(1333,1094498968963555482),(1334,1058466322915647686),(1335,96218677125262),(1336,10588867999156358807584),(1337,1967626492090138439948779473027094),(1338,309520072249205630018011766801),(1339,120410617782426),(1340,86441406115155582617075737),(1341,133605831098555),(1342,133056142303399),(1343,309521584070553927758970847288),(1344,37783396492988639521259576),(1345,35666890770370808720637984),(1346,15638143153),(1347,37783285731457754301284414),(1348,113643639274794003626524728),(1349,133605830910069),(1350,8486475169637500305608),(1351,14765744338),(1352,134156727500883),(1353,13356005721448725102666),(1354,109412682498185),(1355,7505036313164029066113550463688767),(1356,6937128844259199331200007646961686),(1357,35666779945758189213138966),(1358,856686849419560108616812060701),(1359,134702725243050),(1360,10588867999156090306592),(1361,708130114515660456140170567702),(1362,86441664356061815668711446),(1363,515043509127709532471063355532),(1364,1040449725517127830),(1365,1878069771875614780),(1366,13960339611),(1367,3121511),(1368,20771641895413477735266988153133924386),(1369,134156727894203),(1370,13577312604388663763017),(1371,986376289995956366),(1372,1906774311216573471323296314376214),(1373,968376186144219199),(1374,4650209049288324325023103379510474073292103762),(1375,13577312604388730871887),(1376,12987449133546267705432),(1377,106389936675054052161355801),(1378,6420115518126182506542),(1379,129207783759947),(1380,228706338193470),(1381,309520676712115437332733362205),(1382,129207784677578),(1383,37783285817035493875367996),(1384,209464884707390),(1385,37783285817035493875613758),(1386,2393564522011669832017055712542742),(1387,35666779945773033895313434),(1388,38884503164320174429698103823376515102),(1389,120960977551517),(1390,114852565094403134571905113),(1391,1026924630433398941),(1392,1058470171944542412),(1393,2393604140324610122254865685676111),(1394,32245773834903729331148669626335220712184117264418),(1395,106691171848117653227126806),(1396,11946762406),(1397,117659421843502),(1398,1058466873409659034),(1399,6937099130071479023229522543820815),(1400,13614134027244725272656),(1401,279807093712985205293582057552),(1402,1094500068944937170),(1403,113643491664796120766554137),(1404,133604756594787),(1405,12802477288001504935968),(1406,13577348635934058946608),(1407,104575551798932480008347677),(1408,8523413693231168815209),(1409,833261600119259182),(1410,8966176092744169619654),(1411,1035929081311772840),(1412,309520677413177290974124556348),(1413,133605830893746),(1414,8966176092744169717970),(1415,8486475169637231820950),(1416,240186966904296145429062623246),(1417,120410617757883),(1418,20771479616325677961960456857401491490),(1419,111225787599529900205940815),(1420,252563344724350999822212415494),(1421,104576695506072249255059485),(1422,114852565094406983399596124),(1423,127008760471591),(1424,292188005004845597398445711422),(1425,12323339323644752551950),(1426,2170458015464327364691360416505873),(1427,1927607168686342206),(1428,1094495120404332701),(1429,1094504467595583531),(1430,134706080940236),(1431,133602609111139),(1432,931042135182654066981213962281),(1433,127008761258150),(1434,1967626492089843292043600120201238),(1435,52594213549816990774181916),(1436,14020088512500852293692),(1437,13651612996539452907570),(1438,122105197404643204859756578),(1439,783714856116535324),(1440,532377691032703401500782886926),(1441,103366643761309),(1442,129205234262173),(1443,127008760471623),(1444,6369280803736156874078513518837819),(1445,846785747288966696202599587919),(1446,129205167038618),(1447,13577366650333038248013),(1448,13577366650333038239821),(1449,8929264583050610270409),(1450,1058448728716075162),(1451,916182623360171380288575553618),(1452,133603213639846),(1453,106390084249006641032462365),(1454,1010196854678518976518088622146),(1455,1094503917571096746),(1456,309517654397566396361548759069),(1457,87971601793039),(1458,8523413693231168807078),(1459,14020088505352482938909),(1460,106390084249006641502658640),(1461,8929282601847367581903),(1462,20771641885508748347590385332159676450),(1463,292183168969494213759305244697),(1464,65288783422205408773849233),(1465,240188780772735502628161847322),(1466,282281160255261593010564563010),(1467,15237542086821637013542),(1468,282282369181081207639739269186),(1469,8966153550553823953064),(1470,856682920336854876226505072655),(1471,13097638680886774136866),(1472,282282369181081190045405478946),(1473,932332544577454225),(1474,1044962122311327951),(1475,8597223195222067519686),(1476,114363102478511),(1477,1967626492089843292043600120168462),(1478,1103511116020621519),(1479,114363102478481),(1480,106389641527148872808505361),(1481,12349390899),(1482,123615100291544634567647238),(1483,113256207884305),(1484,1860049874935595070),(1485,1058472920455184591),(1486,129207784571087),(1487,8670987642520161861678),(1488,1058466873409667279),(1489,986391685037899933),(1490,29319808829438021958082586),(1491,133605831155925),(1492,15532703510497325809752),(1493,936862535235526815),(1494,119861331804371),(1495,1040428282691272873),(1496,103367400751576146292432918),(1497,94905289007702009469853725),(1498,86441553689108172293513230),(1499,5829873742162616893457),(1500,85768417288283),(1501,87421577068602),(1502,121510062260368),(1503,1067482319471370445),(1504,279807093454690238819551412241),(1505,6420169582762187407393),(1506,8966135553749446967503),(1507,6862891440531216744481),(1508,702645111263797276),(1509,981868288160776281),(1510,64987511373657061065023647),(1511,837722862978023449),(1512,299615645461932319828600889361),(1513,69519654779405142975774766),(1514,282281160255261575416230772770),(1515,37782510941183411468107802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s932943,get4 s932943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s932943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ee43ac84871051 0x2f662b9885c9773 0x2f6e39285730e41 0x225a5eec5731049) (w 0xab244bc5bb0b72 0x3ac5efc12f0062 0x16ec2dc898497c3 0x19de33b8bb0930b)) (q (w 0x2b562dd85b915a9 0x296a5f1c0331469 0xc245884a5b828e 0x2a462b88a9097cb) (w 0x2702525c1451495 0x5244df49c19772 0x288c5494be7889e 0xe0c19d83be97d3))) (q (q (w 0x2fb62c388a297d7 0x64412683730d71 0x16c42d7854903ae 0xd9c56d46b98a96) (w 0xf0417983c297df 0xf0e1d584b68783 0x1de25f8c4fd0a95 0x3a42364bf3869a)) (q (w 0x232629788c897eb 0x146a5fbc33f0a21 0x11dc3bc4bf9836a 0xd5c5df834897f7) (w 0x4343a54357898e 0x14fc44c81ef03da 0x22c244cc78b0a5a 0xd5e1ab8bbf86ca)))) (q (q (q (w 0xf925fec1a904e9 0xbd418c8af506ce 0x266a5ffc4c70efe 0x1b9437185251132) (w 0x131c3bf837f05fa 0xc741ef8567081a 0xd9c3bc84a1006e 0xe41bf8bff05fa)) (q (w 0x1dd4263877f068e 0xbe4458489986ae 0x2ffe58582729337 0x2ff427a4c01847e) (w 0x10b46008467030a 0x1dfc18e899b15ea 0x14ac1a481e506ae 0x1da4cdc4c71132))) (q (q (w 0x81c10085c3042e 0x300630e85bc97fb 0xac3b7898f17fa 0x6bc50181cb039a) (w 0xcdc19888990a56 0xc644b28357127a 0x131c4cd8b3302ee 0x144417988b086af)) (q (w 0x131c27c819f0072 0x160a44cc3571126 0x8744e643ff87fe 0xd9403b87070b86) (w 0x224c27d898f1406 0x14ac1ab84f902ee 0x131c44c85250a5a 0x15a40c382410ede))))) (q (q (q (q (w 0xbd419d83430b06 0x224c27c819f0a22 0x7a40b7878506ae 0x14941bf853f03de) (w 0xe7a1abc4c71132 0xac03b489986c2 0x22f42de493d866e 0xa1c06148bd897e)) (q (w 0xcee19d85109337 0x273621e84430e71 0x27343a3843f106d 0x201c227873497fb) (w 0x30165fe88151807 0x11e41dc8afb15fd 0x2bee2dd8769106e 0x16c2603c6bb0a91))) (q (q (w 0xcd45464c09922a 0x22ec2744c0b885e 0x2abc2744c0d8d9e 0x303e018820c955f) (w 0x1dea608c24304e1 0x304e3948789089e 0x2c450b806308d5 0x11ae1678c13180a)) (q (w 0x1cb43d7844f0f79 0x4c2235c2cd08d6 0x2ac50bc12d005e 0x11ac60bc151182b) (w 0x1d2c1dc8b5a9833 0x4d40ac81550e0e 0x255c16482e296b7 0x100412c809908ce)))) (q (q (q (w 0x1a9c48b8b5b1336 0x61c3c084fd09d6 0x9d417f81770302 0x2bc21882730866) (w 0x1e243c2843d0eee 0x263c3bf877b0f16 0xb3c23582871832 0xa3c21b85b90b76)) (q (w 0xb24163846688d7 0x24260e589089833 0x1e0a607cc0f0425 0xd4410183910d82) (w 0x1c1c3ba85c3075a 0xd464c781b30ede 0x16143c083570f0d 0x67c10946c18b0e))) (q (q (w 0x3ac47c4c1b834a 0x118448f897a983b 0x29341d08347074a 0x229a48fc49f00d2) (w 0x60c0ba4a4d8612 0xab20c1c4d90992 0x11b44e04c1f838e 0xc042854c2188e6)) (q (w 0x8a285c4d305ca 0x308e21980c7066e 0x2fb644e8bed0dad 0x99a064c0950191) (w 0x16cc04682330ae2 0x248c4a981010536 0x2eb2612c2b70bce 0x273460144298852)))))) (q (q (q (q (q (w 0x19862518660939b 0x194a5d6c49f1761 0x128454e465389b2 0x2c6e2518b1a953b) (w 0x22aa352c4a90d49 0x12645b448ab8942 0x23a625188e896d3 0x74a250c4a11695)) (q (w 0x126c36941d38b1a 0x58e0b182ea8da7 0xf62175c9ad15e9 0x135c2be43d985d2) (w 0x2bd621f8b6e8afb 0x142a592c1471649 0xbcc36e450b8612 0x2c5626a8b148dbb))) (q (q (w 0x2ac25a5c4d316d9 0xed400a4ab189aa 0xed62698502802b 0x2f4a253c4a70be1) (w 0xb344fa45038366 0xb9e2c682e68be3 0x74a474c2cf11d1 0x126c4ed41d3893e)) (q (w 0xf0e24d83c293b7 0x2942499c49b1265 0x126c59049f582a6 0x5622680148937) (w 0x2d6a45ec58b1179 0x127c3434a5182a2 0xb9e24f82e68d0f 0x29412586290471)))) (q (q (q (w 0x15842ad845f0106 0x16e425f83cf175a 0xafc2c142398b76 0x20e409d876a8497) (w 0x1b942c18568893f 0x18a627e84e68b07 0x2c4445380490c75 0xc74449463b8b72)) (q (w 0x76e0ed892c9643 0x3fc07e8481090a 0x2982047c0d3011e 0x12d2069c46b01aa) (w 0x16ec48840fd922e 0x200c1d6872481ff 0x1c141d687548903 0x11ac15b80fe890b))) (q (q (w 0x24b614081749223 0x1a742624a61850a 0x21fc37f84a109da 0x19cc344897d128a) (w 0x1bfe2dd85b90966 0x2162581c2851605 0x9ca5adc8030612 0x16ec5164b6d84ae)) (q (w 0x1a2c4a98a30945b 0xf1c25e856c96df 0x18ee184863a9763 0x34a5e9c0391199) (w 0x2e5c38f40d388f2 0x23962dd84b911ca 0x1282601c03514bd 0x261e2dc8309130e))))) (q (q (q (q (w 0x26262dd85b91311 0x2cce27a8b330a21 0x2652613c52f0f15 0x139a614c4fb05fe) (w 0x1a8c44e841d0aae 0xe4c332888b1286 0x20d440383af0612 0x220438a8939106e)) (q (w 0x11ac16685bb0b72 0x2f9439146658092 0x20425f2c801102a 0x11ac09180b10c76) (w 0x293231dc3ad026a 0x30ae1d58a4d8b72 0x7c2616c3ab0ef5 0x30640228783037e))) (q (q (w 0x5143c5874b0a5e 0x1dec47084b90e0e 0x16ec61685490a5a 0x245c36f85d108d6) (w 0x1e143c484fd0dc2 0xa1c39481870f02 0x303c0c0828108ce 0x6fc3c14c2f859e)) (q (w 0x1843c582110a5e 0x11ac2dd88e10e0e 0x15243bd82cf0f0a 0x1b8448b86df0ba2) (w 0xa0423382870e52 0x169461787750302 0x61c3c0878509fa 0x16e43c4846b181e)))) (q (q (q (w 0x78c03c41bf859e 0x238438380610422 0x1dd40df83a50ef6 0xa043948467185e) (w 0x245c0c085bb050e 0x16e423585a50dc2 0x1e043c2878909fa 0x6fe1678c0f030e)) (q (w 0x15e426283250c8d 0x173c53f84b31462 0x1d2c24385b50a6a 0xac460c877b0f16) (w 0x13a427581bf05c6 0x1b8443f8953122e 0x16e42d286d70db2 0x6040bb846b0b76))) (q (q (w 0x1e2427e877d0ee6 0x303c0c387810f0a 0xe41cf41bf859e 0x1c1c0308a6f0b9f) (w 0xe941d583b90eea 0x9445bf46478ef6 0x153c2d984c50322 0x21fc2e8895309d2)) (q (w 0x1a2c1e6852f0a6e 0x12cc57986890d1e 0x1e2c3a584870c8e 0xb8c1588c190ef6) (w 0x1e0427e81bf04f2 0x1db43be87850f12 0xb3c2dd85b90ee6 0x61c0c0817708d6))))))) (q (q (q (q (q (q (w 0x9445c041bf981e 0x1a34445889d15ca 0x216427e886c8c8f 0x29fe031850494df) (w 0x6fc51dc0631475 0xcbe2dc832e837f 0x2904572c0390421 0xebc3f98939185f)) (q (w 0x6fc0a982cd0e2a 0x1a46174939874a 0xeac1dc870f185f 0xe940df81531272) (w 0x1c7c6178b969273 0x54c1d289391066 0xc2437f4939837e 0xf1c1a38bcd1022))) (q (q (w 0x3545d28479141a 0x1e7c0bb846b164a 0x1bfe0c388530fd2 0x2c96076863b0265) (w 0xd1c1e88bcd1021 0x2e9450686ff078e 0x1ff4592882301aa 0x214c09a846b0782)) (q (w 0xf4638f8833030e 0xe8c43d88f90641 0x1bfe1088039006a 0x61c3b2806307a2) (w 0x6fc0a9814d181e 0x1a437f43d19272 0x267237fcc0f030e 0x15cc53a4b258b72)))) (q (q (q (w 0x216423585bb056e 0x23a5d2c71b10aa 0x15d42e4865106f2 0x23e21bcc4d71026) (w 0xfec03183e901da 0x61c05889f90866 0xc0c02683788aeb 0x88c13f85750fde)) (q (w 0x17342fc86230c5a 0x7640c8825102ce 0x153c2a485a505fe 0x222c592887510ee) (w 0x17ac4be887f0ba2 0x1a24347868d09ae 0x16e425c86410d2a 0x5dc23582cd0b76))) (q (q (w 0xbd41f4437989fa 0x15d447c831f01da 0x201c03180b113f2 0x300c47c4575830e) (w 0x61c4068c0380c6 0x2bec4134c2f981e 0x23e40768c31878e 0x1c8c03180b113f2)) (q (w 0x15d46178379102a 0x53409a8c0f030e 0xf4449c81bf02a6 0x268c41343798dfe) (w 0x18c52680d30136 0x215c400883710d2 0x1082069c18708d6 0x59c2ab85c9013e))))) (q (q (q (q (w 0x64412887330ffe 0xc2418684d703b2 0x15242d2887510ee 0x2c9444e84e90a9e) (w 0x25142dd85b909fa 0x1a3c2e8868910fe 0x12e45d2868d1116 0x61c0bb846b0b76)) (q (w 0x206404d89a28aeb 0x199418489871312 0x220441787f3106a 0xde420780d30aea) (w 0x4d40c3817708d6 0xf4449c8c0f02a2 0x34e0df81530dfe 0x10742cf83f112b9))) (q (q (w 0x19ec36b85bf0c26 0xe3c04f80a50172 0x262419786a710fe 0x1ce43f98309164a) (w 0x1e5c3f0882b105e 0x2962dd85b91102 0xc240c88ab11005 0x153c2a485a5060a)) (q (w 0x2c9444e887510ee 0x244205cc5b909fa 0x216415b8a751562 0x1e6c3f2846b0b76) (w 0x141c180801486f3 0x1fe438d8af706f2 0x174444580b90e7e 0x1a24347868d10fe)))) (q (q (q (w 0x11ac2dd80a50972 0xf4449c813502ee 0x61c0df815102a6 0x21b2052cc0f0dfe) (w 0x13b4262851516c2 0x1a242e4887f0d36 0x12e400288b3013e 0x20dc5f28309149a)) (q (w 0x1fb442b87471002 0x16e420780a50f46 0x61c0bb846b0b76 0x54c0a88135181e) (w 0x154c37f8939037e 0xf8c618409f81a6 0x205439180b113f2 0x1b428a8390814b))) (q (q (w 0x58c34e808f098a 0x153c18181d90b9a 0x17440268b2509d2 0x9ec2f5897d10fe) (w 0x1a54344868f04fa 0x1c4425c86d30cb6 0x1f7440487350fde 0x16e460188070f26)) (q (w 0x5440bb846b0b76 0x29427e85531272 0x5340a986ff01a6 0x303c0c381bf026a) (w 0x1361e8809f185e 0x2c941818ab10ed5 0x1b4c13e868910fe 0x13f432d84b90c82)))))) (q (q (q (q (q (w 0x1c9c3b087550eb6 0x1343b487530e9a 0x54449c83d10dfe 0x11ac2dd85b9029a) (w 0x4d4607818702ee 0x2ac43c5404d837e 0x153c2d283030322 0x21fc2e8888b164a)) (q (w 0x1b4c344868f0d1a 0x16ec2dc84b90c82 0x1dcc09a817708d6 0x1e043c484fd0eda) (w 0x6fc6168c0f030e 0x1b6167804d0f0a 0x1dea047c5650995 0xb3c026877500da))) (q (q (w 0x1c1c03083a080db 0x12e4532809f874a 0xcbc37082ff122e 0xb3c2dd85b90b4a) (w 0x29627e813508d6 0x12e453282ff013d 0x1b8443f8917164a 0x11ac16785bb0dae)) (q (w 0x1a243238b76813f 0x244425a852f0a6e 0x16ec2dc82b7090e 0x153a05cc4fd08d6) (w 0x1ca42e881591172 0x12d457b81910d1e 0x16ec04f84870172 0x1db43b9813508d6)))) (q (q (q (w 0x29427e82cf0efa 0x15241828ab0813f 0x14bc2d5864681a7 0x13a42a78549043e) (w 0x1a24347887f0ba2 0xee4470827d0c82 0x55c0aa87070e52 0x16ec2dc809f0e96)) (q (w 0x1db43b9813508d6 0x1dec27e82cf0efa 0x1e240df81770f16 0x1e1460781870f02) (w 0x27e03682cf009a 0x1b404f80a50ef5 0x1343c287890f02 0x303c0bb8187037e))) (q (q (w 0x17c22e404d859e 0xeac1dc87a90e16 0x11ac2dd84b3074a 0x1343dc828f131e) (w 0xe945d0406d859a 0x2afc2a487ad0f52 0x1b423985a908ee 0x27e166804d0f72)) (q (w 0x11dc3a786ab0f59 0x1472052c473090e 0xe7c2da83470526 0xee4032870b014a) (w 0x2c5c2a487a9074a 0x263c04f87b70a5e 0xb3402687b9051e 0x15240528ac4813f))))) (q (q (q (q (w 0x38c48941638b5e 0x1d3c3d68503029a 0x1b42438477014a 0x27c0b1852f0f6e) (w 0x254c2e889170f5e 0x1b6436f86e11392 0x138427e85a50dae 0xa3c4c7846b0b72)) (q (w 0xb3402687bd0f72 0x1eb40a68a2a813f 0x11cc24384770e9e 0x9a40a682e281c7) (w 0xadc27a85690e9e 0x1eec2da84c70562 0x141c2b885731562 0x16942d184fb0a12))) (q (q (w 0x1a2c34689531116 0x1ee423585b900da 0x1ed43de87a70f1a 0x263c3d780e3013e) (w 0x58e166804d051e 0x222c28d8af717a9 0x6fe344868d1392 0x1143d4805f00f1)) (q (w 0x12cc38583a50756 0x2c0c39681bf11c2 0xa4c15a82e3050e 0x2c7451888fd0562) (w 0x1ec43c6846b0b76 0xb343dc852f0f7a 0xa3c026898f029a 0x1c2c5568b82837f)))) (q (q (q (w 0xe941d583b90f52 0x6fc37889170966 0x38c3dc846b0b76 0xb34026828f131e) (w 0x4d460a8bc2837f 0x14bc0df874f1222 0x263c3d781630f6e 0xb3404f87b9051e)) (q (w 0xb3402687bf009a 0xc1c302817c813f 0x2e42fc801502c7 0x9ec51685371562) (w 0x1c2c15b891104fa 0x5440a9874f0e5a 0x11ac2dd8135029a 0x1efc3d387b10f1a))) (q (q (w 0xa3c4c7809f0f5e 0x1343dc87bd09fa 0x58c27440b9859a 0x2ac432385f90ac6) (w 0x1ec43c6846b0b72 0x14dc3de84fd0f4e 0x16cc128868910fe 0x1edc036868b12a6)) (q (w 0xb8c15887b90a5e 0x1ebc07187b50172 0xa3c4c787bf04f2 0x58e04f82cd009a) (w 0x6442748afd16f1 0x16cc2bc8163031e 0x21fc2e889531672 0x1b4344868f0d16)))))))) (q (q (q (q (q (q (q (w 0x16e429a852f0f6e 0x1ebc07187a70f62 0x13f4147898f0f7e 0xb8c15887b90f7a) (w 0x13416687b50172 0x1892036c09f04f2 0xee43d4870b00be 0x2bcc0b1c3a50756)) (q (w 0x1ed427e80b900da 0x1ef43dc846b0b76 0x263c3df87af01c6 0x1b6166804d051e) (w 0x1c2c02f81530c49 0xe941d583b90f52 0xbfc00a40b98f5e 0x18b4582822304fe))) (q (q (w 0x17e43dd83230c46 0x64412885731562 0x14dc3db854f0b3e 0x1ecc2dc8af30a5e) (w 0x1ef43d387b10f1a 0x1a34445868f0ba2 0x1ee403680b90966 0x1ebc2dd87bf01c6)) (q (w 0xb34147898f013e 0xb8a00ac46b009a 0x16cc15882b70a42 0x1a2c4a980150b3a) (w 0x1ebc07180b90966 0x1ef404f82790f7e 0x16ec026898f0f72 0x5623582cd051e)))) (q (q (q (w 0x13042ae86910f75 0xa4412685c70c7e 0x28dc29b85b30f6e 0xb343d8878d0b72) (w 0x85c2a6852d09c2 0xb342ce87bf002a 0x1a2c4a9868913a6 0x16ec259868f0ba2)) (q (w 0x1efa026c50908d6 0x141c02685a31562 0x1e9c3c685b90a12 0x1534346888b059a) (w 0x16ec259868f0ba2 0x1ef400a821708d6 0x2943df404d859a 0x27e17f84f680db))) (q (q (w 0x1eac3968149114e 0x9d404d8abb0156 0x16e458182310332 0xa3c4c780b908d6) (w 0x296166870b002a 0x2940b780e312b1 0x5405c804d00da 0x13ec166828f131e)) (q (w 0xb343dc82cd0f5e 0x85c05c854e809b 0xb34147898f002a 0x38c05c8af1009a) (w 0x16ec3d787bf0f72 0xb34147898f08d6 0x11ac2dd89bc809b 0x1ebc0718015042e))))) (q (q (q (q (w 0x13f4147898f0f7e 0x1ee402687b50f7a 0x1ebc3dc8163059a 0xb34147898f05c2) (w 0x11e45b9404d802a 0x1c1438980d500db 0x2dc09a814d06c6 0x1c3c034846b0b76)) (q (w 0x13400a822b0e0e 0x1c3c5208347059e 0xee41d5822b0e0e 0xe940268015059e) (w 0x5dc4408988814b 0x85404d8807105e 0xe44ba88f9132e 0x2eac5208aad05fe))) (q (q (w 0x8ac38a83af0fe6 0x13400a846b00c6 0x1fca0b1c0a5074a 0x1dea0bec715075e) (w 0x29616780a502c6 0xc6c01c839b133d 0x540528217059e 0x1320b1c2ff009a)) (q (w 0x25408741bf80ce 0x11cc3a587291832 0x19cc09a81470292 0xb40b18777114e) (w 0x6fc1d0839f05fe 0x11ac2dc809b0ef6 0x119c1158707014a 0xb3c00a8229044a)))) (q (q (q (w 0x61c4cf4163809a 0x29410b827502ee 0x8a411284670502 0x88e1678015009a) (w 0x19c0b183a105fe 0x11dc3c54163809a 0xb3c23585bb0966 0xc244ca878084a3)) (q (w 0x26c111429185fe 0x153c27d82910846 0x1a2434789450ba2 0xb3c2dd85b904a2) (w 0x13400a821708d6 0xc241114293814a 0x119c1408a1b0f02 0x540268229044a))) (q (q (w 0x39c0844223859e 0x1ca460c8095059b 0x51c0a484730e96 0x16e44538673026a) (w 0x119c115870708d6 0x540268229044a 0x1572180c09b059e 0x8fc4e9878713c6)) (q (w 0x9c425e86bb0466 0x13ec0c384f90a9e 0xbfc18482910f02 0xa4c3bc82230602) (w 0xa0405282170b72 0x134114822508ce 0x1e22111c2cf002a 0x26543c0829189fa)))))) (q (q (q (q (q (w 0x1a3c2e8854f09f6 0x16ec057872911c2 0x1c1c052821708d6 0xb3c00a804d0456) (w 0xa34073835a8527 0x1ca43bc874b1336 0x9444d28135028e 0x245c27484b911c2)) (q (w 0x153c35d86c510fe 0x5dc10484cb0522 0x9d43c0823f04b2 0x16ec2dc8a1b04e6) (w 0x1dfc052821708d6 0x119c140822b0e0e 0x540268229044a 0x8fc2664291859e))) (q (q (w 0x61c27a82711492 0x13ec3c484fd0f02 0x2c442e880490a9e 0xbfc47081490d1e) (w 0xa4405782930e52 0x11ac2dd82230eee 0x8ac38380a5042e 0x8a411284670502)) (q (w 0x1dec1678015009a 0x58e16781630eea 0x21fc2108bb109d1 0x153c3bb86bb128a) (w 0x1e0417f84fd0526 0x26c0bb8187133e 0x16e411f827304e2 0x29410b846b0b76)))) (q (q (q (w 0x8a411284670502 0x1dec3c48015009a 0x155c2cf4223859e 0x21fc445842109d2) (w 0x1ddc35d86bf128a 0xbfc27e82930a9e 0x5dc0c3899f0f02 0x85c23585bb0b72)) (q (w 0x1e24052804d002a 0x264a149c09b059e 0x1ca43bc80af07ce 0x12cc470825108e6) (w 0x1c1c052846b0b76 0x271c1e082cf0ef6 0x13400a822b02c6 0x2ccc52484cc8603))) (q (q (w 0x17442a784fd0f02 0x6fc14983010d1e 0x8a43c480a5042e 0x5411583c10ef6) (w 0xb3c3c3804d02c6 0x11cc4608778837f 0x13a42598251134a 0x1aec362887f122e)) (q (w 0x5dc1f384fd0a9e 0x286c13a82910f02 0x11ac2dd85b9037e 0x119c14080a5042e) (w 0x1dec3c48229044a 0x58c4e383c1059e 0x58e02680150456 0x15c40c3888f0f01))))) (q (q (q (q (w 0x58c11f822304e2 0x29410b846b0f12 0x8a411284670502 0x58e1678015009a) (w 0x14fa0dfcba90d7d 0x21a2111c52506fe 0x153a128c85509fa 0x85c23585b9037e)) (q (w 0x5d20dfc0a5002a 0x8941408291909a 0x2d9427c41a18342 0x1340d080148527) (w 0x13342b284708343 0xc1e29789be8603 0x215c52689ed1001 0x17442a784fb132a))) (q (q (w 0x229c25c82ff0d1e 0x26c09a8815106e 0x3b447c8133025e 0x11ac2dd85b900c6) (w 0x2940268015042e 0x2eb4403432f82c6 0x149a1adc8351032 0x26fc42f83798a5a)) (q (w 0xdc0a48bb90976 0x20dc43680df006a 0x85c23585bb025e 0x1c8c031832f014a) (w 0x1d1c02680150456 0x142a1c7c1630156 0x4c2a78801032a 0xdbc2f185d1123e)))) (q (q (q (w 0x283434a868f05fe 0x229c4df80d508f2 0x20dc3b483c911c2 0xe3c09a814d15f6) (w 0x1c8c4138747102a 0x2c43d187ed1096 0x16ec2dc809b0156 0x58c052821708d6)) (q (w 0xcbc02680150456 0x10c44e388908027 0x283440a8347179a 0x1da41e383cf01aa) (w 0x4d40a6815115f6 0x8ac3918275014a 0x58c41b832f104e 0x21340ba823f10d2))) (q (q (w 0x540268229044a 0x4c40d0801304e6 0x4c0b1804d00c6 0x9d410581308027) (w 0x13400a82dd05c2 0x20d2197c1630343 0x15b43a2872111c2 0x2ac27484bd0aae)) (q (w 0x540bb822b02c6 0x245c43f826f009a 0x251421083c70d8a 0xcbc04d85b90d76) (w 0x6fc2b8846b0b76 0x238441741bf8026 0x2ac0df871b0e7e 0x540c3822b02c6))))))) (q (q (q (q (q (q (w 0xcbc3628917009a 0x22020dfc46b0b76 0x1c6c39f836f91c2 0x1b1448b81bf09fa) (w 0x2ac009846b0b76 0x540c3822b02c6 0x207a0dfc32f009a 0x21441e4852706ce)) (q (w 0x1f942968a371696 0x91453784fd0f36 0x2514344836e871f 0x20f44ab838f0842) (w 0x153427e871b0e7e 0x16ec2dc81bf0a9e 0x4c052821708d6 0x8ac0b180ab0136))) (q (q (w 0x13400a8209030e 0x238440341bf865e 0x13f42a786c5122e 0x6fc3888735101a) (w 0x85c23585bb030e 0x2c40558013014a 0x1341158163065e 0x15cc40b4013802a)) (q (w 0xb8409740a59026 0x540318215006a 0x4e0098163009a 0x9c411f84cd1665) (w 0x61c37b81750502 0x541128229108a 0x1b20b1c013009a 0xb84098406d8b76)))) (q (q (q (w 0x58c01b88cd0162 0x6fe00a804d00d2 0xd8c41180d500d9 0x23344198765068e) (w 0x23e40978135029a 0x4c2358069037e 0x20ca034c04d02c6 0x1c7c099812f0c76)) (q (w 0x1ff40b188530456 0x4c00a804d00d2 0x20ca0dfc04d00c6 0x108c4a2868911ca) (w 0x1d0c40881430612 0x68404d80ab0162 0x1ff40df80df0eca 0x8ac38f885300d2))) (q (q (w 0x11ac2dd85b902c6 0x1e14009804d002a 0x225a009c2cf0026 0xafc0ba4015889e) (w 0xafc4b6404d8582 0x58e057827280d3 0x13220d0c2411615 0x2d640dfc583030a)) (q (w 0x121c44b42158482 0xe9451b42cf889e 0x12fc55785b0865f 0x2c521b7c5b90a5e) (w 0x6645ac438f876e 0x1364530439b96f6 0x21242b9884e876f 0xf260ba83c1909a))))) (q (q (q (q (w 0x5d21e8c4d902e9 0xebc3ff43e7847a 0x24542af43f18e42 0x219c2b98862883b) (w 0x15744ea854a88d7 0x140e2dc84bf09fa 0x1e1a290c1d5036d 0x13f42d0456393c6)) (q (w 0x15d61f185668adb 0x11ba066c0cd0b95 0x87416945eb81d2 0xee42a4854d0326) (w 0xf9c03441938026 0xb4e117822d08ce 0x64c383815905c6 0x28c415882b90576))) (q (q (w 0x1a3c34585d112a6 0x1db43bf80130ee2 0x64e29782870efa 0x2e4215dc77f05a5) (w 0x2bc06342d38b76 0x119c21e80190eee 0xb8c16082bf0f12 0x4d42fcc2bb086e)) (q (w 0x1dc42dd84b70966 0x119a302c2870026 0xb0415f807b0032 0x4d415d82e300ba) (w 0x16ec52885f88c27 0x12d414380130ee2 0xe941d587750c26 0x64c16987070c0a)))) (q (q (q (w 0xa1c00987710b76 0x1ddc21e87888327 0x14aa302c0af0bf3 0x29f4219461386ca) (w 0xdc21e852b0eee 0x1dc421b8b4d0f12 0x61426546238026 0x188c12083e70446)) (q (w 0x1dc4120877f039a 0x188e3c1826f0026 0xa1c311860504e9 0x18163bd87290326) (w 0xa1c30281630bf1 0x1e1a2fcc77b0e52 0x18161e383cf0ad6 0x14fc30282f90495))) (q (q (w 0x1de44e18527130a 0xabc06580f1006e 0x9cc04d81cd12da 0x1e0c14381630eee) (w 0x4c3b887290326 0x18161b38b128497 0x10c453e837f0519 0xdfe057843504ea)) (q (w 0x18143bc83cf0eee 0x7343c3877f078e 0x1b5c44e82e68c0b 0x274c1d5867b0d06) (w 0xf342af84b30da2 0x16ec2dc878913c6 0x64c3be876d0ee6 0x9043c382330e52)))))) (q (q (q (q (q (w 0xb9e00987710496 0xfec2198a7d054d 0x2bc1bf827507d2 0x1dfc22c82e70eee) (w 0x92c1208605039a 0x1ca414381930f06 0x149a125c0130ee2 0xaf415689c3143a)) (q (w 0x92c3bc80f106ce 0x1ca40c98783039a 0x1dec2fc80130ee2 0x27a451b41938f0a) (w 0x1e1c3838b1d0772 0x90410b87830576 0x25b41718b450f12 0x1dc416181550f0a))) (q (q (w 0xf9a125c2870026 0xa9e15782ad058a 0x1d2c394824b0ef5 0x8f44ab41938326) (w 0x8b411783e68497 0xb9e1e684b4858b 0x295a1bfc2c31685 0x1e0c3c38527006e)) (q (w 0x28b4296852f13c6 0x4c3b88c1301fe 0x51405a82b10f0a 0x17e60c9877b0e96) (w 0x12d41e688d50f0d 0x5142fc8789089e 0x4c3b885bb0e96 0x1dec3be876d0ee6)))) (q (q (q (w 0x1dc41bf87850326 0x192458e45f98026 0x119a302c5bb089e 0x1dc414082850382) (w 0xaec17146238026 0x1c1c3a582c30c46 0x1dc409a8149028a 0x7343b842bb8026)) (q (w 0x12f454546238026 0x181428d85af0f0e 0x254c31187830a5e 0x1e24344868b1392) (w 0x1dc42dd8c13096a 0x6bc3c280b50026 0x1dec0c985f90576 0x17e65338a368577))) (q (q (w 0x16842ad83ed0d71 0x1b3435d86e70b3e 0x146c35889c91116 0x1db43b989a509fa) (w 0x1e0c29785b90efa 0x16e44f246058f0e 0x2ccc56c87808c47 0x23543c28279099a)) (q (w 0x119c16082a904d2 0x189600987710502 0x1e0427084cb13f9 0x274c2ae84bd1666) (w 0x278c60985a30dae 0xab411982690c4a 0xa1c13c85b90552 0xb0446a87870f12))))) (q (q (q (q (w 0x4c3b8828108ce 0xaec2e68b5c8c4b 0x1dec3c585790af6 0x168c2d28af70a0e) (w 0x16e43be876d0ee6 0x7443c2872904f2 0x18b614387891826 0xd1c3bc85eb0e95)) (q (w 0x14742398477090e 0x1dec3c5852f0576 0x27243c280130ee2 0x70c3c1862d0dae) (w 0xa042338625035e 0x2b0a2f5c0130ee2 0xccc51e46258b76 0x1812316c431086a))) (q (q (w 0x110c5d6460593c6 0x17ae14285ea8887 0xaec243837f0e95 0xaee00987710ef6) (w 0x1e2a1bfc2c10445 0x14bc28142bb8576 0xdbe27e836e8c77 0x1e1423381850f02)) (q (w 0x4c3b882c1057e 0x18fe2b981770562 0x14921b7c57306dd 0x1c1a323c22303d2) (w 0x6945994649843a 0xaec01885ce8ccb 0x6141f345cf874a 0x1e12339c27304ea)))) (q (q (q (w 0xe7c3ba468d985a 0xc401c83a50d1a 0x19cc46646a78576 0x1dc40e085eb0efe) (w 0xaec01880390026 0x1dec5fd81928d57 0x2cc05a88ed0f16 0xe401a877f0d56)) (q (w 0x64e20782bb0062 0x8543c3863f04e1 0xaac03484670f16 0x1e0c01a81c10bd6) (w 0xaec0098771039a 0x1aae0c282928c7f 0x1e0427e89a515c5 0x1a9c2dc87750d56))) (q (q (w 0x309c266877f07ce 0x7343c182410f0a 0xaec0e0840f0c7e 0x64e0c980130ee2) (w 0x24144d2817716b1 0xbfc27e852f1206 0xe8c3c085cf0f16 0x1e142f585b91472)) (q (w 0x7343c180310072 0x1ddc15d80130ee2 0x90431f45cf8326 0x1e2a353c0130ee2) (w 0x6bc0c287810c0a 0x4c3b881cd0f0a 0x181635387870576 0x6bc27e89a513a1))))))))) (q (q (q (q (q (q (q (q (w 0x1dc40e687830f0a 0x1dd434682bb0026 0x2fca369c6a70b9e 0x10b427d88c71626) (w 0x1e0427c84f505fe 0x309c30282750da6 0x17ac2dd877f07ce 0x1e0c01c81c10f0a)) (q (w 0x1dd434681930eee 0x73435384cd0b9e 0x18fc15d80130ee2 0x116c2ad41938f12) (w 0x27244e988a30a3e 0xaee23e8b390dce 0x11cc2ad89151671 0x1de4589846f078e))) (q (q (w 0x1e1c4d289e30576 0x73401c8783042a 0x161c0d7878b0326 0xaee0c287810f12) (w 0xaea22dcad11671 0xb0c3a582b1054a 0xb0415f8467050a 0x117c54885b2854b)) (q (w 0x228c34186e70577 0x64c0d985cf91ae 0xb0c3a5847d0562 0x13f427445eb8f16) (w 0x6cc22d4605934a 0x64c2c385eb0f0e 0x32c0c287810562 0x119c078877908fa)))) (q (q (q (w 0xa9415782c1057e 0x1e243c582c30e96 0x17ae1d28392854b 0x119c14282a504e1) (w 0x116a152c2c1057e 0x1a363c4863f8b0a 0x1e1c0d9877b090e 0xac40c982a50482)) (q (w 0xa963c582c30e96 0x59a353c229175d 0x72435346d38af6 0x2d2c220859e8d4f) (w 0x30242ae46ff962a 0xd401c8a34911f 0x229e39e8174912f 0x106e2dc841b023d))) (q (q (w 0x160a45cc84102e9 0x5d2463c28507a2 0x4c3d247f78fee 0x33c3ac47a5801a) (w 0x240e08e88e911cb 0x4c0da86af11e1 0x4c0da8a1e8d5f 0x1fcc1a688189223)) (q (w 0x239606d88e49227 0x1c0a48ac0530ffd 0x1c520a3c147028a 0x23a209ec13d027e) (w 0x247e009820311b2 0x5d249cc82d02e9 0xd1c28e4975907a 0x261e1198b06930b))))) (q (q (q (q (w 0x185248fc04f123d 0x18b4236493f927e 0x21ba4c7c3e314ee 0x21ba19ac335067e) (w 0x302a19cc3310672 0x1b8c43784ef06c6 0x28d419a82fd06fa 0xcd61f1846d14ee)) (q (w 0xcfe1e180571141 0x53a1bec0130b79 0x23c157414f8026 0x2c4c07881cd0a56) (w 0x13be0e188d4811f 0x264e16b8281118e 0x2d5415482d914bd 0xe2429f49978392))) (q (q (w 0x266e02b89b28713 0x42408280470925 0x267e33d835a808f 0x9524d1c2d10325) (w 0x2fe212ac031004e 0x9a410649a58a5e 0x70446a49bd8552 0x9042b549d18582)) (q (w 0xebe1d786d493cb 0x27a60f781e900f1 0x42a4f6c1771665 0x13c08e4a0d88e6) (w 0x2aaa515c0db143f 0x6d448f4a3d9562 0x1a410a8b7a923f 0x4c3e281a10482)))) (q (q (q (w 0x6cc4514a4183e6 0x298627088e3149b 0xe943f78b8f0e21 0x152c2a48abf043a) (w 0x1aec408880709fa 0xd1c2898a4114c2 0x12fc40984e1097a 0x1454291880e94c3)) (q (w 0x14561a384bd0a5a 0x6bc28b852b101d 0x2b8228bc347097a 0xe941d587ef0dba) (w 0x22fc2d046dd9022 0x2ac02c8130917f 0x29de02c8ab694cf 0x2a2e2b9857b1701))) (q (q (w 0x7662d985b503b2 0x76a548c47f0c95 0x76e2a7854b0762 0x18fc2d9857907b1) (w 0x8ac10087aa87b3 0x56458a82e3031e 0x9e41268c05088a 0xac42d585a117da)) (q (w 0x22940d7808907b2 0x1c442928477150e 0xee42968515100a 0x152c1d983b10dba) (w 0x1e4c40487dd0a9e 0x205427e880f097a 0x18742e88817100e 0x254c46b86830b7a)))))) (q (q (q (q (q (w 0x239c37d888b1592 0x22640881b309c2 0x2de21ecc3b1169d 0x1684222844b0ae6) (w 0xa643e245158b4a 0x2c5417182470586 0x6bc602844b02aa 0x14b42d4852517da)) (q (w 0x20143ab86dd0a92 0x76423b848708fe 0x175440784bd0f26 0x85c56489530c2a) (w 0xf6428a819104f2 0x1bec44585bd0ba2 0x13f440388170366 0x138447388151022))) (q (q (w 0x76604487dd1012 0x2fb4222844b0c95 0x9340eb81671516 0xf6428a819103b2) (w 0x1bec2e8888b0112 0x1e4c40487dd0b7a 0x204427e84e111ce 0x205c40381b3102a)) (q (w 0x191c0f68a628113 0x7660e485250446 0x152c2d5c52d0de9 0x15c455980a48dbb) (w 0x4b41518be0950f 0x2a2e055815104e6 0x168444e8279180a 0x205427e84e111ce)))) (q (q (q (w 0x201453b87569557 0x16ba53bc477090e 0x299c4e68a770a8a 0x1b7410e871102a6) (w 0x1b844a985d1122e 0x2a1c55586d90dbe 0x7643d589a3100e 0x16ec40a84fd102e)) (q (w 0x204404480130f8a 0x1f12044c4bd101e 0xa1c17145458482 0x56451882b114cf) (w 0x20542d28c050956 0x6cc46483b90e22 0x2612555c217100e 0x184108839f035e))) (q (q (w 0x2abe02e83a0930b 0x14740fa84eb05fe 0x85c4c287ab14c2 0x1acc3f787110a96) (w 0xeac1dc85d11176 0x201c46485bd074a 0x239c40b852f0366 0x205427e808909c2)) (q (w 0x2a1c2d04a619022 0x160c0e38a9e956f 0x4c3e28ab30482 0x1f1455b88149577) (w 0x2aec3d54ab78026 0x12fc4098a611482 0x138425e80890a26 0x120c23f86508113))))) (q (q (q (q (w 0x7440d782229483 0x6e60dc820094c3 0x9042c181cd153d 0x120c5484a9f9566) (w 0x2aee11f895a9523 0x2034562c187181d 0x1a6c2614ad98112 0xfdc2b98b7495c3)) (q (w 0x16c42a5832b06e6 0xcae2978a371462 0x2b8e2b9857b17a9 0x2b1434281870cc9) (w 0x80c003817e8ccb 0xecc5ba40078402 0x1a165488ae082ff 0x2b8600381b10b99))) (q (q (w 0x2b62578cb1f0401 0x12f40c38b330452 0x1542579c089101a 0x2cca57dc5150762) (w 0x145257ec4f51836 0x12ca29acafb0a6a 0x2bee5488add95ba 0x2612581c2b50b99)) (q (w 0x1fbc38889858456 0x14b45694b1f8772 0x6bc0d8852515c6 0x14245488609000e) (w 0x14d434d869d0a0e 0x12f43c9880f0982 0x1aec36b837d0c3a 0x2244038815149a)))) (q (q (q (w 0x6cc40887dd1012 0x14d657987ab102e 0x14bc0da8af10a95 0x187457987ab0a6a) (w 0x22440684bd06fa 0x1aec40b88110366 0xecc2a84535949a 0x16d42d88a910b3a)) (q (w 0x2bf22a8c2b50a6e 0x1b72578c1871406 0x173257ec4f509f6 0x149429688fd11fe) (w 0x2bf40bb8201035e 0xdf430e8af10f56 0x130434d869d0aa2 0x1e4c40487dd101e))) (q (q (w 0x6cc044880d097a 0x20544088817100e 0x14d452686e70d76 0x59c5488ad28aa3) (w 0xecc15a85090b3a 0x28dc19588fd0a96 0x1b9c29a85510a5e 0x20243ee8a4d0d76)) (q (w 0x201c0d980890f26 0x14d640a8811102e 0xe7a2a8c0570eed 0x6bc02482ad006e) (w 0x26143d58201040a 0x1fbc38884f502ee 0xeac1dc82b109f6 0x28dc195854b074a))))))) (q (q (q (q (q (q (w 0x1aec37386210d66 0x14bc45186150b7a 0x203425e88090fba 0x205c40381b30112) (w 0x14d43e288151022 0x203425e8afc8657 0x6e24c2c8110112 0x5dc600820114c2)) (q (w 0x184452686bb130a 0x13040ec869d0f56 0x14d43e2832b101e 0x6e60d98089097a) (w 0x2b640d780070f55 0x5a40c581a50446 0x203425e84f51666 0x1614261869d0c12))) (q (q (w 0xcae04488150372 0xdc3f781330aa1 0x5bc2c1826f06ca 0x6bc024852b0446) (w 0x61c3d58201040a 0x203425e832b02ee 0x6e42c288130112 0x15e42d3432b902a)) (q (w 0xf641d9864b088a 0x15042d745358a9e 0x165c2c88a910966 0x245c35d85350a0e) (w 0x187c30b89531116 0x1f7419586190c36 0x205c40381b31012 0x1614261869b1022)))) (q (q (q (w 0x14d604488150372 0x1f143d581b5000d 0x6940d4821515b2 0x13d4599816b0316) (w 0x1824409880d097a 0x6e42c284c30d3a 0x6a64078089102a 0x2acc53d89b907fd)) (q (w 0x6bc0da87c507ff 0x5dc0c387ab0402 0x22440684bd0352 0x20540dc85851026) (w 0x2a442d741a9901e 0x152c1d985910aa3 0x185c4a986bb146e 0x203c29781a90c32))) (q (q (w 0x205c40388090fba 0x1614261869b1022 0x6a604488150372 0x185c2cc86bb0db9) (w 0x6e40d4832b0a6a 0x6a640a8811097a 0x276c40786130fdd 0x6bc28b81b503ee)) (q (w 0x9043e282b30532 0x173412285830466 0x1a743d5821b0432 0x161440984c315b2) (w 0x22425e87931012 0x20544088817100e 0x25f431981a9042e 0xf6428a41b9949a))))) (q (q (q (q (w 0x12cc2cd8ad28657 0x141c2a185471522 0x1f74260869b0656 0x201c0d980891012) (w 0x6a440a8811102e 0x6e436b86bb0d12 0x204455588168657 0xac40ac8a668a2b)) (q (w 0x1c4445485b1180a 0x1eac10c821d15c6 0x14bc28a850915e6 0x2243c988090656) (w 0x205440888170366 0x1b9c36b81a9042e 0x112c548432b8372 0xacc2a185b30b4e))) (q (q (w 0x160c12087c511fa 0x86457185cd048a 0x1a6c34e87ab0436 0x161440984c315b2) (w 0x1e4c40487dd0656 0x205c4038089097a 0x6a410b88151022 0xcae0dc86e70dae)) (q (w 0x203c40684bd15e1 0x112c2cf45158112 0x14b42d845179522 0x2b8c2e6824d0dea) (w 0x1a7428a87ab0432 0x1e4c404880f0982 0x204440b8089097a 0x6440dc86e7102a)))) (q (q (q (w 0x2c7a28ac1a90656 0x201c4648b17074a 0x16f435988110a5e 0x2cf229ac1b3102e) (w 0x2b4c2d88a9103ae 0x75e0c885070b3a 0x2b8c56984ab0b3d 0x232429a87ab0432)) (q (w 0x1f7428a852f03ae 0x6cc04487931012 0x20544088817100e 0x6e437386d70d76) (w 0x75e0d4832b0322 0x14b429786f5101d 0x8642e6824d0b62 0x130c56c869d0f56))) (q (q (w 0x6440eb85850b2a 0x85c0dc86e70656 0x205c40888150352 0x22425e87931012) (w 0x6e625e86f48353 0x12f455b888d0db9 0x192a0ebc1a90b72 0x15342d183b1088a)) (q (w 0x1bbc37685d11116 0x75c2838a910b5e 0x205454381b90a5a 0x12f440487dd100e) (w 0x6a400987c50b72 0x224260869b101e 0x2f84151827283af 0x301414380ab14aa)))))) (q (q (q (q (q (w 0x16bc376888b0b46 0x874388815314ee 0x268c40b85b903ae 0x2a1c40381b90a5a) (w 0x203c0ec87ab102a 0x12f40d480130f8a 0x222c28b85ae83af 0x1b7435e86bf12a6)) (q (w 0x205c2dc88090fba 0x14b404484c10d36 0x205454388070372 0x6a400987c5101e) (w 0x2e743f742a3897a 0xcae2a683a50756 0x2a442d786ef0ba2 0x20243ee82a30a0e))) (q (q (w 0x224260869b102e 0x2a1c40381b90a5a 0x4c3e2880f102a 0x19ca0dcc4bd0352) (w 0x1cd417180ab0582 0x1734388827b02a6 0x85c10d8219043a 0x20540eb82790372)) (q (w 0x76434e87ab1346 0x202c404880f0982 0x22440684bd0f26 0x6e60d480130f8a) (w 0x4c3e282871515 0x1d5c0708b8283af 0x12d41d581450fde 0x1bc42e889170a9a)))) (q (q (q (w 0x54c53b85af0dde 0x1cd44e68be70e22 0x2a1c3d589a303ae 0x22440684bd0cca) (w 0x6a400987c50b76 0x205c0dc852f102a 0x151c2cf42a3900e 0x1bb448b888b0966)) (q (w 0x54c53b85af0de2 0x8740eb8711139a 0x199454387ab1346 0x6e429788070546) (w 0x16e4044880d097a 0x6a400987c50b76 0x6a64088815102e 0x13ec27284f51019))) (q (q (w 0x3a457641b982ee 0x1f140d783fe8547 0x14bc0d489a50a36 0x171c301800687ff) (w 0x145e04d811a8a2b 0x1d5a29ac1cb0c01 0x11dc24388050546 0x18438842a388e6)) (q (w 0xe941dc83a10b2b 0x3a607487568b33 0x204a2cdc05d1131 0x20544738585098e) (w 0x81402483a08b3b 0x13a22d3c17709e2 0x14b459546019296 0x186e0e582108c23))))) (q (q (q (q (w 0x1ab436b46dd9406 0x1bc602d89ae8d5b 0x146a446c05b1299 0x16643f748998d66) (w 0x153c31483ab05fe 0x13f40d485d11176 0x205440381b30b7a 0x252e23b84b68b33)) (q (w 0x724353804d14c5 0x72c0338210929b 0x111423f84b2930b 0x245c2a7854d1696) (w 0x1f742de88d70ba2 0x205440b81b30f26 0x201c11587110772 0x8a4112895b048a))) (q (q (w 0x166440649af958a 0x16543f74599935e 0x1aec51b83ab0772 0x84c0d7851b1392) (w 0x84e29781a9041a 0x8a41128abb04e1 0x1674407821305ba 0x16140c386651026)) (q (w 0x205c403859911ce 0x172c5204213902a 0x166661483928b2b 0x26be10982171589) (w 0x22ec2748177181d 0x85c0d981a90b7a 0x203427e88e70426 0x2a52109c815135e)))) (q (q (q (w 0x13cc03b807902b2 0xe941dc84fb0e22 0x5a40f7854d0a96 0x12429282230a5a) (w 0x5dc1008205035e 0x1854310880715fa 0x84c3d585bd0ba2 0x27342d149af8366)) (q (w 0x29361388279050e 0x141c58a84450965 0x9242a7854d1662 0xe9440284770b66) (w 0x1e4c3ee85a71402 0x16f42e88817100e 0x13c446b891712a6 0x29340bb82050092))) (q (q (w 0x1b2c409855d0466 0x131c05281a91592 0x188440a86fb1116 0x84c3d581b30c2a) (w 0x4bc01b852694c3 0x1ddc296815314cf 0x14c02b854d0e22 0x12453087ef0756)) (q (w 0x5dc1008205035e 0x2942ae8233149a 0x6a44d784c71026 0x18543108815100e) (w 0x2b2436585bd0ba2 0x84c3d586fb1116 0x1a0437a49af8366 0x21ca53bcb3302d2)))))))) (q (q (q (q (w 0x29dc3f78abf158e 0x13d427c84fb05fe 0x45449a4a77900e 0x1242e980cb026a) (w 0x20141038477114a 0x14941a38361035e 0x188440b88070a46 0x6cc56489830c2a)) (q (w 0x173249ac2130f56 0xa8c52087c511fa 0x14b42a4850715ba 0x1e4c40487dd126a) (w 0x174440a8817100e 0x245c56489530b7a 0x2e72151c1b311ae 0x86c1518935874a))) (q (q (w 0xa8e10987ab0432 0x54c5c3834300f5 0xbfc3bb84f3052a 0x276c439804900ae) (w 0x2c021a1c8071016 0x14b429f854905e6 0xd1c295852303ca 0xa8c3f783ab0686)) (q (w 0x17444038a7702ee 0x1c440d985bd0cce 0x84c3d589af043a 0x11142258b148547) (w 0x150c2d0859f048e 0x92450c83d68a87 0x2b4c2d8847708fe 0x18342ae808b0a86)))) (q (q (q (w 0xa8c2638813014a 0x222c4d7821b0432 0x2b2437d86cb12a6 0x6a43c988090fba) (w 0x205440b88070366 0x2a7a045c2130f56 0x11145f642a3898e 0x152c1d98ab10b6e)) (q (w 0xf5e27e83d90a9e 0x21ce222844b0b6d 0x1f141198a531569 0x15e454385690b6e) (w 0x21cc5f68571014a 0x20243ee83d703ea 0x13f41ec81b30f26 0x5ec4038817102a))) (q (w 0x26be10987ab02f2 0x7e4291834713b5 0xeac55f854f0a5a 0x22ec31484e9135e) (w 0x16f42ea85d10cce 0x201c0d981a90c2a 0x205427e82130f56 0x1f9901a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(3,747804643539526401888490962984),(6,95663820357678),(9,516155),(10,299616551934913566875400273945),(14,954875282531164297),(35,539805937133561809179447034001),(38,125357010673832),(52,12550840498),(54,240187873930720264126225162266),(66,56831352566439494956843066013801676870),(68,117654657196118),(69,581901641826210635998303010878),(71,1058472370967756987),(72,16443482301),(76,116560246309013),(79,127558852329543),(82,1089988765688963158),(86,1058459725644046478),(91,111611168940174),(92,783713753920839726),(100,65288783476248604570755208),(102,123615100178952994481725446),(105,33615931619901783123973475719641144025665392410658),(108,122407096840658888262115334),(113,6420183078717662928942),(116,8080637777419780669468),(123,2941281),(126,15827743316089871466528),(127,309517654397539365418002808861),(139,113812742340767),(148,309520676712101922135804739615),(149,846786654426053264943509856278),(158,79167052046361),(163,684626314707345437),(165,8929206034605851328662),(167,4353854972749735673882),(177,118209849475225),(179,14905419600110310195234),(190,927820695659610193),(191,18943791104790258640237320400450191426),(193,8634098642579275219111),(201,10603716638),(203,127243279689435022388150280),(205,1089997566144528534),(208,133605830910137),(209,62871485144761566481203340),(211,109413823348873),(212,14362107990),(217,95),(219,247605539200129040543652315170),(220,8338892157064963604519),(223,8966171561103640043687),(233,12618090910408166268998),(235,963857741700055103),(236,129207784399023),(237,33615797792288566055551687413644021402669643268130),(238,124523344187269095199424524),(252,581901340037648726895878651966),(263,11142585555746422120490),(265,963866535108722750),(266,8966171564952333484201),(273,129207784276138),(284,2268352339660451890939053325606752926706107787283620184089),(285,34458075464564892649193490),(293,1026923531391606959),(296,1089997561312190569),(298,71335035919336430667890831),(301,1094498968963571893),(303,16443408569),(304,66498742218954119836795020),(325,8966185102140568354862),(326,1026940026482163865),(328,98967590600824),(329,1040455773099507878),(330,1040456873416392902),(337,133606435250363),(338,103916399476766),(339,8412557564211637756058),(349,63145348115199028344674593087513133082),(350,129207382007995),(354,1026923531391606929),(358,8117553784115428565140),(359,2535600817008393585952042715947033),(361,106389641527147771350720529),(362,14020088509751939129404),(371,93547158677756774881031413287717325903724250684194845),(373,133605831114962),(375,534854176828931903333271257224),(376,14794739153262386675778),(384,8634098664021563957402),(387,2535581007247682065363910395166737),(389,14020088512500382531669),(391,12027664488512367419398),(392,12027736546106405347334),(393,12027736550504451858438),(405,7464508634274483368398025151660080),(406,1040456873416532166),(407,13577744959299411337264),(410,8966167083895043580058),(412,1094495120404390089),(413,15638077608),(415,18777313066954026511164838425565323286),(417,454655628249106538593076359306545193369647),(420,1094504467595583690),(423,1486237360290627659),(424,454667425350373421740721181635997675683870),(425,1486246157188956235),(427,1094503917570736158),(428,114363102503054),(429,103372086783084842814472214),(436,1040450275608510671),(439,2535600816706752625042968336105510),(443,1630361895557636173),(444,129206173646957),(446,233104384704571),(447,1058470169931112618),(452,15906209933),(455,20771479616320842147974504603294384145),(460,309519165923766777377276010522),(461,8966153550553823977646),(467,8523422703179806687439),(471,2535593388461832583465130476830737),(474,2454431560583041301546289728946210),(475,15235227820),(480,16242221173),(481,12987016787981905813536),(484,1089970077414260853),(486,3936251688831021646868733900778557884997058589),(488,124806650757288),(491,151392697117098750386372584372167613503519582996983943140626153478),(492,13577366650333038387277),(493,118211393167510),(494,133053592060083),(499,1026923531391565992),(504,8929151952371149840465),(510,133055739748507),(511,7342833983693201965984685008535599),(525,708137671482750790520034025486),(526,14056950472702100652082),(532,119861331779735),(545,103367622207080622914215958),(553,1062978719843983530),(554,118208238706830),(557,309521584181337978293138735164),(558,129206576603278),(562,30830043550556201469231110),(563,810742502202261534),(565,133049028092016),(570,173181000990782),(576,927820696397815889),(578,7600761199081552486428),(582,2028478672963555933725056765018140),(584,1026942225773822109),(589,35667481079691966308540478),(591,85770228736031),(592,103367400792108542938767439),(595,2393542236974530736983432948293646),(598,15975159623998677270554),(605,2535581007247682056356713288040480),(608,194620672491619),(609,194621209362531),(610,194621209395299),(612,15705358563),(613,16242229475),(614,16242262243),(631,1094503914685292717),(639,12349390871),(641,20106926480521241346459497879342301232),(642,87971601817742),(645,297137346941367964621597106216),(646,15638249672),(647,15638249640),(648,15638003880),(650,411078048925834402188981232981037143097378),(651,86443767442528698257104922),(652,1094495120471548054),(656,247606446115881703097323814946),(660,1058470169796755610),(666,129206509232294),(669,15906717900),(670,15906717868),(671,15906472108),(673,34346682438567400797444304795903147870192744595490),(674,1094492369208393786),(680,8215316761691995404733564278341698),(684,63145348290970495287153816260730904605),(689,133051511119902),(694,113643491687329515422146616),(698,1099011914909573335),(702,297140974714950986839901093940),(703,4192708897484716978948441061965146411800002626),(704,16443654356),(705,133605830852786),(714,2535548817784198423396313035063302),(716,827013768165550123909087092750),(717,1058466322915647633),(718,1058470721364090966),(723,6125859697215169354720878369570863),(725,15772434541),(731,247614002861602096447494873094),(734,233104384704574),(735,1751936541212688390),(736,111829992268435379989569586),(737,927828394320977935),(738,1787965338231652358),(739,14315123789751604543522),(740,1823994135250616326),(741,1842008533760098310),(742,15089887040847405711394),(743,40378910950396946238214569407233359898),(744,3481969),(745,35666890770370808183767072),(746,3547451),(747,113812742193227),(749,3285261),(750,3318029),(751,3547409),(753,3547417),(755,3416349),(756,3514653),(757,12323366345242449592334),(758,3383583),(760,130873008645351149733797930),(762,3514655),(763,157787838201918),(764,13023964328121953026096),(765,14794739135668052885538),(766,126034501461787381667807244),(767,1842006886103498782),(768,35667149065323536238231590),(769,3186983),(770,59487861733902764436764260410608369694),(772,3350823),(773,14499591248083033849922),(774,35667591841224500796080190),(775,2535581007247054731934273276076046),(776,1094503917570334763),(777,129207784562858),(778,237502431215678),(779,3383599),(781,129204428857486),(782,3481903),(784,3547439),(785,299616552599050415966396022834),(786,106389936675052950703570969),(787,13208891138769618264102),(788,108203325499062034197397574),(790,8412710711340798935190),(793,3383611),(794,2744635),(797,20771641892938202267211529747220021296),(798,118761685434439),(799,37783396492988639789695036),(800,2454463750953809599534918059819040),(801,94905289007684416478355482),(802,3219811),(803,129207784317098),(804,5829819707764255350814),(805,14942313105852063088706),(806,70427603630808318149271692),(807,27808651491856696322809878),(808,15052993570294320398402),(809,133056746512539),(812,26296350451642499535708185),(813,2454451367624149564049094705676313),(814,3187019),(816,12765561280205473407007),(818,15503999151),(819,3481935),(820,3514703),(822,3187027),(823,13651613030074691780723),(824,810743601982406702),(825,8523422685585539956886),(827,2332717293200714834256562932154390),(829,3514711),(830,8560329705974331457736),(831,2842911),(832,1067482319471370412),(833,3514715),(834,2535583481616714064593564941746242),(835,8377150211930747717907568852140119),(838,391226835589217649929698639902),(840,133606502392039),(841,10588710354475488264218),(843,94905288935628472513347613),(844,1418702609883955260),(847,13208620922791976034402),(849,3449191),(850,86441110967250403264249873),(851,1058472918575866025),(852,842266600015085719),(853,1040455773099507881),(854,1697916440328028202),(855,32644945066125572801159182),(857,3481963),(860,34714767393885933500583382057903757640672481845282),(864,1058432781971808286),(865,134704738697353),(868,100949106390486919353589774),(869,3416435),(870,3449203),(873,1000293335139089261252850286626),(874,309520677302469797786337919024),(877,10551947470165694996502),(878,129207784308911),(881,133605831188693),(882,133605831123122),(884,37783212016548400826384464),(885,2535600817008984079946625629782072),(888,102816149790865),(890,15839617250),(891,129204361674911),(892,13208413754460270772294),(893,230905361449022),(894,1589832797848731696),(895,34346682438567400797444304795534294061758384767010),(896,106389936675054051826204704),(978,102266259095598),(1019,927840490828922958),(1079,1094495120471548102),(1080,783705507583754289),(1081,2454419179369444230804929025466374),(1082,1612353544764842051),(1083,1612353544764842019),(1084,8412701700842472407194),(1085,113813011112078),(1086,13208413749512468447302),(1087,3383655),(1088,126451421356128),(1089,126454038577241),(1090,69518842983037269615321177),(1091,10201464921),(1092,120410483581070),(1093,3449209),(1094,96768768712849),(1095,309520677413186298723403530290),(1096,119311240405144),(1097,1094503917638443206),(1098,130869429985993204787527705),(1099,133605361377451),(1100,1914089222441812010),(1101,2454463750953551331603788172034080),(1102,13872496542763753201752),(1103,2892063),(1104,106691171848117653227094030),(1105,227057070751806),(1106,12765709902292852490266),(1107,810742502202212376),(1108,36574359997413167716614200),(1109,104576695564619044209549341),(1110,194071721918526),(1111,35666890770368609160511520),(1112,1094503917571113162),(1113,29319698112943136233275424),(1114,2892091),(1115,1035907085978312785),(1116,1053941280395296874),(1117,3481959),(1118,34760565381074805980643366),(1119,36574359997418665677406264),(1120,1058466873409683663),(1121,94904034426425421198606367),(1122,8523422700980246069390),(1123,1094476426357653676),(1124,309520677302469803284835729470),(1125,1089973376754548886),(1126,1035945575932575886),(1127,3547423),(1128,133603213639830),(1129,3023151),(1130,133603280773290),(1131,235303407960126),(1132,2482463),(1133,279805884528897659532103385105),(1134,783714855579664412),(1135,12348448791),(1136,106389641527148872540037137),(1137,126458199482487),(1138,981870484633411611),(1139,15436791927),(1140,10551947470165694996494),(1141,117659422089262),(1142,8412701699742960402574),(1143,91277847263391892245962790),(1144,91277847263391892245962766),(1145,37783285731457754703839264),(1146,13577312602188029493265),(1147,8670992151613790937178),(1148,118208171557006),(1149,1094498968695120022),(1150,14020088512500382261301),(1151,13577348635934796931113),(1152,118211527385238),(1153,5801308935653081399160779732934670),(1154,309521583996834513706021339174),(1155,129758144053391),(1156,129758144102575),(1157,14429921439),(1158,7490080713748104462364),(1159,3121505),(1160,32644945066126123295170586),(1161,981897975645864011),(1162,8929151935873978343439),(1163,3514721),(1164,11179150291018728390670),(1165,10588867999156358742048),(1166,3383643),(1167,264946673646399610962649014289),(1168,2842939),(1169,3416379),(1170,2580767),(1171,86322065391674),(1172,37783211930970660580843549),(1173,101166882226237),(1174,125356742115496),(1175,1040449725382910154),(1176,292182261942975501325476028438),(1177,34155733468823776722681870),(1178,129207784562769),(1179,3121455),(1180,98967590600800),(1181,120410080493661),(1182,62871559107391442671247502),(1183,35666779945766986380034086),(1184,11585361456711785209882),(1185,3449175),(1186,3383639),(1187,8322474071),(1188,14362312823),(1189,106390084249006641771053088),(1190,8671010171514288210095),(1191,871547570905799729630734385232),(1192,106692057435979169445494806),(1193,3416445),(1194,14362271840),(1195,125356406612143),(1196,98967925784622),(1197,963869287847886934),(1198,14315123807345938333762),(1199,98967590600828),(1200,117660227395642),(1201,86869405261854),(1202,117658348347422),(1203,120960977592474),(1204,96218006151322),(1205,95667176079409),(1206,12617998514),(1207,13023680565607273906190),(1208,7600896314770914394139),(1209,1040451924875935951),(1210,1035926881885814886),(1211,2535581007247682056356711945732113),(1212,1094504467595583658),(1213,12986944727638753280032),(1214,3383631),(1215,837756402579406875),(1216,13023824698389683552270),(1217,3416411),(1218,129206509240495),(1219,1035929081043288115),(1220,257522661258232982507863982102),(1221,114363102445743),(1222,13960339654),(1223,8966144560948835467414),(1224,15369683063),(1225,1094503914618167474),(1226,127558852591791),(1227,129205167079599),(1228,8929260079443331440723),(1229,232756605441688001758707834902),(1230,108203325499062034197168166),(1231,129666223359703027364331542),(1232,106390084249006641569333277),(1233,10603716655),(1234,109412398870107956040917039),(1235,120407261962382),(1236,981863889644167215),(1237,981870487116439579),(1238,16309330130),(1240,113812004274351),(1241,232747236229651964539936358414),(1242,8486340030308973068315),(1243,35666779945758189213106190),(1244,12550840490),(1245,114912589840528),(1246,6936818046561747853482),(1247,279807093454717274161278091281),(1248,14631010397),(1249,129206173802669),(1250,15906513068),(1251,14295900304),(1252,3383659),(1253,125908511481958),(1254,117657945710681),(1255,792727553399988360),(1256,16308986029),(1257,3383667),(1258,3039601),(1259,15200662117169748443192),(1260,113812742193233),(1261,12322934001327489499150),(1262,8929206034605448298646),(1263,247613398103517356855681761286),(1264,702630268863225915),(1265,86869271273502),(1266,134156727763131),(1267,1711471770639171692),(1268,8744693534779314937998),(1269,129207784661194),(1270,127008760987687),(1271,1657452763561164848),(1272,153522700935622380045549748238),(1273,837765196256469035),(1274,7674746342010023714956),(1275,15975632503058324643854),(1276,1035946125889749142),(1277,14020088509751603503133),(1278,129207784259739),(1279,129207783759915),(1280,1058466322848465038),(1281,15772434575),(1282,4219251282054298898613384639799311),(1283,35666779945773584255172650),(1284,13577312602189237444625),(1285,1094498968963571890),(1286,6936696433977169379421),(1287,13577312602189237452817),(1288,91278068624314179288088593),(1289,11476926623),(1290,240186966941153587736965496854),(1291,10738720918),(1293,127005942472854),(1294,15906611372),(1295,708130114515606412944642097169),(1296,13355929156954310008879),(1297,3416427),(1298,1089970077414260850),(1299,837768498281513018),(1300,8929210537655118815386),(1301,5801001906877113450976767297970193),(1302,309520072249178594676352221213),(1303,1657421977235587152),(1304,14020088508102268911676),(1305,29319845736440270149648410),(1306,1094495120404332698),(1307,13577366650333239574576),(1308,1040449725315760270),(1309,96768768606367),(1310,567611759666010865804776694124919514267682),(1311,8412710711340798976150),(1312,123315045737123898500644930),(1313,86441553675596823252877329),(1314,10066747431),(1315,1040455773166624934),(1316,129204361674894),(1317,2454456317570733495200561041195033),(1318,113646923051970691368665204),(1319,126455783997590),(1320,871558452566413900990726783006),(1322,87971601793169),(1323,133606434889882),(1324,102815948423322),(1325,264948488215860274008162443278),(1326,1094491271777910962),(1327,96768768688283),(1328,39050758174889810306812825075794296880),(1329,846779546095444138),(1330,106389641527148872540094481),(1331,8707921642172567511182),(1332,37783212016548399215509552),(1333,1094498968963555482),(1334,1058466322915647686),(1335,126452159619177),(1336,10588867999156358807584),(1337,1967626492090138439948779473027094),(1338,309520072249205630018011766801),(1340,86441406115155582617075737),(1342,133056142303399),(1343,96218006151325),(1344,37783396492988639521259576),(1345,35666890770370808720637984),(1346,15638143153),(1348,113643639274794003626524728),(1350,8486475169637500305608),(1351,14765744338),(1352,122408351372412926619615298),(1353,13356005721448725102666),(1354,109412682498185),(1355,7505036313164029066113550463688767),(1356,6937128844259199331200007646961686),(1357,35666779945758189213138966),(1358,104576031414278396255133725),(1359,133606435209403),(1360,10588867999156090306592),(1361,708130114515660456140170567702),(1362,86441664356061815668711446),(1363,515043509127709532471063355532),(1364,1040449725517127830),(1366,13960339611),(1367,114363102445713),(1368,2535600817311215543840439949131810),(1370,13577312604388663763017),(1372,1906774311216573471323296314376214),(1374,4650209049288324325023103379510474073292103762),(1375,13577312604388730871887),(1376,12987449133546267705432),(1377,106389936675054052161355801),(1378,15503589551),(1380,228706338193470),(1381,309520676712115437332733362205),(1382,129207784677578),(1383,37783285817035493875367996),(1384,209464884707390),(1385,37783285817035493875613758),(1386,240188176162233725026115518486),(1387,35666779945773033895313434),(1389,120960977551517),(1390,63145469517485573163278127267844948048),(1391,1026924630433398941),(1392,4560913503049950824589897327110615590722928674),(1393,2535600817310809674953263623241762),(1394,111612242813070),(1395,106691171848117653227126806),(1396,11946762406),(1397,117659421843502),(1399,6937099130071479023229522543820815),(1402,35666890738839013051064345),(1403,113643491664796120766554137),(1404,133604756594787),(1405,36998497815664545201982148809878600409573084430402),(1406,111229846414716297439748144),(1407,104575551798932480008347677),(1409,1012672734756927588787456114722),(1410,8966176092744169619654),(1411,1035929081311772840),(1412,309520677413177290974124556348),(1413,133605830893746),(1414,8966176092744169717970),(1415,8486475169637231820950),(1416,240186966904296145429062623246),(1417,120410617757883),(1418,2535581007851665260734022372622370),(1419,111225787599529900205940815),(1420,252563344724350999822212415494),(1421,12765709898993713274909),(1422,114852565094406983399596124),(1424,73450914556265487358607560),(1425,12323339323644752551950),(1427,1927607168686342206),(1428,1094495120404332701),(1430,134706080940236),(1431,133602609111139),(1432,931042135182654066981213962281),(1433,127008760987814),(1434,1967626492089843292043600120201238),(1435,52594213549816990774181916),(1436,14020088512500852293692),(1437,13651612996539452907570),(1439,783714856116535324),(1440,532377691032703401500782886926),(1442,129205234262173),(1443,127008760471623),(1444,6369280803736156874078513518837819),(1445,2535600816102142132265419658395682),(1446,129205167038618),(1448,13577366650333038239821),(1449,8929264583050610270409),(1451,916182623360171380288575553618),(1452,133603213639846),(1453,1035941172315086919),(1455,1094503917571096746),(1456,309517654397566396361548759069),(1457,87971601793039),(1459,14020088505352482938909),(1460,12987070831177098764368),(1461,8929282601847367581903),(1462,103916198338710),(1463,13023964328121953124412),(1464,65288783422205408773849233),(1469,8966153550553823953064),(1470,856682920336854876226505072655),(1471,13097638680886774136866),(1474,1044962122311327951),(1476,114363102478511),(1477,1967626492089843292043600120168462),(1478,1103511116020621519),(1481,12349390899),(1482,123615100291544634567647238),(1483,113256207884305),(1484,1860049874935595070),(1485,1058472920455184591),(1486,129207784571087),(1487,8670987642520161861678),(1488,1058466873409667279),(1489,986391685037899933),(1491,133605831155925),(1494,12618090910408166268950),(1497,94905289007702009469853725),(1498,86441553689108172293513230),(1499,5829873742162616893457),(1500,119857237205085),(1501,87421577068602),(1502,121510062260368),(1503,1094503917571137740),(1504,279807093454690238819551412241),(1506,8966135553749446967503),(1507,6862891440531216744481),(1508,702645111263797276),(1509,981868288160776281),(1511,837722862978023449),(1512,299615645461932319828600889361),(1513,1035945575932321934),(1514,282281160255261575416230772770),(1515,37782510941183411468107802),(1516,8929278042715825545322),(1517,1089950282781990928),(1518,8929205985121787617370),(1519,846779545021571226),(1520,103366643679391),(1521,1094495120403939471),(1523,299615645646399760565159534609),(1524,15385147569556775780426),(1525,130307765969102),(1526,36574286196931022201487422),(1527,129207382007965),(1528,13577348635934797389872),(1530,990912328639144093),(1531,15638143144),(1532,13355929156955920621615),(1533,8043492053604476100638),(1534,10201276503),(1535,133605830836374),(1538,14362542169),(1539,1855545176132223056),(1542,13688015584630034677798),(1543,11812593830),(1544,1089973376754548902),(1545,86871619870750),(1547,1302681),(1548,851272699154243614),(1550,118210050646158),(1551,103366643802266),(1552,115459191160925),(1553,534855083523247076908274466960),(1554,567622228614437841728377093450252589178906),(1557,2292167330180429690711001501270038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s932943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f42a783ab07ad 0xecc4a78ab487af 0x21cc5f685790b6e 0x1f14126829890e7) (w 0x150c2228241162a 0x2ac45f685a1149a 0x7d44398abf0606 0x5dc0bd817907ae)) (q (w 0x245c1ec862909d2 0x17542e888bb1116 0x18542de86fb11ae 0x6a43c988090fba) (w 0x1eac40b88070366 0x132c40a84fd0426 0x22c0bdc80d03f2 0x28c424387568117))) (q (q (w 0x1fba0fcc2b10586 0xc0e1d283ab155a 0x11dc24380e91009 0xc0c4648add01d3) (w 0x1f140d781f9055a 0x254c48b89a50a36 0x16f456488d70d66 0x201c0d981a90a5e)) (q (w 0x84c3d58815102e 0x1fbc5308b9c8607 0x85c40383a50756 0xf5e181880f0116) (w 0x191c57e81af041d 0xc0c407808b042e 0x16f42e886150c42 0x83e0d982130f56)))) (q (q (q (w 0x15c0d78a670eed 0x5dc10282010092 0x1fbc2ae8233149a 0x83c2638a611026) (w 0x1424283852d1562 0x1f741eb854f0a9a 0x205440b81a90f26 0x203c04582e1042e)) (q (w 0x174430a86210606 0x222c56486cb0b7a 0x6cc10987ab0df6 0x22e181880f02f6) (w 0x5ee37a852d0655 0x83e3408539177d 0x14ac1a386470685 0x80402981af0e22))) (q (q (w 0x1fbc1498177040a 0x18844be8691041e 0x201c0bd86c70d76 0x204c47382130f56) (w 0x22c2ce88150b0a 0x83e10786f482f7 0x7bc459813500f9 0xcdc458853f068e)) (q (w 0x2c8417f82f30662 0xc0e27d85971126 0xbcc195c5110cf9 0x25f41a183471162) (w 0x14b41818abf0d76 0xa4c1d581850dea 0x874388820f0fde 0x201c2ce817b042e))))) (q (q (q (q (w 0x204c47382130f56 0x5ee40a808b0b0a 0x6bc0da88d50f89 0x6e42d882010562) (w 0x1884297854b0b22 0x272437386bb0d6e 0x204c0bd880f07fe 0x1eac40a808b0b0a)) (q (w 0xc2a0dcc8170426 0xf641d9864b1522 0x83e37386bb0a92 0x83c2a3850715f5) (w 0x15142c1420f8dce 0x83c0b3824511fa 0x1b9c47f81b90432 0x1ad44e489170d76))) (q (q (w 0x1e4c40487dd07fe 0x84c3d588070366 0x205404585851026 0x205c0bd880f0a5e) (w 0x16bc54886068373 0x272431086e7000e 0x14bc4d281b50d6e 0x23540f18aa68607)) (q (w 0xb7c16e88c7062e 0x13dc57482d7050e 0x2fa2185c24116b2 0x169c1ce8619068e) (w 0x904034830b09e2 0x1fbc38883030f8a 0xeac1dc84fb0b22 0x28dc2a583a50766)))) (q (q (q (w 0x6a440487dd11fe 0x239c10987ab100e 0x22c2c288130b0e 0x5ec407852f102a) (w 0x23520dcc1b9102e 0x146c3e281af03f2 0x1af44e48953134a 0x14bc40381a90d76)) (q (w 0x23f40b34303902e 0x245c373820f0617 0x14bc4d286b51392 0xb5c4b6420f8432) (w 0xd0e1208b59062f 0xd0c0c289d112b5 0x83c3e2824100d2 0x14bc18188ff0372))) (q (q (w 0x1614409817b101e 0x84c3d5808b11ce 0x6cc4038817102a 0x6a43c988090fba) (w 0x23e1b3808e8117 0x29520bdc0570239 0x17444441b981be 0x22e04588108427)) (q (w 0xc0e16d82e114c5 0xf421a1c241132d 0x132c4a686a7044a 0x7240ec89b90686) (w 0xd0e0758a5683b3 0x2f821ebc1451459 0xffe3ab82c3029a 0x27341a180a507ae)))))) (q (q (q (q (q (w 0x1eac4d181d70e6a 0x4c3e2880b03b2 0xd0e40a88070116 0xb6416081830419) (w 0x9044dc88d50b06 0x16d407482aa8307 0x146c4e486e703f2 0x6a41208183035e)) (q (w 0x14bc40380130f8a 0x22c4088343101e 0x222c0bb8a4c81d3 0x2034376823306de) (w 0x29433285b1111e 0x6a40748813099a 0xd0c407852f0b72 0x3a60458811102a))) (q (q (w 0x27341ff814501fd 0x1eac4d181d70e6a 0xd0c407852f01d2 0x1f144038811102a) (w 0x1f12074c08b0026 0xac4045801312da 0x22620c1c81701d2 0x157453186cf035e)) (q (w 0x8f440980a512ae 0x14bc0c182330482 0x7644088815101e 0x1f142dc81a91016) (w 0x3a4158808b0026 0x54c17141d9902e 0x168c3888279058a 0x274c48b86d711c2)))) (q (q (q (w 0x204c052855d0da2 0x20540c182330482 0x1cd460288071022 0x7643d589a303ae) (w 0x1f1440b80e90562 0x22c00985b90b76 0x1d5a074c80b0352 0x22641be4183819e)) (q (w 0x12b430a41a98a5e 0x7661da84e883af 0xf920fcc0cb0265 0x174a106c56f0dca) (w 0x1d5c2438343875a 0x254c4c182ba876b 0xf5e54881668577 0x252a1ffc5d106f9))) (q (q (w 0x121c2e944ad8772 0x150e0d988070772 0x1fc002832913bd 0x12dc2d9837507f2) (w 0x40408e811b096a 0x17d448b86e70206 0xa6c31c86330bd2 0x4c15b80cf090e)) (q (w 0x11dc59a4005893a 0x1fe24e801301b6 0x2bfa081c67f1539 0x124108437588f2) (w 0x301445443f991d2 0xee42a6449d8366 0x21ec5de839e8a8b 0x165e2fb86a48a8f))))) (q (q (q (q (w 0x16c22cec8cf11d1 0x16fa2d3cbf9165e 0x131427440d781ae 0x4c0da8a06898b) (w 0x17a610d8ab08b77 0x16ea2fbc21d146d 0x15dc2ae467d8466 0x15de34d81670982)) (q (w 0x19fe27a852d13dd 0x203a352c15905c5 0x14c3f746a78b76 0x11dc06d82ba8d9f) (w 0xaee00980db1282 0x1b460ef81e90a4d 0x8ea3c9c1b50531 0x4c14e8299010e))) (q (q (w 0x8ee25f81a8810f 0x204a3d5c8df1535 0x11cc54147dd8b0a 0x95c12e82709013) (w 0x202e02b88e884bb 0x3042406c34d1441 0x5dc27f48138302 0x21ce10384ff823e)) (q (w 0x1b4244cc2830191 0x29c451548b18066 0x1daa459c01308ee 0x21a24a0c7670ae6) (w 0x12e24a5c5890b1a 0xeb4400494d9142 0x253e25a84b7087a 0x3762e285e501b9)))) (q (q (q (w 0x171608f88d9040d 0x179618488bd10bd 0x15cc1e7841d1671 0x10761198241106a) (w 0x1092000c0010bc1 0x2b9a174c2e505d2 0x106651984b50832 0x106420884171571)) (q (w 0x25f420d83928823 0x105e34a8689119e 0x149a20cc3b910cd 0x10f4391441b8a72) (w 0x1c0229cc94f096a 0x1c022f0c769090a 0x1784243886d0902 0xeac38f45398a72))) (q (q (w 0xe4a2f0cb970e1e 0x22bc4db8669082a 0x344539441591ae 0x23661dc85d28e03) (w 0x12d41dc843d10c9 0xf34169494f896e 0x1444db42d3890e 0x11dc1d687f0932f)) (q (w 0x1fc24d7c4b50972 0x15c08f49b991e6 0x117a503c0a313df 0x184a209c6830826) (w 0x1544ef4613839a 0x2ed41ea83ed06d6 0xca4467845f08c2 0x174c30a8a831306))))))) (q (q (q (q (q (q (w 0xf5606884791592 0x212c3d1876910d2 0x104c54d43ed8fda 0x10462088a8311ae) (w 0xf52209c4790e01 0x179442b47018b0a 0x12843da45e590d2 0x12863d687a90f76)) (q (w 0x1bf61d586fd0785 0x286639284770e25 0x208a510cbfb0f15 0x2ed2526c76501a2) (w 0x9d2081c4790206 0x36c20849f793ee 0x185404d89f694a7 0x61460849f7936e))) (q (q (w 0x135c269859e94c3 0x299e119816289a7 0x2d62539cb4510a1 0xe9459a4a77830a) (w 0x2a1e0e082ac94f7 0x1e2545c4870ecd 0x67413a4a9d842e 0x21b423b8a529557)) (q (w 0x27cc42f4a53904e 0x2ac65ca8a4093e7 0x2dc2559c5850ffd 0x8fc0b142898512) (w 0x2540614ab78506 0x213414481750506 0x2ae60d7893e8507 0x1f764a587dd1029)))) (q (q (q (w 0x1ff24a5c177127d 0x1e0255dc7fb0a5e 0x208255fc7890b0e 0x1e2563c86108ee) (w 0x2aac0634ad9874a 0x2aae1798b04818f 0x230a06bc0d70241 0xd2c28548c3836a)) (q (w 0x276c1c98b69162e 0x272433489170d76 0x183c4d2821b0d6a 0x44c22f434b8756) (w 0x2002089c3cf175a 0x15c103450b8bca 0x276e067811c8bcb 0xed440b4ae78276))) (q (q (w 0x10f445443b58e22 0x1e0c515871c95db 0x15c5734af18fa2 0x1f443fd87830ec6) (w 0x15c09d890295cf 0x1f1c3f887790eb2 0x1f4c2b687d695e7 0x246c5da456d8f9e)) (q (w 0x504382447988f2 0x19243c2491b8276 0x233c102811d0c93 0x98c2b44afb8c42) (w 0x2ecc413426384ae 0x1f5c42f886d0ed2 0x1e24067864295fb 0x2c063eb886d0ed2))))) (q (q (q (q (w 0x1e2a58fcbb515e5 0x6d442d449f893e 0x23a43c54b218fa6 0x14c3074b258fb2) (w 0x2cae3f9871502fa 0xbbe05782ef02c5 0x2cbe0b5816f0461 0x2cf648d8bb70e0d)) (q (w 0x2d0e3e180570ee1 0x1dc43c5860f0f09 0x27c60da89f0969f 0x2d563fe821d0e1d) (w 0x11e25aec4dd02e9 0x4ec5524b658756 0x2dc658f875096d3 0x50438c4b739206))) (q (q (w 0x2dde029871096eb 0x20025bcc1390eb5 0x1a5c3b84b818b12 0x2c9425b8485163e) (w 0x248c2fa891715e6 0x8142e186190c3e 0x1a4c4814b1f8b86 0x26ac41c875b056e)) (q (w 0x270458f87c90ef6 0x60c3e246938b86 0x1c1423c87128307 0x1d9423c8822963f) (w 0x2bc657888209707 0x28aa5c3c4bf17f1 0x17d43308a190282 0x50446c4b8f8d06)))) (q (q (q (w 0x22ce0a088b29723 0x1cdc397880b0e51 0xee44574b978e66 0x209c2098768974b) (w 0x162405187468827 0x4fc09d87269753 0x1ca40a2874a9757 0x21140ba4bad9756)) (q (w 0x281c1d58aa0975f 0x1ccc22788009763 0x2dce4d18b72976b 0x21925b2c05716c9) (w 0x30143a388151762 0x1c344058712976f 0x14240ae8464977b 0x57610e854f040a))) (q (q (w 0x11963e9880b1045 0x5d25dfc65b02b9 0x202c5e74bc3903a 0x2e5e5e58bb5172e) (w 0x1c0a27fc4ff0409 0x2ed41d68723089e 0x1c421d6c4b5096e 0x1c125e6c7350292)) (q (w 0x51e0a387270292 0x7965af81e50691 0x103c2c48a5312c1 0x1d24227886c8693) (w 0x1dc45a18b7096bf 0x2f3e5e7872e96e3 0x16244b28a070e8d 0x233c34488a3081e)))))) (q (q (q (q (q (w 0x121c3b44be58d2a 0x103c2c4894917d3 0x1d54243880297e7 0x12d423b848097f7) (w 0x28c4984c018972 0x219c24387649807 0xeb423b8b5e9813 0x2fa65f4886c9817)) (q (w 0x1dda600cc0b1801 0x1b4a50fc711143e 0x1e3c3e087d701b2 0x47c08e88e90142) (w 0x29dc47340d989ae 0xeac44344d78fba 0x1b4e25a84b7176a 0x302e0a081490e51))) (q (q (w 0x302c383813f0e05 0x306e5c087ee982b 0x1c8c432897710bd 0x219425d885e984f) (w 0x209c2c488049853 0x1d5c5d9880e985b 0x1fc402987129767 0x30bc10e8204985f)) (q (w 0x2eca618c8230e26 0x25244b08afd0b12 0x9a45994bb3985a 0x1ccc0a287549867) (w 0x1cdc23b8748986b 0x1c8a61bca190292 0x228c2c487470292 0x30dc61cc4b30d12)))) (q (q (q (w 0x2f366028bcd0bc2 0x219261bca811449 0x12cc1d588110b12 0x25e45d98639122e) (w 0x1d9261dc9c111ce 0x304261ec743028a 0xf34412425d84ba 0x1d6441487951046)) (q (w 0x1fe23cac7df104e 0x200438787fd17a2 0x2aec2da47df8e66 0x2942d94c3f9006) (w 0x145a052c817102a 0x33c61282730bde 0x42c20580968a2f 0x29c436d440b820a))) (q (q (w 0x2edc3c44c2588ee 0x306c2c48bb79346 0x2cc1394c41881e 0xecc02a8ab09887) (w 0x1fd43fe89b71536 0x28c622c7db0f22 0x311e4d187750f86 0xeac4d18c030f09)) (q (w 0x12e405a8c41188e 0x268c5c088a29807 0x1a2405a89a317ca 0xb8a5f2cc031703) (w 0x31060ab8c03845a 0xb2443283b90e46 0x1f74621823f0522 0x2fcc2c480b5081e))))) (q (q (q (q (w 0x2a6c4a18a98988f 0x312e0518c498df6 0x1e141dc8c410e0d 0x8fc6258c1908ce) (w 0x2d420789a31886 0x1d2a626cc4708e6 0x11cc4d18c4d1896 0x2bba626c487188e)) (q (w 0x2bbe37d89b71286 0x6c40034c4f8146 0x91413e8ae098a3 0x278c2338a8117da) (w 0xb8c10b822d0f12 0x2904383860702ae 0x1e141d983b91522 0x1dc43a58c190f0e))) (q (q (w 0x18843b9876d0efa 0x311c6268615189e 0x2f9424389a3074a 0x20fc5fc87ca9483) (w 0x191430584c309aa 0xbf419183110caa 0xb9411f829102e2 0xf1c1f0841f1886)) (q (w 0x11bc236836106aa 0x16242c6838b081e 0x32c02a87dd0b1e 0x268c0518a79023e) (w 0x103c4b280b5081e 0x28c54c8a788623 0x1a244a28695119e 0xc4446b43558972)))) (q (q (q (w 0x245c46789451392 0x290425c86950d12 0x120c23f84731346 0x2ab4085431197ca) (w 0xee43918045083f 0x23405e44d5874a 0x1a5406585e30212 0x219426a84b9142a)) (q (w 0x26440ba82c905be 0x16244b28ba917e6 0x9e423980b5081e 0x11cc625408d8502) (w 0x2f94188808d017b 0x23fc1eb44d59346 0x17441d985a90af6 0x1e141be88af15da))) (q (q (w 0x1dc4233878903a2 0x13543b9876d0efa 0xc4413c8281011a 0x1532188c9a317ca) (w 0x17441ebc54f1696 0x1e24233837d048a 0x85c116878512ca 0x30643b6877305c6)) (q (w 0x25c1f08b4889ab 0x17543c385710b5a 0x18545408aed021e 0x119c4b28789008a) (w 0x103c26a82790502 0x1dc460c847f08e6 0x302c09f84af0e0e 0x268c1888135175a)))))))) (q (q (q (q (q (q (q (w 0x2e0425a4311816a 0x2a4c42f43e18622 0x1a741a383610986 0x1e8c4328b9511da) (w 0x32c4b089910fda 0x103c2c685890b1e 0x47c02480551506 0x233c4d180a314f2)) (q (w 0x12d434489c90d2a 0x2a0a1f0c3e10622 0xc444d183e112c6 0x5dc477878287c3) (w 0x8fc583827106ae 0x167a26ac9a303e6 0x1bec4458ad30a82 0x28c447f8b028a83))) (q (q (w 0xbfc53687830a5e 0x19444ae866d010a 0x15044f185790af6 0x12cc1d283b10766) (w 0x17444a989430d12 0x2b2437d88a30eea 0x1e243c2849b06fa 0x1db43be877112ca)) (q (w 0xc441f0813f0ee6 0x21622c840f1346 0x4fc4018bb110cd 0x22bc1d28aee8623) (w 0xd541d28c4e87c3 0x251c1888809027e 0x268c042878b027e 0x2144d18348810b)))) (q (q (q (w 0x30943f84085827e 0x17844a643498f86 0xc1a1aac9a30b86 0x2cc13a4307843a) (w 0x2d447385ad830a 0x10fc0428285081e 0x2b1c1838822810b 0x1c4a322c4771432)) (q (w 0x2edc60d4655809e 0x1624207813f016a 0x23be1208c428cdb 0xaac34a80cb1129) (w 0x23bc04682d7096a 0x90421f813f016a 0x2144d1840f0fba 0xa1426b408d8cda))) (q (q (w 0x2162078085011a 0x268c49889711535 0x4fc05e8a82811b 0xfdc2bf40bd887e) (w 0x15fe16084ee87ef 0x1a42c189d107a1 0xc4244ac2410cdb 0x4fc498843f1372)) (q (w 0x268c05e43118146 0xf8418848ef810a 0x10fc09f89a311de 0x2c1a042c0850146) (w 0x15945664311858a 0x132a21fc46f08e2 0x282a477c16b14c2 0x2ccc58688fb04de))))) (q (q (q (q (w 0x251e1f189ad098e 0x11cc08d889f0da5 0x10fc4a6c4690196 0x2c1c4fc809b06ce) (w 0x268c04583e3128e 0x7cc05a813f010a 0x11c64a6847092c7 0xd540ab84030929)) (q (w 0xd544488075086e 0x10dc2028a8f0d86 0x21bc1ae8033005a 0x15ac04d84f108e2) (w 0x268c13982710ade 0x15c4b8435d87c6 0x1244467811f0236 0x13dc36983190d2a))) (q (q (w 0x263c19a847304de 0x268c2388037151e 0xbaa19ac3e3135a 0x146421a84f1174e) (w 0xd7419a809b04ea 0x1014546433587c6 0x15d4175835d85ea 0x22c1f183350992)) (q (w 0x4fc04289a312c6 0x2e9c22b4403816a 0xd761ae825e892b 0xd742b5826b13f1) (w 0x97c2048a8e86bb 0x7c41c3862c8d87 0x225c01b802908d2 0x15ac1e8826b131e)))) (q (q (q (w 0xf8c4d686c30ace 0xa0404582dd05ae 0x100e04289a30806 0x26c535803708e1) (w 0xeac457456785d6 0x253604280e88d87 0x5a426388970445 0x11c61b3847092c7)) (q (w 0xf8c4b189f90136 0x13242b389f892c7 0x25341f18963066a 0x2d44d18403050a) (w 0x8743074403827e 0x2ab22b3c04f0772 0x62413a809b14f6 0x2e3412f494d8196))) (q (q (w 0x9ac51f8aac9323 0x11cc4a689910ad6 0xd844608a35128e 0xbaa460c3e3135a) (w 0xe9c4a6c4c9178a 0x23061f189ad1182 0x2ab44c8c9c50a4d 0x25341b08a35112e)) (q (w 0x26b44608169074e 0x7cc20180e907c6 0x100e042813f1346 0x17b434483c31021) (w 0x1f143f784771016 0x2bca4a6c805102e 0x1a544678b710db6 0x289c23b864e9373)))))) (q (q (q (q (q (w 0x1b4a327cbc312be 0x26e64d189c11372 0x28fe5de821d08c9 0x1a5431088cf040a) (w 0x170c2f087df0972 0x2df45794a419346 0x1a24467891d16e6 0x27044dc86d30d2a)) (q (w 0x30045e54a6b9346 0x4742f686890972 0x32c0ab85c30bc2 0x29e64d1810d021e) (w 0x29e4249838708a5 0x114e1648043038a 0x2f3c5af807f1795 0x22e41a6864e94f7))) (q (q (w 0x26ba54ccbc30fee 0x300450c88291796 0x2b0c57e49af875a 0x17bc2f689230d12) (w 0x113c5194ac39382 0x289c148847701b6 0x28ce09f8bc312be 0x2d52570cb251051)) (q (w 0x55c5534aed8726 0x2aac5964aa7845a 0xf7c1398569085a 0x114a555c4dd098e) (w 0x2aac11f8175012e 0xf7c26386f509ba 0x170c45089ae95df 0x2ed41a44af39346)))) (q (q (q (w 0xb1c54c43499006 0x266c10b82e30592 0x5dc57981570692 0x266e13982710136) (w 0x170c2f08aed0409 0xbfc5538a999346 0x1a2414a862112fa 0xe0436982f30d2a)) (q (w 0x10c53c84730926 0x2ccc0b882c902ee 0x8fc2b28a33012e 0x25341ef8aef1336) (w 0x100c1e38a6b010a 0x1932553c0b5027e 0x2bcc27b80450676 0x9de13b809b085a))) (q (q (w 0x115c53c82f30925 0x9b427884330086 0xa0404b8b0b04ee 0x1594619427787be) (w 0xb7416b8a3304ee 0x29ac553828105be 0x100c4a680b5078e 0x26e213bc13f010a)) (q (w 0x15bc04d84c71336 0x9bc5994a7984e6 0x2a9e58684c711f6 0x10d2576c2c91881) (w 0x2bca577c27509e2 0x1252581c9b915da 0x10d42188aef0632 0x8fc0ba8b030136))))) (q (q (q (q (w 0x2bca24ac9ad14f2 0x10c404d825500f6 0x1014012853b077e 0x131c12f82f505f2) (w 0x97e4d68b0b0ad6 0x1a543e1859d0fe1 0x170c2f089af1682 0x14ec1df825500f6)) (q (w 0xc6454a845705f2 0x9ac55384350862 0xb7c16e82d704be 0x9dc4d684950502) (w 0x214201894d016a 0x3645f6425f827e 0x6443e787d70fa6 0x30c41028a4101b6))) (q (q (w 0x5dc5cb811d15c2 0x1a5413a8621119e 0x2c0c2e189af0136 0x29ac5198aed03a2) (w 0x36609f80b51346 0x27e40ba809b1605 0x8fc06c83c7135a 0x253405a81f3160e)) (q (w 0x97c09f80850806 0xdc20d849281b3 0x11402381c5021e 0x1324527809b15e6) (w 0xa0404b81f31616 0xb945df8c288323 0x2ef41c98645043a 0x17445cb8ae108ca)))) (q (q (q (w 0x28431088cf12fa 0x1a54344868f013a 0x17844d78af30fbe 0x4fc05a89a30b86) (w 0xe044f481f084ef 0x43c01a802f0926 0x114c13b8045008e 0x28cc04b81910aca)) (q (w 0x2d41e383df14d6 0x4fc0428403129a 0xb7c140827904be 0xd7406c82d705ba) (w 0x100c4a6825f01b2 0x13e2023c13f010a 0x193206cc565085a 0x10ac25c84f7074a))) (q (q (w 0xaec3e94191886e 0xe4c1d588671046 0x3640c8842f05fe 0xac449186670d12) (w 0xb8c2f785f30bda 0xfc02b8157023e 0x2bcc1a489b9045e 0x9d404d8ae91346)) (q (w 0x241a0c8c285030a 0xfc03e8073138a 0x6bc4dc815704bf 0x5dc0ce84c9040e) (w 0x5a40b58ae90b06 0x17cc30e8af3045e 0x268c1a48057023e 0x1f6423b892684ef))))))) (q (q (q (q (q (q (w 0x2a32172c0cb0536 0x25c17a83df080e 0xb8c15882e5020e 0x26e42398157007e) (w 0x1a2413b82330da6 0x47c2f785ed1246 0x2bcc1a4822f00ae 0xa140b589a30136)) (q (w 0x28fc5aa41078322 0x1a5431088cf040a 0x9de4d185c3135e 0x1f44808891161d) (w 0x29ac13b8157007e 0x6740cc83c707be 0x41c13a89f902ee 0x11c083c191050a))) (q (q (w 0x21409f80b5129a 0x191420c40478806 0x64625c84b51432 0x1c4c38688c30e39) (w 0x233c2ea811f009e 0x1c8a13bc1910d2a 0x113c443885f0ace 0x2d413b8bcf16be)) (q (w 0x2da45e44277827e 0x161c54142e5979e 0x46c4da82e50826 0x218217ac9c11586) (w 0xd763e8882100fe 0x81c25b804f1431 0x17cc2f6861d0d12 0x47c36d86548703)))) (q (q (q (w 0x12ea1c0c1b50702 0x1f4c3868645043a 0xd741c087d9179e 0x26341d2833b1126) (w 0x2c1c138831b02ee 0x26321c0c9a303e6 0x10ae18d84f70676 0x280c4488565085d)) (q (w 0xd944c683a3138e 0x22dc2c3886488a7 0x1c8a232c4b914ca 0x113c5e58887095a) (w 0x286224ac0b516be 0x167624a84b508ca 0x47c4db85ed0d12 0xf1422e86558092))) (q (q (w 0x26b40ba81c50836 0xd942298315085a 0x8fc137842b04ee 0x4fc05a83810466) (w 0x100c02380e90136 0xda21c0c9a3010a 0xbf41ef856b080a 0x28e41d0837b077a)) (q (w 0x13844e5831b00ba 0x13dc5fb8368880b 0xc6c202826f01b2 0x7c416d807286d3) (w 0x193c29d8025045a 0xdec01c802d077a 0xe8c1d0834706ca 0x161c57e437b80ba))))) (q (q (q (q (w 0x1a544da81c50baa 0x12dc59a85d30076 0x3cc03b83a5072e 0x8b457680411382) (w 0x10b454a89ad02ea 0x2c1c11f805d06f6 0x7cc04d838106d2 0x11c074813f016a)) (q (w 0x3ce4d180850806 0x15941c0c32d0865 0x1384554831b1396 0x9cc13a8189077b) (w 0x2140f980e901e6 0x268c17a40f3808e 0x80a17ac13f016a 0xa7c08c80db1352))) (q (q (w 0x642202c6210baa 0x268c578464f892a 0x10160da84048fbf 0x24063e785870fad) (w 0x233c45187df080a 0x9dc32786950d12 0x4fc4d18bff0466 0x26b2202c4c90806)) (q (w 0x1f7e0ba8a33078e 0x940d383410865 0x1740208076834f 0x270425a4341834e) (w 0x1024344810d092a 0xbf42b585ed081a 0x12418a842d023e 0x4fc22e898d155a)))) (q (q (q (w 0x27045c5410d8136 0x124c43d810f0092 0xe944e383c5012e 0x106c29381ef021a) (w 0x10ac2648365038a 0x136404d813f016a 0x10454a8072821b 0x231c086837b00ba)) (q (w 0x26c135826d1616 0xb7c140813f016a 0x293a086c2d705ba 0x2402136cbff098e) (w 0x2a0c34a88cf1206 0x43c02489c1096a 0x18b4203845d086e 0x7bc17e83c50862))) (q (q (w 0x14ac29383150aca 0xd940e284530836 0x1f7c0b8826d077a 0x10ca0e2c13f016a) (w 0x2aa418d83df08ae 0x2d40e283db080a 0x43416b82df0502 0x11c07980850116)) (q (w 0x7160f989a30806 0x69c02e804100e5 0x4340e280b50fbe 0xa0404582df05ba) (w 0x100c04289a301e6 0x12445040f3808e 0x1f6423b87c6821b 0x29720e2cac70f26)))))) (q (q (q (q (q (w 0x11741d189c7085a 0x61432a837b86ca 0x26c0b5813f15d2 0x153c2728200880f) (w 0x29344da86210ba2 0x174c59a86950d1e 0x43c0d789c1096e 0x271404b83850a4e)) (q (w 0x151c1d289c7078a 0x19541b289a308ba 0x6b410b82e105b2 0xc5418d80210a1a) (w 0x2d4203826f08a6 0x5ac0238403027e 0x3cc04d828502d2 0x8604289a30116))) (q (q (w 0x233c2c382e50825 0x174c59a8695136a 0x204bc9c1096e 0x93c049878f0f82) (w 0x2ec14c80550102 0x178c2ea811f017e 0x12e450a8695119e 0x674574823314f6)) (q (w 0xb8c03982b10022 0xac04b80f502ae 0xbf429383eb035e 0x2b443d83a5138a) (w 0x8bc02e8a3908ba 0x2d404d83650042 0x5a40238403027e 0x22c079828502da)))) (q (q (q (w 0x10c2000c0851346 0x271422b86f50aca 0xbe422b4011938e 0x159429384310a7e) (w 0x4422e8b9d0062 0x461b28453062a 0x81c08c829f1201 0x22bc34a86210baa)) (q (w 0x55c21b80970972 0xf7c0d789cf0862 0xe944e282fd0a4e 0x17422e80ad10f6) (w 0x6740cc83650022 0x9d41de823302ee 0x4fc05a800104e6 0x5b40b480470806))) (q (q (w 0x268c04580f3050a 0x6fc5744001810a 0x7dc28f401182d6 0x27242e8854f023e) (w 0x1a243478a4d1586 0x12e450a835d02ae 0x6ac21b83a500e6 0x12f41a3802d09f6)) (q (w 0x28e427b842f0742 0x4fc18d80d9148e 0x8cc13b805d045e 0xe5c01d40218136) (w 0x2e9c50a842f0196 0xeec00e8a7b07be 0xfc03c8073074a 0x8426482f502ae))))) (q (q (q (q (w 0x9bc13b822f00ba 0x100c09f80b50136 0x2144d1808b008e 0x8cc0f98169039e) (w 0x7607980010022 0x17417e83bb06b1 0xf6c264840511f6 0x4008801d077a)) (q (w 0x11c079816d0116 0x231a000c0851346 0xdec2f0401d8502 0xbc4e08b3500e6) (w 0xb0c06580f10052 0x295c0b5819d05b6 0xa8c583839b12da 0x2d64139809b0116))) (q (q (w 0x86120857f003a 0x1a444a82850429 0x412080210077 0x21409f89a303e6) (w 0x121c06783988003 0x20602e8a38808f 0xe9408f8a7b1541 0xd9451c892f0092)) (q (w 0x257c61b82908127 0x1a242ce88d6812f 0x215205dc5ed0bea 0x2b7a05fc5850b0e) (w 0x2c0442f40f38592 0x6ae545886a8233 0x1c8a0dfc5851261 0x12e423288b70b0e)))) (q (q (q (w 0x17b42fa868911ae 0x93e2c58868839f 0x1c8a13bc58b0475 0x13c14cc7210b0a) (w 0x1a2446788a3023e 0x113c04b42f58d2a 0x143b442fd8522 0x1fb43d1884b10da)) (q (w 0x2a0c05f83158fae 0x23a441143599382 0x28641dc804f0fa6 0x218a1aec4b50972) (w 0x2fea1bdc8671502 0xe1625a84b90756 0x200a1cbc0571265 0xe021ddc7ff1502))) (q (q (w 0x21921c0c31b1396 0x21b4391885f0ace 0x22743b043c58fae 0x6d443043db9282) (w 0x43425c43eb8fb2 0x263404983a51402 0x4364d183550636 0xd9c2398adb17d1)) (q (w 0xbd41dc8495096e 0x43422788870e46 0x43609f80b51346 0x11dc5f48bef104d) (w 0x20217ac86d08e6 0xcfc400808186ca 0x1ff2201c86505ea 0x3112202c863037e))))))))) (q (q (q (q (q (q (q (q (w 0x1ffc3e188030b0a 0x2aba202c4050756 0x12e41d284050636 0x16144514407896a) (w 0x10364d187ff0813 0x103418d8a010125 0x233c08f804900ae 0x24e4d186950d12)) (q (w 0x100c049844f080d 0x4fc05a89a3021a 0x2e1419d83a08127 0x12402b88010636) (w 0x4360f989f30b8a 0x100e25a84050971 0x233c08f80570819 0x268c20186950d12))) (q (q (w 0xcec4b98b528807 0x272c5c2832d052a 0x100a14ac4e10636 0x5dc0868295089e) (w 0x268c04984cd1666 0x1942049c09b027e 0x2e541d883b3088e 0x1a2425b8a8300aa)) (q (w 0x2e6417a89b71536 0x21a442b88650b16 0x1f5c3f687a31096 0xd844f5410d827e) (w 0x100c49a88ae8677 0x268c086844f017e 0x2192086c4cb027e 0x215c42f89f304ee)))) (q (q (q (w 0x9de3eb886d10d2 0x193c0ab803f00e9 0x10b454a8c2108da 0x12406589170742) (w 0x2a6c46b83a508e6 0x100c4578a83136e 0x43413b844f017e 0x2d40f9809b0126)) (q (w 0x268c0458001027e 0xc8c1894075810a 0x11bc3b486570922 0x209c06580cf172a) (w 0x202c08e83930142 0x1a24467897d023e 0xe5c25c83470d2a 0x1fb409f80570756))) (q (q (w 0x2f5a049c7a3109a 0x2244536882701b6 0xc6c1e3843307f6 0x2d404988011552) (w 0x2ac2191c4e1027e 0x47c08e86d30142 0x19ac4be88cf0d12 0x2ed402b83ab0726)) (q (w 0x113421982ff0636 0x21b44328323086e 0x1f5c3f687a31096 0x2572191c13f016a) (w 0x1ff423f85bf0752 0x219c3f4879f1086 0x165440143a986e6 0xecc3fa87910fb6))))) (q (q (q (q (w 0x12e41d4c3a90756 0x10244314405896a 0xc4c1768352880f 0x202c1c986570cbe) (w 0x172c02b83ab072e 0x1fac3ea87a10ffe 0x25f420388a30b0a 0x101434a8689119e)) (q (w 0x100c04e80a105db 0x113c28984e1027e 0x404580750646 0xfa2189c9a3010a) (w 0x10cc1fd889114da 0x2d41898aa90636 0x2144d1808b0002 0x24c400431380ea))) (q (q (w 0x1792049c7d710ca 0x16143ea87ff036a 0x1a5434486211146 0x274050840505da) (w 0x268c09f80930806 0x2ccc0bb84e1010a 0x24e0008313099a 0x81a176c4e10701)) (q (w 0x15c1d582ff1232 0x221c5da843313e6 0xbb40498437089e 0xc4c2668b3302ee) (w 0x22c00080b503e6 0x24e03a80851346 0x2194400858b0d85 0xea2189c86910ae)))) (q (q (q (w 0x22bc541809d0142 0xc4c05f84030647 0x209a189c13f1346 0x9dc2c5833b11e6) (w 0x132c436886910ae 0x40f9819a86a7 0x298203ac09300ea 0x14bc5c3409382d6)) (q (w 0x1c7c39087250e1a 0x55c0d143818e3a 0x11b4610802d0c9e 0x32c1d0839f085a) (w 0x47c08d810d0092 0x4fc05a89a30136 0x403a82850126 0x17d448b819b08e6))) (q (q (w 0x22bc46b8a83074a 0x22c1898353017e 0x24c042813f1346 0x7cc0008075050a) (w 0x81c22e8a04821b 0x6bc018802b138a 0x188413b82230dea 0x220c434858b0c2a)) (q (w 0x30440bb819d0332 0x23bc049810d089e 0x1d40b58169050a 0x405a89a303e6) (w 0x40e02b810280eb 0x21a4400858b1261 0x93c42b410d90ae 0x8f403440bf817e)))))) (q (q (q (q (q (w 0x93e1dd880080d3 0x3c408d89c114e1 0xf445768b4d0196 0x7341bf43138136) (w 0xc4c599826f12da 0x6fc3fb431380d2 0x25b20dfc291144a 0x2ccc13781bf0582)) (q (w 0x268c18984cd00d2 0x25b20dfc09b06aa 0x6fe0df82d704d6 0xc4e5a683d10a51) (w 0x14ac53e814b15dd 0x73418980f1006e 0x52e1398275047a 0xbfc33984db09e5))) (q (q (w 0x32c54c81af14b2 0x188457d897d040e 0x178425c86950d12 0x9d40bb89a30b86) (w 0xdfe2c288ae86a7 0xa4451287f70756 0x277429d4397975e 0x10452c81f101e2)) (q (w 0xe5c160822d0382 0x8f40a584cd06a6 0x21920f8c9a304e6 0x32c543435386f6) (w 0x12e434a88cf023a 0x93c02b83530756 0x9e414082d705fa 0x268c04581bf03e2)))) (q (q (q (w 0x4fc042800100ea 0xbc18941bf816a 0x1a41b281cd1472 0x7c60458295099a) (w 0x404289a3037e 0x70c4fe41bf80ea 0x32c54d43a9969a 0xb041f4ca870777)) (q (w 0x100e04d823d072e 0x2fc2018317160d 0x403a813f1346 0x9d218bc1f3037e) (w 0x101e0f984038312 0x9e412786c306a5 0x268c18b80bf080e 0x93e0df8001027e))) (q (q (w 0xf9c1e4889d1079 0xc5e11e8baf0522 0x22dc38f8bdb1139 0x2fb441e44078e46) (w 0x2ebc14883e70792 0x26c1f44409847a 0x102420183e98582 0x101a206c0bf160e)) (q (w 0xe941dc86d70682 0xd4c1f488af1146 0x9e414082dd05fa 0x93c04580bf081a) (w 0x2d44d181f3037e 0x1d40008085027e 0x218c2c28864837f 0xbf65598800849f))))) (q (q (q (q (w 0x1a5417e88cf13dd 0x1ff21a0c24f070a 0x2dbc25a43e99262 0x259c4e0440d890e) (w 0xb0c0ab82e28827 0xfa445683848837 0xd54117841b0682 0x264449743419346)) (q (w 0x291c2668365039a 0x19cc04d834107d3 0xa140b68169030a 0xa1419183408857) (w 0x268c045842b017e 0x4fc03a81bf010a 0x106c61043238002 0xe84203842d045e))) (q (q (w 0x1b5c0658049009e 0x228c54d89b7074a 0x26c05f88af1506 0x114e0e68222885f) (w 0x1da217c285085d 0x13c1cf8407005a 0x104a016c3a50092 0x81c0d782ad0586)) (q (w 0x188436b8aad005a 0x185445183a508e6 0x66405f88af1506 0x10bc13a8177033a) (w 0xa14045842b0646 0x21409f89a3037e 0x277a016c0750002 0xbfc1ca839306d6)))) (q (q (q (w 0x26c04e80a10866 0x4fc5da810d00ae 0x30142268447086e 0x212c3d187ed016a) (w 0x2c8c2374077889e 0x17cc5e589270cce 0x47c239847717d2 0x15c5af828f067e)) (q (w 0x11dc06e410d8756 0x1a2408e86d3090e 0xe4c335897d119e 0x274050843305fe) (w 0x15c1d5810d0136 0x1fb43d18865176a 0x2d44d18b5f180a 0x10dc03a828f027e))) (q (q (w 0x268c0f8802d089e 0x37604280750002 0x13b42a683b10b6d 0x14bc28d81ff03ee) (w 0xea422941bf897e 0x26dc02a81bf10be 0x1aec432884b0136 0x1a8c5648a231146)) (q (w 0x217a0dfc38b0df6 0xf9c2b084bf0752 0x10c41e38a4f0466 0x19a43658077037e) (w 0x21a405f88d71592 0x2d7c6028883109a 0x268c0f980dd0996 0x1d4000813f016a))))))) (q (q (q (q (q (q (w 0x113c2268447086e 0x200206ec085005a 0x219404d810d07d2 0x5a40c28673180a) (w 0x217a086c28502da 0xbfc0bb88bd0c26 0x1dc0df843304ea 0x21a405f88d70cd2)) (q (w 0x132c5af8c051106 0x113c06e8285021a 0xb421b8447089a 0x2d44d1800100ea) (w 0x27c2000c085027e 0x217c400802d80ae 0x239c35340758fae 0xb43fc40778f8a))) (q (q (w 0x275a042c7cf10a2 0x2d943b440dd9146 0x4364008865104e 0x10c421a833308ad) (w 0x7c627e80dc837f 0x1f3c3e98bd10e19 0x85c2a741ff8fae 0x1fdc3618bae8647)) (q (w 0x3f607e863886d7 0x2dfa188c22f0621 0x23fc1c5c4c30432 0x14bc4d28a3711fa) (w 0x161c2c286c10f06 0x27242e889530f12 0x22bc344868f0d16 0x268c3c283ab0972)))) (q (q (q (w 0x1dc43c5877d0eda 0x1a121f4c0010eea 0x232424d81a90a0e 0x234c51b44138756) (w 0x119c171821709aa 0x16442d8442b9832 0x18cc2e886e7162e 0x8cc15887930c6e)) (q (w 0x10ac117801105c6 0x1e0c29781b50826 0x1dcc4d184e106ae 0x1e141d5878b0efa) (w 0x10ae57685530f12 0x126c45185a9180d 0xeac2c384fd17da 0x10bc2158780885f))) (q (q (w 0x1e2c3b887850f12 0x2c2a215c0011346 0x23fc10744479866 0x2fe44e486bb146e) (w 0x10ac1428447097a 0x1dcc1ab87830a5e 0x1e041d5877d0eda 0x1dc43c28789085e)) (q (w 0x10ae00089a30f16 0x30645a58a2f05c5 0x1aec36b80930b3e 0x228c13c827b08fe) (w 0x278c2c28a810936 0x10bc3c0842b0f0e 0x1c1c3c283ab0f12 0xfa409a8bad1816))))) (q (q (q (q (w 0x1db43b980b51346 0xfa600087750f16 0xfa4215c44f0f11 0xad457143e98002) (w 0x269447f8a310b5e 0x1a2c4e485d112a6 0x14bc25a86890d1e 0xe9e1f183a6889b)) (q (w 0x2594457817f0351 0x2884241847f074e 0xd5c3c181b5089a 0x1dcc3bf89a30aa6) (w 0x1e243c5877d0eda 0x59a0bfc4e10f0a 0x2a4458a85b1056a 0x9ec1d9847f0dce))) (q (q (w 0x22bc54188a304fa 0x1dcc4f185851502 0x113c3c5877d0eda 0x8640b344578f12) (w 0x1aec13e8bf11522 0x3742bd85a90766 0x2fb44578a831146 0x5fc3c0858709fa)) (q (w 0x1dcc4d184570f0e 0x113c3c5877d0eda 0x9ca0bfc7850f12 0x76a22bc369077a) (w 0xecc10785790b22 0x23fc51885af11fa 0x245c35d86e70966 0x14bc5fc86b51392)))) (q (q (q (w 0xbb40c2836883b7 0x28840ed84bd148e 0x1dcc3bf8965074e 0x1e243c5877d0eda) (w 0x76e1ab87830f0a 0x18242e68219000d 0x130c47f88fd0d3a 0x6a431086bb0dce)) (q (w 0x6d40ed86151146 0x154c1ab87830a5e 0x1e2c3be876d1346 0x76e27087850f12) (w 0x235c48b85410965 0x12bc58a854c86d3 0xb8c10b836908fe 0x24c2cf8c190a0e))) (q (q (w 0x9f413d86bb0dae 0x161454088a304f2 0x268c0ed878713c6 0x113c3c5876d0ee6) (w 0x302c38387850f12 0xfa40bf8135175a 0x120e05a80010ee2 0x124e583823f08cd)) (q (w 0x28041d08a211581 0x1bd425e862905fe 0x161c3c280ad0a7e 0x1e0c33e8010815b) (w 0x8bc17182b1015a 0x1e1c576805d0926 0x278c48b86a304f2 0x2fb446b86fb01ba)))))) (q (q (q (q (q (w 0x120c3c0858709fa 0x4d45d68c0b0e0e 0x1e24227878502fe 0x2d44d181f307d2) (w 0xfda056c0010ee2 0x2fb436b83b10766 0x161c45188af1506 0xa944b6417f89fa)) (q (w 0x75400343e98482 0x59c2d886070432 0xecc23f8a91162a 0x9f413d86210dce) (w 0x185445188af1506 0x1e244f185851502 0x2d44d18c130f0a 0x1e1c3be876d0ee6))) (q (q (w 0x43c580ad07d2 0xb144b6400789c2 0x1c1c1fbc2e303ab 0x4d45d68c0b0586) (w 0x43bf80b5000e 0x278c5f64007815a 0x1e0421587850f12 0x268c1f48787000e)) (q (w 0x1e1a003c001015a 0x1e2c4d18a8113a2 0xa14140846704f2 0x1c3c4844f015a) (w 0x13240d040018002 0xb1c5d6400789de 0x162449f40ad914e 0x8744b741a182ee)))) (q (q (q (w 0x2ca215c04f14ca 0x8fc139856f1556 0x120e26388a70dea 0x1c9c25bc2330009) (w 0x120c0b78aed0b06 0x2ccc0bb842b0e06 0x1cac39d89a3098e 0x1d0c3a4872f0e62)) (q (w 0x310c460833489ab 0x2bb439b88a7047e 0x1134381872708ee 0x13543a08567008e) (w 0x1cec27089a303e6 0x1d1c3a4872f0e56 0x41a26ac0010e86 0x131c2d68a4712c6))) (q (q (w 0xcd2083c1851346 0x16ec2c48735074e 0x55c39b82e30562 0x11343818477045e) (w 0x1c9c08387410ace 0x6141388233000a 0x1cec27089a309aa 0x1d1c398873d0e56)) (q (w 0x439787490e86 0x115c1d5873289ab 0x162435d8735146e 0x5dc100893f0c2e) (w 0x1d0410b8271036a 0x229c24182e3047e 0x1d243a389a3015a 0x4d400087430e5e))))) (q (q (q (q (w 0x1932272cbad15da 0x13d437a802b17d6 0x131c2d68223148e 0x36457c44ef830a) (w 0x1b9c39a89a50b62 0x18dc31985890d66 0x1d0429787930b76 0xb8c11982b109de)) (q (w 0x614117827504e2 0x2eb43818aed09ca 0x1d0c26a81350282 0x268c39787490e8e) (w 0x7a411840d98002 0x55407982e289ab 0xbcc55b832a8a1b 0x271429f8175173a))) (q (q (w 0x2e0a195c4dd098e 0x170c3498b1f043a 0x7cc26a850d0bc2 0x1a9228fc4dd1346) (w 0xd9c119851f045a 0x7b40f2858306ca 0x5dc37a832b02de 0x1c6228fc4c71666)) (q (w 0x257c45c81750ace 0xd52294cbaf144e 0x9cc2c4809b07c2 0x268c55b823f01d2) (w 0x26dc2c480e88a8f 0x22a2cac09b015e 0x208c2c480e7131e 0x1f4c59088b3127e)))) (q (q (q (w 0x9d40bb842b10ce 0x42a2cec04f0b2a 0x1134239864501ce 0x1c3438b87090e3e) (w 0x85c2ce871d0e4a 0x55428682c90086 0x1d92085c17109c2 0x1fa43cf8843000a)) (q (w 0x16fe43387d30b3b 0x9d411981770856 0x1716027859504e6 0x1c9438680470e3d) (w 0x42c2e2871d0e0a 0x268c1e285470a52 0x30b2085c0d90a3e 0x32c0738a830822))) (q (q (w 0xfc087810508e6 0x2adc04a82c701d2 0xd8c18e441182b2 0x2074073857508de) (w 0x13cc226847308ee 0x137c26784db0f32 0x257c45c817505ee 0xa441e88baf144e)) (q (w 0x1da217bc4e10822 0x1046432885f008e 0x2364d183e10119 0x16244b084111291) (w 0x3a4139809b011a 0x1d7a226cab7047e 0x257c45c8175008e 0xbdc2268baf144e)))))))) (q (q (q (q (q (w 0x42c06c851f1346 0x1e402e840485ef 0x245c1d280a70152 0x162446b88af011a) (w 0x1e4c57340a79346 0xe1434a88cf0baa 0x58c22b82330b3a 0x268c20880a70116)) (q (w 0xac40208aed0a3e 0x56417b822d05c6 0x1d42054c0d90216 0x2a43e987d1081a) (w 0xb8c1588aed0a3e 0x42c0ac82f7045a 0x245c1c240a981b2 0xa74045863908ae))) (q (q (w 0x21b40da80cf014e 0x1f6443088670ed6 0x10417182b10152 0x56417b8aed045a) (w 0x3644d1851f0216 0x7b40f482e28083 0x2a626386f50656 0x6a449f84bd13d9)) (q (w 0x170c307410b836a 0x2bc0b183bd0bc2 0x85c08585890116 0x1c3438f87190a1a) (w 0x246c1e2871d0e4a 0x4d405481411346 0x80449b85ae85ef 0x43c0bb857108e6)))) (q (q (q (w 0xfc10b827104ce 0x14bc11f8095058e 0x219442f82910a1a 0x2bb40f9884d13e6) (w 0x3a40d082708657 0x143455b823f042e 0x6864228b21175e 0x43c2b8847306d1)) (q (w 0x22e411f809504ce 0x101610b82d90216 0x2104158867d0b05 0x1434171817309b2) (w 0x2032202c0a9080a 0x81c5e186191446 0x6d429780570aea 0x22e43fb817709be))) (q (q (w 0x115c13a817507a2 0x162407480af156e 0xcac0d0803f080a 0x1502202c0a915da) (w 0x99c36a84730ae2 0xb1c10b8961021e 0x143455b823f012a 0x10143e687d1144e)) (q (w 0x2bb4054832b0342 0x252c13841a1807e 0x2adc11f82171292 0x21844af850d036a) (w 0x2bb40d0884f0fb2 0x86c1c541a18152 0x3a42c4810b0352 0x154c2708245156e))))) (q (q (q (w 0x8cc2d3438b836a 0x2b242dd86e71446 0x5dc01644059146 0x115c13a82330eaa) (w 0x162404580af02c6 0x8b417182b1080a 0x1d7c297838b02ea 0x1d443a6875d0eca)) (q (w 0x68424f87630ed2 0x4d409d80a905ee 0xb606c89a30082 0x131c37a86810d55) (w 0x16241f0404182d2 0x6864d183c506aa 0x22bc2ca84171001 0xe94024805d0972))) (q (w 0x55401f807d00e6 0xb8a17bc0af01d2 0xbdc0ac83558596 0x268c0d08019045e) (w 0x3a404d816902d6 0x1a1815e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,711622073747103769),(2,20771215915279992755492794126762762269),(3,8966153551103781183661),(6,95663820357678),(8,133606367707305),(9,516155),(10,299616551934913566875400273945),(14,133603079372972),(16,40380067201265844326979962189226704927),(22,330792845878514274926611966490460276776991),(29,133606367781042),(32,1094503917571195049),(35,309519165923789295375412879389),(38,125357010673832),(52,1532085),(54,240187873930720264126225162266),(58,38884097513637106202960099393252147231),(59,4746653364356956115693839197814831),(63,309514329630138465305336471574),(64,1058472920455176337),(66,318542514921514141009818952486166871719967),(67,6368958896100940945220405467365416),(68,117654657196118),(69,14362001470),(70,2074184387841581467599601695985971045853290518),(71,129208053096635),(72,16443482301),(73,1089998115900424361),(75,599217387022443329140474495032),(76,116560246309013),(79,127558852329543),(82,14020615484783001780284),(83,1140308395856542817482380515838663533216746384161924972575),(84,73450914551736046120599705),(86,467993324858934834043308744728),(91,111611168940174),(92,783713753920839726),(93,5821621074557870954790678151036953),(94,542253404097766928464012894233),(95,16242229367),(99,7969822195093433688214),(100,65288783476248604570755208),(102,123615100178952994481725446),(105,33615931619901783123973475719641144025665392410658),(107,529526884736539489460436963280445837000710),(108,330792845878514271904076056525002825392159),(110,36574359943369972188168248),(113,6420183078717662928942),(116,1753174),(121,125357010518173),(123,2941281),(126,11621885667284093698080),(127,309517654397539365418002808861),(129,2170458015464327360181163719385117),(131,22199176768975730736668571941342673740921074614303),(133,314448823358452011935321700671004141289519),(134,36225641447790873391454882922812932127),(137,57496047686536682561383837842467463199),(139,113812742340767),(140,94909310753731288864063535),(148,309520676712101922135804739615),(149,846786654426053264943509856278),(158,79167052046361),(163,702645114417979425),(165,599234011929390551305574219926),(167,4353854972749735673882),(174,33617905235851188246957671227231431298580215873542),(177,118209849475225),(179,14905419600110310195234),(189,708130115142863273691581767706),(190,927820695659610193),(191,1382810917918279476257669451221791443729760288),(193,7896044218846057586715),(200,7139987602315543815389450422575136),(201,10603716638),(203,127243279689435022388150280),(205,1089997566144528534),(208,21376535665743823726902291626647834991100367732767),(209,62871485144761566481203340),(211,7932933209995349246089),(212,309520677302469799986300674090),(213,1089956879381831773),(217,95),(219,247605539200129040543652315170),(220,87971601817745),(223,968390482211307670),(226,52176945458203278260478730039332323375),(231,710647101097535313044801306656),(233,12618090910408166268998),(234,1026924081684291729),(235,35666779945773584255107098),(236,3991998106810773545229533037847680853813280802),(237,330792846304380496767680226543848116314142),(238,124523344187269095199424524),(242,1094503917571096749),(248,299617156988168741189172314168),(252,87421241901083),(255,569508638434986200783366062105),(262,1094498968896454834),(263,93547158655447862905714977460906025244738301653745698),(265,120410483581073),(266,8966171564952333484201),(273,129207784276138),(284,2268352339660451890939053325606752926706107787283620184089),(285,2535593389066516912761321021726762),(293,1026923531391606959),(295,16241320048),(296,1089997561312190569),(298,71335035919336430667890831),(301,1094498968963571893),(302,1089975026156241062),(303,581885017546637434150481698952),(304,66498742218954119836795020),(305,133605830926517),(310,1094503914014097558),(315,73148646198841741694402654),(321,534842086685192960662194757752),(324,7969754636150751019153),(325,8966185102140568354862),(326,1026940026482163865),(328,98967590600824),(329,1040455773099507878),(330,8929264587448589607080),(332,133050571612176),(337,133606435250363),(338,103916399476766),(339,8412557564211637756058),(349,69292378558580928103273571913132630047),(350,129207382007995),(354,1026923531391606929),(358,8117553784115428565140),(359,2535600817008393585952042715947033),(361,1393961290683698279873004532226591023360614417),(362,14020088509751939129404),(370,5801229707492707114780968733630486),(371,93547158677756774881031413287717325903724250684194845),(372,12618104422856248549398),(373,133605831114962),(374,1040455773166624918),(375,65289927314005957083865224),(376,14794739153262386675778),(378,129200670122077),(382,133054732361806),(384,8634098664021563957402),(385,102816082641057),(387,2535581007247682065363910328057873),(389,67133721412309223028738880079508340770),(391,12027664488512367419398),(392,69521647185413086368874641),(393,8670811986741263925402),(394,56220806536716538958053407),(395,931004058041037197243757953112),(401,1657421977235554384),(405,22199165557351972794048294639779673273472337297455),(406,1040456873416532166),(407,13577744959299411337264),(410,181855290582274858688160334181296635640699949355892767),(412,1094495120404390089),(413,129207784661199),(415,18777313066954026511164838425565323286),(416,22107509495947141420897776398962849072056518303766),(417,292183169190877660091664039953),(420,36225641522076947155134625245244416022),(421,11419319740185001146478918572389646522574319247374),(423,1486237360290627659),(424,454667425350373421740721181635997675683870),(425,8928728586516641071160),(426,56221839824644083232800924),(427,1094503917570736158),(428,2698703265025008463104057139505422789190615071),(429,103372086783084842814472214),(430,479165096947556518114474670112794499874847),(436,20771641897890264655762913561980633150),(437,34231272151092393780412473540348461088),(439,2535600816706752625042968336105510),(442,104575662488404121520398365),(443,1630361895557636173),(444,129206173646957),(445,73144476703205743999303736),(446,233104384704571),(447,299616249703467684162867544096),(448,896341737088615979290546528272),(450,871572053092510978019376693280),(452,15906209933),(455,20771479616320842147974504603294384145),(459,40213325494582461550970734338659303456),(460,309519165923766777377276010522),(461,8966153550553823977646),(467,8966158076695788839119),(468,129207784399021),(470,871572052945076637018148798496),(471,2535593388461832583465130476830737),(474,35560013299707067465722861314229387296),(475,15235227820),(477,46850229365040727955070998),(478,8966158069548157657238),(480,16242221173),(481,12987016787981905813536),(482,579412158749372827423524380703),(484,1089970077414260853),(486,3936251688831021646868733900778557884997058589),(488,124806650757288),(490,10779857004293390097178919215362656839533240508445),(491,61147023406922231373257586619848196130),(492,13577366650333038387277),(493,931004058040897553765512183836),(494,133053592060083),(496,34396167955456709733639554803911876630),(499,1026923531391565992),(500,133603213426718),(501,1053944575707963435),(502,329419253559567574099459568252442430930975),(504,8929151952371149840465),(507,8412562077158187729041),(508,708154901664426648692720926751),(510,133055739748507),(511,202867814940731),(513,1035929081043288214),(514,40377835965353770314762076954040950831),(515,931004058040843497374166425616),(516,4908912633025662293595491538763838),(517,56826155070416369027842188),(520,579403091104749442903549796383),(521,6277843551536957234330809772362627839520863756289753521545258),(522,19608080564318087811425257139193765902),(524,68176231145489),(525,842274297200484497),(526,31074335262313046359384785392673415228),(527,66498594856687755479720076),(532,119861331779735),(533,18777313066952816958088366348052979729),(535,2535600816101920735313237159567422),(543,8966176086145354850458),(545,103367622207080622914215958),(547,1094501718212157608),(553,129207784399020),(554,118208238706830),(555,73450766905738507863785617),(557,309521584181337978293138735164),(558,129206576603278),(562,7139977676429179532272926019813393),(563,810742502202261534),(565,133049028092016),(568,319901816781882861733389475484978775318550),(570,173181000990782),(572,1967626491787611837139942826549262),(576,927820696397815889),(577,4929207435328075301023850094067736),(578,7600761199081552486428),(582,2028478672963555933725056765018140),(584,1026942225773822109),(585,601708379116508194808073011230),(586,871575679427175904894230200345),(589,35667481079691966308540478),(590,64683139704581502433476664),(591,86871888592929),(592,6937183316949163745137512682283054),(595,2393542236974530736983432948293646),(598,871547570758171732196060299281),(603,29744011954505275858463334919016013853),(605,2535581007247682056356713288040480),(608,194620672491619),(609,194621209362531),(610,886472062417313241543805296678),(612,15705358563),(613,16242229475),(614,16242262243),(617,1693419988264460376),(618,1067450430144184464),(619,963873136943898743),(626,2709854993436788940198807258861387227360256033),(631,330793511405220601967242059830400694550673),(639,50184158065617565081253314150703292430),(641,20106926480521241346459497879342301232),(642,87971601817742),(645,4908922549542925027447071652167718),(646,8412544056711290527897),(647,15638249640),(648,15638003880),(650,411078048925834402188981232981037143097378),(651,2096520526561326369070061155710290800119373853),(652,1094495120471548054),(655,22199176768975730736666096061300996468518695469087),(656,247606446115881703097323814946),(660,38883691850605472644870119163362140191),(666,129206509232294),(668,871572053092650589607825170464),(669,15906717900),(670,15906717868),(671,15906472108),(673,4340745175858759845929310530805777),(674,13577312604388260708369),(680,8215316761691995404733564278341698),(684,63145348290970495287153816260730904605),(689,133051511119902),(691,2535581007247681921232779333591057),(694,113647513383783458478178360),(698,1099011914909573335),(699,4505254168113195908854473693717504993710637090),(702,297140974714950986839901093940),(703,133606434889901),(704,16443654356),(705,133605830852786),(714,378855293435552254660169687054),(715,292182261942975493079071670289),(716,827013768165550123909087092750),(717,1058466322915647633),(725,15772434541),(726,8523359633540482580632),(731,247614002861602096447494873094),(733,35667259705234688779370543),(734,233104384704574),(735,56220806500687741939089439),(736,111829992268435379989569586),(737,927828394320977935),(738,16992008414891632139943596006100066320933881896977),(739,14315123789751604543522),(740,1823994135250616326),(742,15089887040847405711394),(743,40378910950396946238214569407233359898),(744,3481969),(745,35666890770370808183767072),(746,3547451),(747,113812742193227),(749,3285261),(750,3318029),(751,3547409),(752,113259362132049),(755,3416349),(756,20771641895413477735140884063891873826),(757,12323366345242449592334),(760,130873008645351149733797930),(762,3514655),(763,111225787599529898594918417),(764,13023964328121953026096),(765,14794739135668052885538),(766,126034501461787381667807244),(767,1842006886103498782),(768,35667149065323536238231590),(769,3186983),(770,59487861733902764436764260410608369694),(773,14499591248083033849922),(774,35667591841224500796080190),(776,1094503917570334763),(778,237502431215678),(779,3383599),(781,129204428857486),(782,3481903),(784,3547439),(785,299616552599050415966396022834),(786,106389936675052950703570969),(787,13208891138769618264102),(794,2744635),(797,20771641892938202267211529747220021296),(798,118761685434439),(799,37783396492988639789695036),(800,2454463750953809599534918059819040),(801,94905289007684416478355482),(802,38884340798566899171732993144460271648),(803,129207784317098),(804,711647909250457630),(805,14942313105852063088706),(808,15052993570294320398402),(809,133056746512539),(812,26296350451642499535708185),(813,2454451367624149564049094705676313),(814,3187019),(816,12765561280205473407007),(818,15503999151),(819,3481935),(820,3514703),(822,133603213590696),(823,13651613030074691780723),(824,810743601982406702),(825,8523422685585539956886),(827,2332717293200714834256562932154390),(829,3514711),(831,111229920201692592277954608),(833,3514715),(835,8377150211930747717907568852140119),(838,391226835589217649929698639902),(840,133606502392039),(843,94905288935628472513347613),(844,1418702609883955260),(847,13208620922791976034402),(849,3449191),(852,842266600015085719),(853,1040455773099507881),(854,1697916440328028202),(855,32644945066125572801159182),(857,3481963),(860,34714767393885933500583382057903757640672481845282),(864,1058432781971808286),(868,100949106390486919353589774),(869,3416435),(870,3449203),(871,7896134252353080664079),(872,129206173704365),(873,106393072869246211692658720),(874,309520677302469797786337919024),(877,10551947470165694996502),(878,129207784308911),(881,133605831188693),(882,133605831123122),(884,37783212016548400826384464),(885,2535600817008984079946625629782072),(888,102816149790865),(890,15839617250),(891,129204361674911),(892,13208413754460270772294),(893,230905361449022),(894,34155991763780352463994912),(895,34346682438567400797444304795534294061758384767010),(896,11053888561292934394342110121496959905718727860253),(969,94904624722236330264117295),(970,7160289818960266787265264594124863),(978,102266259095598),(981,455597601236965709797518467098),(1006,16242098295),(1019,927840490828922958),(1028,66797505402210504164229152),(1029,86441553765684210439553055),(1033,8929061902373264679081),(1079,1094495120471548102),(1080,783705507583754289),(1081,50184158065617565081248807802296852494),(1082,1612353544764842051),(1083,1612353544764842019),(1084,8412701700842472407194),(1086,13208413749512468447302),(1087,3383655),(1088,126451421356128),(1089,126454038577241),(1090,69518842983037269615321177),(1091,10201464921),(1092,120410483581070),(1093,3449209),(1094,96768768712849),(1095,309520677413186298723403530290),(1096,119311240405144),(1097,1094503917638443206),(1098,16308986024),(1099,133605361377451),(1100,7969808679346547925128),(1101,2454463750953551331603788172034080),(1102,13872496542763753201752),(1103,2892063),(1105,227057070751806),(1106,12765709902292852490266),(1107,810742502202212376),(1108,36574359997413167716614200),(1109,104576695564619044209549341),(1111,35666890770368609160511520),(1112,129204495949967),(1114,2892091),(1115,1035907085978312785),(1116,1053941280395296874),(1117,3481959),(1118,34760565381074805980643366),(1119,36574359997418665677406264),(1121,777458686794480180998057615391),(1122,8523422700980246069390),(1124,309520677302469803284835729470),(1125,1089973376754548886),(1126,1035945575932575886),(1127,3547423),(1128,133603213639830),(1130,133603280773290),(1131,235303407960126),(1132,292188005004845597396700495889),(1133,279805884528897659532103385105),(1134,783714855579664412),(1135,12348448791),(1136,106389641527148872540037137),(1137,126458199482487),(1138,981870484633411611),(1139,15436791927),(1140,10551947470165694996494),(1141,117659422089262),(1142,8412701699742960402574),(1143,1089995916877168809),(1144,91277847263391892245962766),(1145,37783285731457754703839264),(1146,13577312602188029493265),(1147,8670992151613790937178),(1148,118208171557006),(1149,1094498968695120022),(1150,14020088512500382261301),(1151,13577348635934796931113),(1152,126456320417850),(1154,309521583996834513706021339174),(1156,129758144102575),(1157,14429921439),(1158,7490080713748104462364),(1159,3121505),(1160,32644945066126123295170586),(1161,981897975645864011),(1162,8929151935873978343439),(1163,3514721),(1165,702640713216827423),(1166,3383643),(1167,264946673646399610962649014289),(1168,2842939),(1169,3416379),(1170,2580767),(1171,86322065391674),(1172,37783211930970660580843549),(1173,101166882226237),(1174,125356742115496),(1175,1040449725382910154),(1176,292182261942975501325476028438),(1180,98967590600800),(1181,120410080493661),(1182,62871559107391442671247502),(1183,35666779945766986380034086),(1184,1089956879851757596),(1185,3449175),(1186,3383639),(1187,8966176092743565762728),(1188,14362312823),(1191,106389051217826615373594641),(1192,106692057435979169445494806),(1193,3416445),(1194,14362271840),(1195,125356406612143),(1196,98967925784622),(1197,963869287847886934),(1198,14315123807345938333762),(1199,98967590600828),(1200,117660227395642),(1202,117658348347422),(1204,96218006151322),(1205,95667176079409),(1206,12617998514),(1208,7600896314770914394139),(1210,1035926881885814886),(1211,2535581007247682056356711945732113),(1212,1094504467595583658),(1213,12986944727638753280032),(1214,3383631),(1215,837756402579406875),(1216,13023824698389683552270),(1217,3416411),(1218,129206509240495),(1219,1035929081043288115),(1220,257522661258232982507863982102),(1221,114363102445743),(1223,8966144560948835467414),(1224,1058460824954568874),(1225,1094503914618167474),(1226,127558852591791),(1227,292182261942975493079071637521),(1228,8929260079443331440723),(1229,1434578972036132097899770244276556308591461050946603450399),(1230,108203325499062034197168166),(1231,129666223359703027364331542),(1232,106390084249006641569333277),(1233,10603716655),(1234,109412398870107956040917039),(1235,120407261962382),(1237,981870487116439579),(1239,871575681714819895502048051232),(1240,113812004274351),(1241,232747236229651964539936358414),(1243,35666779945758189213106190),(1245,114912589840528),(1246,6936818046561747853482),(1247,279807093454717274161278091281),(1248,14631010397),(1249,129206173802669),(1250,15906513068),(1251,14295900304),(1252,3383659),(1254,117657945710681),(1255,792727553399988360),(1256,16308986029),(1257,3383667),(1258,3039601),(1260,113812742193233),(1261,708130114515660456140170567694),(1263,247613398103517356855681761286),(1264,702630268863225915),(1265,86869271273502),(1266,134156727763131),(1267,1711471770639171692),(1268,8744693534779314937998),(1273,1053944579064004651),(1274,7674746342010023714956),(1275,3732255549333223081158718804713486),(1276,1035946125889749142),(1277,14020088509751603503133),(1279,129207783759915),(1281,15772434575),(1283,5801001905668814834171443130130457),(1284,13577312602189237444625),(1285,1094498968963571890),(1286,6936696433977169379421),(1287,13577312602189237452817),(1288,91278068624314179288088593),(1289,11476926623),(1290,240186966941153587736965496854),(1291,10738720918),(1292,981863890114289680),(1293,127005942472854),(1294,15906611372),(1295,47524241676198501125843350148574609434),(1297,3416427),(1298,1089970077414260850),(1299,837768498281513018),(1300,8929210537655118815386),(1301,5801001906877113450976767297970193),(1302,309520072249178594676352221213),(1304,14020088508102268911676),(1306,1094495120404332698),(1307,13577366650333239574576),(1308,1040449725315760270),(1309,96768768606367),(1310,567611759666010865804776694124919514267682),(1313,86441553675596823252877329),(1314,10066747431),(1315,1040455773166624934),(1316,129204361674894),(1317,2454456317570733495200561041195033),(1320,871558452566413900990726783006),(1321,4421862428525412149074347853873183),(1322,87971601793169),(1323,133606434889882),(1324,102815948423322),(1325,264948488215860274008162443278),(1327,96768768688283),(1329,846779546095444138),(1330,106389641527148872540094481),(1331,118209849270323),(1332,37783212016548399215509552),(1334,1058466322915647686),(1335,126452159619177),(1337,8486349053451213553766),(1338,309520072249205630018011766801),(1339,1094501715594903721),(1341,4422025853233438528453320995233814),(1342,133056142303399),(1343,96218006151325),(1344,37783396492988639521259576),(1345,35666890770370808720637984),(1346,15638143153),(1347,103366643785882),(1348,113643639274794003626524728),(1351,14765744338),(1352,122408351372412926619615298),(1353,13356005721448725102666),(1355,7505036313164029066113550463688767),(1357,35666779945758189213138966),(1358,7674566190327676370993),(1359,133606435209403),(1361,708130114515660456140170567702),(1362,86441664356061815668711446),(1366,13960339611),(1367,114363102445713),(1370,13577312604388663763017),(1371,133605092663449),(1372,51685932643499245727768614),(1373,1053955570891857998),(1374,4650209049288324325023103379510474073292103762),(1375,126454441369630),(1378,15503589551),(1379,1053962166686457949),(1380,228706338193470),(1381,309520676712115437332733362205),(1382,129207784677578),(1383,37783285817035493875367996),(1384,209464884707390),(1385,37783285817035493875613758),(1386,240188176162233725026115518486),(1387,35666779945773033895313434),(1388,6493974569610265067601),(1390,63145469517485573163278127267844948048),(1394,111612242813070),(1396,11946762406),(1397,117659421843502),(1398,101166680875153),(1399,8523418197380820304022),(1402,35666890738839013051064345),(1403,113643491664796120766554137),(1407,104575551798932480008347677),(1410,8966176092744169619654),(1411,1035929081311772840),(1412,309520677413177290974124556348),(1413,133605830893746),(1416,240186966904296145429062623246),(1417,120410617757883),(1418,2535581007851665260734022372622370),(1420,252563344724350999822212415494),(1421,12765709898993713274909),(1422,114852565094406983399596124),(1424,1053944574902657067),(1427,1927607168686342206),(1428,1094495120404332701),(1429,34230541867963675491598873632262455343),(1431,99517682008208),(1432,931042135182654066981213962281),(1433,127008760987814),(1434,1967626492089843292043600120201238),(1435,52594213549816990774181916),(1436,14020088512500852293692),(1437,13651612996539452907570),(1438,711654512695975969),(1439,783714856116535324),(1440,532377691032703401500782886926),(1441,7600896314764337471503),(1442,129205234262173),(1443,127008760471623),(1445,2535600816102142132265419658395682),(1447,3772919407673342312013749144502286),(1448,13577366650333038239821),(1451,916182623360171380288575553618),(1452,133603213639846),(1453,1035941172315086919),(1454,130304208896168),(1455,83571206004825),(1456,309517654397566396361548759069),(1457,87971601793039),(1459,14020088505352482938909),(1460,86441775194167088290963478),(1461,8929282601847367581903),(1462,103916198338710),(1466,1031403486014873631),(1467,7895855029178331422735),(1468,702614320642777105),(1469,8966153550553823953064),(1471,13097638680886774136866),(1474,1044962122311327951),(1476,114363102478511),(1479,583960766020122713967263761582703495208991),(1480,292188005004845597396700487697),(1481,12349390899),(1482,123615100291544634567647238),(1485,1058472920455184591),(1486,129207784571087),(1487,8670987642520161861678),(1488,1058466873409667279),(1489,986391685037899933),(1490,292188005004845595197677240337),(1493,702645111263338527),(1495,98967590600816),(1497,777497074875410557166043455535),(1498,927825092632322126),(1500,119857237205085),(1501,87421577068602),(1504,279807093454690238819551412241),(1505,981883686357368922),(1507,6862891440531216744481),(1508,702645111263797276),(1509,981868288160776281),(1510,4422095194198166464101646770618401),(1511,837753100084912186),(1513,1035945575932321934),(1514,282281160255261575416230772770),(1516,8929278042715825545322),(1517,1089950282781990928),(1518,8929205985121787617370),(1519,846779545021571226),(1520,103366643679391),(1521,1094495120403939471),(1523,299615645646399760565159534609),(1524,85769960824925),(1526,36574286196931022201487422),(1528,13577348635934797389872),(1529,702626969321971799),(1530,990912328639144093),(1533,927827291655610446),(1534,10201276503),(1535,133605830836374),(1537,846777896626552977),(1538,14362542169),(1540,85769423954013),(1541,711652310518079505),(1542,13688015584630034677798),(1543,11812593830),(1544,1089973376754548902),(1545,86871619870750),(1546,711652313672720417),(1547,1302681),(1548,851272699154243614),(1549,117661569572942),(1550,118210050646158),(1551,103366643802266),(1552,115459191160925),(1553,534855083523247076908274466960),(1555,4746440411769164587157427046547488),(1557,2292167330180429690711001501270038),(1559,8043708236831480209423),(1562,7600761203479598972961),(1564,25258252827085108198435373829438554145),(1565,22199187901658299260643884296363010495628496724015),(1566,702645112270495777),(1567,14020579451587936239676),(1569,963871487273713816),(1572,36558212023970648495807031495010541590),(1575,34564126641378030866406233537574592537),(1576,6126015639875800333810663961239592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s932943 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c15a82b316fd 0x16240da81a90b76 0x1c3438b87090e3e 0xbde1e287250e3a) (w 0x245c2ea81c50965 0x217a0e2c8d70c2a 0x252460d88650696 0x12f40e2858912c2)) (q (w 0xcc01786ab0602 0x1cc1d2804900ba 0xb2a0e2c23300fa 0xb8c15881c5007e) (w 0x50417b8019045e 0x3a402081a1026a 0x9d413880af0466 0x5ac0b4818b030a))) (q (q (w 0x268c2a980d9005a 0x60c50f402d89c2 0x16141b440d99346 0xc5411985168307) (w 0x1f5c1488be90ed2 0x12dc3b341a190da 0x1fac3d088470faa 0x7163ee858502c6)) (q (w 0x15da17bc55514e9 0x59447e82350a5e 0x1424548863104fe 0x1b9c365859f0a0e) (w 0x228c56483690dae 0x1d1c2c285731502 0x1cbc3a487430e8a 0x59639d872b0e62)))) (q (q (q (w 0xc06432842b0e45 0x1614127842b0e41 0x29b41ae438b8602 0x1a242fa83a50bc2) (w 0xe2c45188d7115e 0x3044323817714fa 0x7cc1188b2f03be 0xd41c38526881b)) (q (w 0x1c4082810f06be 0x2bc14180c1051a 0xa4404a884d0fba 0xbd454144178126) (w 0xff4577444d882e 0xd7c082810f159a 0x30c060828d00e2 0x58c4248a2504b2))) (q (q (w 0xa363ee8585015e 0x32c060809b1535 0x1c6087810900e2 0x2541e88b9d072d) (w 0x22bc23983a500e2 0x2bb4226828d1506 0x55404982e3081a 0xf445ae86f486bf)) (q (w 0x103616382c907fb 0xb40b2809306be 0xd7e4d1800109c2 0x286410283610b85) (w 0xdf40bb83690c3a 0x1b4460885850ae6 0x1c8439187250e1a 0x7cc1188b2f0e3e))))) (q (q (q (q (w 0x3a2226c2171346 0x19840898347125e 0xe94400859b104e 0x1a0c17a84b30936) (w 0x228c46b86890cf6 0x1f5c4328869082e 0x554049840d05c6 0x31442fd411395da)) (q (w 0x9fc315862f0c06 0xdec235859f032a 0x185431087d30f3e 0x65645186d709a6) (w 0xda42b98aad0ffd 0x1a2425983a50936 0x2ab440144b79146 0x12cc24d83a5096e))) (q (q (w 0xfc087810508e6 0xa344518689032a 0x85c12280950226 0xd7c0a0844d15da) (w 0x5940aa840d05c6 0x24c4d1800109c2 0x2ae43234113805a 0xf4414881770b0a)) (q (w 0x2bb40898c11144a 0x10341718217089a 0xb40b281550126 0x5044d1800109c2) (w 0x121c0c1411386be 0x1c7c390872517b6 0xbda0c1c5c50e0a 0x1da418a8a83056e)))) (q (q (q (w 0x1f5c434872317d2 0x268c59e818310da 0x16140e2886a8307 0x6542cd8384838b) (w 0x1a242708001048a 0xe9454189c11146 0xcea0cac9a3115e 0x27040ca836b07a2)) (q (w 0x24c0d081c51506 0x564171822d042e 0x13840b281130306 0x65601689a30002) (w 0x12bc23f86bb07ad 0x16141b482451146 0x1d343a9894102ea 0x1d943b4875f0ece))) (q (q (w 0x8b40ca813b093e 0x56404982e3042e 0xb40b281130306 0x6564d1800109c2) (w 0x26c07487dd0119 0x23612b8b6d02c6 0x7140b182330629 0xd9c4e041a18fba)) (q (w 0xb2c4e181a11506 0x15da0e2c9a3011a 0x2d2c548828d846a 0x2cc42d885070a6e) (w 0x1b5c37386cb0b3e 0x11fc4518ac90d76 0x250431f8585095e 0x1d443a6875d0ea6)))))) (q (q (q (q (q (w 0x127c3b287690ece 0x65415881c50276 0x4270802d02ca 0x44e08985131346) (w 0xe942f08473083d 0x8c44578a8303ce 0x5dc0f989a30716 0x30c213832c832b)) (q (w 0x25402b83ab1682 0xbb41cb82fd02e6 0x7163ee824f015e 0x25445c81b5144d) (w 0x2a0c49f847300e2 0x85c0ca8aed038a 0x1334599817705c6 0x5940aa80930226))) (q (q (w 0x268c00084e1005a 0x257c0e28b08832b 0xb2445c8baf0792 0x24c0ca82b1058e) (w 0x5940aa8113099a 0x268c00084e1005a 0xe4c5a3854e832b 0x187c30b86690d76)) (q (w 0xbf402b83ab040a 0x1f7412780af05da 0x1c34085871c838b 0xfc08741e78e4a) (w 0xfc08242f788e6 0xbde04a82f7096e 0xbdc45c810b144d 0x27cc0f38aed07d6)))) (q (q (q (w 0x85c0e2893f1642 0x2ccc0bb81f305c6 0x5040aa8093099a 0x14bc2c28ace838b) (w 0xa445d783c912be 0xb1c16488b9144a 0x24c0ca81c50562 0x4270802d02ca)) (q (w 0x1d420cac1131346 0xfac24387630216 0x232a0e2c93f1642 0x7ac03c80490b2a) (w 0x85c171808d0596 0x22bc5f483a5038a 0x2ccc0bb81a11506 0x60c0ac8093099a))) (q (q (w 0xb40b28113032a 0x2364d1800109c2 0x85c37389e705c5 0x1614297810b1146) (w 0x1d8c3b387511282 0x4ec24f87650ed2 0x6540c18159011a 0xb404981650226)) (q (w 0xb627080011346 0x21ca046c0af1845 0x462089c141009e 0x190a08cc9a308ea) (w 0x2e3a0cac5ef1246 0x1b140f28737068e 0x41c2a68483128e 0x1c0c0a083b9043a))))) (q (q (q (q (w 0x14b43a1872f1346 0xb460280010dea 0x8bc2774107898e 0x41c57681570906) (w 0x2c0ae41078002 0x4744db82050106 0x50402783b9043a 0x17d445186bb09c2)) (q (w 0x2e30a862111ae 0x12ac5cd84b10da5 0xb8c10b83d7074a 0x55c4538245058e) (w 0x1aec005870315da 0x11142c288a30d12 0x24c3a28747180a 0x1cac01689a3020e))) (q (q (w 0x43a187490e62 0x94c2aa857c8017 0x4042d989cd07ea 0xecc2f389531736) (w 0x1ccc2f783a50762 0xcfc54d811b166a 0x1411982730136 0x1c9c24380cf056e)) (q (w 0x1d243a1800b1756 0x1cec39587310e5e 0x2e01680011346 0x104041c0af04e9) (w 0x4060548041830a 0x26c2de84330fb9 0x13c10289b30c3a 0x10f439181410e46)))) (q (q (q (w 0x5dc53e808d01d2 0x2cbc0ef8c110c8e 0x103417182170462 0x41e0aa843703e6) (w 0x1c400d849114a5 0x25406480af01d2 0x1f5c20b82910506 0x2bb420682e3109a)) (q (w 0x3260aa81010126 0x58c06180950485 0xde42a6411b815e 0x41435d8035006e) (w 0x25425888a3007e 0x10f443282910192 0x85c08d87dd01d2 0x41c576840d05c6))) (q (q (w 0x10dc0aa81010126 0x4d4020851e8193 0x1c8a020c00b0202 0x41e4328be911b2) (w 0x90c01182590189 0x2bc0b184330632 0x41c21e808b02bb 0x32421b8b3d0342)) (q (w 0x24c4d1802d0016 0x33c3d541a18082 0x7163eb8769062a 0x10c406184010131) (w 0x71204cc0af02c6 0x3a421e87690276 0x6840ac80990fba 0x268c00580c90082))))))) (q (q (q (q (q (q (w 0x1f12005c02d086e 0x1c0a020c8170ace 0x1d243a187410ace 0x10440840c38e5e) (w 0xbba020c80f0e22 0x23418c81550046 0x9d421983df030a 0x30c02080af0862)) (q (w 0x8e21b83c5087a 0x139419a823f1335 0x2bb46028457114e 0x1cbc3a180471792) (w 0xb401187490e82 0x326000800b1346 0x16ec3c985930d31 0x4417182330562))) (q (q (w 0x2f240ab80c9045e 0x1d043a380470a5e 0x8c39787490e86 0x268c000802d0016) (w 0x564195886c8193 0xe5431a88c28343 0xbfc5e18057069a 0x8cc45c8a270fee)) (q (w 0x2adc22b84330a32 0x10f407480af02c6 0x68657684370342 0x219442f84bd0695) (w 0x1aac400886d0fae 0x3a4024805d087a 0x6411780af00e6 0x10dc01f81a10512)))) (q (q (q (w 0x10443eb41a182b2 0x11c3e241e790da 0x203c4088757102e 0x94e04c81e7087a) (w 0x8c06481590342 0xb421b80011346 0x57402040238016 0x10dc1e280c3087a)) (q (w 0x2a4418540418126 0x2b4c10d82190dce 0x16142b9810b1146 0x1d1c3a2852f0896) (w 0x1cbc3a487430e82 0x268c39d872b0e62 0x57610b82e28193 0x27cc148893f058e))) (q (q (w 0x1f74599843d02ee 0x10dc576811b01d2 0x564266809303e6 0x104064815904a6) (w 0x10dc00580230126 0x2e00089a3005a 0x1d0c011c4fd1411 0x161c45186bb005b)) (q (w 0x268c3a387030e7e 0x2bc0cd40418002 0x46e05784028193 0x1784344836106b9) (w 0x6860e788af1146 0x161c429842b0e35 0x2bc13a81770602 0x11bc1ae425391ce))))) (q (q (q (q (w 0x17843448473155a 0x22bc4518a83074a 0x68612981cf0342 0xd1c1b08b8f0e25) (w 0xb8c3688174839f 0xa0e583840d047e 0xad410c853703b9 0x176c2fd803d0362)) (q (w 0xa0c0c5827f0c5e 0x15ec38783d9039e 0x235c5f6842f0ba2 0x161c06e837d1146) (w 0x1c8c392870d09fa 0x1c7c38b87090e32 0x268c0d081410e36 0x55407a81f30002))) (q (q (w 0x20020e7c00b0082 0xee420a8a5306c2 0x21943918141009e 0x239c074843d0fae) (w 0xb8c11886d10236 0x7760aa81f3081a 0x219439182f51721 0x2bc47380e9087a)) (q (w 0x73c21b81dd018e 0x2c02089a302aa 0x1c942438704839f 0x6820eec5c51506) (w 0x2cf400580411346 0x46c04541a1839e 0x2c1c1198315087a 0xf7c0ce82ee8513)))) (q (q (q (w 0xbde057843104ea 0x239c074843d0389 0x68421b828905ee 0x268c0f981cf167a) (w 0x191a0d0c00b0082 0x1034171823103be 0x117402b870e838b 0xc44e28113040e)) (q (w 0x88c37a8177035e 0x7140b581691822 0x132c020818302aa 0x185431088d70bea) (w 0x2c0d080bf1346 0x10f4083418383e6 0x73e4d18b3d01b2 0xc0639181af0225))) (q (q (w 0x3a40b4843d0446 0x3240e78155038a 0x18542fa86210306 0x68426580bf11ae) (w 0x2c02089a303e6 0x1da402789da8083 0x36421e87d70e46 0x229a06ccb3d1346)) (q (w 0x2ad20c1cb07047e 0x18bc2fd82f10a6e 0x3742bc857b04fe 0x13f41ec86d7113a) (w 0x6862c388a30d76 0x1cdc60283671651 0xb8c15882bb0342 0x55c0c1818b045e)))))) (q (q (q (q (q (w 0x1cc4395873b15da 0x161c30a85d51592 0x73e3a187470e7e 0x1c9c00288df16d1) (w 0x1cc4395873b1756 0x11142d586b885e3 0x13f42b98bed0b42 0x73c3a184cb0e8a)) (q (w 0x1b5c37385f505e2 0x161c45188d70d76 0x1cbc3a487470e7e 0x7cc39d872b0e62) (w 0x10400580011346 0x2c1c11f83fc839f 0x8bc4e7825e8617 0x2bb40ac830b0032))) (q (q (w 0xc5218cc1f304bf 0x243218ac7690276 0x1d943a8842f0576 0x29c09d849f0ec2) (w 0x185456485d5062a 0x270c08d88e701d2 0x8b417182b103d6 0x144c583830b0466)) (q (w 0x1040ac89a30632 0x29e0e781f30016 0x5ac0b4822f06a9 0xcae1b389c283d7) (w 0x46c074843d014d 0x7ac5838233062a 0x56400581f30632 0x2c1a053c041039e)))) (q (q (q (w 0xd4082432d8486 0xb1c04a82230056 0x8bc4e78222866b 0x2bb419a832d0032) (w 0xa7a19fc4cb02b2 0x117402b8b4312e2 0x271431085d50406 0x1bd430a81af0062)) (q (w 0x95c17182170c8e 0x2c1c196823302de 0x132c05f833f03d6 0x7cc0e78159014e) (w 0x106020800b1346 0x402089a30185 0x8bc4958404814f 0x60c2c380c38a5e))) (q (q (w 0x2bb40ab87470e86 0x1cbc4d181f3014e 0x1cfc02087410e92 0x652053c00b0002) (w 0x60e39382f1019e 0x162c25f81a90e85 0x6d40c180a70e8a 0x1cbc3a487410e7e)) (q (w 0x29e00580410002 0x216442885670e35 0x2fc20c1c8530f9e 0x1c7438f81958a5e) (w 0x2c8408941a98e4a 0x18840d481138046 0x235c30a86bb0bea 0x85c0c185871146))))) (q (q (q (q (w 0x14a41e282c905c6 0x5540f98b07047e 0x1c342dd871c839f 0x5040278594853f) (w 0x85c0cc81a904ea 0xbc62c388a30d76 0xb8c1588113053d 0x1aec2fa862105e2)) (q (w 0x161c45188d70c2a 0x60c00883c50466 0x2fc20e7c155039e 0x16ec35d82b102ba) (w 0x20f429785871146 0x2ebc45c8a2712be 0x8cc11f829102ea 0x1d214fc1f3160e))) (q (q (w 0x9d40bb80850b0e 0x214203ac8e7015e 0x217a042c7cf0b76 0x1da1a5c7d70b76) (w 0x208421b82ff10de 0x36c0d083930d92 0x216c3ce883f0ff6 0x16ec14d88610fce)) (q (w 0x18542ea88d70cd2 0x232203bc34b010a 0x1f643e987d109fa 0x1d4042834b00ee) (w 0x1f4024805d074a 0x8cc01f82b100e6 0x64117801105c6 0x73c576829f0316)))) (q (q (q (w 0x2c00089a302aa 0x1d8203ac0a70082 0x1e6c3f2883b000a 0x1d7a03bc7cf10b2) (w 0x133c3cc87e3000a 0x8cc0ba8a2712be 0x79c12981dc800b 0x1044d181f30512)) (q (w 0x1d459e80a70016 0x10dc17b80d8810b 0x161c46b81dd0bea 0x2cf4042818303ce) (w 0x29c00580411346 0x11c3b0408580ea 0x214c3e7885910a2 0x6842d488fe808f))) (q (q (w 0x134c43b887502fe 0xa2427e889d1506 0x8cc2a980010b7e 0x1b5c35d81f3160e) (w 0x161c37d86a31146 0x5640f581e7008e 0x268c03a80a7010a 0x1d4206cc00b0082)) (q (w 0x36409d87630b76 0xb8c15880470b0e 0x8cc14f81e7045a 0x2140ac81eb160e) (w 0x2c4d181f300ea 0x1c203ac0a70082 0x2c7451b8473095e 0x214c42c885510a2)))))))) (q (q (q (q (q (q (q (w 0x85c45186e70d76 0x10f406480e8810b 0x1c640480708193 0x218c42d846b0b81) (w 0x5fe2978bd881b3 0x1884478811515ad 0x21841f587d90c2a 0x3645f8889d02fe)) (q (w 0x8c404280c900e2 0x2541718277042e 0xcb4119816f058e 0x1aec0aa81f3160e) (w 0x2b2436588a30dae 0x44c1c04071817e 0x15cc16a40858306 0x216442a88510227))) (q (q (w 0x155c435418390a6 0x227443b84e90342 0x134c37d86a309fa 0x9fa0d0c8a30dae) (w 0x2ce454882470c62 0x219c431837b01b2 0x108421183050342 0x58c04d80e905d2)) (q (w 0x235c33d86e704e6 0x1b5c2698ac90d96 0x3240c182431146 0x66417182b104ee) (w 0x5ac0c58c1102ee 0x2fc45186e700e2 0x44d181f302aa 0x1d4053800b0082)))) (q (q (q (w 0x1884511808480e3 0x185456486bb0bea 0x2fc08c88a311ae 0x1d400580411346) (w 0x312440b408580e2 0x11cc243809b015e 0xd6454183db0336 0x2c1c11983150512)) (q (w 0x46605f88a30dae 0x46409d84b107b5 0x1b2c06c84fd0a9e 0x228c56486bb0dae) (w 0x2fc18a8047042e 0xcb4119825705c6 0x2140ac81eb160e 0x7cc053807500e2))) (q (q (w 0x2e00580411346 0x170c4b280af1189 0xee45a786d50092 0x1dfc4d186490e0e) (w 0x5d2020c7850f16 0x2bc55b8275030a 0x104c0ed8774808f 0x11c3bb8965087a)) (q (w 0x1e243c2804115da 0x1ca43b9877f1346 0x13843c5877d0002 0xd5c3c181b50aa6) (w 0x2592020c00b0ee2 0x1754451879314ce 0x1e1451886f30dce 0x1043a58487056e))))) (q (q (q (q (w 0x1ca44d183570f06 0x2c3b8878b0002 0x1de414b88a48083 0x5dc1a38361127e) (w 0x12f460886d10aba 0x2cbc26a823106a2 0x18744f181f3038a 0x235c341837d0cce)) (q (w 0x42c3c18ac90d96 0x1e143c387890b0a 0xb8c10b87710f16 0x1ca40498c1902aa) (w 0x2c4d180410002 0x43c50e8652808f 0x25419a803f020a 0x1e0c0238aed08ce))) (q (q (w 0x161410b87850216 0x55460c878905c6 0x1e2c00087291346 0x24c00587870ee2) (w 0xadc34640478082 0x1e1c023874b090e 0x1dc43c589a30082 0x30c3c140418016)) (q (w 0x1c1c57683190926 0x228c35d87850046 0x7cc0aa87890b0e 0x1e2c00087291346) (w 0x2c02087810ee2 0x1a5c1958778808f 0x2c1c116823305c6 0x1c1c3c181eb0926)))) (q (q (q (w 0x175452880231462 0x185434486bb0dce 0x1e143c485871146 0x11c3a58487056e) (w 0x439489a303e6 0x1043c087710f16 0x3245f640478016 0x7cc3c489e30f0a)) (q (w 0x11c3c380010e52 0x2c02087811346 0x23f410785148017 0x188435d86e711fe) (w 0x14bc4d286b71392 0x12f42638741036a 0x1cec4d184e1088e 0x7443a387310e56))) (q (q (w 0x1d241428281114e 0x2c14387430e5e 0xc00b40418002 0x5e410d8197040a) (w 0x192c2bd85d902ce 0x8c1ec85a10c16 0x1b5c31084450896 0x185437d80dd0d76)) (q (w 0x1cfc2c384fd1146 0x9e44d187430082 0x1d1c398872b0e76 0xa1414088a703a2) (w 0x400582870e92 0x2a441468b148007 0x1b9c2b9863f0b62 0x161456486cb1146)))))) (q (q (q (q (q (w 0x59c58a8550802f 0x23f429780168083 0x13f428480410566 0x112c36b86e70b42) (w 0x1d0c54088a3088a 0xc3a285850ae6 0x1cac39d82791346 0x229c0e887470e62)) (q (w 0x1cbc3a482850502 0xe000800b050e 0x432005c21d11b5 0x1b6c3ac401785da) (w 0x43a34047954a 0x1a44e8817480e3 0x1d65ac8185109a 0x1a241c28c091505))) (q (q (w 0xf5441140859146 0x1e7c42188630eca 0x14bc56940a78fd2 0x3c407280168187) (w 0x7040a58a59099a 0x268c057867302d2 0x1c4143884d00ea 0xb1418040178006)) (q (w 0x3944b682e3055a 0x213414382c302aa 0xe9410988008193 0x41c2e983c3104e) (w 0x18840648be907da 0x235c30a86890bea 0x219400b87dd1146 0xa1c00189a300ea)))) (q (q (q (w 0x173c413401780e2 0xbd415880cb01e2 0x4426b896d14ae 0xa1c1208b7b02c6) (w 0x19741a7407590da 0x10e425f895d1526 0x2645b580e910be 0x10dc19483b11002)) (q (w 0x174c1e1882702b2 0x2fa41f681071506 0x17d43108a230192 0x235c30a8ac90d12) (w 0x132c05f88691146 0x1fb4425885700ea 0xa1c00b886510da 0xc4d181f300e2))) (q (q (w 0xb0c0ea841a802f 0xa1c42687690e46 0x1d6188841a80e3 0x4ec0a080710e8d) (w 0x5e0018001002e 0x1cda038c24112d9 0xf1c239847717ea 0x8cc3a0855f0186)) (q (w 0x2b24365896d168a 0x1c43a285730b0a 0x1d0c00189a30586 0x29dc44a40c98002) (w 0xea086c5850e8a 0x466120803b8546 0xd8449741978006 0xe9460287410da6))))) (q (q (q (q (w 0x2a0c06187370d12 0x15cc38088a30ba6 0x121c08681970e8a 0x268c3a180c90e4e) (w 0x1cac39d80170006 0x32600087490e62 0x1aec01180750e05 0xc4d181f31146)) (q (w 0x1d0c39f85870e7a 0x3dc25a40758002 0x8425e8bfd09d2 0x5dc0b580110b06) (w 0x861208b5916f6 0x1d0436983610a45 0x30c39b86890a5a 0x15cc38088a315a6))) (q (q (w 0x121c01087450996 0x1d0c27e80750e4e 0x7cc064873f0b0e 0x1cec00b80031346) (w 0x43a487310e56 0xa1444a80028043 0x249c15540c98042 0x2ccc23b826901ef)) (q (w 0x2d143a084cd0186 0x18fa086c743051e 0x43439384870572 0x1b9c2d085090082) (w 0x228c222844b0dae 0x1d142b985851502 0x1cec00b89a30192 0x9e43a487310e56)))) (q (q (q (w 0xa1445382c103a2 0x1d0c00180210502 0x15cc45f40418002 0x13f4064c0070e8a) (w 0x1d0c020873f0b0e 0xa0414288a70582 0xc4d1802104f2 0x860008749002e)) (q (w 0xb0c12080e50555 0xb0c1fb40419756 0x65c142810c832f 0x1043a285730b0a) (w 0x50438187490e7a 0x1065d582c3026a 0xa0414280c9114d 0x161c27e807504f2))) (q (q (w 0xb0c3a180410e7e 0x268c3a480211756 0x8600b80030002 0x704020c0e514b1) (w 0x1f7442480af0ce6 0x283203ac2870b0a 0x22e406180e5007e 0x8c44af83c9175e)) (q (w 0x6140d284f48193 0x3240ef8040821b 0x7cc03482c305c6 0x1d45a284cd021a) (w 0xa1c161815505c6 0x209408182fc8083 0x133442e80f105da 0x6140e0814b14b2))))))) (q (q (q (q (q (q (w 0x1d9c05782750ce6 0x4642c287dd1092 0x52c3884075850e 0x26c1dc843d02b2) (w 0x2a6c2e98a8305c6 0x29c1e881ed03d2 0x3c429585271382 0x73418980cb006e)) (q (w 0x464020807500d2 0xc00b8021050e 0x121c3af40a79346 0x22e406181750193) (w 0x40e4af83c9175e 0x170c21e82ed0e21 0x8b403c410d8322 0x174c08683a502b2))) (q (q (w 0x3c408e89c1009e 0x9bc0658029005e 0xb040e0896d14b2 0x2ccc34485f50206) (w 0x1a426688a311ae 0x4640208075014e 0x268c00180170042 0x10f41f08340814f)) (q (w 0x19cc04d80af01d2 0x1d4053816902da 0xc4d181190082 0x1d60108287002e) (w 0x22e40ba80c91639 0x29e512895f175e 0x13c064c1a90e35 0x1fba086c0cb023a)))) (q (q (q (w 0x228c3448539076a 0x66e3af817482db 0x22bc20383b91811 0x2fc45186d71506) (w 0x1d5c2a188168343 0x68421e87111022 0xeec52b41c1817e 0x58c008809b11c6)) (q (w 0xa1c1208b7b11a2 0x191c0e18230839f 0xb0c0aa82e283ab 0x46e08d81c083b7) (w 0x132c14381d503b6 0x79e0b4845283bb 0xa9a0eec4cb03ba 0x8c40b881df021a))) (q (q (w 0x7cc14381db042e 0x228c35d82870236 0x77405f88d70bea 0x5c0108075039e) (w 0x4360f989a30006 0x214c08dc8b7146d 0x85c178885914e6 0x1aec14382c303b6)) (q (w 0x73c0ee80bf1146 0x268c001801700ea 0x5c6010810d03e6 0x67417784010189) (w 0x2bc21b82750862 0x4340b881c10342 0x8403a81cf050e 0x7cc4d18003002e))))) (q (q (q (q (w 0x4361618b44818b 0x10dc21e80990111 0xf2418b883d0aba 0xa1c11682c5144a) (w 0x8f41198159017e 0xb0415082228113 0xa1c086808905c6 0x20f2086c1590996)) (q (w 0x28941e488b90b82 0x2fc20d8aed058a 0xb8a0b8c23d0466 0x5c405380890582) (w 0xa1c583823d021a 0xe9403d408982b2 0x17604288af00ba 0x10dc21e80990115))) (q (q (w 0x8bc00c81db00ba 0x1b2c06281590112 0x228c56486d70dce 0x840e780bf050e) (w 0x1d40f989a30006 0xb04601405d802e 0xa4017807280eb 0x6740ed8a571236)) (q (w 0x160c5bd839b0992 0x9045ac80690232 0x75203dc135050e 0x132c38d81a903ce) (w 0x85c45186bb0082 0x2cf439081db0b0a 0x1ec0a082871346 0xc00b802100ba)))) (q (q (q (w 0x10f42cf408983e6 0x2bc0d680e909f6 0x19cc0c2822f0032 0x228c03486d702ea) (w 0x1d7c3b389410b0a 0x1ec09d89a30082 0x22403a81f3002e 0x84143805d026a)) (q (w 0x1aec19140198006 0x12c445184fd0836 0x10245d7883d0ebe 0x268c583823d07ce) (w 0x2fc001813500ea 0xac4584408b83e6 0x1d8c24f89410eca 0x8bc0f381db05c6))) (q (q (w 0x6426580bf0116 0x4d409d807b0112 0x5c010828700ba 0x5e00189a303e6) (w 0x66391854510c9 0x1bd40e686530559 0x1aec3c1854d0a5a 0xee42c288a30daa)) (q (w 0xa943c286490f12 0x1e1c3c589a30e0e 0x8600b800307d2 0xb8c117806908cd) (w 0xa1c0ac8075054a 0xc00b87290042 0x301407e40018002 0x301454189c11766)))))) (q (q (q (q (q (w 0x163c40740039382 0x1941cf401790a2 0x16140d5402186c6 0x121c242405d97d2) (w 0x2a0c457807b8902 0x2d7c2438bc88113 0x1a240a38089075a 0x14bc5f3408b9146)) (q (w 0x17c451b89e0814f 0xee43b240c5836a 0xe842f040fd8e0a 0x163c408410d874a) (w 0x163c3ab417190a6 0x25dc38841ab8ec2 0x2a0c00b81710b1e 0x22dc07e8487056e))) (q (q (w 0x6ac2978b60835b 0x6b4457801702e2 0x219c2c78ba4802f 0x5c6392881710b2) (w 0x1c343e883070fa5 0x51c6028171002e 0x2a0c2c38c26802f 0x22dc07e8487056e)) (q (w 0x1d9410e80c48357 0x2142062c7050ec6 0xadc61387930b0e 0x17542e880c5090e) (w 0x12e445786950d1e 0x161c49f41ab8356 0x21b442c8867043a 0x29a0d6c72507d6)))) (q (q (q (w 0x1f443e987d7043a 0x1a5a0e7c72f0e1a 0x7565e583751242 0x228a0eec1cf0fb1) (w 0x79e25a86890fba 0x8e22780230e05 0x1e3c3eb8bcf05a5 0x83e00987c10f96)) (q (w 0x84e392800b10cd 0x2a0c457848701f9 0x31607e80c48487 0x16cc613817f0b69) (w 0x17444a980c5056e 0x12d434a868f0d16 0x73c121824f00ba 0xee41bf4247828e))) (q (q (w 0x1c94436886b10ce 0x88a123c147048e 0x5340e281691426 0x1784010882284a7) (w 0x161c45788f3074a 0x4b212bc86510a6 0xe1c130427f81be 0x149c0b4853f05f2)) (q (w 0x94c26c84c70506 0x4bc0188033004e 0x17da130c14d01be 0x1c8c432885f0ba2) (w 0x12e44a485890d1e 0x11cc61c4283915e 0x9841418bcd08de 0x4bc03280330bc2))))) (q (q (q (q (w 0x2c40748c0501be 0x40f9814d04fe 0x1a5430885f084c3 0xee410e82b716c2) (w 0x1c8c3b48865096a 0xa264b0858917e6 0x224541833b1381 0x5d401b81e48113)) (q (w 0x1bd450184dd11f2 0x9cc13a823f030a 0x25220f2c4c70162 0x301426380890512) (w 0x51c00081e501d2 0x29bc109408984c2 0x19422e421390ce 0x2c44fc81bf138e))) (q (q (w 0x26fc4ff8200837f 0x2bfc3894201843a 0x2474100870d0e0a 0x12d434a86890c42) (w 0xf1c1f185651382 0x9cc13a8177037e 0x90c47382570162 0x9840a380010426)) (q (w 0x8cc0ea42578112 0x6fc1398519078e 0x2f245e78c050162 0x22412b843716be) (w 0x1782044c2610002 0xa0c0eac3a50042 0x51c00080e90006 0x32c420898e84af)))) (q (q (q (w 0x1a5c14d87931042 0x8cc0e780c5056e 0x219a062c5d504e6 0x31439283eb1422) (w 0x1a5434786210ba2 0xef40bb85e10972 0x95c058827304ea 0x22413081470002)) (q (w 0x26bc45a8696818b 0x146411983bd1796 0x2f3c60280b104e6 0x31421b8b5f1792) (w 0x31613081470002 0x2f2c34b892115fd 0x27040e781ab1792 0x5dc1e383e3035a))) (q (q (w 0x9cc13a82eb0466 0x5c26480b111f6 0x9840a38089018a 0x1a443e740178002) (w 0x2f04005852d09fa 0x1f5c5e781cf0292 0x1cbc3ec870d0fa6 0x4ba005c0170026)) (q (w 0xb8c06f82311162 0x191200bc14d081a 0x2a0c1d285e10042 0x407487dd0506) (w 0x226058827e8043 0xa0c062c4190e49 0x81a010c0e90042 0x1c740da80df16c6))))))))) (q (q (q (q (q (q (q (w 0x52401041ab8e1a 0x18740d58c0502ca 0x5dc04487dd0b7a 0x53400b84cd1666) (w 0x24c00084e103e6 0x31445740218016 0x194c47c40c58486 0x26fc102852d0092)) (q (w 0x188414c8201043a 0x12d413a869502ee 0x93c3ee805d0162 0x2d8202ec001018a) (w 0xc6c37a85e10a5a 0x2c413a843309e2 0x2d7c5e48bcf180a 0x4005805d086e))) (q (q (w 0x260202ec021028e 0x2ed4369829900a6 0xbb417f85e10116 0x301424380b10866) (w 0x91c21b8b5f1792 0x840a3805d099a 0x642010c00b0002 0x17600084b903aa)) (q (w 0xb60a4802d02c9 0x17401683810e35 0x94c0448277180a 0x17442658001029a) (w 0x228c34485bd0d66 0x2c0f98021017e 0x220c0118886805b 0xb40a381a1020e)))) (q (q (q (w 0x8405f85bd0ba2 0x23bc00b40218016 0x73c107875104a6 0x1f6438687d50fa6) (w 0x7cc00580210026 0x54c0dc400b8002 0x270461d849a8043 0x17545d988a28047)) (q (w 0xe9425986950d12 0x30d402f812f155a 0x30140018c3d0046 0x3b4106402d9382) (w 0x164098812f04de 0x17626381e51666 0x27a202fc059134d 0x22629e853b0706))) (q (q (w 0x1f0c21182ff022d 0x1b4344834d128a 0x1f443e38145096a 0x4c2dc872f0ea2) (w 0x3a46028089005a 0x26c05880cb006a 0x17c098812f1382 0x840f5805d00b2)) (q (w 0xb6005800102a6 0xb8a036c059016d 0x22e185822d1386 0x2a0c61e80231869) (w 0x30aa011cc051382 0x1d443e787c3028a 0x8c009872f0fa6 0x239c466808b0112))))) (q (q (q (q (w 0x2c401a80e9180a 0x1b413a812f0136 0xb40c4805900be 0x54c0f9802103d6) (w 0x2fb2011c0010016 0x84005402d8ae6 0x116c3b440898002 0x79c0a2876b0ece)) (q (w 0x270460287dd02ca 0x14fc17989f48117 0x2c743b140b7938a 0x254c3b587670ed2) (w 0xc5648c3d028a 0xb8c11680b70a4e 0x54c0b2808b0562 0xe4e08c050fba))) (q (q (w 0x22e3a88a4b0f8d 0x4c39787d50fae 0x32c01a80290006 0x17c036812f1382) (w 0xe0a980e900b2 0x30d205bc05908a9 0x41e5418c3d0936 0x4c397808b0fa9)) (q (w 0xd41118277020e 0x2704466816f0196 0x1b4265832d025e 0xc270805900be) (w 0x2dc07487dd180a 0x2240f5802303e6 0x305c005800102a6 0xb2400e40038002)))) (q (q (q (w 0x4bc13580270816 0xa1c14080df025a 0x131c223400b829a 0x17e0ff872e8047) (w 0x2e001800b0001 0x84a036c0651189 0x51c60288e70486 0x1da432d87608113)) (q (w 0xa045c7270eca 0xadc613410785be 0x3f44a4858917e6 0x7740098283018a) (w 0xa1460280e90046 0xc143800b028e 0x45e0588a1681fb 0x3f6083800101fa))) (q (q (w 0x17c00981170111 0x4005810701fa 0x2e001828704f2 0x1cc03c833d0049) (w 0xa400e822d004b 0x164098812f04d6 0x54c0018285050e 0xb3a005c0010016)) (q (w 0x1f543eb87510ae6 0x226009872f0fb2 0xb245138013012d 0x37c09780270816) (w 0x51c04480c481bf 0x45c60287dd01be 0xa1c14082790002 0x41c0058003050a)))))) (q (q (q (q (q (w 0x4c5e3808881fb 0x37c05b8c048113 0x8b404b40df82a6 0x1640978029004a) (w 0x37c0448153180a 0x4140828501fa 0xc13c82870016 0x407e8153016e)) (q (w 0x2e48a87208007 0x2c33b86cf0e21 0x10845bb400b985e 0x1a244be89450722) (w 0x11bc1e384b9068e 0x11cc6108bfb00f6 0x1e4411c87f080b3 0xc243fd87ff0e66))) (q (q (w 0x2b5421182e91332 0x201452d87ee8113 0x2243888757101e 0x274c48e89450016) (w 0xe22005c4b50d12 0x89c446408983de 0x2de009829a812f 0x17fa06fc0130539)) (q (w 0x4c34b40fd8026 0x51600988f0820f 0x1b220b2c83d12ad 0x125c256416f894a) (w 0x6ae198893c8313 0x14820d6c15f036d 0x9044c9415f82be 0x6e61688a2a836f)))) (q (q (q (w 0x24c20e7c4a5140d 0x4c0eb41d58952 0x77624c894e83af 0x11e20f3c4970ced) (w 0x4c2ac41ef892e 0x8062c6868683ff 0x165a103c16b0429 0x4c595420d8952)) (q (w 0x3662c380d8841f 0x1bfa109c81b0f29 0x16142bb42158b12 0x89e24b82ba843b) (w 0x73a0dcc4a30371 0x4c46141cf85a2 0x75616881d48473 0x12d20f7c13b03dd))) (q (q (w 0x28a203dc4b900f6 0x3ac09642478066 0x48c16d82aa849f 0x94e16f824104e6) (w 0x27ea12bc3631451 0x257c1e4819b0a5e 0x1c72130c8b9175e 0x7ec392871f0976)) (q (w 0xac461f839100a6 0x28a41a38039055a 0x1f740b685e100b2 0x1a244be800304a6) (w 0x301403d868b12a6 0x4d40a6815302a2 0x64202cc0010136 0x13e412b82ff12a2))))) (q (q (q (q (w 0x133404d826f0526 0x4ce018813280f7 0xaac15681cd00f6 0x54c09a80e905b6) (w 0x94c3ee8151180a 0x11aa03dc0010006 0x309c2d985b502fe 0x219406c885282ff)) (q (w 0x9ae1dc840683f7 0x2a02cc25700b1 0x16404d89c117a6 0x734062828f024e) (w 0x5340a982db055a 0x1ec0a88c05026a 0x400182530fba 0x416d82ad0266))) (q (q (w 0x400180eb0006 0x294095886a8017 0x25144a982b102fe 0x1a24345821317c2) (w 0x2ac60280c50322 0x27043ee812d0136 0x2c001800101d6 0x3841618bde80b3)) (q (w 0x3bc123812e80f7 0x3be055824e81c3 0x38402c812b828e 0x2c001800100f6) (w 0x4ce0758a5480b3 0x2c001800100b2 0x79c2da886a80b3 0xac405282130a5a)))) (q (q (q (w 0x2f844a9816d0a4e 0x1a2c03281cd0066 0x26c0558c05096a 0x27043ee812f025a) (w 0x4005805901d6 0x38403d812b0006 0x4cc00080030016 0x2e00580030002)) (q (w 0x2dec0758a570021 0x2c02cc2410232 0x296001800103e6 0x2c12089d10039) (w 0xab2005c003014a 0xc647c803105b6 0xc601881251839 0x93c00580030002))) (q (q (w 0x400580b10006 0xe27e88da8003 0x2e1b58013144d 0x29638681490e5d) (w 0x4661d089bb0745 0xd6c33a89531639 0xe44188a291382 0x53416d82ad039a)) (q (w 0x201c0a88bfd106e 0x48c04d88351072 0x2d2c2d841238002 0x222c4a984890b3e) (w 0x1bec564863f04f6 0x15cc00982b71502 0x1bc07d8b1c824b 0x1b1c35e85df12a6))))))) (q (q (q (q (q (q (w 0x5f4029854d14d2 0x7cc43887150fe6 0x2062029c52f0ae6 0x1fcc1d2883114da) (w 0x153c17f84bf079e 0x13ac274855f11ea 0x1b7c43f89d30ba2 0x2204417859f0dae)) (q (w 0x2eec543406f906e 0x8cc0bb806f0ce6 0xb7c16d827304ea 0x21c441687150246) (w 0x1f242b981f302a6 0x2ff441c8835024a 0x1ce43cb8955100e 0x1d6c3f0883702a2))) (q (q (w 0x44198001029a 0x15e413e838e80df 0x16942a5854f0af6 0x276436a40fb8b3e) (w 0xbfc4498831041e 0x21c404d81270846 0x1012091c01303e6 0x49e00982b70a5e)) (q (w 0x8cc0a78a0303f1 0x49c41884c717fe 0x3ec27d88810246 0x1bec2e8888b1286) (w 0x1f2400982b706fa 0x20cc438806f04a6 0x1c540a6875b03e6 0x1ce441b87e102a6)))) (q (q (q (w 0x5445fe89550f2e 0x1be0008839100e 0x48e4c186cb1579 0x74c2cf84e30ab5) (w 0x1bb44a289d31116 0x13fa093c3cf0dce 0x7cc38a8871009e 0x4d414381590257)) (q (w 0x1541e98b18825f 0x141c08f84210846 0x2fb42cf80a3039e 0x20dc3f08bfd0e72) (w 0x233c45186d70f2e 0x15637d89430c2a 0x185430e88cf025e 0x20dc2b981350b7a))) (q (q (w 0x20e441a88330002 0x268c00088070ef6 0x16c2099c7dd00de 0x3e62978b1d01f2) (w 0x9044f280910555 0x108462487c9078e 0x19ec06589ab019e 0x2463ad88d71536)) (q (w 0x24402781570e29 0x301439c80a3136e 0x255440389a3026a 0x4099806f0ef6) (w 0x90406787c88123 0x26c2fa8273023a 0x1d6c02789b711ae 0xa1c0ac81550e2a))))) (q (q (q (q (w 0x44aa877b0122 0x4cc03789a3026a 0x146c0fe84e880df 0x17d40954091897e) (w 0x1dec2de88d70c3a 0x28c55241339346 0x272404888a282ff 0x14bc5f886bb10fe)) (q (w 0x4b65dd812c8123 0x1b5c4a2835b0136 0x2ac0964191913a 0xa3c0708191180a) (w 0x3012096c833106e 0x1f240098bed182e 0x20d441c8573025a 0x802096c833106e))) (q (q (w 0x48c37386bd065e 0x27040a18053163a 0x1c5441c85730eb6 0x20641e781f310e2) (w 0x4419883100f6 0xac420e82ae8287 0x6460758be1039a 0x50c0c8807b1381)) (q (w 0x20e40378c050e72 0x44038819106e 0x20d43ee80e101de 0x20c203dc00100de) (w 0x1d6c04980170216 0x1ce424e812504f2 0x1e5c3f087dd180a 0x20dc41a88390ae6)))) (q (q (q (w 0x4b4417883310e2 0x1f2400981f300de 0x5e60b800100f6 0xf3c49480210eb5) (w 0x29545dd80ed1032 0x3be0ff881880f7 0x20e42b9807b002d 0x441b8807106a)) (q (w 0xe94100401780de 0x1f1c23e875080f7 0x28c4cf8b26825b 0x20d43bd8c050e72) (w 0x50e4d18837100e 0x64606e8a8114dd 0x50e00b80010285 0x1041388199160d))) (q (q (w 0x2c6c2af875b0466 0x2c9c37d86830d9a 0x1dec40c83cf0ae6 0x3a441b88351072) (w 0x1f7400081f305c6 0x18fa0e7c2871346 0x20dc41a88391382 0x50c0e782b10586)) (q (w 0x5c4d1806f0002 0x110400489de839f 0x26c1ad84250242 0x8dc1b6847b04e6) (w 0x157c231845f0466 0x1f242b980db079e 0x20d441c877b1032 0x1f8441b87971056)))))) (q (q (q (q (q (w 0x1b344c185f501d2 0x1bec56488d71286 0x5c4d187dd0002 0x50e0a18287039e) (w 0x4f409b81970eb5 0x1ce424e805504f2 0x4403882d106e 0xb0415f8290839f)) (q (w 0x6bc1618ba283a7 0x13c09c82030eb6 0x7cc38a88710266 0x16f430e80010ef6) (w 0x1a449c41e79346 0xaf441841f9845e 0x18fc2d884730a5e 0x1d40fc82e30562))) (q (q (w 0x228c14386e703ce 0x1dec4198573039e 0x441b88351072 0x5c4d187dd00de) (w 0x4dc55241cf8286 0x85c1b983d683cf 0xb1c56982e3091a 0x24c1e58939042a)) (q (w 0x2204283842115da 0x9e413d827d0eb6 0x4942cf80a3027a 0x301439c8055093a) (w 0x250c45186d70d76 0x1e5c3f087dd0df6 0x20dc2b987c91056 0xb8a02ac001106a)))) (q (q (q (w 0x5dc6088b2f058e 0x13c09c82050eb6 0x7cc38a88710256 0xd9c293412b9066) (w 0x14b40d788310273 0x33c2d885f10c86 0x9bc27b41f9856e 0x30419f8333150a)) (q (w 0x6c41882671132 0x123c2488b1d0b02 0x1d6c04a82cd08e6 0x8b4117893903f2) (w 0x20b40f982e3042e 0x20e42b987c91066 0xa1c0008835106e 0x30647786f4812b))) (q (q (w 0x75c09cc1af0271 0x304206875b019e 0x16c4296852f1062 0xa1c09580950562) (w 0x20cc3e4857300aa 0x20dc41a88390ef6 0x248c30e85f501d2 0x16f446b86150dce)) (q (w 0x1bc00088a31592 0x116400b89a30fba 0x220200bc1cf0286 0x1ce407d8423013e) (w 0x1e5c41b87e1180a 0xd9c21f405592aa 0x32c06d88311032 0x1dec0278121028a))))) (q (q (q (q (w 0x250c2fa8055182e 0x235c2e8861d0dae 0x4c1be88a30df6 0x2ba413a87c90136) (w 0x20e4419871516b2 0x8bc0d2819912aa 0xa1417180e9042e 0x15600b806f0002)) (q (w 0x23fc47e84d117a9 0x20ba04ac52f134a 0x20dc297810b17e2 0x20cc1be85d10026) (w 0x1740548c42813f 0x24e4118830b047e 0xd943f940a985ba 0x1a4444088f50183))) (q (q (w 0x8b40f486d10e2a 0x85c04f88310152 0xdf42e8806f03e6 0x20cc00b88390f92) (w 0x20c2054c00112aa 0x13f40118095812a 0x30140e880dd1102 0xb8c13c8287125a)) (q (w 0x174435986e70152 0x1f24009837d1146 0x255441c883300e2 0x441b882d0f2e) (w 0x15400b855300de 0x20dc3cb809480ab 0x273444080dc812b 0x122c32540a991ce)))) (q (q (q (w 0x81c49c40fb82ce 0x42e16b82c1057e 0x42c3e480130809 0x20e415888310a5e) (w 0x12f4300410b8002 0x268c0bb882f1102 0x1645ac82a3153e 0x149a0a1c00103e6)) (q (w 0x1be429683090182 0x12f4263882f17e2 0x20dc2f881af0446 0x20cc1be88bb0ba2) (w 0x171a060c16912aa 0x9ec18681f701ae 0x20bc0548423010e 0x273439c85ad0146))) (q (q (w 0x1e5c41b87e10aa6 0x248c37d89431056 0x4c46b85f51592 0x1dec10c818b12aa) (w 0x35c080825e81af 0xb2c06088710042 0x1bc0f9816b02d2 0x4c30a80e90562)) (w 0x20cc08581430f92 0x255400b805505ae 0x218002 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6510329903),(1,2454451367624149564053492215316497),(2,3772973898799130300159669892808735),(3,8966153551103781183661),(5,34231393865358267089589700864217120800),(6,95663820357678),(8,133606367707305),(9,516155),(10,299616551934913566875400273945),(11,133055269027887),(12,13577452222574517559344),(14,133603079372972),(16,117659086340143),(17,1094503917570957480),(18,53198934889711963091353740),(22,309521584070648511599563440190),(24,118210050662559),(29,133606166454450),(32,4908915108904929122022566673236015),(35,708167594684214036332414230550),(38,125357010673832),(41,280416598982378239086285570089981023879197),(42,117660361408559),(44,1094477526137684127),(46,601709892007821689819952832657),(47,569508638730345776796888678456),(52,1532085),(54,8523422700980246143126),(55,117658549469231),(56,16308994235),(58,842274296999182481),(59,569508638877730578199262527519),(61,1022601038604054682279067967569),(63,309514329630138465305336471574),(64,1058472920455176337),(65,118209849376921),(66,510078448646410146038514434080),(67,6368958896100940945220405467365416),(68,1941645),(69,4665340492074901473242193810685980),(70,65289927187896371692904592),(71,129208053096635),(72,170161290427514572180300197062713729744943),(73,1089998115900424361),(74,4237642543517239220944170675629467640558641196),(75,11745468561),(76,7969961814928219406489),(79,3407754334090561690552442728874031),(82,6862873421734660751393),(83,2535600816102068309265824151183377),(84,4665484093120344106646811731017784),(86,467993324858934834043308744728),(91,1414163272303001626),(92,783713753920839726),(93,5821621074557870954790678151036953),(94,542253404097766928464012894233),(95,16242229367),(97,309520677413177290974124802110),(98,386280817940413274661077893152),(99,7969822195093433688214),(100,111229809516679467396104208),(102,123615100178952994481725446),(105,33615931619901783123973475719641144025665392410658),(108,111834567592393714858516530),(110,36574359943369972188168248),(111,1414163272302936090),(112,8929210537654111961247),(113,6420183078717662928942),(116,1753174),(119,63145348290998603181489316206335189021),(121,125357010518173),(123,6936818042712181391418),(124,7707625170971742312112400156041243),(125,170157800696888632009403852109842401738781),(126,224854356115486),(127,309517654397539365418002808861),(128,8966176092741216501913),(129,40213893402051363798008330434453946430),(131,11585118278274758623261),(133,73450877469060426776690735),(134,891791900586811473),(137,114852565094406983399596092),(139,14429716639),(140,932355087317205134),(141,7464496230087827692049708358574128),(145,69288544873678108697265579342330290258),(146,1393961291182199375297089614961540541941260313),(147,7727897676148385334777677701906519),(148,309520676712101922135804739615),(149,3367801848218801504264376728659039096108605471),(150,8043618171438351753274),(151,50184158008690156811749231426695192607),(153,3732354599650004984860748863103008),(156,129758144454699),(158,79167052046361),(161,601709890384508183842566946863),(162,11142315338119512449038),(163,702645114417979425),(165,599234011929390551305574219926),(167,4353854972749735673882),(174,103366442352689),(175,30225396254380090710122536),(177,118209849475225),(178,1035926882221416550),(179,14905419600110310195234),(182,4340945733631063206139825031200800),(183,12322888959833724805134),(184,4665484090702603075823301686706208),(189,708130115142863273691581767706),(190,927820695659610193),(191,708130115437997659825648148505),(193,114856882141490211782967356),(196,106390084321065885076029457),(200,4665253825996946198261348080009272),(201,10603716638),(202,111225787635561995961163824),(203,8412557571907682279569),(205,810742502202245148),(208,4908912623655195581686301380296736),(209,62871485144761566481203340),(211,7932933209995349246089),(212,111229809129357253850562576),(213,7416487430725586526350),(214,30225285546890752019488808),(217,95),(219,133606434889913),(220,86441553675605619815735313),(223,71032878373022749684859024),(224,40213812356588035273852681751800299552),(226,581900129562122493580952182928),(233,103916399558776),(234,4353787411606687440918),(235,4353854972749735608346),(236,3991998106810773545229533037847680853813280802),(237,842274297200484505),(238,12986944727638752886801),(242,8966176092743297073311),(243,86441664356061265778647062),(245,6863017550670860615825),(247,29319808793398229755731982),(248,299617156988168741189172314168),(253,13651680614313188261938),(262,35666226543435977926590481),(263,4178532942866659605908065427521583),(270,549957784193497929607120731413282958934050),(273,129207784276138),(275,8458542304514273450104985848602655),(284,94904624852840169098043423),(285,2535593389066516912761321021726762),(289,3164412462684260507114346119675936),(293,1026923531391606959),(296,1089997561312190569),(298,71335035919336430667890831),(301,1094498968963571893),(302,1089975026156241062),(304,940907578502862662986676535393),(305,133605830926517),(309,931004058040843506170863485009),(310,1094503914014097558),(325,8966185102140568354862),(328,98967590600824),(330,8929264587448589607080),(335,330793345231443673427115052677324931055663),(337,133606435250363),(338,103916399476766),(354,1026923531391606929),(361,1393961290683698279873004532226591023360614417),(370,5801229707492707114780968733630486),(371,93547158677756774881031413287717325903724250684194845),(373,133605831114962),(374,1040455773166624918),(375,65289927314005957083865224),(378,129200670122077),(385,102816082641057),(389,73450914547232446895980712),(391,12027664488512367419398),(392,69521647185413086368874641),(394,6862891422939030634527),(405,129207314653357),(412,1094495120404390089),(413,129207784661199),(417,292183169190877660091664039953),(420,36225641522076947155134625245244416022),(425,8928728586516641071160),(436,20771641897890264655762913561980633150),(439,2535600816706752625042968336105510),(443,1630361895557636173),(446,233104384704571),(450,871572053092510978019376693280),(460,309519165923766777377276010522),(461,8966153550553823977646),(467,8966158076695788839119),(468,129207784399021),(471,2535593388461832583465130476830737),(475,15235227820),(478,8966158069548157657238),(480,16242221173),(484,1089970077414260853),(486,3936251688831021646868733900778557884997058589),(488,124806650757288),(493,931004058040897553765512183836),(494,133053592060083),(496,34396167955456709733639554803911876630),(499,1026923531391565992),(500,133603213426718),(504,8929151952371149840465),(508,708154901664426648692720926751),(511,202867814940731),(516,4908912633025662293595491538763838),(517,56826155070416369027842188),(518,129205301215389),(532,119861331779735),(535,2535600816101920735313237159567422),(545,103367622207080622914215958),(555,73450766905738507863785617),(558,129206576603278),(562,7139977676429179532272926019813393),(563,810742502202261534),(565,133049028092016),(568,319901816781882861733389475484978775318550),(584,1026942225773822109),(586,871575679427175904894230200345),(592,6937183316949163745137512682283054),(595,2393542236974530736983432948293646),(608,194620672491619),(609,194621209362531),(610,886472062417313241543805296678),(612,15705358563),(613,16242229475),(614,16242262243),(641,20106926480521241346459497879342301232),(642,87971601817742),(645,4908922549542925027447071652167718),(646,8412544056711290527897),(647,15638249640),(648,15638003880),(652,1094495120471548054),(666,129206509232294),(671,15906472108),(680,8215316761691995404733564278341698),(689,133051511119902),(694,113647513383783458478178360),(698,1099011914909573335),(703,133606434889901),(705,133605830852786),(716,827013768165550123909087092750),(731,247614002861602096447494873094),(733,35667259705234688779370543),(734,233104384704574),(735,56220806500687741939089439),(740,1823994135250616326),(742,15089887040847405711394),(743,40378910950396946238214569407233359898),(744,3481969),(745,35666890770370808183767072),(746,3547451),(747,113812742193227),(750,3318029),(752,113259362132049),(756,20771641895413477735140884063891873826),(757,12323366345242449592334),(760,130873008645351149733797930),(762,3514655),(764,13023964328121953026096),(766,126034501461787381667807244),(770,59487861733902764436764260410608369694),(774,35667591841224500796080190),(778,237502431215678),(781,129204428857486),(782,3481903),(784,3547439),(785,299616552599050415966396022834),(786,106389936675052950703570969),(787,13208891138769618264102),(797,20771641892938202267211529747220021296),(798,118761685434439),(799,37783396492988639789695036),(800,2454463750953809599534918059819040),(803,129207784317098),(805,14942313105852063088706),(808,15052993570294320398402),(812,26296350451642499535708185),(818,15503999151),(819,3481935),(820,3514703),(822,133603213590696),(823,13651613030074691780723),(824,810743601982406702),(825,8523422685585539956886),(829,3514711),(831,111229920201692592277954608),(833,3514715),(847,13208620922791976034402),(849,3449191),(852,842266600015085719),(854,1697916440328028202),(855,32644945066125572801159182),(860,34714767393885933500583382057903757640672481845282),(864,1058432781971808286),(869,3416435),(873,106393072869246211692658720),(874,309520677302469797786337919024),(877,10551947470165694996502),(878,129207784308911),(881,133605831188693),(882,133605831123122),(884,37783212016548400826384464),(885,2535600817008984079946625629782072),(888,102816149790865),(890,15839617250),(891,129204361674911),(892,13208413754460270772294),(893,230905361449022),(894,34155991763780352463994912),(978,102266259095598),(1006,16242098295),(1029,86441553765684210439553055),(1033,8929061902373264679081),(1080,783705507583754289),(1082,1612353544764842051),(1083,1612353544764842019),(1084,8412701700842472407194),(1086,13208413749512468447302),(1087,3383655),(1088,126451421356128),(1089,126454038577241),(1090,69518842983037269615321177),(1091,10201464921),(1092,120410483581070),(1093,3449209),(1095,309520677413186298723403530290),(1096,119311240405144),(1099,133605361377451),(1101,2454463750953551331603788172034080),(1102,13872496542763753201752),(1103,2892063),(1105,227057070751806),(1108,36574359997413167716614200),(1109,104576695564619044209549341),(1111,35666890770368609160511520),(1115,1035907085978312785),(1116,1053941280395296874),(1117,3481959),(1118,34760565381074805980643366),(1119,36574359997418665677406264),(1122,8523422700980246069390),(1124,309520677302469803284835729470),(1126,1035945575932575886),(1127,3547423),(1128,133603213639830),(1130,133603280773290),(1131,235303407960126),(1133,279805884528897659532103385105),(1134,783714855579664412),(1135,12348448791),(1136,106389641527148872540037137),(1138,981870484633411611),(1139,15436791927),(1140,10551947470165694996494),(1141,117659422089262),(1142,8412701699742960402574),(1145,37783285731457754703839264),(1146,13577312602188029493265),(1147,8670992151613790937178),(1148,118208171557006),(1150,14020088512500382261301),(1151,13577348635934796931113),(1152,126456320417850),(1154,309521583996834513706021339174),(1156,129758144102575),(1157,14429921439),(1159,3121505),(1160,32644945066126123295170586),(1161,981897975645864011),(1163,3514721),(1166,3383643),(1167,264946673646399610962649014289),(1169,3416379),(1170,2580767),(1174,125356742115496),(1180,98967590600800),(1181,120410080493661),(1184,1089956879851757596),(1186,3383639),(1187,8966176092743565762728),(1193,3416445),(1194,14362271840),(1195,125356406612143),(1196,98967925784622),(1197,963869287847886934),(1199,98967590600828),(1204,96218006151322),(1205,95667176079409),(1210,1035926881885814886),(1212,1094504467595583658),(1213,12986944727638753280032),(1214,3383631),(1215,837756402579406875),(1218,129206509240495),(1219,1035929081043288115),(1220,257522661258232982507863982102),(1221,114363102445743),(1223,8966144560948835467414),(1224,1058460824954568874),(1226,127558852591791),(1227,292182261942975493079071637521),(1230,108203325499062034197168166),(1232,106390084249006641569333277),(1233,10603716655),(1234,109412398870107956040917039),(1239,871575681714819895502048051232),(1240,113812004274351),(1241,232747236229651964539936358414),(1243,35666779945758189213106190),(1246,6936818046561747853482),(1247,279807093454717274161278091281),(1248,14631010397),(1250,15906513068),(1252,3383659),(1254,117657945710681),(1255,792727553399988360),(1257,3383667),(1258,3039601),(1265,86869271273502),(1275,3732255549333223081158718804713486),(1276,1035946125889749142),(1277,14020088509751603503133),(1281,15772434575),(1285,1094498968963571890),(1287,13577312602189237452817),(1290,240186966941153587736965496854),(1293,127005942472854),(1297,3416427),(1298,1089970077414260850),(1299,837768498281513018),(1302,309520072249178594676352221213),(1304,14020088508102268911676),(1306,1094495120404332698),(1307,13577366650333239574576),(1308,1040449725315760270),(1309,96768768606367),(1310,567611759666010865804776694124919514267682),(1313,86441553675596823252877329),(1314,10066747431),(1315,1040455773166624934),(1316,129204361674894),(1323,133606434889882),(1327,96768768688283),(1329,846779546095444138),(1330,106389641527148872540094481),(1335,126452159619177),(1341,4422025853233438528453320995233814),(1343,96218006151325),(1344,37783396492988639521259576),(1345,35666890770370808720637984),(1348,113643639274794003626524728),(1351,14765744338),(1352,122408351372412926619615298),(1355,7505036313164029066113550463688767),(1357,35666779945758189213138966),(1358,7674566190327676370993),(1359,133606435209403),(1361,708130114515660456140170567702),(1362,86441664356061815668711446),(1367,114363102445713),(1371,133605092663449),(1373,1053955570891857998),(1375,126454441369630),(1378,15503589551),(1379,1053962166686457949),(1380,228706338193470),(1381,309520676712115437332733362205),(1384,209464884707390),(1388,6493974569610265067601),(1390,63145469517485573163278127267844948048),(1394,111612242813070),(1397,117659421843502),(1398,101166680875153),(1402,35666890738839013051064345),(1403,113643491664796120766554137),(1410,8966176092744169619654),(1411,1035929081311772840),(1413,133605830893746),(1416,240186966904296145429062623246),(1417,120410617757883),(1418,2535581007851665260734022372622370),(1433,127008760987814),(1435,52594213549816990774181916),(1437,13651612996539452907570),(1438,711654512695975969),(1439,783714856116535324),(1442,129205234262173),(1448,13577366650333038239821),(1451,916182623360171380288575553618),(1452,133603213639846),(1453,1035941172315086919),(1455,83571206004825),(1459,14020088505352482938909),(1461,8929282601847367581903),(1466,1031403486014873631),(1468,702614320642777105),(1469,8966153550553823953064),(1474,1044962122311327951),(1476,114363102478511),(1481,12349390899),(1482,123615100291544634567647238),(1486,129207784571087),(1487,8670987642520161861678),(1488,1058466873409667279),(1490,292188005004845595197677240337),(1495,98967590600816),(1500,119857237205085),(1505,981883686357368922),(1508,702645111263797276),(1511,837753100084912186),(1513,1035945575932321934),(1518,8929205985121787617370),(1521,1094495120403939471),(1523,299615645646399760565159534609),(1524,85769960824925),(1526,36574286196931022201487422),(1528,13577348635934797389872),(1535,133605830836374),(1538,14362542169),(1541,711652310518079505),(1542,13688015584630034677798),(1543,11812593830),(1545,86871619870750),(1546,711652313672720417),(1548,851272699154243614),(1550,118210050646158),(1551,103366643802266),(1553,534855083523247076908274466960),(1575,34564126641378030866406233537574592537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s932943 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131c4bc81ed0445 0x41c19588188183 0x35e583830b0466 0x7cc2f881af0182) (w 0x2b2449186150562 0x25543e480131072 0x14940fa862682d3 0x2a40f081ed010e)) (q (w 0x7cc185882f1102 0x20ac41b82b10aa6 0x1f240098ac91246 0x21e10c821b12aa) (w 0x1740d786590ef5 0xac439c80870182 0x1f241be88bb01d2 0x7cc419887112aa))) (q (q (w 0x21e083881880bb 0x5a402e810101ad 0x248c010840d0eb6 0x50c3e480131592) (w 0x255441c88330216 0x1bc00081f305ae 0x223a00bc055002e 0x14bc25f81771726)) (q (w 0x49a010c36f0ae6 0x28945e18261087a 0x1f740b2895b0792 0xf9c11e882d044a) (w 0xee42fc4055844a 0x219442f872303ba 0x17641b881510da 0x2124422863b1079)))) (q (q (q (w 0x8cc1f383c1109e 0x1f22037c3e71082 0x1f4c3e7870d0006 0x9ac41140c18026) (w 0x5c445786d708ee 0x35e3ee88a31506 0x20d4419802d105d 0x10f43e4402d9072)) (q (w 0x4c06081078f8a 0x22bc0aa89cc8183 0x49e09a85e102da 0x1e220a1c1c914c5) (w 0x71c1544169862a 0x14bc25f86ac82db 0x3740c8825082e3 0x216415b818281bb))) (q (q (w 0x1c3416987508323 0x1f2c3e0878f0f92 0x4c3ec87d50fa6 0x69629780fe8333) (w 0x121c21e8a2d06d1 0x256c1e4895f175e 0xafc16089390336 0x73e15887dd0586)) (q (w 0x1f243a8843d0349 0x1f443e287d90fa6 0x15cc51641a58026 0x1f543e48751087a) (w 0x4c0e787c50fb2 0x72411141cf8562 0x49439c41e18582 0x2b2c3f08797106a))))) (q (q (q (q (w 0x1e2c0bf8748824b 0x1b5c2fa83db024a 0x19c2092c8a311ae 0x5fe3d282bf0582) (w 0x25020f4c50b1029 0x2f742da85b108fa 0x14425341ed8b62 0x1c943a4880316b6)) (q (w 0x2a8a0fac8170f16 0x1dec3ad87c90bea 0x7de06081c111ae 0x2cf438a8b790ef5) (w 0x20dc5f4805c83f3 0x7de0fc87dd03ee 0x1e1206ec0dd06a5 0x4640be41fd9486))) (q (q (w 0xe941dc82ff068a 0x6a427e854f09d6 0x22dc0ab87608233 0x1d420ffc8af1596) (w 0x8063ec87c91596 0x81e3e48a650e19 0x208c0a680bd0f09 0x20cc56588f30eca)) (q (w 0x4d443388110e86 0x21640ff882e817b 0x6943eb41ff826a 0x220404841a58026) (w 0x20bc41b88391062 0x24605f88351066 0x242109c04f13ed 0x1a7c13840918002)))) (q (q (q (w 0x1aec119887f042b 0x63c126815e845b 0x13a428d85b10b42 0x21fc4e489531116) (w 0x152c35d86bd0d7e 0x13f429784bf0ae6 0x1efc3da87bb0f6e 0x2fc3dc87b10f7a)) (q (w 0x8c60a9896a831f 0x20cc41c81131061 0x1b9c0008113906a 0x8de05f89a31146) (w 0x157a123c90b1345 0x8cc1e388f513aa 0x9cc4fc85731102 0x20cc41b88390fe6))) (q (q (w 0x2c41188715106a 0x22fa127c0bf02a6 0x20dc41c85731102 0x94605f88351066) (w 0x90426480690b05 0x20642c385ce84a7 0x20bc41b88391382 0x28c449d81ec84af)) (q (w 0x12fc44741ed8a5e 0x13f42a483f10ae6 0xf1c589425f8a5e 0x15cc455855f103e) (w 0x97c42a87f90ec2 0x1bbc48e89d30ba2 0x2eba0f6c1ed0dce 0x85c0b288b9032a)))))) (q (q (q (q (q (w 0x18143c041958452 0x8940ca425f8f0a 0x168427e8974832b 0x98605f8baf0792) (w 0x289c4ac83ff0329 0x656112822903e6 0x14bc281822d17e1 0x1f3c2b984bf09fa)) (q (w 0x1f643ea87d30fa2 0x220c0ff422d8026 0x1f3c0c8876084cf 0xc9c32b830e8323) (w 0x265c0258b9509d2 0x1c7c3e984bf117a 0x218c3f4885b10a6 0x2a6c4db86fb0d46))) (q (q (w 0x2aec1d288888097 0x13f45f888f50a9e 0x1f4401087ce84ef 0x8600987d50fa6) (w 0x22e455282c90ec5 0x15e42db427f8fa2 0x16c41b9838d064a 0x242978a311192)) (q (w 0x2a9416387628013 0x134400487d104fe 0x97c27484eb136e 0x26c05881770302) (w 0x13f41ee827304e2 0x1b9c30a88cf081e 0x8437d86a31146 0x5dc0ec40098562)))) (q (q (q (w 0x8d4306827107de 0x14c429984bf0466 0x7ec3e9863f0b62 0x1e7c3f4846b10b6) (w 0x1a8c0c1800910c6 0x2b2437d86e70d96 0xac405f80211146 0x1a8c1ee82148043)) (q (w 0x1f6425f80130df6 0x219c430885914de 0x6b20c1c0bf10d6 0x13a428d8bf1031a) (w 0x92443f89c90ba2 0x15b431186d70dbe 0x14bc25f86eb03a2 0x1f3c513857309fa))) (q (q (w 0x1f543e987cb0fa2 0x6b605f80130fb2 0x22ac23085d70f85 0x1f1c3a8812d01a2) (w 0x2c4521878a81a3 0x9cc41487490136 0x8fc12d8ab70e4a 0x1f6426481950456)) (q (w 0x207c2b88574825b 0xadc5b3847d0b62 0x1c6c5f3882e83b3 0x8560aa81570e7e) (w 0x1d0c04d80b103f9 0x2adc38f82731046 0x654115823f04b6 0x214c2c387d30992))))) (q (q (q (q (w 0x8d65e4875a83fb 0x97e22783b90e05 0x7660ec890f1341 0x1644283855102cd) (w 0x17444a9854911fa 0x87c110868f0d16 0x55c38d88b708ca 0x220c0ec8761042a)) (q (w 0x20ec3f2879b105e 0x12520ecc1350b0e 0xa44362825b122e 0x8941148a37137e) (w 0xee4436852f042e 0x1d6a10ac8650e46 0x1522077c83501de 0x21dc2d0854f0bd2))) (q (q (w 0x131210fc4fd10ea 0x192c2e6869b02f2 0x2d442d0857b0ca2 0x11242e888bb0dae) (w 0x7441be88a308a2 0x1f843cb858703e2 0x24e439c88810fe6 0x19020bcc82f1056)) (q (w 0x15cc27e844f0772 0x1f3c39787c90e1a 0x5ac409427f8faa 0x112458a86b88507) (w 0x9ee13e827b08a2 0x1c543bd85870425 0x534419882f10e2 0x84e000813502ae)))) (q (q (q (w 0x20b441a806d00a5 0x2c40a988310eb6 0x14e00081351346 0x2e14523819f0529) (w 0x44c15c85cc833f 0x1aec373865111fe 0x228c22884490916 0x161454081d10186)) (q (w 0x1ce449c852f0ae6 0x20d441587e10f2e 0x44a13ec8310eb6 0x1f2415b858515a2) (w 0x44e41c875b106a 0x83a049c2850125 0x20b43e4883100da 0x54c11888391066))) (q (q (w 0xf8c234406d8162 0x244423989c1068e 0xadc067852f0732 0x1d6c3e4877b1062) (w 0xadc06780b68513 0x20e41448832851b 0x1c542c283ae8513 0x20d441887f31066)) (q (w 0x14242e4821c8527 0x4742d081b1052e 0x28404e81450406 0x233c36b86cb04f2) (w 0x2b244fb89b70c42 0x16142b986151146 0x247c1d38818813b 0x20cc4388292828b))))))) (q (q (q (q (q (q (w 0x21c409e809c8363 0x1f843cb8739106a 0x2763d287c91056 0x20c2106c0db0419) (w 0x2b1210ec7c9041e 0xd0c3ba42938452 0x64c360877b0e0e 0x1bf44be8598852b)) (q (w 0x26bc2f083490d12 0x4c2c2820c8533 0x1c5441a88190fe6 0x2852106c2990f92) (w 0x208c00985e101b6 0x8343e98833110e 0x441c420d852a 0x282c40c42958f7e))) (q (q (w 0x16ec0eb823301aa 0x20c42c382b7036a 0x1f2414a882f0eb6 0x3563d280010992) (w 0xf8c54786e305d5 0xa0e14282828533 0x1e243c0819317d9 0x8cc11c429b8f0a)) (q (w 0x15c42ba85691032 0x1bec2ea888b0b42 0x1dec44085870c2a 0x20cc41788371062) (w 0x1f5a11cc4c90f92 0x1f3a060c0130182 0xe3eb87d30006 0x1c0a103c2070fa5)))) (q (q (q (w 0x17843888707189e 0x245c4578a65074a 0x10f449c429d91ae 0x1f5a150c95b0522) (w 0x30342b04107820e 0x9d411983c702ee 0x2bc14381630862 0x1f4439784bf09fa)) (q (w 0x21f2153c7d50f9e 0x1d143a082ff097e 0xab605881510866 0x12fc04d863d09cd) (w 0x1ca43a28741154a 0x267211ac437046a 0x10cc13a82ff02ee 0x16da157c0af050e))) (q (q (w 0x10cc1bb809b132e 0x1c0c17f800f0ba6 0x55c27384e904be 0x1d0439d8235097e) (w 0xab415787290e8a 0x4d421b840f09fa 0x17d42258445089e 0x1a8c5648a2311ae)) (q (w 0x13b2007c0130df6 0xf1c17f8561148a 0x237211ac4310866 0xee448b870b1342) (w 0x15cc2cf86410dc2 0x1ee43dd87af09fa 0x5c57587bd0f6a 0xc405f8135052a))))) (q (q (q (q (w 0xfcc19480fa84bf 0x2324061875b049a 0x8644408573046e 0x84c128802d0436) (w 0x20ac3f087971062 0x2444198835106e 0x2fc14a80011346 0x19042438b368123)) (q (w 0x1892061c1350dd2 0x1cb4243844f079a 0x1c2c0ab81590e9e 0x15cc29780c30772) (w 0x1eec3d787b709fa 0x1e343d387b50f72 0x2443de800d0f62 0x24605f8135052a))) (q (q (w 0x56407dc27b0e71 0x16f409989530ba2 0x22042b9802d1592 0x20ac3f0879704a2) (w 0x268c4198835106e 0x2fc16f81350002 0x14b40e685248437 0x8de3d787b90186)) (q (w 0x8dc1d283ab173d 0x1eec3d784fd0ae6 0x86c3de87b50f72 0x132c05f825f0122) (w 0x25ea048c2df052a 0x38c05c874f079a 0x1e343d88135029a 0x8de3d787b90f4e)))) (q (q (q (w 0x13cc39682ff15e9 0x19043a784fb02aa 0x3409a83b905a6 0x15cc3d3878d0f62) (w 0x97e24382e6849b 0x1574221823301ed 0x1a2425e894513a6 0x1cb4532824d0146)) (q (w 0x1d3c0ab81550e16 0x15cc11b876f04be 0x1e9c3dc87bb0f5e 0x1ef400687b10f1a) (w 0x3a400b87dd15d6 0xb6c09a828f052a 0x1940d842378122 0x6140a58c1d00a6))) (q (q (w 0x2c40a9814d04ea 0x441982df052a 0x3e40bd87f280a7 0x15cc2668831033e) (w 0x2b244a988d70bea 0x20d441988370b0a 0x8cc0e682a880cb 0x3e656486cb0aba)) (q (w 0x75408e80a10199 0x67c34e87f300ae 0x144c07c84bd0982 0x17d43ad873900ca) (w 0x4cc46b815702b2 0x15cc02989a30ef6 0x20dc3f087970b0a 0xa540008833106a)))))) (q (q (q (q (q (w 0x138416f82db026a 0x2cfa029c2370122 0x113c4a9872d13f6 0xbfc1c98b110cc6) (w 0x30c02884fb09e6 0x1edc0cf852f0f52 0x342dc8135099a 0xee43de87bb0ae6)) (q (w 0x6140a540518f72 0x2d140ad40a184ea 0x1c2c02880a1015e 0x1dbc3d782df05b6) (w 0x1cb4227825e80a3 0x1440ab81590e9e 0x1ee43dd87af0062 0x343d8878d0f4e))) (q (q (w 0x24411b80530f7a 0xb6c0388135052a 0x128403d87ac8063 0x1eec07180e10966) (w 0x5045324051928a 0x1c609d825e80a7 0x146c124818d02bd 0x12fc2d8855d09d2)) (q (w 0x1ec40c787b70a5e 0x274c4e4887f09fa 0x227436c89530dae 0x1ef43dd85730f6a) (w 0x2e843d6407b8f72 0xeac23984770f52 0x24632084b5074a 0x1cb4143831103b5)))) (q (q (q (w 0x1ec04880a1827e 0x14c38580710e9e 0x1b8448b80510ede 0x1ed427e889d0dae) (w 0x1f740748031051e 0x1e343d987b115d6 0x343d787b90f4e 0x5c3de87bb0ae6)) (q (w 0x48c5ab4051852a 0x1a2434583cf13a6 0x3f425987ad0d3a 0x44407180b901c2) (w 0x1eec3dc80e9052a 0x2e6270800d0f5e 0x226c4df827902b9 0x3da061c1410772))) (q (q (w 0x28c13489450886 0x168c3968b330dae 0x65c13c8287050a 0x1edc29780c30e16) (w 0x15cc3d9828f099a 0x1eec038874f0586 0x1ec43c687a70f72 0xb0c5a287bd001a)) (q (w 0x2e43b780710e9e 0x1eec3d7857300a2 0x1ec43c687a70f72 0x1f7457587bd001a) (w 0xc414a80e9002e 0x9e4123825080a3 0x2e615780fa8147 0x10dc4a986a30ba2))))) (q (q (q (q (w 0xb456486fb0b7a 0x15cc08b89a304a2 0x20ac3f087971102 0x20cc4178835106e) (w 0x1c2a066c0bf0002 0x245c02980910142 0x1ec03886e10e9e 0x1ec405f828f0b3e)) (q (w 0x343d3878d0f66 0x1ed427e87bb0ae6 0x308a03dc7bd0f72 0x58c0ed80c7058a) (w 0x1cb405782870132 0x1ec048c437089e 0x1ecc3d781170ede 0xc414a80cd0f7a))) (q (q (w 0x7e4099407b80a2 0x75404087f28133 0x2bc39c813700ca 0x26403a86730136) (w 0x161441688330eb6 0x1dec4d18837106a 0x4f409940658002 0x19402081970e72)) (q (w 0x161414a882d1066 0x1dec4d18837106a 0x19bc1d440418002 0xaaa032c1c30552) (w 0x9f427a80e504d2 0x24e427d8065099a 0xa1c14282d70b42 0x222c02082790502)))) (q (q (q (w 0x268c56486fb0d96 0x20dc2c28573022e 0xa540008833106a 0x10603d80510062) (w 0x30c2978b450f6d 0x1ee43d981970e16 0x1eec2b985b90f5e 0xb0c00681170ede)) (q (w 0x11dc54b87ac80cb 0x4fc00a89d308e6 0xa1c2d1872d0dae 0x1d3c161806504f2) (w 0x1e9c3c687b100e2 0x15cc2dc87af0f72 0x45c3b782950f76 0x1ecc3d78091001a))) (q (q (w 0xc402880410f7a 0x4ec51e80fe802b 0x1d3c18286a1090e 0xac4161898909d2) (w 0x26c1f481770316 0x2d645bd84bd05c6 0x13f41cd88d100b2 0x94c3da81b7153e)) (q (w 0x1ee43d3878d0f7a 0xec456e40418f5e 0x141c0b38a910c96 0x168c2d285790af6) (w 0x245c373872d15ee 0x272413c82871116 0x146c17186b10d6a 0x12f40e881af03be)))))))) (q (q (q (q (q (q (q (w 0x160c338852f11aa 0x4403487b702fe 0x1ee43d780410546 0x343d8878d0f4e) (w 0x5c4758aeb0f7a 0x904018829501d2 0x268c12b400d802a 0x14fc179828b0002)) (q (w 0xac416180cb0a4e 0x7340478a57006e 0x6dc08b839b05c6 0x90401882530afe) (w 0x90401d800d002a 0xcec127400d802a 0x84c10d80ef0226 0x5c26580a3019a))) (q (q (w 0x18542ea88d70d06 0x20d42c28ac912a6 0x43e48013106e 0x4614a800d0f4a) (w 0x3b4102804911f1 0x8c413a80ef02ee 0x1f2400980b1029a 0xa3200ac7a50002)) (q (w 0x1ce43ad81e711be 0x1dec099812f02ae 0x187409a82df002a 0x235c34185f506fa) (w 0x2b244a986150baa 0x43e488330026 0x4e200ac2950f4a 0x33c2d880df0a5a)))) (q (q (q (w 0x1d6c0778113056e 0x175446b86830ae6 0x161456489530c2a 0xc63e48013106a) (w 0x5dc14b8b3b1665 0x15c10281210406 0x4c04d80810fe6 0xee41b88350b0a)) (q (w 0x12402b88c50fe5 0xec13a8177040a 0xb8c10b809f1062 0x4ac5768939058e) (w 0xdf430e8573105a 0x2b2436588d70bea 0x4c41b88350b0a 0xee04980010f92))) (q (q (w 0x1e9438a804f0139 0x102a020c7c90026 0x14604d81210196 0xc6c03e85eb0fe5) (w 0x14421981a705fe 0x10402280250092 0xb5c4548939086e 0x9e414082dd050e)) (q (w 0x45c3bd80310076 0x442708093002a 0xdf446b86670bea 0x5c41a85850ae6) (w 0x1f240098833106e 0xa5400687a50002 0x8cc1f180868023 0x54c0a88273037e))))) (q (q (q (q (w 0x9b200ac2df0162 0xa3455282330136 0x3543ad80150ef6 0x5c09a82df0426) (w 0x175446b85f50022 0x20dc41785870c2a 0x1e9400087c90026 0x261a00ac295001a)) (q (w 0x1d6c04c828d03d6 0x1f2400986150baa 0x1e94000877b052a 0x5dc04187388063) (w 0x4cc0278205027a 0xee3bd871510e2 0x42c14f822f05c5 0x161c3e480131066))) (q (q (w 0x1060008837105e 0x2064028c3671469 0x9c202cc0cb01b6 0x1241198073033a) (w 0xfc02c8121016e 0x53a032c0130136 0x194139823300b2 0xc2c11782e30562)) (q (w 0xc401d8aed0082 0x235c2fa837d0c3a 0x20bc2c386150baa 0x1f244198013106e) (w 0xc63d280010ef6 0x12f41ce82ff0df1 0x5e41d28b9d06ca 0x1ce42288513043e)))) (q (q (q (w 0xa1c14281f10472 0x45c01882790502 0x174445d888b002a 0x20bc2c3837d0df6) (w 0x4c4198837002e 0x343d280010f92 0x560088553052a 0xc616f81e500d9)) (q (w 0x1bd44a9852d16cd 0xee04d80470bde 0x1fcc14689251015 0xec13982ed0466) (w 0xa6440c89c10077 0x1f24144875b098e 0x1dec16f8135052a 0x5c00880150062))) (q (q (w 0x10600687a50002 0x20cc41881450439 0x16638a87c9105a 0x5dc37a85d10cfd) (w 0x26c08f89b30be6 0x20642fa81b880cb 0x61410289470c3e 0x131c032827502ee)) (q (w 0x1c54438804f00b2 0xc43bd804102ae 0x5c14a813505be 0x43e480131066) (w 0x54008800d0f4a 0x270409b803a8063 0x40414c87391032 0x1f24144875b098e)))))) (q (q (q (q (q (w 0xc408b877b052a 0x400b80150022 0x16201dc00d0f4a 0x1064198871027a) (w 0x206402b83a70fe5 0x4c41686db023e 0xdc42ee803c80b3 0xad410c85fd0d36)) (q (w 0x269428e80950986 0x17cc51189530ba2 0x20c40da852f0bde 0x102c1588910807b) (w 0x28e40b58347006e 0x12402b87f308ae 0xde01f80130242 0x124435783391539))) (q (q (w 0x28d423683470066 0x45406d881907c6 0xf402c80370196 0x1ce4020806b007e) (w 0x20b43d2809b015e 0x3d427085530f92 0xde41988310a5e 0x5d45768871041d)) (q (w 0x9cc0c283bd047e 0x1e94418803704ea 0xde3e4882d1066 0x21c409e804f00c9) (w 0x68c582403d8e2a 0x2bb429f89c505e6 0x280c37a8089007a 0x1ce4263882d1066)))) (q (q (q (w 0x2bb40e2403d8002 0x9cc0c2823f02ea 0x131c080803d04ea 0x20b414a803b006e) (w 0x45c3bd87c90026 0x5c00a80110062 0xde00687a50002 0xa04012802f0815)) (q (w 0x1040228285050e 0x8c16b87390512 0xb741438285125a 0xc408b877b006e) (w 0x5c4168011002a 0xa5400687a50002 0x278c21e829a8003 0xc0a006c7890f0e))) (q (q (w 0x3ac4b44011838e 0x5600080110002 0x5e1f3806f1099 0x7840e4864705c5) (w 0xc60788c1e8047 0x27040b6805500b9 0xb8c10b82290062 0x297c354403183f2)) (q (w 0xb6401bc1c7181e 0x4401180150062 0x1bc2018c0010996 0xc600080310456) (w 0x894148806f0205 0x1c201dc23d042e 0x40c26787990fc6 0x2ebc0cd82a112be))))) (q (q (q (q (w 0xb0402681d3144a 0x60411e803b05c6 0x239c018827504e6 0x132c0088023001a) (w 0x5607480150002 0xc613882090551 0x8f400b82a10811 0x85c11282290062)) (q (w 0x8c00a82c305c6 0x5600080110996 0x25d44af817104c1 0x28941488baf1172) (w 0x50c4de81af0376 0xa0416e828505ae 0x400a803b84f2 0x2d640c0866c802b))) (q (q (w 0x1c00e403d8482 0x1e120803d05ae 0x211442083b90da9 0xf9c38c8017109e) (w 0x8ac11480310046 0x132c10b82e1044a 0x5e1718007017e 0x22e44af823303d9)) (q (w 0x9cc01981d3175e 0xdc1088a5f0302 0x1bc40e389b1181e 0xb0c15f82c1054a) (w 0x45c00b82b105b2 0x2fc26580110046 0x560008007002a 0xc2003c0070075)))) (q (q (q (w 0x5e112822907ce 0x4600b801105c5 0x13400bc181181d 0x54416801105b2) (w 0x2b12003c001000e 0x460c382710496 0xb5c1db81bb1379 0x199426c801105ba)) (q (w 0x682003c001000e 0x2ac60281470182 0x1f5a008c09b03ee 0x5605f8013045a) (w 0x8e21e80530191 0x21b442f852f0031 0xde53f800c8063 0x17440fd80310046))) (q (q (w 0x2b242de89170d96 0x85c008801511ae 0x1c000822b05c2 0x1c0a01dc0e9017e) (w 0x191a01ec13f1816 0x401d803f8396 0xc201dc2330996 0x1b2c2e881fb0046)) (q (w 0x235c56485bd122e 0x4c4111800d002a 0x85c13a820b0412 0x4115822505c2) (w 0xec05f84cb000e 0x22ba006c0e90466 0x1c7c17f8141021a 0x19ec21e80230846))))))) (q (q (q (q (q (q (w 0x16f42e888d7122e 0xc601888648047 0x17440188023006d 0x88c00880150b7a) (w 0x9c404d820b0412 0x85c074800d04e6 0x4115822505c2 0x3605f84cb000e)) (q (w 0x4660985630535 0x8e27e8a0f0351 0x8c42c811b10a1 0x17440fd80238062) (w 0x5456485bd0d96 0x8cc01f8037817e 0x12a01dc4cb042e 0x16f40b085d10046))) (q (q (w 0x8241118015006e 0x26c008803d02ee 0xec139816304e2 0x2fc006840f022e) (w 0xb8410b80070996 0x36000822b044a 0x8a411281950521 0x1f3c13b870c802b)) (q (w 0x235c00987d90fa6 0x108433c867b0ba2 0xffc0184023887a 0xf9410580230fae) (w 0x15bc138809b078e 0x5411f8bff0dca 0x85c00380e911ce 0x132400680010456)))) (q (q (q (w 0xa442c380148047 0x56114822502ca 0x1c345e780a50005 0x28dc08c88508007) (w 0x1a8c2e881fd025a 0x235c37d85bd0bea 0x1cfa018c22b042e 0x2144429871b014e)) (q (w 0x85c018858710b2 0x302c10a40318456 0xc442f87230e8e 0x82c08680030026) (w 0x7c214842d02ee 0x96c139856f04e2 0x45c00a823f156e 0x85c00384c90046))) (q (q (w 0x8a4287822b05c2 0x283a00ac00d0002 0x13f41be87190ba2 0x5941488baf02ea) (w 0x89410b823f144e 0x64a00fc2290456 0x1c3400181410156 0x51a011c0130182)) (q (w 0x43a018c0ab0a0a 0xc40fc81090052 0x99445784b308e6 0xf1c17f856b021a) (w 0x19ec48b84210846 0x8c014c09b11ae 0x9cc11582e1042e 0x82411183d10416))))) (q (q (q (q (w 0x34473801f04e2 0x8a41128015000e 0x8e074843d0002 0x642a785011629) (w 0xa42e884390876 0x1c8c00983b906fa 0x21b443288570fae 0x91401187a30fda)) (q (w 0x82c104822307a2 0x239c00f827304e2 0xb8410b800701d2 0x4114822b044a) (w 0xa4200cc015001a 0x8fc00f81650b0e 0x178200fc229044a 0x13a2011c3a508ba))) (q (q (w 0x1a8c4418887110a 0x236a014c6fb115e 0x219c3928b5f14de 0x174c01482f48063) (w 0x117201bc0030026 0x11c201dc3651322 0x23dc413403d87c6 0x4c55f807f007a)) (q (w 0xec0018031006e 0x88c25e8023182a 0x26c0bb820b0412 0x7c139816304e2) (w 0x3400a8019022e 0x85c17082250456 0x662001c0070002 0x1f4c083827f02aa)))) (q (q (q (w 0x4d400987d70fb2 0x2dac06c400d817e 0x22bc06b81ff04d6 0x132c09a843d024e) (w 0x1bec4458ac90d96 0x5545f44015817e 0x29940ee8019980a 0x245c00a88650e46)) (q (w 0x3405f813511ae 0x1b74153401581d2 0x15cc05a8641086e 0x1f5413f84fd0772) (w 0x1f643e987cf0e1a 0x7e05f84cb0fae 0x1bec445826b115d 0x55439f4023817e))) (q (q (w 0x8c227800f0322 0x1b2c00a813503f6 0x2fc0098ac912a6 0x132c36e8031800e) (w 0x4d41198015003e 0x1c000800305c6 0x217c25f8234806f 0x10dc60786dd04de)) (q (w 0x219442b88690046 0x1bec36586a3006e 0x400f80131592 0x5405f84cb026a) (w 0x1c00182e30466 0x1f540388750802b 0x1f643e587c10f1e 0x49410040378026)))))) (q (q (q (q (q (w 0x2fc0748c05006e 0x4c5e780368077 0x2144488aae806f 0x10cc21a843707f6) (w 0x1bec35184eb05fe 0x303c0bb826f006e 0x1dc2df84fd0076 0x54c0ac8011062a)) (q (w 0x4119801502ae 0x1c00182e3026a 0xf843c24015817e 0x7040938023029a) (w 0x3421e80bf026a 0x6600c85d28077 0x219439183b90046 0x4d4074800d0076))) (q (q (w 0x9fc3e9400d817e 0xee05f87d70fb2 0x584025800f0045 0x103c05f81350062) (w 0x3e0098007001a 0x2194434823b10bd 0x8440d7800f10da 0x4c4db82670092)) (q (w 0x2c400886dd0076 0x4d4000800d02c6 0x132c003800305c6 0x5dc139809b017e) (w 0x1f4a006c01504e2 0x2ee2007c013006e 0xb9425a838511da 0x25fc2fa891702e6)))) (q (q (q (w 0xc654d88d70206 0xc4009800f0fad 0x1b7410880350072 0x564008809700b6) (w 0x26c006815702a6 0x132c05f801504e6 0x4d400080070506 0x952006c00305c6)) (q (w 0x174410885490a5a 0x13f41dc868f037a 0x1f3c3868207144e 0x2f2007c7cd0fa6) (w 0x3140a68155053a 0x10f409a800f0026 0xee400c88ae8023 0x21943eb87230026))) (q (q (w 0x3a44738011002b 0xcdc1774011826a 0x554033831f07be 0x2f3c10884330862) (w 0x289c00781bd086e 0x604008826f026a 0xb8c006823f181e 0x3e00080070006)) (q (w 0x17840338ae5073d 0x24145af4019874a 0x5541338ac7110e 0xbfc2b289c10dba) (w 0x10dc21984310a32 0xc609a88af0ba6 0x1dc2b2815503b1 0x19c55f852d13f2))))) (q (q (q (q (w 0x6f4108806304aa 0x216441e885312ea 0x3c00980310b0e 0x9bc0bb8233026a) (w 0x8fc60781810022 0x3400c800705c6 0x23a2007c0010006 0x1e244138189113e)) (q (w 0x297c0248063131e 0x1c8c14881bd0422 0x213443688650fae 0x6041378011001e) (w 0x4003823f181e 0x3400182e3026a 0x19042e880d2801f 0x13f41dc868f1312))) (q (q (w 0x1f3c38682070442 0x1f643e987c10f1e 0x10f447380130182 0x1c1c53287848023) (w 0x3141f08917029a 0x10f409a812711ae 0xb8c09a80070022 0x5dc139809b0006)) (q (w 0x239c074800f04e2 0x4d400388e7002a 0x15a2008c00305c6 0x1a242b8887f0c4e) (w 0x2f3c27e88e10c82 0x1f4c3e7870d0e5e 0x29ea00ac0130b72 0xa460984bd1416)))) (q (q (q (w 0xd9c2644031915e 0x32c40f8a351416 0x21644418a1500fe 0xc44808587157e) (w 0x1442644015802a 0x1fc4138a0b01ce 0x5443687d70f12 0x58c058815b0032)) (q (w 0x9c404d81770022 0x4003800f04e6 0x3400182e3026a 0x25c0028466801f) (w 0x5640594005847e 0x303c0c0800504e6 0x34007815702a6 0x1c00182e3026a))) (q (q (w 0x3443e840118002 0x5600981930fb2 0x228c4808047157d 0x1a24467891d002a) (w 0x10b41d186d30d2a 0xe42648bb90ade 0x16c10881cb112e 0x14139809b0022)) (q (w 0x54c0ac8c0f0302 0x4d4006800f02ae 0x1c000800305c6 0x73c3e680f28007) (w 0x24243e840058026 0x17442a4852d0a5e 0x81c27e83b90d1e 0x1f643e987cf0e1a))))))))) (q (q (q (q (q (q (w 0x2e94386400d8026 0x64457400f8fa6 0x3a421e8007001a 0x400182d911ce) (w 0xb1c00b81748023 0xee42e98be90592 0x21943eb87230026 0x239c0038011109a)) (q (w 0x46000800305b2 0x60460c8b7502e9 0xb241638c0f002b 0xb6c51d801103f2) (w 0x46000800305b2 0x4400f80130045 0x4003800305b2 0x1cfc36e8008802f))) (q (q (w 0x10dc227808d0e92 0x132c14182db002e 0xc16c8011017e 0x82004c001000e) (w 0xb6400488670dba 0x400380030022 0x3cc5f440098996 0x219439183b90ba6)) (q (w 0x7c0098009109a 0x1c0008283017e 0x26008800305b2 0x2f3c05780c71845) (w 0x4009800d086e 0xc16d82d9000e 0x2404007400d8022 0x84452f8be2801f)))) (q (q (q (w 0x17541134017912e 0x1a2c42c881f003f 0x12e42c38abf0d2a 0x4a2007c00f115e) (w 0x1d2439f80238b0e 0x113c04687370e52 0x1c006800f086e 0x6416d81170562)) (q (w 0x2400b8c0f0302 0x400182d90022 0x1a5400f868a801b 0x1f5c39187890312) (w 0x34413886d10ca 0xac40038009002e 0x4408b800105b2 0x9d2004c00305b6))) (q (q (w 0xb2416380af002a 0x45c00481f9182a 0xc16d80010022 0x22bc0158ad88013) (w 0xc82006c05b0422 0x18410883a10356 0xb24163800a801f 0x22bc1d2800f010a)) (q (w 0x16473843d000a 0x1b741088bd303d1 0x1f5c00984cb00b6 0xa0c12e8177000a) (w 0x400182d9000e 0x692002c0e90012 0x5d410882c70396 0xb64158809700b6))))) (q (q (q (q (w 0x303c0c080130f9a 0xb6c006400b85b2 0x36074843d05b2 0x32007c05b0c35) (w 0xc00488e70016 0x98a005c001000e 0x25c00781750992 0x303c0c0800b109a)) (q (w 0x400182d9000a 0x840c140058012 0x1400780070002 0x400182d90012) (w 0x217c0d7823a8017 0x1f5c02d800f0422 0x21b4432885710d2 0x2400380bf0016))) (q (q (w 0x2e000800305b2 0x119c5e180130045 0xa44513897512be 0x9403c8ab7074a) (w 0x16c00b82110056 0x303c0c0800b012e 0xb6c0038005022e 0x24000800305b2)) (q (w 0x1d4447281d6800b 0xefc17d850d10f2 0xac00d88cd00f2 0x6bc4e780350072) (w 0x25c02d80ad0422 0x4fc16d82d90562 0x23343ba400b8276 0x1e2c3c28039085e)))) (q (q (q (w 0x2c10881930f02 0x3a421e82d900b6 0x303c0c0800b0f12 0xb6c00388e71476) (w 0x24000800305b2 0xf740b14005800a 0x16c108802b004a 0xb64607818105b6)) (q (w 0x161c06d81d68017 0x25d42338a271786 0xac0128ab70522 0x16c00b8211035e) (w 0x303c0c0800b012e 0xb6c0048005022e 0x400182b105b2 0xd944184003800e))) (q (q (w 0x5f42978067119a 0x16417854f17e2 0x1fcc0338ae51199 0x303c0bb899d0612) (w 0x20bc2c38005042e 0x233418487f2800b 0x8440bb8039133a 0x1402d822b181e)) (q (w 0x20cc41785871072 0x1aec440800101d2 0x4c37d86a31146 0x20dc41785871066) (w 0x1600180070f92 0x9442b984370171 0x1f844158835005a 0x1b9c35d88810f2e)))))) (q (q (q (q (q (w 0x4c37d86a31146 0x20dc41785871066 0x2641c80070f92 0x14bc033845d1061) (w 0x153c5f883a502fa 0xe944c5817c8017 0x12f436e88311192 0x5dc4ce84e905fe)) (q (w 0x161c0058217181e 0x14745c489128017 0x23240d78039074a 0x5c41882110a5e) (w 0x2c115800f00b6 0x288c45186bb1072 0x20cc37d86a31592 0x14004800b8b0e))) (q (q (w 0x20dc41788810026 0x400188330f92 0x8340b44003800e 0x26545dc831d015e) (w 0xbcc1c3851108de 0x41429381f90a7e 0x124013802f0066 0x292437b81cb0a6a)) (q (w 0x8cc149809b000e 0x8ac11282e1042e 0x8fc266825905b2 0x2b1450d84d912ae) (w 0x40c3866504e2 0x1b2c56440058006 0x4c2c285730aba 0x20e43e48837106a)))) (q (q (q (w 0x13644ab823f000a 0x19945628233097a 0x4001818704e2 0x1b740d64003800e) (w 0x132c0f980dd000b 0xa0413c80070002 0x3014473828505ba 0x7d2004c003050e)) (q (w 0x224009840b0486 0x261402f8c1514be 0x132404b81bd1212 0x28ec1348b0b003a) (w 0xb741408279181e 0x301447382d705be 0x1c0008009050e 0x7cc00240098006))) (q (q (w 0x13f454440058996 0x2d7c44386d70e8a 0x374451844f1106 0x1c0008005017e) (w 0xa1c16e828104f2 0x17a002c003050a 0x40098a27012e 0xa1c1408279000e)) (q (w 0x22a006c003050a 0x102c55f88f703de 0x297c04480290092 0x242400c8c150422) (w 0x12f42648097037a 0x5dc1348b0b003a 0x460780171476 0xb7c16e828104f2))))) (q (q (q (w 0x2400182d7050e 0x102a002c00d000a 0x174c5f4804301ce 0xee44708149092a) (w 0x219416b82df0e46 0x1d1c14282810522 0x228c3448003050e 0x2600387d70026)) (q (w 0x3610881e30049 0x405f80970011 0xc14282810522 0xeac0b74009800a) (w 0x3402480611002 0x1a2433488e10e46 0x239c60288a311ae 0x3642b874701d2))) (q (q (w 0x6f441383f90f11 0xb7c16e80171476 0x2ec14282810522 0x5c3a387230292) (w 0xa041488013001a 0xb7c143828510ca 0xa44004809705ba 0x1c00080050fae)) (q (w 0x2b1400182850502 0x1600182dd0002 0x2204128800b0151 0xa1c13c8001105e) (w 0x4c41b88330006 0x2b1400380050f92 0x6cc000800305ba 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  intro h55 h61 h69 h91 h96 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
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
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s932943 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4112 u124 124),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R Z1151 u55 55),(R u98 Z2152 98),Z3496⟩,⟨(R u1 Z411 1),(R u96 (R u91 Z1421 91) 96),Z2342,Z3737⟩,⟨Z694,Z1751,Z2654,Z3886⟩,⟨(R u91 Z948 91),(R u98 Z1942 98),(R (R Z3012 u124 124) u126 126),Z3975⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4128,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1201,Z2193,Z3543⟩,⟨Z517,Z1478,(R u63 Z2396 63),Z3786⟩,⟨Z750,(R (R Z1796 u67 67) u97 97),Z2732,Z3915⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),(R Z3093 u64 64),Z4011⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4144,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u91 Z1274 91),Z2231,Z3612⟩,⟨Z612,(R u96 Z1528 96),Z2511,Z3829⟩,⟨Z786,(R u98 Z1840 98),Z2871,Z3935⟩,⟨(R u69 Z1057 69),(R (R Z2061 u112 112) u120 120),Z3318,Z4051⟩⟩,⟨⟨⟨Z336,(R Z4161 u126 126),Z336,Z336⟩,(R u82 Z1331 82),(R Z2300 u61 61),Z3680⟩,⟨Z647,(R u128 (R u96 Z1652 96) 128),Z2594,Z3863⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,(R Z2938 u61 61),Z3955⟩,⟨(R u82 Z1107 82),Z2096,Z3417,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4116,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1156,(R u98 Z2160 98),Z3506⟩,⟨(R u1 Z424 1),(R u91 Z1428 91),Z2348,Z3758⟩,⟨Z720,Z1763,Z2665,Z3898⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1950 98),(R u63 Z3024 63),(R Z3979 u124 124)⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z4132 u126 126),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u96 Z1213 96),Z2200,Z3560⟩,⟨Z530,(R (R Z1495 u95 95) u125 125),(R u63 Z2402 63),Z3792⟩,⟨(R Z771 u95 95),(R u34 Z1810 34),(R Z2751 u125 125),Z3919⟩,⟨(R u82 Z1011 82),Z2016,Z3194,Z4022⟩⟩,⟨⟨⟨Z300,Z4148,Z300,Z300⟩,(R u18 Z1293 18),Z2239,Z3633⟩,⟨Z617,(R u96 Z1540 96),(R (R Z2537 u81 81) u97 97),Z3833⟩,⟨Z795,Z1854,(R (R Z2880 u55 55) u64 64),(R Z3939 u126 126)⟩,⟨Z1064,Z2065,Z3325,(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z346,(R Z4165 u124 124),Z346,Z346⟩,(R u91 Z1369 91),(R (R Z2323 u111 111) u125 125),Z3686⟩,⟨Z654,(R u34 (R u1 Z1668 1) 34),(R Z2616 u55 55),Z3874⟩,⟨(R u82 Z906 82),Z1905,(R (R Z2960 u123 123) u125 125),(R Z3959 u124 124)⟩,⟨(R u82 Z1115 82),(R (R Z2115 u73 73) u97 97),Z3456,(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4120 u120 120),Z141,Z141⟩,(R (R Z1179 u95 95) u119 119),Z2173,Z3525⟩,⟨Z472,Z1448,Z2364,Z3762⟩,⟨Z724,Z1769,(R (R Z2699 u120 120) u124 124),Z3907⟩,⟨(R u18 Z981 18),(R Z1982 u55 55),Z3073,Z3993⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R Z4136 u112 112),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R Z1231 u120 120),(R (R Z2219 u111 111) u123 123),Z3586⟩,⟨(R u91 Z557 91),Z1500,Z2453,Z3805⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1826 98),Z2761,Z3926⟩,⟨Z1025,Z2025,(R (R Z3199 u61 61) u64 64),Z4026⟩⟩,⟨⟨⟨Z309,Z4153,Z309,Z309⟩,(R u18 Z1303 18),Z2243,Z3641⟩,⟨Z622,(R u63 Z1573 63),(R u34 (R u18 Z2551 18) 34),Z3840⟩,⟨(R u96 Z809 96),(R Z1875 u5 5),(R Z2885 u64 64),Z3945⟩,⟨Z1076,Z2077,Z3335,Z4060⟩⟩,⟨⟨Z391,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3706⟩,⟨(R u69 Z664 69),(R u34 (R Z1729 u2 2) 34),Z2636,Z3878⟩,⟨(R u82 Z912 82),(R u34 Z1912 34),Z2965,Z3965⟩,⟨Z1126,(R u34 Z2125 34),Z3463,Z4104⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4124 u112 112),Z184,Z184⟩,Z1186,Z2186,Z3538⟩,⟨(R (R Z510 u66 66) u73 73),(R Z1469 u61 61),(R u63 Z2388 63),Z3767⟩,⟨Z735,Z1780,(R (R Z2721 u55 55) u61 61),Z3911⟩,⟨(R u82 Z997 82),Z1991,Z3080,Z4002⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z4140 u112 112) u126 126),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R Z1256 u27 27),Z2224,Z3595⟩,⟨Z573,Z1519,(R Z2460 u64 64),Z3823⟩,⟨Z779,(R u98 Z1836 98),Z2789,(R Z3931 u112 112)⟩,⟨(R Z1048 u5 5),Z2031,(R u63 Z3243 63),(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u69 Z328 69),(R Z4157 u126 126),(R u69 Z328 69),(R u69 Z328 69)⟩,(R u82 Z1322 82),Z2276,Z3654⟩,⟨Z631,(R u128 (R u96 Z1647 96) 128),(R u98 (R u82 Z2577 82) 98),Z3859⟩,⟨(R u96 Z820 96),(R u69 Z1882 69),Z2922,Z3951⟩,⟨(R u18 Z1089 18),Z2088,Z3352,(R Z4064 u126 126)⟩⟩,⟨⟨Z403,Z1394,Z2333,Z3721⟩,⟨Z681,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3882⟩,⟨Z924,(R u34 Z1924 34),Z2977,Z3971⟩,⟨Z1135,(R u34 Z2137 34),Z3488,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z4113 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1153 u55 55),(R u98 Z2154 98),Z3498⟩,⟨(R u1 Z417 1),(R u91 Z1423 91),Z2343,Z3739⟩,⟨Z695,Z1752,Z2655,Z3895⟩,⟨Z950,(R u98 Z1943 98),(R (R Z3017 u124 124) u126 126),Z3976⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4129 u120 120),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R Z1203 u32 32),Z2195,Z3546⟩,⟨Z519,Z1479,(R u63 Z2398 63),Z3787⟩,⟨Z751,Z1799,(R (R Z2747 u119 119) u125 125),(R Z3916 u124 124)⟩,⟨(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),(R Z3094 u64 64),(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R u69 Z281 69),(R Z4145 u120 120),(R u69 Z281 69),(R u69 Z281 69)⟩,(R (R Z1286 u73 73) u81 81),Z2233,Z3613⟩,⟨Z614,(R u96 Z1529 96),Z2512,Z3830⟩,⟨Z788,(R u98 Z1841 98),Z2872,(R Z3936 u120 120)⟩,⟨Z1058,(R (R Z2062 u112 112) u120 120),Z3319,Z4053⟩⟩,⟨⟨⟨(R u69 Z340 69),(R Z4162 u120 120),(R u69 Z340 69),(R u69 Z340 69)⟩,(R u82 Z1332 82),(R Z2302 u61 61),Z3682⟩,⟨Z648,(R u96 (R Z1653 u95 95) 96),Z2597,Z3866⟩,⟨(R u18 (R u1 Z840 1) 18),(R u69 Z1893 69),Z2947,Z3956⟩,⟨(R u82 Z1108 82),Z2102,Z3439,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1161,(R u98 Z2161 98),Z3510⟩,⟨(R u1 Z426 1),(R u96 Z1432 96),Z2349,Z3759⟩,⟨Z721,Z1765,Z2671,Z3900⟩,⟨Z970,Z1958,(R u63 Z3029 63),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z4133 u112 112),(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u96 Z1216 96),Z2205,Z3581⟩,⟨(R u91 Z544 91),(R (R Z1496 u95 95) u125 125),Z2446,Z3799⟩,⟨(R Z772 u111 111),(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z3920⟩,⟨(R u82 Z1012 82),Z2019,Z3195,Z4023⟩⟩,⟨⟨⟨Z305,(R Z4149 u124 124),Z305,Z305⟩,(R u18 Z1297 18),Z2240,Z3635⟩,⟨Z618,(R Z1551 u126 126),(R (R Z2538 u81 81) u97 97),Z3835⟩,⟨Z805,Z1855,(R (R Z2881 u55 55) u64 64),Z3940⟩,⟨(R u69 Z1065 69),Z2067,Z3327,Z4057⟩⟩,⟨⟨⟨Z353,(R Z4166 u126 126),Z353,Z353⟩,(R u91 Z1370 91),(R Z2324 u111 111),Z3688⟩,⟨(R u69 Z658 69),(R u34 (R u1 Z1669 1) 34),(R Z2619 u55 55),Z3875⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),(R Z3960 u126 126)⟩,⟨(R u82 Z1119 82),Z2117,Z3458,Z4097⟩⟩⟩,⟨⟨⟨⟨Z146,Z4121,Z146,Z146⟩,(R (R Z1180 u95 95) u119 119),Z2174,Z3527⟩,⟨(R Z484 u2 2),Z1449,(R (R Z2376 u112 112) u126 126),Z3763⟩,⟨Z725,Z1770,Z2700,Z3908⟩,⟨(R u18 Z983 18),(R Z1983 u55 55),Z3074,Z3995⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z4137 u112 112) u120 120),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1235,(R (R Z2221 u111 111) u123 123),Z3589⟩,⟨(R (R Z560 u67 67) u73 73),Z1507,(R Z2456 u64 64),Z3806⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1827 98),Z2762,Z3928⟩,⟨Z1032,Z2028,(R (R Z3200 u61 61) u64 64),Z4027⟩⟩,⟨⟨⟨Z310,(R Z4154 u120 120),Z310,Z310⟩,(R u18 Z1308 18),Z2253,Z3642⟩,⟨Z624,(R (R Z1574 u27 27) u32 32),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R u96 Z811 96),(R Z1877 u5 5),Z2912,Z3947⟩,⟨(R u18 Z1077 18),Z2080,Z3337,(R Z4061 u120 120)⟩⟩,⟨⟨Z400,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2329,Z3716⟩,⟨(R Z667 u73 73),(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3879⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),Z2966,Z3967⟩,⟨Z1129,(R u34 Z2128 34),Z3464,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4125,Z185,Z185⟩,Z1189,Z2190,Z3539⟩,⟨Z512,(R Z1470 u61 61),(R u63 Z2390 63),Z3773⟩,⟨Z747,Z1789,(R (R Z2722 u55 55) u61 61),Z3912⟩,⟨(R u82 Z998 82),Z1997,Z3085,Z4005⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4141,(R u69 Z244 69),(R u69 Z244 69)⟩,(R Z1259 u27 27),Z2228,Z3596⟩,⟨Z587,Z1520,(R Z2461 u64 64),Z3826⟩,⟨Z781,(R u98 Z1837 98),(R (R Z2800 u120 120) u126 126),Z3932⟩,⟨Z1051,Z2041,(R u63 Z3246 63),Z4031⟩⟩,⟨⟨⟨(R u69 Z329 69),(R Z4158 u120 120),(R u69 Z329 69),(R u69 Z329 69)⟩,(R u82 Z1323 82),Z2287,Z3658⟩,⟨Z634,(R u128 (R u96 Z1648 96) 128),(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨(R Z825 u112 112),Z1886,(R Z2933 u61 61),(R Z3952 u112 112)⟩,⟨(R u18 Z1094 18),Z2089,Z3376,Z4079⟩⟩,⟨⟨Z404,Z1410,Z2335,Z3722⟩,⟨Z691,(R u98 Z1740 98),Z2647,Z3883⟩,⟨Z936,(R u98 Z1932 98),Z2978,(R Z3972 u112 112)⟩,⟨Z1137,(R u98 Z2145 98),Z3489,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4114,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1154 u55 55),(R u98 Z2157 98),Z3500⟩,⟨(R u1 Z421 1),(R u96 (R u91 Z1425 91) 96),Z2344,Z3745⟩,⟨Z718,Z1754,Z2656,Z3896⟩,⟨(R u91 Z952 91),(R u98 Z1944 98),(R u63 Z3019 63),(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4130,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1210 96),Z2196,Z3551⟩,⟨Z521,Z1481,(R u63 Z2399 63),Z3789⟩,⟨Z752,(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),(R Z3917 u126 126)⟩,⟨(R u82 Z1009 82),Z2011,(R Z3096 u64 64),Z4018⟩⟩,⟨⟨⟨Z287,(R Z4146 u120 120),Z287,Z287⟩,Z1288,Z2235,Z3620⟩,⟨Z615,Z1534,Z2513,Z3831⟩,⟨Z790,Z1850,Z2875,Z3937⟩,⟨(R u69 Z1059 69),(R (R Z2063 u112 112) u120 120),Z3321,Z4054⟩⟩,⟨⟨⟨(R u69 Z341 69),(R (R Z4163 u120 120) u124 124),(R u69 Z341 69),(R u69 Z341 69)⟩,(R u82 Z1334 82),Z2307,Z3683⟩,⟨(R u69 Z652 69),(R u34 (R u1 Z1663 1) 34),Z2603,Z3868⟩,⟨(R u18 Z894 18),(R u69 Z1894 69),Z2958,(R Z3957 u120 120)⟩,⟨(R u82 Z1109 82),(R (R Z2112 u73 73) u97 97),Z3445,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2163 98),Z3517⟩,⟨Z459,(R u96 Z1437 96),Z2351,Z3760⟩,⟨Z722,Z1766,(R (R Z2694 u120 120) u124 124),Z3902⟩,⟨(R u18 Z971 18),Z1965,(R u63 Z3030 63),Z3981⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4134 u112 112),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u96 Z1222 96),Z2211,Z3582⟩,⟨Z545,(R (R Z1497 u95 95) u125 125),Z2448,Z3801⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1813 34),Z2753,Z3922⟩,⟨Z1021,Z2020,Z3196,Z4024⟩⟩,⟨⟨⟨Z307,(R Z4150 u124 124),Z307,Z307⟩,(R u18 Z1299 18),Z2241,Z3637⟩,⟨Z619,(R u63 Z1568 63),(R (R Z2539 u81 81) u97 97),Z3837⟩,⟨(R u96 Z806 96),Z1866,(R (R Z2883 u55 55) u64 64),Z3941⟩,⟨(R u69 Z1069 69),Z2074,Z3328,Z4058⟩⟩,⟨⟨⟨Z356,(R (R Z4167 u124 124) u126 126),Z356,Z356⟩,(R u91 Z1375 91),(R (R Z2325 u111 111) u125 125),Z3697⟩,⟨(R u69 Z659 69),(R u34 Z1719 34),(R Z2620 u55 55),Z3876⟩,⟨(R u82 Z909 82),(R u34 Z1910 34),(R Z2962 u123 123),Z3961⟩,⟨(R u82 Z1120 82),(R u34 Z2119 34),Z3460,(R Z4099 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4122 u124 124),Z159,Z159⟩,(R (R Z1181 u95 95) u119 119),Z2179,Z3528⟩,⟨Z497,Z1450,(R (R Z2381 u112 112) u126 126),Z3764⟩,⟨Z726,Z1777,Z2706,(R Z3909 u112 112)⟩,⟨(R u18 Z985 18),(R Z1984 u55 55),Z3075,Z3997⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z4138 u112 112),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1242,(R (R Z2222 u111 111) u123 123),Z3591⟩,⟨Z565,Z1509,(R Z2458 u64 64),Z3808⟩,⟨Z777,(R u98 Z1828 98),Z2767,Z3929⟩,⟨Z1038,Z2029,(R (R Z3201 u61 61) u64 64),Z4028⟩⟩,⟨⟨⟨Z317,Z4155,Z317,Z317⟩,(R u82 Z1316 82),Z2258,Z3644⟩,⟨Z628,(R u96 Z1644 96),(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨(R u96 Z815 96),Z1880,Z2916,Z3949⟩,⟨(R u18 Z1081 18),Z2083,Z3339,Z4062⟩⟩,⟨⟨Z401,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2331,Z3718⟩,⟨Z671,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3880⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1918 34),Z2968,Z3969⟩,⟨Z1130,(R u34 Z2132 34),Z3465,Z4106⟩⟩⟩,⟨⟨⟨⟨Z186,Z4126,Z186,Z186⟩,Z1192,Z2191,Z3540⟩,⟨Z513,(R Z1471 u61 61),(R u63 Z2392 63),Z3774⟩,⟨Z748,(R (R Z1794 u67 67) u97 97),(R (R Z2724 u55 55) u61 61),Z3913⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),Z3086,Z4007⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4142,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u91 Z1262 91),Z2229,Z3601⟩,⟨Z588,(R Z1521 u32 32),Z2488,Z3827⟩,⟨Z782,(R u98 Z1838 98),(R (R Z2801 u120 120) u126 126),Z3933⟩,⟨(R u69 Z1052 69),Z2044,(R (R u63 (R (R Z3247 u55 55) u61 61) 63) u64 64),(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4159,(R u69 Z330 69),(R u69 Z330 69)⟩,(R u82 Z1325 82),(R Z2297 u61 61),Z3661⟩,⟨(R Z643 u5 5),(R u128 (R u96 Z1650 96) 128),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),(R u69 Z1887 69),(R Z2934 u61 61),Z3953⟩,⟨Z1100,Z2091,Z3378,Z4081⟩⟩,⟨⟨Z405,Z1414,Z2339,Z3733⟩,⟨Z692,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2652,Z3884⟩,⟨(R Z938 u27 27),(R u98 Z1936 98),Z2989,Z3973⟩,⟨Z1140,(R u98 Z2148 98),Z3493,(R Z4110 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),(R Z4115 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1155 u55 55),(R u98 Z2158 98),Z3505⟩,⟨(R u1 Z423 1),(R u96 (R u91 Z1426 91) 96),Z2345,Z3756⟩,⟨Z719,Z1756,Z2664,Z3897⟩,⟨(R u91 Z961 91),(R u98 Z1948 98),(R u63 Z3023 63),Z3978⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z4131 u124 124),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1211,Z2198,Z3553⟩,⟨Z525,Z1490,(R u63 Z2401 63),Z3791⟩,⟨Z755,(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z3918⟩,⟨(R u82 Z1010 82),Z2014,(R Z3097 u64 64),Z4020⟩⟩,⟨⟨⟨Z288,Z4147,Z288,Z288⟩,(R u18 Z1290 18),Z2236,Z3632⟩,⟨Z616,(R u96 Z1538 96),Z2525,Z3832⟩,⟨Z792,Z1852,Z2878,(R Z3938 u124 124)⟩,⟨(R u69 Z1063 69),Z2064,Z3323,Z4055⟩⟩,⟨⟨⟨(R u69 Z342 69),(R (R Z4164 u120 120) u126 126),(R u69 Z342 69),(R u69 Z342 69)⟩,Z1337,Z2309,Z3684⟩,⟨(R u69 Z653 69),(R u34 (R u1 Z1666 1) 34),(R Z2615 u55 55),Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),(R u69 Z1898 69),(R (R Z2959 u123 123) u125 125),Z3958⟩,⟨(R u82 Z1114 82),(R (R Z2114 u73 73) u97 97),Z3452,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1178 u119 119),Z2170,Z3521⟩,⟨Z460,Z1447,Z2362,Z3761⟩,⟨Z723,Z1768,(R (R Z2695 u120 120) u124 124),Z3906⟩,⟨(R u18 Z972 18),(R Z1979 u55 55),(R u63 Z3035 63),Z3985⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z4135 u112 112),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u96 Z1225 96),(R (R Z2217 u111 111) u123 123),Z3585⟩,⟨(R u91 Z548 91),(R (R Z1499 u95 95) u125 125),Z2450,Z3803⟩,⟨(R (R Z774 u95 95) u111 111),Z1824,Z2755,Z3924⟩,⟨Z1023,Z2021,(R (R Z3198 u61 61) u64 64),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z308,(R Z4152 u126 126),Z308,Z308⟩,(R u18 Z1302 18),Z2242,Z3639⟩,⟨Z621,(R u63 Z1569 63),Z2541,Z3839⟩,⟨Z808,(R Z1874 u5 5),(R (R Z2884 u55 55) u64 64),Z3943⟩,⟨(R Z1071 u81 81),Z2076,Z3333,Z4059⟩⟩,⟨⟨Z377,(R u91 Z1381 91),(R (R Z2326 u111 111) u125 125),Z3703⟩,⟨Z660,(R u34 Z1720 34),Z2623,Z3877⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125),Z3963⟩,⟨(R u82 Z1121 82),(R u34 Z2122 34),Z3462,Z4103⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R Z4123 u126 126),(R Z163 u2 2),(R Z163 u2 2)⟩,Z1182,Z2180,Z3536⟩,⟨(R (R Z509 u66 66) u73 73),Z1464,(R u63 Z2385 63),Z3765⟩,⟨Z727,Z1778,Z2719,Z3910⟩,⟨Z995,Z1985,Z3079,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z4139 u112 112) u124 124),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1254,Z2223,Z3594⟩,⟨Z571,Z1510,(R Z2459 u64 64),Z3809⟩,⟨Z778,(R u98 Z1829 98),Z2768,Z3930⟩,⟨(R Z1044 u5 5),Z2030,(R u63 Z3242 63),Z4029⟩⟩,⟨⟨⟨Z320,(R Z4156 u124 124),Z320,Z320⟩,(R u82 Z1319 82),(R (R Z2275 u112 112) u124 124),Z3651⟩,⟨Z630,(R u128 (R u96 Z1645 96) 128),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨(R u96 Z817 96),Z1881,Z2920,Z3950⟩,⟨(R u18 Z1087 18),Z2086,Z3341,(R Z4063 u124 124)⟩⟩,⟨⟨Z402,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2332,Z3719⟩,⟨Z674,(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),Z3881⟩,⟨Z917,(R u34 Z1922 34),Z2969,Z3970⟩,⟨Z1132,(R u34 Z2134 34),Z3467,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4127,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1198,Z2192,Z3542⟩,⟨Z516,(R Z1473 u61 61),(R u63 Z2394 63),Z3784⟩,⟨Z749,(R (R Z1795 u67 67) u97 97),(R (R Z2726 u55 55) u61 61),(R Z3914 u120 120)⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),(R Z3092 u64 64),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4143,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u91 Z1265 91),Z2230,Z3608⟩,⟨Z590,(R u96 Z1527 96),Z2499,Z3828⟩,⟨Z784,(R u98 Z1839 98),(R (R Z2805 u120 120) u126 126),Z3934⟩,⟨Z1053,(R (R Z2058 u112 112) u120 120),Z3317,(R Z4033 u126 126)⟩⟩,⟨⟨⟨Z335,(R Z4160 u124 124),Z335,Z335⟩,(R u82 Z1329 82),(R Z2299 u61 61),Z3670⟩,⟨(R u69 Z646 69),(R u128 (R u96 Z1651 96) 128),(R u98 (R u82 Z2587 82) 98),Z3862⟩,⟨(R u18 (R u1 Z836 1) 18),(R u69 Z1888 69),(R Z2935 u61 61),Z3954⟩,⟨(R u82 Z1103 82),Z2093,Z3399,Z4083⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1415 u27 27) u32 32),Z2341,Z3735⟩,⟨Z693,Z1746,Z2653,Z3885⟩,⟨(R Z941 u27 27),(R u98 Z1937 98),Z2990,Z3974⟩,⟨Z1141,(R u98 Z2151 98),Z3495,Z4111⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
