import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s2574811 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13825130574) (lf 155655) (lf 155655)) (lf 7315234829) (lf 5973401683) (lf 3293515)) (node (lf 81605370651179753903570950) (lf 7852171285) (lf 1876069) (lf 95667175669776)) (node (lf 1261056275853262868) (lf 1663171) (lf 64329148424243) (lf 113260301500446)) (node (lf 811043) (lf 1504246261309063238) (lf 3482023) (lf 113261912113206))) (node (node (node (lf 4764852231) (lf 15704342614) (lf 4764852231) (lf 4764852231)) (lf 1360112928808026126) (lf 66526963769369) (lf 3318163)) (node (lf 6420178585566483398790) (lf 16711606453) (lf 1044962122311188646) (lf 136349106503696)) (node (lf 50031738740763) (lf 1026937276964864194) (lf 134706483601589) (lf 12482723875)) (node (lf 1876141) (lf 53331750412305) (lf 3522845) (lf 12482953274))) (node (node (node (lf 2885787659) (lf 128657893703776) (lf 2885787659) (lf 2885787659)) (lf 106114751783085) (lf 53332555817045) (lf 3391851)) (node (lf 5570453523) (lf 1414163272302936090) (lf 59930564976683) (lf 126454038577176)) (node (lf 157232243359766) (lf 15638077641) (lf 8121131113) (lf 15435874339)) (node (lf 3288670247) (lf 132506252353741) (lf 3309867) (lf 123158187999296))) (node (node (node (lf 112709673787531) (lf 131956831289446) (lf 112709673787531) (lf 112709673787531)) (lf 8855301943827497320616) (lf 139103053717661) (lf 3252619)) (node (lf 30238650343447) (lf 103916399599773) (lf 132507057627309) (lf 119857237147676)) (node (lf 10537345169) (lf 6241755211) (lf 1135040162709586106) (lf 113261375242286)) (node (lf 90068884532266470469812234) (lf 1089987672217763986) (lf 3350935) (lf 15033983072)))) (node (node (node (node (lf 1204359) (lf 15369617486) (lf 1204359) (lf 1204359)) (lf 11611234445) (lf 5839151127) (lf 3457359)) (node (lf 96216999387271) (lf 2007221) (lf 958565) (lf 9664225296)) (node (lf 14563877015) (lf 630851) (lf 16443662563) (lf 10604027934)) (node (lf 1859747) (lf 114912858300615) (lf 3178761) (lf 12214640694))) (node (node (node (lf 10134610055) (lf 16912449622) (lf 10134610055) (lf 10134610055)) (lf 96218677297294) (lf 136904298930329) (lf 3490145)) (node (lf 10035389090457605750792) (lf 16711606441) (lf 62129453998121) (lf 10939990040)) (node (lf 120407194837147) (lf 927851487757353094) (lf 991347) (lf 1335363)) (node (lf 30239724216359) (lf 62128917192777) (lf 3473695) (lf 15369453626))) (node (node (node (lf 5033385995) (lf 138553498501216) (lf 5033385995) (lf 5033385995)) (lf 97318524493969) (lf 68725718605909) (lf 3309933)) (node (lf 12013756563) (lf 1548349) (lf 1630361895557480490) (lf 136349643374616)) (node (lf 10671546511) (lf 58829979623499) (lf 16712016089) (lf 16107462768)) (node (lf 7046832169) (lf 123709085524113) (lf 3457327) (lf 128655746220096))) (node (node (node (lf 1171471) (lf 131957099724906) (lf 1171471) (lf 1171471)) (lf 32439284424723) (lf 1843297) (lf 3187075)) (node (lf 30238650327047) (lf 175926223011888) (lf 1657386792527921200) (lf 131951865233436)) (node (lf 15100780689) (lf 7315496973) (lf 1711436585663037500) (lf 11677769774)) (node (lf 102815948431499) (lf 7852433491) (lf 3473729) (lf 15435874371)))) (node (node (node (node (lf 1335435) (lf 133054732320846) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 53332287348821) (lf 3359063)) (node (lf 113811198713999) (lf 3691307031) (lf 2007269) (lf 119856431841296)) (node (lf 50029859676187) (lf 1646787) (lf 68727597867123) (lf 131951999451166)) (node (lf 10773348927599370633250) (lf 114363102445710) (lf 3277077) (lf 131953610063926))) (node (node (node (lf 13355901063) (lf 126458467762266) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 51133398278219) (lf 3260771)) (node (lf 14027202705) (lf 16711688361) (lf 132506789404841) (lf 105563317338136)) (node (lf 102815008776331) (lf 5973352521) (lf 942183) (lf 1335382)) (node (lf 100617059377319) (lf 132505178595533) (lf 3195173) (lf 133053390143546))) (node (node (node (lf 11476787339) (lf 16108003440) (lf 11476787339) (lf 11476787339)) (lf 132503030849681) (lf 68725987057741) (lf 3457393)) (node (lf 10182981059645553156114) (lf 68723839311931) (lf 62129722712141) (lf 95667980976156)) (node (lf 12953313437) (lf 99740291233316286277107722) (lf 2072795) (lf 16644333688)) (node (lf 15637749927) (lf 8855378520966094717072) (lf 3277107) (lf 138551351017536))) (node (node (node (lf 25840603766799) (lf 133057014022256) (lf 25840603766799) (lf 25840603766799)) (lf 102816619585683) (lf 193520556802128) (lf 3416479)) (node (lf 100615985504407) (lf 175926223011888) (lf 132506990739664) (lf 10603487262)) (node (lf 15101075601) (lf 13758980237) (lf 1139544861982818492) (lf 131953073193006)) (node (lf 8633913991695816810658) (lf 7852433429) (lf 3178821) (lf 16107044931)))) (node (node (node (node (lf 873787397950750854) (lf 15033172054) (lf 873787397950750854) (lf 873787397950750854)) (lf 26941189349391) (lf 66526426882073) (lf 3391835)) (node (lf 96217938911367) (lf 100617327796375) (lf 128108608643271) (lf 126453501706256)) (node (lf 32437673615379) (lf 1876169) (lf 112434528969722038816768052) (lf 11677319203)) (node (lf 1417385) (lf 62127843434573) (lf 3522841) (lf 105565599039546))) (node (node (node (lf 9740205152083120300038) (lf 136354072559706) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 62125695688721) (lf 1558295504352788506) (lf 3211625)) (node (lf 1812127763) (lf 1116998272785121432) (lf 136905372803241) (lf 10201251864)) (node (lf 10478164998020038606868) (lf 14564270279) (lf 843831) (lf 15033720928)) (node (lf 127005338427527) (lf 114912858284177) (lf 3162407) (lf 13087801408))) (node (node (node (lf 13624500363) (lf 16644874360) (lf 13624500363) (lf 13624500363)) (lf 106114751733905) (lf 123709890977997) (lf 3277173)) (node (lf 1237015) (lf 68723839311925) (lf 132507057873101) (lf 10469531676)) (node (lf 15100797081) (lf 120410416439435) (lf 1990843) (lf 102266258800686)) (node (lf 1400875) (lf 102158438002440724053245970) (lf 3391803) (lf 1597526))) (node (node (node (lf 43432789794827) (lf 138554706460786) (lf 43432789794827) (lf 43432789794827)) (lf 4094074931) (lf 106994141352965631956762658) (lf 83572547584016)) (node (lf 711652314142883974) (lf 614467) (lf 1085497268139327664) (lf 102265185058846)) (node (lf 1008911880117485712) (lf 15906480269) (lf 3260675) (lf 102266795671606)) (node (lf 3288703019) (lf 14295916693) (lf 3342661) (lf 16643981379))))) (node (node (node (node (node (lf 548871) (lf 119860592590926) (lf 548871) (lf 548871)) (lf 90673421238059478307651596) (lf 5973401671) (lf 3342667)) (node (lf 87420906365067) (lf 1482931) (lf 827491) (lf 100065222246416)) (node (lf 1261056275853262856) (lf 1728707) (lf 7718330451) (lf 10603905054)) (node (lf 1368227) (lf 1504246261309063182) (lf 3514795) (lf 12214517814))) (node (node (node (lf 4764917767) (lf 16107044950) (lf 4764917767) (lf 4764917767)) (lf 96768768688294) (lf 136904298930389) (lf 3375457)) (node (lf 7600770206283894702214) (lf 12953510057) (lf 127558852591782) (lf 138548129792016)) (node (lf 87421711769747) (lf 1630279) (lf 139104933028053) (lf 12483584058)) (node (lf 1876149) (lf 62127843434513) (lf 3359007) (lf 119859250413626))) (node (node (node (lf 1812062219) (lf 131956428636256) (lf 1812062219) (lf 1812062219)) (lf 97318524526737) (lf 53332555817037) (lf 3457387)) (node (lf 10134659219) (lf 1414162721943142426) (lf 1630362445917470794) (lf 128653061865496)) (node (lf 157232243359758) (lf 15638143177) (lf 8121131097) (lf 15436374118)) (node (lf 2751782921) (lf 123709085556881) (lf 3375405) (lf 12885729344))) (node (node (node (lf 95118293049483) (lf 133056342933606) (lf 95118293049483) (lf 95118293049483)) (lf 8855301943827363070096) (lf 139103053652125) (lf 3309943)) (node (lf 47830836387863) (lf 139100905906333) (lf 9298226494919463764140) (lf 123155772080156)) (node (lf 12953297049) (lf 6241787981) (lf 2072701) (lf 11677646894)) (node (lf 102816082665643) (lf 1089990970752647314) (lf 3375425) (lf 1876035)))) (node (node (node (node (lf 1335431) (lf 126457662455886) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 5839052823) (lf 3490127)) (node (lf 113809185431687) (lf 1499191) (lf 1876195) (lf 13087408144)) (node (lf 1253513) (lf 696387) (lf 16309313715) (lf 15369224222)) (node (lf 368681) (lf 114912858267791) (lf 3244301) (lf 15369420854))) (node (node (node (lf 11208351879) (lf 123159932829786) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 136903761928345) (lf 3514795)) (node (lf 9731956873) (lf 16711606425) (lf 108807751456828358694338600) (lf 95667712540696)) (node (lf 102814874558611) (lf 1035937878814244998) (lf 991335) (lf 1597603)) (node (lf 30239724199943) (lf 62127843385361) (lf 3490079) (lf 126456320278586))) (node (node (node (lf 11476770955) (lf 15435874405) (lf 11476770955) (lf 11476770955)) (lf 132503030849705) (lf 68725718605901) (lf 3285391)) (node (lf 7748434236364146507923) (lf 35738222026805) (lf 15772442795) (lf 138548666662936)) (node (lf 87421510402190) (lf 58829979639883) (lf 136905574121688) (lf 16241279011)) (node (lf 7046766601) (lf 132505178546321) (lf 3506479) (lf 131954281152576))) (node (node (node (lf 17043571204107) (lf 133056611369066) (lf 17043571204107) (lf 17043571204107)) (lf 92487031301390908245950482) (lf 53332555800657) (lf 3219847)) (node (lf 47832447049751) (lf 21475369020) (lf 1657386792527724592) (lf 133051376877596)) (node (lf 15101075613) (lf 14027432139) (lf 1711436585662906428) (lf 15369355310)) (node (lf 102816082649227) (lf 7852466261) (lf 3506497) (lf 15436636262)))) (node (node (node (node (lf 1597579) (lf 136353267253326) (lf 1597579) (lf 1597579)) (lf 15906349229) (lf 53332287348809) (lf 3424599)) (node (lf 96217938911371) (lf 12282388647) (lf 1892455) (lf 123154966773776)) (node (lf 50029725442067) (lf 1679555) (lf 68727329415253) (lf 133051511095326)) (node (lf 1384611) (lf 113813011087502) (lf 3277079) (lf 133053121708086))) (node (node (node (lf 13356032135) (lf 128657491050586) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 1558296054712647754) (lf 3309923)) (node (lf 7674638247921714299016) (lf 16711688345) (lf 136904835915977) (lf 10201096216)) (node (lf 8043618171440365453450) (lf 7047094345) (lf 942167) (lf 14630469667)) (node (lf 127005875314855) (lf 114912858316945) (lf 3260709) (lf 136351925076026))) (node (node (node (lf 13624270987) (lf 16241279077) (lf 13624270987) (lf 13624270987)) (lf 106114751766673) (lf 68725987057693) (lf 3482023)) (node (lf 117108525670547) (lf 68723570860085) (lf 68726792478765) (lf 100066027552796)) (node (lf 15100797085) (lf 120410416455883) (lf 2072763) (lf 16912449571)) (node (lf 1450153) (lf 8855446076609772716176) (lf 3309875) (lf 13825065027))) (node (node (node (lf 43432789811215) (lf 136355548954736) (lf 43432789811215) (lf 43432789811215)) (lf 133602945163411) (lf 193520556769360) (lf 3473789)) (node (lf 100615582834823) (lf 1581233) (lf 132506990739632) (lf 10940039198)) (node (lf 864778000343957648) (lf 14832771277) (lf 3162371) (lf 133052584837166)) (node (lf 8633859947400709554314) (lf 14564368595) (lf 3195205) (lf 16107724912)))) (node (node (node (node (lf 1105927) (lf 827478) (lf 1105927) (lf 1105927)) (lf 1360113478899417126) (lf 66526963769429) (lf 3473755)) (node (lf 113810124955783) (lf 100617260679318) (lf 127008828350631) (lf 128652524994576)) (node (lf 50029859659795) (lf 1745101) (lf 139104933028083) (lf 11678277678)) (node (lf 1482921) (lf 53331750412361) (lf 3375389) (lf 12482797626))) (node (node (node (lf 756688309946753158) (lf 138553095848026) (lf 756688309946753158) (lf 756688309946753158)) (lf 62126769446957) (lf 14832853203) (lf 3309929)) (node (lf 3422740499) (lf 1531963) (lf 8855486620552901755048) (lf 119856968712216)) (node (lf 10478164998020038606860) (lf 15638012103) (lf 712759) (lf 1876003)) (node (lf 127005875298439) (lf 132506252353743) (lf 3211559) (lf 113262583201856))) (node (node (node (lf 7453250302387237781643) (lf 16912449637) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030800529) (lf 123709890928797) (lf 3309941)) (node (lf 17044108140563) (lf 68723839311917) (lf 132507057873069) (lf 13087506460)) (node (lf 12953313425) (lf 129206509461643) (lf 1925339) (lf 105564793733166)) (node (lf 32438747488267) (lf 133605361361107) (lf 3473723) (lf 14630469699))) (node (node (node (lf 25840603750407) (lf 138555109113976) (lf 25840603750407) (lf 25840603750407)) (lf 7852171315) (lf 133606435250403) (lf 85771570872336)) (node (lf 819738705199775878) (lf 680003) (lf 1990771) (lf 105563719991326)) (node (lf 319523) (lf 8707854109071898132620) (lf 3293443) (lf 105565330604086)) (node (lf 4094009387) (lf 14832836821) (lf 3162443) (lf 16644595832))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123159127523406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686315) (lf 5973401623) (lf 3359055)) (node (lf 96216999387275) (lf 1548469) (lf 860261) (lf 102264245534736)) (node (lf 1261056275853246472) (lf 1859779) (lf 7718330419) (lf 119857371365406)) (node (lf 1400995) (lf 1504246261309030414) (lf 3547567) (lf 119858981978166))) (node (node (node (lf 9597689991) (lf 16241279062) (lf 9597689991) (lf 9597689991)) (lf 96768768688270) (lf 136903762026649) (lf 3408225)) (node (lf 1187857) (lf 12953510041) (lf 127008761233574) (lf 85772107743256)) (node (lf 87421711769739) (lf 127007486189767) (lf 139104933028021) (lf 12885426211)) (node (lf 1026919682631073954) (lf 62128917192781) (lf 3408159) (lf 123157785346106))) (node (node (node (lf 2885804043) (lf 133055940280416) (lf 2885804043) (lf 2885804043)) (lf 132503030849709) (lf 68725987057755) (lf 3506539)) (node (lf 10403111059) (lf 12550758555) (lf 1630362445917470762) (lf 131951596797976)) (node (lf 157232243326990) (lf 8560262142083443769480) (lf 8121032793) (lf 15704809578)) (node (lf 7046766631) (lf 132505178579089) (lf 3359023) (lf 15369502784))) (node (node (node (lf 112711552966797) (lf 136354877866086) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 9298167940976811344076) (lf 3342711)) (node (lf 47830433718279) (lf 9298023808194401697964) (lf 1974385) (lf 126454307012636)) (node (lf 15100780697) (lf 7315529805) (lf 68726792364093) (lf 119858445107246)) (node (lf 96218878664843) (lf 1744981) (lf 3408193) (lf 1597541)))) (node (node (node (node (lf 1597575) (lf 128656685744206) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 12617969311018801217558) (lf 3539279)) (node (lf 96217938927759) (lf 3691405351) (lf 1908965) (lf 113259361976336)) (node (lf 1269787) (lf 696393) (lf 1099011914909499570) (lf 126454441230366)) (node (lf 434217) (lf 114363102478534) (lf 3244303) (lf 126456051843126))) (node (node (node (lf 13355835527) (lf 14630559834) (lf 13355835527) (lf 13355835527)) (lf 35737416622125) (lf 1008925627771322520) (lf 3539297)) (node (lf 11879456911) (lf 16711688373) (lf 136905372803303) (lf 100065759117336)) (node (lf 102815008776339) (lf 5973286983) (lf 991319) (lf 13825761358)) (node (lf 56628540203047) (lf 62128917192721) (lf 3522847) (lf 128655343566906))) (node (node (node (lf 13624254603) (lf 15436914790) (lf 13624254603) (lf 13624254603)) (lf 106114751783057) (lf 68725718605853) (lf 3375473)) (node (lf 15944596496403) (lf 35738222026797) (lf 1941613) (lf 86871887822876)) (node (lf 10671595673) (lf 99739700883462732043010058) (lf 2072819) (lf 16241680498)) (node (lf 11879653543) (lf 132506252353681) (lf 3522863) (lf 133053792796736))) (node (node (node (lf 17043571204103) (lf 136355146301546) (lf 17043571204103) (lf 17043571204103)) (lf 102816619602099) (lf 1585320401323098192) (lf 3375485)) (node (lf 84023517546404981246148614) (lf 175926223011888) (lf 1657386792259289136) (lf 136349911810076)) (node (lf 15100747921) (lf 14832738507) (lf 1711436585126035516) (lf 126455514972206)) (node (lf 129205167055019) (lf 7852499029) (lf 3522881) (lf 15704342595)))) (node (node (node (node (lf 1335443) (lf 138552290541646) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 66526963769431) (lf 3539287)) (node (lf 113810124955787) (lf 12282388631) (lf 7047274567) (lf 9664503824)) (node (lf 50029725442059) (lf 1679561) (lf 68727329415221) (lf 136350046027806)) (node (lf 1417379) (lf 1712209) (lf 3375385) (lf 136351656640566))) (node (node (node (lf 40133852274697) (lf 131956025983066) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622097) (lf 1558296054712647706) (lf 3342691)) (node (lf 1204243) (lf 16711491737) (lf 136904835915945) (lf 13087473688)) (node (lf 8043618172539877081226) (lf 7047159881) (lf 942135) (lf 14631067738)) (node (lf 100617059360903) (lf 123709085573321) (lf 3309861) (lf 138550948364346))) (node (node (node (lf 11476885643) (lf 16242221170) (lf 11476885643) (lf 11476885643)) (lf 132504104607917) (lf 68725718556701) (lf 3506545)) (node (lf 117110136348821) (lf 68723570860077) (lf 110016382146554406048989228) (lf 102265050841116)) (node (lf 10671562897) (lf 113813212455051) (lf 1990891) (lf 16912769148)) (node (lf 15637815465) (lf 1728595) (lf 3326259) (lf 13826023502))) (node (node (node (lf 43433863553039) (lf 138554572243056) (lf 43433863553039) (lf 43433863553039)) (lf 8929061900174174208146) (lf 123709823844560) (lf 3539325)) (node (lf 100615985488019) (lf 1597507) (lf 132506990543024) (lf 95668115193886)) (node (lf 1008893188419813520) (lf 15906513101) (lf 3187075) (lf 136351119769646)) (node (lf 8633913990596238000266) (lf 14832804051) (lf 3260741) (lf 16241279043)))) (node (node (node (node (lf 1006706695) (lf 1876054) (lf 1006706695) (lf 1006706695)) (lf 1360113478899417102) (lf 66526963769417) (lf 3490139)) (node (lf 113811198697607) (lf 12953510069) (lf 127558852821190) (lf 131951059927056)) (node (lf 32437673615371) (lf 1876173) (lf 136905641320661) (lf 12214255651)) (node (lf 1876137) (lf 62127843434569) (lf 3391773) (lf 13087752250))) (node (node (node (lf 900812294652502150) (lf 15369764960) (lf 900812294652502150) (lf 900812294652502150)) (lf 62126769446953) (lf 990912328639266970) (lf 3342697)) (node (lf 3422773267) (lf 1414163272303001642) (lf 9150666052578913616040) (lf 123155503644696)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 13798705061769037660214) (lf 1335397)) (node (lf 6715398561535624495238) (lf 123709085573265) (lf 3309863) (lf 12885606464))) (node (node (node (lf 9887797121270329483274) (lf 16913309820) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132504104607889) (lf 123709890863261) (lf 3342709)) (node (lf 47830433718291) (lf 68723839311901) (lf 139104396091597) (lf 113260167282716)) (node (lf 15100797073) (lf 8634058123378647646346) (lf 1925307) (lf 11677491246)) (node (lf 58827831894059) (lf 133604958691475) (lf 3506491) (lf 14631329882))) (node (node (lf 43432789794823) (lf 4094074901) (lf 8634112179769926238370) (lf 86871082516496)) (node (lf 819742003734659206) (lf 811075) (lf 7852679251) (lf 10603749406)) (node (lf 352291) (lf 1695823) (lf 3326211) (lf 12214362166)) (node (lf 4094042157) (lf 14564368533) (lf 3195211) (lf 16912449603))))) (node (node (node (node (node (lf 1138823) (lf 13825253454) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 5839151175) (lf 3408207)) (node (lf 113809185431691) (lf 1482901) (lf 893029) (lf 105562780467216)) (node (lf 1253527) (lf 598083) (lf 7718199347) (lf 123155906297886)) (node (lf 1466531) (lf 1504245711217672206) (lf 3383707) (lf 123157516910646))) (node (node (node (lf 13355786375) (lf 16643981398) (lf 13355786375) (lf 13355786375)) (lf 96768768655502) (lf 136904298930377) (lf 3473761)) (node (lf 44533509398541) (lf 16711688375) (lf 1908841) (lf 86871619387416)) (node (lf 102815008792731) (lf 127007486173319) (lf 9298262528114529304756) (lf 12886237248)) (node (lf 1368103) (lf 62127843418129) (lf 3440927) (lf 12483076154))) (node (node (node (lf 5033287691) (lf 136354475212896) (lf 5033287691) (lf 5033287691)) (lf 106114751783081) (lf 53332555816989) (lf 3539307)) (node (lf 14161207443) (lf 846779546229620890) (lf 1630362445917274154) (lf 133051108442136)) (node (lf 1288046537603203086) (lf 1663051) (lf 16712114409) (lf 16107044899)) (node (lf 3288670217) (lf 132506252353737) (lf 3408175) (lf 126456722931776))) (node (node (node (lf 918828892453707914) (lf 138553901154406) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284441139) (lf 9298154428528259072156) (lf 3449251)) (node (lf 47832447000599) (lf 1581121) (lf 1657386792527921232) (lf 128653330300956)) (node (lf 12953297041) (lf 6241755149) (lf 1711436585663037532) (lf 123156980039726)) (node (lf 129204361732267) (lf 6241820755) (lf 3440961) (lf 1876163)))) (node (node (node (node (lf 1204363) (lf 131955220676686) (lf 1204363) (lf 1204363)) (lf 11879686285) (lf 1777753) (lf 3162451)) (node (lf 113810124972175) (lf 3691405335) (lf 1941733) (lf 9664380944)) (node (lf 32437673631771) (lf 11953940565911115726914) (lf 2007157) (lf 128653464518686)) (node (lf 434221) (lf 114363102478478) (lf 3457297) (lf 128655075131446))) (node (node (node (lf 11208417415) (lf 15369715802) (lf 11208417415) (lf 11208417415)) (lf 62125695688749) (lf 1794139) (lf 3195235)) (node (lf 14026940559) (lf 16711590041) (lf 132506789404873) (lf 102264782405656)) (node (lf 120407194820755) (lf 4899528713) (lf 991287) (lf 704547)) (node (lf 88859811120682653817520134) (lf 123709085573325) (lf 3178789) (lf 131953878499386))) (node (node (node (lf 10403045515) (lf 15705350250) (lf 10403045515) (lf 10403045515)) (lf 132504104607919) (lf 68725987057749) (lf 3408241)) (node (lf 29139004497941) (lf 35738222026781) (lf 68727060930667) (lf 10940022812)) (node (lf 10671595665) (lf 99740291179273090748661770) (lf 2072811) (lf 16643981347)) (node (lf 1384615) (lf 8265082710607389065360) (lf 3162419) (lf 136352327729216))) (node (node (node (lf 25839664226311) (lf 138554169589866) (lf 25839664226311) (lf 25839664226311)) (lf 133602945179827) (lf 193520556802136) (lf 3391869)) (node (lf 100615582834835) (lf 21475369008) (lf 132506789224625) (lf 138548935098396)) (node (lf 15101075609) (lf 15906480331) (lf 16980484317) (lf 128654538260526)) (node (lf 129204361715851) (lf 6241820693) (lf 3547567) (lf 15705071722)))) (node (node (node (node (lf 1597587) (lf 14630469718) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 53332287348761) (lf 3359067)) (node (lf 113811198697611) (lf 12282290327) (lf 7047274535) (lf 15369109520)) (node (lf 50031738724379) (lf 1745097) (lf 68727597867061) (lf 138549069316126)) (node (lf 1482915) (lf 53331750412365) (lf 3424537) (lf 138550679928886))) (node (node (node (lf 40134926082057) (lf 133055537627226) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446959) (lf 1558296054712582170) (lf 3178857)) (node (lf 1812111379) (lf 864791196094234776) (lf 136905372803273) (lf 113259898847256)) (node (lf 51131384569877) (lf 14027399367) (lf 843863) (lf 15033172003)) (node (lf 127005875364007) (lf 132505178595529) (lf 3326245) (lf 12885450816))) (node (node (node (lf 13624369291) (lf 16643981413) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 123709890978005) (lf 3539313)) (node (lf 954862087250813074) (lf 68723570860061) (lf 139104396091627) (lf 105563585773596)) (node (lf 12953313433) (lf 129207314800843) (lf 1990875) (lf 100067235512366)) (node (lf 1908905) (lf 50033618231379) (lf 3359035) (lf 704579))) (node (node (node (lf 25840603750411) (lf 136355683172466) (lf 25840603750411) (lf 25840603750411)) (lf 1482805) (lf 1859683) (lf 3383707)) (node (lf 100615985488007) (lf 581699) (lf 132506722107568) (lf 100066161770526)) (node (lf 1008911880251703440) (lf 15906611405) (lf 3227907) (lf 138550143057966)) (node (lf 1417261) (lf 16443416787) (lf 3293509) (lf 16241942642)))) (node (node (node (node (lf 2617368583) (lf 15435874390) (lf 2617368583) (lf 2617368583)) (lf 1360113478899384334) (lf 53332287234073) (lf 3539291)) (node (lf 113811198828687) (lf 12282405017) (lf 127558852821158) (lf 133050571571216)) (node (lf 50029859659787) (lf 1876181) (lf 136905641320629) (lf 12215148598)) (node (lf 1482925) (lf 62128917192783) (lf 3490077) (lf 113262180548666))) (node (node (node (lf 1138699) (lf 126458870415456) (lf 1138699) (lf 1138699)) (lf 62126769446929) (lf 1810525) (lf 3359083)) (node (lf 5570256915) (lf 1414163272303001626) (lf 1925227) (lf 10201374744)) (node (lf 1302559) (lf 14564335817) (lf 2039929) (lf 1876131)) (node (lf 8486285992611741450374) (lf 132505178595473) (lf 3195179) (lf 119859653066816))) (node (node (node (lf 86321394720907) (lf 128658296356966) (lf 86321394720907) (lf 86321394720907)) (lf 7084346957107568115856) (lf 139103322218653) (lf 3211639)) (node (lf 17044108140551) (lf 103916399665309) (lf 139104396091565) (lf 10469687324)) (node (lf 15101075615) (lf 1679437) (lf 1794235) (lf 13087653934)) (node (lf 90067113590792198824411146) (lf 981901281160872082) (lf 3522875) (lf 15033172035))) (node (node (lf 43433863667727) (lf 7852236853) (lf 8929278099347788546210) (lf 10939924496)) (node (lf 1253401) (lf 1630403) (lf 7852679219) (lf 13087522846)) (node (lf 417827) (lf 44535523139599) (lf 3350935) (lf 13087719478)) (node (lf 7315365933) (lf 16443482325) (lf 3244363) (lf 16913031292))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f611c823f0eb5 0x21f434082370d0d 0x22061cf838090ff 0xe3a441c33f0641) (w 0x209a442c393066e 0x14e43ca48878a6e 0x168a445c8651113 0x223e2f1888d8cee)) (q (w 0xbb2448c6770bc5 0x4840a04893911e 0x225e2c285ec912b 0x160c2f5489985de) (w 0x1e9244dc5ab05de 0x19dc2e2489d8242 0x22864468622913f 0x229623988a3828a))) (q (q (w 0x1c52444c52b1111 0x14bc3c648a78a56 0x11ca444c88910ca 0x19dc2eb48a99142) (w 0x21841d686988baf 0x1c441d6867c9157 0x22be4548140915b 0x12f22e2c8910b89)) (q (w 0x19dc32641d183a2 0xecc1dc83209163 0xee6296886c8767 0x8a22d6c5850b59) (w 0x227c32641ed83da 0x22d611b82ee9167 0x22de2e486530b51 0x21ca45cc2cf0dd1)))) (q (q (q (w 0x14b442348bb8a5a 0x22fe29b87aa917b 0x1f3a460c3ad08e5 0x14b440f48c38a5a) (w 0x221c43248c58a56 0x4840a14887918a 0x231e2968762918b 0x14ec3ca48c98eea)) (q (w 0x14bc3c148cb8a5a 0x872466c8cb104e 0x1bd437c88cf83ba 0x16bc33485ce91a3) (w 0xba22e7c19104d6 0x22dc0a148d385a2 0x235e070814491ab 0x13c246cc5d70bc5))) (q (q (w 0x172410f48db89ae 0x12b427948dd8b02 0x23860db849e91bf 0x238e176888f0289) (w 0xc3c2c8864b0be9 0x19bc33886248b23 0x1cc400c45f588e2 0x161c33648e58fb2)) (q (w 0x23a6315862891cf 0x23b623888eb8bd6 0x194c30448ef85da 0x172c315860a8c13) (w 0x168e47385a28c17 0x1792478c8a108e1 0xbb2479c66f0ce2 0x23d631485830bd6))))) (q (q (q (q (w 0x188c47bc6770c2d 0x23ee2c185dc91f3 0x169447ec6710bb1 0x23ee47d861c91ff) (w 0x1cd63ee87350031 0x623eec8f70cd9 0x62480c7550ffe 0x62393c7b90e4e)) (q (w 0x6239cc7390fc2 0x1c0a391c79d0e46 0x16042e447e18a66 0x237646e85e88b93) (w 0x240e39c80951009 0x62482c3af0641 0x184a39fc3210e7e 0x19dc30846138cce))) (q (q (w 0x20a4296887a8c23 0x13b42c28656920f 0x1c7c00c45ed8bda 0x16142e6471f8efe) (w 0x242629d87968b9b 0x188a485c1b70535 0x19c4337490d8c22 0x160e2c185aa8cdf)) (q (w 0x8922d5c8bd1031 0x1cc40d248bd813e 0x17c41874731903a 0x21743aa81a4921f) (w 0x1e8429687b28eab 0x1c0c296871490bb 0x6442bf85b69223 0x1eec04a87268aff)))) (q (q (q (w 0x161c30283848b6f 0x27c0a545878c46 0x1dec29787ce9227 0x1e1c2978846922b) (w 0x1ef429987cc922f 0x239e47386049233 0x181248dc8dd05d9 0x247e311891d8cee)) (q (w 0x21d2490c6710c31 0x152a491c867095a 0x18242d449258a36 0x208c256881e924f) (w 0xe3402980a09253 0xbfc195492b8722 0x24be0db84a2925b 0x164498c1b70451))) (q (q (w 0x25c1c8838f0656 0xb4416786ee9267 0x1bac16787b0926b 0x1b4416e8776926f) (w 0xbfc18284a49273 0x153429989369277 0xb3c15d89350dbe 0x13d41058222927b)) (q (w 0x51249fc3bb048a 0x1d7c00c49419136 0x1cb400c471b8e36 0x7ac112472d8faa) (w 0x6fe0c181be9287 0x251629b85311049 0x1dd24a3c5810ca1 0x20aa4a4c763082a)))))) (q (q (q (q (q (w 0x252e3718849089a 0x253618b831b07a5 0xe4233bc6770c7d 0x774160494f864e) (w 0x8d4177495185ae 0x255646e82ee92a7 0x18fa4abc8b10c7d 0x74c12f463f9122)) (q (w 0x256e47982ea92b3 0xbaa4aec48f09c5 0x236415f495f8bc6 0x19a42b9496185d6) (w 0x64400285af12c7 0x259e11584f492cb 0x25a610e85c505d9 0x15ce2ba85730009))) (q (q (w 0x193a2bac3371259 0xc41c8464f8cde 0xe4c2ba838e92d7 0x25b610281f48aeb) (w 0x17644b7c6710b8d 0x25c646c82c08bb3 0x25ce3d981dd0ee9 0x177a4bac3b70641)) (q (w 0x13342b645858b0a 0x25de2eb866c8bbf 0x18124bcc3570725 0x16042f446059162) (w 0x22c617785818ca2 0x19024bdc6530c85 0x22cc10e497d8ce2 0x19064b786409167)))) (q (q (q (w 0x183a4b7c4cd09e1 0x17ea307c5f10cd2 0xd342f885fb8cd2 0xeec23a497f861e) (w 0x1dc411a869c9303 0x261610b82371307 0x15b24c1c87f1305 0x133c2754987899e)) (q (w 0x262e0e781be9313 0x1b5a22cc4590641 0x27c1c7498d85ae 0x1eec04d85b6931f) (w 0x26460cf82628b6f 0x259a4c9c4270641 0x66415c4967899a 0x265e0ee8798932b))) (q (q (w 0x149e2a582890a4d 0x152a22bc45708b1 0x12ea22cc4a70a1e 0x98a25dc54b03ae) (w 0x7bc114499983a6 0x24161da89049337 0xe324cec09f0725 0x262c14d499f8776)) (q (w 0x1ad435480189317 0x144b185f08d53 0x9a44b245f1861e 0x64c00c426784ce) (w 0x9a61e383208327 0x1ad62a584910a4d 0x258e40b81170dbd 0xca223ec48b08f9))))) (q (q (q (q (w 0x23d423749a18672 0x268e315865491eb 0x5024d2c8a108dd 0x19c42d249a781c6) (w 0x26ae47f81429353 0x26b61a083370945 0x269c4d7c8ff0581 0xb7417549b1821e)) (q (w 0x11d40b483d09367 0x138a4dac31b062e 0x133c26144e386ee 0x9c19e803c936f) (w 0xcf625684f6804f 0x225430cc9a90c31 0x264a4d4c121086e 0xf0413449938846))) (q (q (w 0xd2c088843684d3 0x13c410884e29373 0x194c30d44e389ee 0x190e26484330c86) (w 0xe84454c8a90285 0x43c0a049bb80e6 0x152c24c850c937b 0x27062228436937f)) (q (w 0x24ae1c8802b1255 0x270e02b804f071d 0x10d44e2c8f908dd 0x272643f82ee938f) (w 0xd3c2be85e10c05 0x268c3144603800a 0x11cc48f83808c53 0x6cc258849e9347)))) (q (q (q (w 0x1d8c29b876c9397 0x11bc31484e6939b 0x17e62fc830e939f 0xbac4e8c8f30ad9) (w 0x11c24eac2d113a7 0x56407d49d7872a 0x276e0ac86f493b3 0x26ca4eec8a10281)) (q (w 0xe324efc62d112e 0x11ba4f0c38f005a 0xb5c15f49df93be 0x27961dd89e093c7) (w 0xcaa4f3c39f08e1 0x13aa195c38d13c2 0x23e423849e9873e 0x17d62fa856c93d7))) (q (q (w 0x1944329862708e1 0x276c355465189ce 0x12d40e7849e93b7 0x27be29d875693db) (w 0x12d44f8c1b3093d 0x27164e2843293e7 0x27d6273864f0acd 0x127424f80330651)) (q (w 0x12740e884a493ef 0x27e6256854a83a3 0xb0a4fdc02b0721 0x5a434049fd8242) (w 0x48421b49ff8746 0x17de2fb830e9403 0x11c2501c58105d9 0xe840398383123e))))))) (q (q (q (q (q (q (w 0x183e307830e923f 0x18722c3c58708e5 0x224430b461d8c56 0x12b4278461785d6) (w 0x11f60c4847c9123 0x6f213ac18704e9 0xc0c1ef41bd8306 0x11fe0c4847e87bf)) (q (w 0x7c2194c2ff0651 0x6140fa41f1830a 0x7ce0c281f283eb 0xf8a1f0c30307c1) (w 0xc041ae43e38606 0x12f624684bc86bb 0x25b24c1c2e71305 0xbfc4d0496d830a))) (q (q (w 0xd4617c83509343 0xd321a7c2f9069d 0x5f40f0434d85f2 0x12ae24284aa83c3) (w 0x9aa28cc4890a31 0x121c26a426b82fe 0xf6617d83d889ab 0x6ba0efc17d03bd)) (q (w 0x60423c41af82f6 0x11e6049899a8303 0x26d22e7c17f0b9d 0xbe4301499b88b6) (w 0x24ce00989328c07 0x122bdc57b0009 0x15dc002457d8afa 0x162bc80048aef)))) (q (q (q (w 0x6422bcc5af0321 0x16cc0c845af8b62 0x6462da81908b63 0xc3a101c5c30405) (w 0x197c29e430f8be6 0x16d6331853c8b67 0x167229ec6650a79 0x199c2cb459d8ce2)) (q (w 0x163e329858e8b2f 0x16622cfc62b0b3d 0x17bc2d045998bde 0x16e633485b88b43) (w 0x16fa2e1c66b0c5d 0x19ac2fe45bf8cd6 0x16be33585ae8bdf 0x15da187c66b061d))) (q (q (w 0x192c31845778cc2 0x1632580048be7 0x18022d8c64b0b61 0x18842bd45fd8c42) (w 0x17de31085f68af7 0x15f22eac5e10ba9 0x60c00c457d8bc2 0x65e0cb80188307)) (q (w 0x620c4c1890031 0x61c00c4185830a 0x6560ca8018830f 0x622f0c7290031) (w 0x1bcc00c46018e7a 0x18ae3a180188c43 0x62317c74d0031 0x1b3c00c46318e92))))) (q (q (q (q (w 0x194e3a880188c97 0x6232fc7450031 0x2c0d240198cfe 0x4600881a48017) (w 0x69200ac0150349 0xbf40c041a58e56 0xc1423e41818906 0x11fe245847e88fb)) (q (w 0x17820c4c3050311 0x1f9430045e185ea 0x6963f381a48c03 0x18aa310c6ff0c41) (w 0x1fdc317462b8fd6 0x18c63f986308c5f 0x194a325c6db0c95 0x1fbc32f46538ff6))) (q (q (w 0x6634580188cbf 0x181a330c0071265 0x45c4f146639242 0x4400581868ccb) (w 0x1bd409089a68ccf 0x19a60b281530d56 0x13aa335c2cf05d5 0x174a338c2ed0b02)) (q (w 0x50a33fc26b0af6 0x14c1ae468b924e 0x2322367c391071a 0x8444ae46db9326) (w 0x10e2379c4f109ee 0x21fc27547298c32 0x15fa395c395077a 0x1f7421b473d85b6)))) (q (q (q (w 0xb5c22681170ada 0x1b4436d899a8e87 0x1d643b884cf0e86 0x155c3b287610696) (w 0xc842ac854d0eee 0x15543b7875f0ed6 0x113407189a88e8b 0x5bc36886f50d56)) (q (w 0x27e23a4c16b02be 0x1d46464874d8a3a 0x1f9607b80f50311 0x27343a286db0ea1) (w 0x1d163af876b0642 0x26fc1c682a70e55 0x14ec46482650eae 0x19cc2c289470cca))) (q (q (w 0x1dc4267856d0cea 0x1dbc1a3876305ae 0xfd41ff843f0ea2 0x1d4622d86d10eee) (w 0x1d2411582ed0eb5 0x1dc444b83bb09ea 0x10dc26684cf0c3e 0x45c3b187510e86)) (q (w 0x10fc22d86d105ae 0x15b23a8c7770ede 0x45c4d385a38b46 0x1bd435582d7089a) (w 0x5ac0af816f0da2 0x1cac1688a028fcf 0x1cae1de875b10fe 0x133c39587e70ec5)))))) (q (q (q (q (q (w 0x1d4423a89810ee2 0x1d1436d87770ede 0x1dac19089cd0aaa 0x15643ac854d0ebe) (w 0x26e236dc5570eca 0x251c275472b889a 0x1d4649584a28e8b 0x1b423f3c9d105d9)) (q (w 0x31c1ef47eb93fe 0x6042be8634924f 0x24ce16888929257 0x9aa4cdc22b05d9) (w 0x26ac16049a984f6 0x54005871a9357 0x1a2c1c1471b8022 0x1a2a4dac0730d17))) (q (q (w 0x269a4dcc0730746 0x4844dc49bf8222 0x1b440a986f51373 0x1d84267834b0e86) (w 0xf041d786810ee2 0x1ddc2aa876f0786 0x1b6c2a685590eb2 0x50c26085a28787)) (q (w 0x138a2d1c2d71362 0x21f417649b1895a 0x23c34082a70eb6 0xe3c03485a30dea) (w 0x225c08b834b0ec2 0xb5c267856d0cea 0x21f40a189da90fb 0x14ec33a87570b5a)))) (q (q (q (w 0x45c16b84cf0ada 0x11744d886d10ee2 0x1d8c3bb876b087e 0xd2c3b0838f00d2) (w 0xbaa4edc3470ede 0x5ac3ad89e385a2 0x103421885a30da2 0x169c44686130bc6)) (q (w 0x1bd409080e30286 0x10c635580690ec6 0x13dc266822b0fcd 0x27ba2d1c4ad09e2) (w 0x11342d1877110fa 0x54c3ad86d105a2 0x10a4355843102be 0xc8c4ed8475081e))) (q (q (w 0x1d843b1838f071a 0x1ddc3b783470696 0x168c26787708863 0x169e168844d0e86) (w 0x19a4309c88d12bd 0x1d6c16885a70da2 0xf0c21887630e92 0x15643bb87591192)) (q (w 0x27342aa876f0a9a 0x155c3b243c38db6 0x1d321e1c3c30863 0x239c1c045a78846) (w 0x19a6267834b0ace 0x10d236dc5330ec5 0x225c17847498c32 0x24b41c842f18cea))))) (q (q (q (q (w 0x1dca3f3c053000e 0x239e1e1887d8db6 0x15ac33285010869 0x276e30981408a03) (w 0x27be27386050701 0x135626a85f70c91 0x1402324c4cf09cd 0xbba280c44d022e)) (q (w 0x113421a45ed8bda 0x1dac38d49ff8222 0xf6630783d88e37 0xc82307c1a7093d) (w 0x13c2230c46108c6 0x13ca231c33b066e 0x24aa1a0c4f50682 0x130c0218021017e))) (q (q (w 0xe041c184370866 0x188c48e88f70cee 0x11ba495c34b08da 0x11c1a84a0591d2) (w 0x11ca023c3850702 0x15fc31e4351873e 0xbac475846e940f 0x129419d849e9413)) (q (w 0x283616788f49417 0x502507c45308dd 0xd0c46d48f191e2 0xf1c47348db867e) (w 0x12bc37943c788ea 0x1d240a04a11862a 0x284e44b82ea8e93 0xe542388a158c5a)))) (q (q (q (w 0xb5c2fa45a38b46 0xcc0de45f588a6 0x9d20dec49f093a 0x6ec13ac29b0506) (w 0x12dc1904a1781ee 0x286e259849c9433 0x287624e833913ed 0x10ae21584250641)) (q (w 0x27e450fc3ff0a4d 0xdcc4414a21895a 0x12dc293488387f6 0x13642784a23862e) (w 0x28960e9871a89b3 0x16f250ec4ad1439 0x129c24e4a278af6 0x28ae138829a9453))) (q (q (w 0x251c2b3845909cd 0x1166312866f0c4e 0x135c25c81d309e5 0x28be18b88e6945b) (w 0x11c24e4c9c90eb5 0x11343f5445988b2 0x28c616888f48fd7 0x1362519c8f9086d)) (q (w 0x27ac21944d984d2 0x256e4ad856a946b 0x21f251bc9ed0379 0xb4430b4a398aaa) (w 0xe7c267892a9477 0xb442d1492b888a 0x28fe153875b147b 0x232443e85590eb2)))))))) (q (q (q (q (q (q (q (w 0x290e19f8a109483 0x14ec3ab84451481 0x1dbc207892b0ee2 0x21f43ae871909f6) (w 0x1ddc3b185370eda 0x10ca495c7671472 0x247447b8881080e 0x29061cf846d0c46)) (q (w 0x24ae43e854d1255 0x19461cf84cf0ca1 0x256c16885590eb1 0x27ba522c2a70eb6) (w 0xe7c2678a410806 0xd2c25384ad0ee2 0x27be29b876d088a 0x21f42a5850f1489))) (q (q (w 0x1d5c4f784451192 0x23243bb87630a76 0x21f4495854d0ede 0x12aa495ca390ece) (w 0x502186c519061a 0x23a432249ef81c2 0x291620b84729483 0x10c643e892b0861)) (q (w 0xbaa495c39f0c91 0x136c5124a4785b2 0x1a02512c4f109ee 0x54c0b486f51372) (w 0x1d643b784670696 0xc542ac855508ea 0x273237ac42f0786 0x21f421883c30966)))) (q (q (q (w 0x12543b649b99192 0x133c334849d13ea 0x142437a876f066e 0x143c3bb8a2f0aaa) (w 0xf0c21389b90a96 0x19a6464843110fa 0x1d9237ac60d0709 0x24e44ad46698cd2)) (q (w 0x155c43e49398eb6 0x24e2334c669139b 0xe8c340816902e2 0x152c28787770cd2) (w 0x10c41e184271372 0x2722334c8c910fa 0x2894379493982d6 0x9a425b854b0a3e))) (q (q (w 0x1dac3af86690ee2 0xf0c2138315145e 0x19a6464843110fa 0x24e623a83c91271) (w 0x5ac2f4887f0e89 0x133c23a89390792 0x109c3f58a390ede 0x1134368843f1192)) (q (w 0x1d9443e84310786 0xf1a1e4c6690eee 0xf221e3c3c3084e 0x10fc1e387710aae) (w 0x2324218887d0cd2 0x14021e3c87d0a9a 0xce419543c985ae 0x21c1c94431871a))))) (q (q (q (q (w 0x243c2fd834e8a03 0x17ee1558a36869f 0x15fa334c051071d 0x13a211dc23b047a) (w 0x197418647458456 0x7240fe857f0c7a 0x72613f84e709d6 0xb5c3ad81670da1)) (q (w 0x1a042ac875905a2 0x1d8c29b81c9075a 0x251c27d87190ed2 0x19bc2b685670c4e) (w 0x1ddc3b784cf0c4a 0x17dc32d85188393 0x28e40e4846e861b 0x15343b8887d0ece))) (q (q (w 0x1d5a0e4c8c710fa 0x105c355853b0556 0x1a41c7465b8ec6 0x196e32d87748d03) (w 0x9fe13f83eb0619 0x159a355c35b071d 0x1d9a13fc56d04fe 0x25222b3c1c90cb6)) (q (w 0x1d9c0e485670a7e 0xdbe1b784f08393 0x14dc3b68a3f0ecd 0x14ec3ab85590eb2) (w 0x72443e87770ec6 0x159e1d889748393 0xc841db84b70de5 0x7260e487748cb7)))) (q (q (q (w 0x13da368c8990c59 0x15340e4471983a6 0x1bca0e4c8c710fa 0xcec379436f86de) (w 0xc542ab85550d9e 0x27343b24757876e 0x1d9c0e48777088a 0x6ec19384a28393)) (q (w 0x1d961928a1a8eb3 0x7243b3c54d10f9 0x1da631484ec8393 0x23223b7c1690391) (w 0x12cc3a84771884e 0x14dc464876d064a 0x241447381530ec6 0xf1c3b081c9145e))) (q (q (w 0x1d463b7875f0ed6 0x11d23b6c8fb0581 0x28bc48284670ee2 0x1d7c3b583c70ec2) (w 0x1dcc1e183150ea2 0x1dcc2ab81c90db6 0x236c36741c98db6 0x72219cc3150672)) (q (w 0xffc19041c98ece 0xc841bb84f08787 0xf1e256849c86ef 0x11ca1ffc3af1325) (w 0x45c21a44678ed2 0xbc06381828db7 0x1d7e2228a308ea3 0x1d9e1c2840308e5)))))) (q (q (q (q (q (w 0x23d23b5c45313bd 0x1e323b7c2dd08a6 0x23b446947718a62 0xb5c2b64775888a) (w 0x1fae0ec82248eef 0x21f611f86d11181 0x1e32463c9d111a5 0x16044c448c98a6e)) (q (w 0x8b4118857891b7 0xb444b888d291cf 0x46c08f857a9273 0x117422d83208237) (w 0x283222ec47508b7 0xb241764949888e 0x54008871e92eb 0x111c4e349b98f16))) (q (q (w 0x26e600589b89393 0x89a4e6c4771451 0x8d43ba49d18112 0x27d6122822493bf) (w 0xf7a506c0970725 0x25b41144a1b87e6 0x13644c9496d844e 0xfcc4934a258846)) (q (w 0x28a61b5835c924f 0x89a4dcc78b1371 0x45c4a84a2f8122 0x28de08881429463) (w 0xb5c4a88977130d 0x287e50f854a9473 0x22ce4c481dd1165 0xe424b8c97105d9)))) (q (q (q (w 0x28fe4ce8a299452 0x234a02ac05512d9 0x8a246dc23f11b6 0x2672524c1850306) (w 0x5e24cec2ff0602 0x17641604a4b849e 0x210c1df86928bb3 0x131a526c237046a)) (q (w 0xdcc1e946418c82 0x17162e2821a949f 0x1762bb858b00b9 0x162e015802d0949) (w 0x2392528c23511a5 0x3ea529c0f701ea 0xe4252ac007001e 0xcee1db86f30676))) (q (q (w 0x253a1dbc4ad093d 0x33409c4a578136 0x14dc3e340cd8226 0x208c29b886094b3) (w 0x1d403f867c90c3 0x1c04038868c94b7 0xe8c2764a5b94b6 0x297e29c884c94bb)) (q (w 0x298629b85390f05 0x298440f853b0f19 0x1c4408786e894c3 0x14ec40b4a638f5e) (w 0x24244144a658f0a 0x299e11b88b09213 0x1bea534c5371031 0x1702535c7bb00fe))))) (q (q (q (q (w 0x18ba0efc1df0af6 0x170642a80110016 0x1ea4008800b0e45 0x10dc331838294db) (w 0x6140c1822294df 0x29c60d280110016 0x29c2536c01514d9 0x443104a71802a)) (q (w 0xe0a539c70b0016 0x545394a758c0a 0x543934a738e16 0x29de3e2800b0022) (w 0x257253cc0990e4d 0x13cc27b895d86ea 0x29e60498a7894f7 0x89c0f280990309))) (q (q (w 0xca253ec2450446 0x11ec2524a7f9416 0x74c0e782229503 0x15602a82289507) (w 0x25b21fac3f507bd 0x203a542c22903ce 0x1bba543c3a1075a 0x13da544c445088e)) (q (w 0x24741c14a8b84d2 0x2a3e26b84f2951b 0x15fe2bf86350301 0x20ea31ac34b0701) (w 0x2a2654486e108a6 0x18da548c51d1209 0xb141144a938b72 0x2a56253849e858b)))) (q (q (q (w 0x2a524a5ca891295 0x133c3874a8988ee 0x162c0dc8226952f 0x156423f849e9533) (w 0xbc1134a9b8aba 0x9145394a9d8052 0xc6c1e74a9f8496 0x89c02881f49543)) (q (w 0x74c0e781991506 0x95c12d8a729507 0xc441348a109547 0x14cc3894a11862e) (w 0x1c6625c8718954b 0x2a92553c5370e05 0x1c12552c7030a9a 0xd2c21b4aa98696))) (q (q (w 0x2ab61e583209557 0x15240eb83430979 0x6bc0c6826a8687 0x2f42bd85bd0ba6) (w 0x87415e82c1003e 0x178c44f85d70436 0xb022dec1dd05d2 0x227c2eb821d0086)) (q (w 0xba42de85e3155f 0x77455745bd83ba 0x2ac60ee84c4955f 0x4d2559c4450e09) (w 0xd5c1c7413580ae 0xef4048838e956b 0x2a9e553870c956f 0xcac496836d0d9d))))))) (q (q (q (q (q (q (w 0x118417185709573 0x105420c86bc85c7 0x1b2420b88468833 0x108435c44198832) (w 0xc6c1e846bd9032 0x287c2938475062e 0x106435e882687a3 0x1af61a5886e8a4f)) (q (w 0x287e42084170d85 0x2aee36384171089 0x14611380510445 0x14a455ec5550e25) (w 0xcee18a833a957f 0x2b0618a835d1109 0x152a561c4b914f5 0x124418f848d085a))) (q (q (w 0xc0d74ac58632 0x18dc31c85b9061e 0xe24281c50956 0x18e63c8839f0f01) (w 0x1e02033c04d00cd 0xb3c4774ac780fe 0xc5418d842c91df 0x10b6182847e862b)) (q (w 0x199a23fc3030ea1 0xc645114667802a 0xce619f83388ea3 0x285a19fc2fb07b1) (w 0x122418643d98012 0xd3e17c834e861b 0xb8a0efc17d03bd 0x66456142e38342)))) (q (q (q (w 0x199e0d28666942f 0x29b2511c09f147d 0x9445454a3f8f52 0x2b0e45f87a094db) (w 0x2b2640a83a10d45 0x88c028820b03e9 0xa8c14e8a709597 0x2b3e1a58742959b)) (q (w 0x2b4600980170e4d 0x1b7c40c85f51051 0x123424784f295a7 0x1894337898695ab) (w 0x2b660a986d695af 0x3d456dc2730535 0x65253cca7915bb 0x9bc1398a7703ca))) (q (q (w 0x133c2624ad195a2 0x2b06560892c95bf 0x1642ba4a239446 0x132e265842c95c3) (w 0x12f624f8a0b0979 0x2922503ca070955 0x2012571c0f501ee 0x1882572c6930746)) (q (w 0x2922310c09d012e 0x543294ae7802a 0x2164329c00b0022 0x29fe53f84a495d3) (w 0x2bae003835b0ae9 0x52a576c9f304c5 0xd2c21c4aef81ea 0x2bce1a584c895e3))))) (q (q (q (q (w 0xde627883790de5 0x1f42290c5210a19 0xeec0ba4af5888a 0xd2c5464175877e) (w 0x4400a818895ef 0x199a57cc48b0016 0x540c1426d84da 0x1a7c1d1881095f7)) (q (w 0x1bb4226883895fb 0x10c417f838c95ff 0x2b5e56b89e68863 0x193e4c3864f1311) (w 0xb1a580c2510449 0x1574216412b8256 0x229e453870c9607 0x2c1638985550e1d))) (q (q (w 0x29be1a5811714dd 0x2c1e15082a915f1 0x1aa2584c4cf0d85 0x512354c0f501ee) (w 0x2c0c24b0b8816 0x2c3964b0d802a 0x1cb640480150022 0x1b82404c7710f25)) (q (w 0x19044674b0f821e 0x14c440f464183ba 0x20aa589c8251623 0x2c3a58ac8050696) (w 0xbcc2794b0f8242 0xa9c29a89b8962f 0x4400a800b0c5e 0xab426f848f0a9a)))) (q (q (q (w 0x14e43154b198562 0xab415882a71372 0xa9c29c89b89637 0x213415682b1163b) (w 0xac41568b1b0016 0x2c6c52f80109637 0xab415882a71372 0x5458e884c94bf)) (q (w 0x297e15682b114be 0x297c58dc4ad0379 0xac457c82a7042e 0x2b545384a5f855a) (w 0xab452f871b049e 0x14d43c142b18562 0x1d4408471b904a 0x14d429c886294bf))) (q (q (w 0x38435c48099012 0x14e440f40e181d6 0x2c7e29c8830963b 0x2c8629885350f19) (w 0x2c8e3bc81dd0f1d 0xa9c27984ad1011 0x2c64158854d04aa 0xa740de888a84ab)) (q (w 0x2222158c42d0ca6 0x17020dec42d037a 0x6f414e80150a52 0x2c39c41bd8562) (w 0x2222158c011002a 0x6f415181cf093e 0x14d43ca41bd885a 0x14bc3c9465390ee)))))) (q (q (q (q (q (w 0x1b1a329c6530a52 0x2b3432948098a52 0x1b320dec48f037a 0x1b52444c1170242) (w 0x38c3d0488b8222 0x1e0a566c6af0df2 0x38607086ad01c6 0x2c5c26f82f30379)) (q (w 0x6f62a6854f04aa 0x2c5e10e88b71189 0xac258cc0110031 0x2c31542b1907a) (w 0x2c964268011002a 0xe0a2e0c0150b81 0x131a305c21d0c16 0x1c458b4b27868e))) (q (q (w 0x2ca62998800962f 0x2c5a595c0711189 0xefc27b4b1783ba 0x2cbe03f88a2965b) (w 0xbb2598c07f070d 0x7142554b33846e 0x1fc4024b35892e 0x2ce603f8144966f)) (q (w 0x2cee11a80711281 0x9ac28c85d50cb9 0x154440b45d584f6 0x14d429d88248cbb) (w 0x1244246854a967b 0x261443f87ca967f 0x2d062678ab090ff 0x2d0e3c785550f25)))) (q (q (q (w 0x2652046c08d1601 0x1db421b4995833e 0x118446988288edb 0x23bc31686df112e) (w 0x1f6440e843f08e2 0x23be038814288c3 0x1cf2580c0710e05 0x924398473d85b2)) (q (w 0x113c2fc4b458486 0x145c2bf4b4788a2 0x6ba288c5690a22 0x145e10d821d003e) (w 0x8fc2bfc1690d1d 0x139c19a84729693 0xe7c4bf44e78752 0x139c2228451089e))) (q (q (w 0x251c47489871312 0x17942f485eb0cde 0xcfa4bfc4cf05da 0x15ac1f484fd017e) (w 0x205c22289c10866 0xea41cf880106ae 0x178c47b83471036 0x145a27ec5e50cde)) (q (w 0x2d2e2bc85b98b72 0x25b25a6c08b129d 0xbc42b44b4f8cc2 0xbc650184e90a82) (w 0x1114501c557102d 0x250e042894296a3 0x11c25a9c1670dbd 0x25c1124b55888a))))) (q (q (q (q (w 0x2d662c58a7e96af 0x28225adc5430ad5 0xe3a2a1c95b0a86 0x4742b94a0986b2) (w 0x2d7608786de823b 0x2d7e46f820b14f5 0x2d8624988231252 0x2d8e34783cd09e9)) (q (w 0x2d9612582450e61 0x22525b3cb1d0f05 0x22342eb82bf051e 0xb443c182eb0bc6) (w 0x1ef42ab88170242 0x156c40b4b698e06 0x1e0c5b48b3c96d7 0x54c4b14b698f42))) (q (q (w 0x2dbe0a6896296db 0x1a3a5b8c5a31045 0x8ac1124b7382ba 0x11144c38b7096eb) (w 0x15b4260843696e3 0x2de60a986de96ef 0xb045bb8b7b889a 0x23345b8881916da)) (q (w 0x17942eb88f70cde 0x205c16882eb0bc6 0x155441085570f7a 0x1c6c5b487a116ce) (w 0x22540b180e096cf 0x2dc62d3826896d3 0x20625bec16b0dbd 0x1a43f54b7f82d6)))) (q (q (q (w 0x2df23f5c1430582 0x59c3474b7d821e 0xcc41f8830c9703 0x11c409c856b06ca) (w 0x2e0e229846f0ada 0x208c34783ad0c9d 0x936115824f049a 0x2e162d685850fd5)) (q (w 0x208c28789f9103d 0x15ac4668539081e 0x18b433a846f130e 0x1e0c222824d170a) (w 0xab4466424d8242 0x90612382410e62 0x261c41183bb0679 0x1b7c395844d1002))) (q (q (w 0x233429c881f02d6 0x2e1430f86750f06 0x208412688190482 0x15542ab88170242) (w 0x133c4488822848f 0x14e413f881f099a 0xcc41ca88cd0a5e 0x270423784710692)) (q (w 0x1e0c40d87d7088a 0x2484337862316fe 0x1b7c5b485a5111a 0x2084090824705ae) (w 0x13ec2ab8555102e 0x2cf43818b670f42 0x23fc0a342478f06 0x2d9a156c2c1049b))))))))) (q (q (q (q (q (q (q (q (w 0xeb45aa42418482 0x20041d08a6e91ff 0x2b4a537c069013e 0x8945b083ad099e) (w 0x155440b882114de 0x2cf4229881f0aae 0x1a3c36f88cd0a72 0x57c0ad81511032)) (q (w 0x2d9c3d085630f06 0xc820adc241048e 0x2082120c42b0e9a 0x155c4b142478aaa) (w 0x4e40678b8292c7 0x175c2cf88e90cda 0x175c3f540cf8bba 0x1534414459f911a))) (q (q (w 0x111c36d415b82b6 0x56e0ad871a94df 0xafa38dc4df0e61 0x293c1c74ad3821e) (w 0x2a3c5414a4f910a 0x275c27a4a8f83ae 0x1c6e547871a93af 0x2a3e10d828d0579)) (q (w 0x11cc287840f13f1 0x13dc26683950ad2 0x207c411892911be 0x24a42d38a8a96ab) (w 0x207c3ec881d1046 0x1e0c2aa8b3c96c3 0x227c2eb8a8e96cf 0x2da42f188d296d3)))) (q (q (q (w 0x90415b4b7f85a2 0x13dc1ba819f0796 0x1a3c46f8a1714f6 0x8dc11a88231252) (w 0x20840ee8b7f0456 0x2c742498b3d16ce 0x1e843ec881d119a 0x20a40ad87630f06)) (q (w 0x8d45b942418f7a 0x2d9e0388b80963b 0x160c46b81630d71 0xaf4147814482c7) (w 0x171c2e588fd0b06 0x235c15986b896e7 0xa3415e85dd0b06 0x2cb2159cb730442))) (q (q (w 0xd3246bc8231252 0x11142fec6330bfa 0x131c4c3818106c2 0x175c4bd866d1682) (w 0x8cc13382bd0bb6 0x8ac46b84cf045e 0x2004397881b0fae 0x11142fe8180845f)) (q (w 0x15b455884c706ce 0x80e33684d30406 0x13a413b83a9140d 0x208c39884cf1312) (w 0x206c12e825904a6 0x2a2427442338e5e 0x8cc46b84cf1682 0x6a42ed897b0406))))) (q (q (q (q (w 0x14fc10d8a8f034e 0x14e440f880109f6 0x280a101cb690c9a 0x171c47e82c10242) (w 0x1c4347822f0406 0xacc03b807b00fe 0x56c3b185551042 0x13ec12087a11052)) (q (w 0x172a101c7830a72 0x46408e416382c6 0x46412682c28233 0xa4414681a90af2) (w 0x58c110411d8356 0x1cbc40d87d7023a 0xb4c16a87830ec6 0x1b7c5b382d70dbe))) (q (q (w 0x56c3b1820305ae 0x47612087a11052 0x4740b1c1dd048d 0x20640ad87630f42) (w 0x1c0c3c188cd167a 0x8ac0d68b60823b 0x87411c821d0442 0x6a416b85d88353)) (q (w 0x1a3c0b580710dbe 0x1c0c5be878302e2 0x20a43b188cd02c6 0x1e840ad8241023a) (w 0x258a08ec783167a 0x90408e87a102a2 0x33e22980ce82c7 0xb5c0678951048d)))) (q (q (q (w 0x5440ab86df0d72 0x15aa067c4fb0fae 0x58c06741a9888a 0x20a40ad87630f42) (w 0x14fc40c8241023a 0x57c3c18b3d119a 0x33e2a68241023a 0x2cf208ec5230acd)) (q (w 0x15ea067c783019e 0x12aa0adc07b00ee 0x7fc27584e90666 0x54c381416383fa) (w 0x6b607087028357 0x2de20ffc3bb09ed 0x22dc10e4203859e 0x8ce0ec8938845f))) (q (q (w 0x150a120cb510a85 0x904413424d888a 0x20643d0882905a2 0x94e1a5876c8483) (w 0x209212cc529104d 0x964412425d8a52 0xb02120c24104b3 0x23dc337826796ee)) (q (w 0xa362f185e50bae 0xa4615082a90e61 0x133c557897f098d 0xbb42f1867703ba) (w 0x1752159c2d1046e 0x138450c42d58182 0x2ab21b0c4f509ee 0xf161b08367878a)))))) (q (q (q (q (q (w 0x23a4269c4cd13ad 0xbac12285eb13aa 0xb4440c80cf0522 0x111412087a11052) (w 0x20a440c8557102e 0x13540ee82bc8af3 0xfac186818f04f6 0x19bc2b6856b06ca)) (q (w 0x178c2f283310bae 0xb4417687750ebe 0x134c2b6418f888a 0x17942f5866f11d2) (w 0x1d8c0c7822b05d6 0x155c40b84450af2 0xb4440c881b0fae 0x90429f87a11052))) (q (q (w 0x91a0c7c4e509f6 0xbac2f2866f130e 0x63c41187a105a2 0x20642ab8817088a) (w 0x914148418f9052 0x2d52123c0cf0482 0x17ac33788e90a62 0xcc616888190bca)) (q (w 0xb4412382eb09ca 0x209412087a11052 0x2c42123c763031e 0x23fc5b54365836e) (w 0xfae40c82430d1e 0x23a41f583650445 0xa4417581e70bd6 0x9043d0882905a2)))) (q (q (q (w 0x33c3b1818f104a 0x22521b2c2471046 0x76449843eb81b2 0x8ec27444d380d2) (w 0x23842fc8515094e 0x1144227856909ce 0x19bc4a388e9103e 0x17a42f5894513aa)) (q (w 0x206c3eb82eb0bca 0x33c3d082d10e5e 0x129c47044e7904a 0x1d8c27388188a2b) (w 0x2084267818f085a 0x91c411882906ca 0xa4412b8176848f 0x1ef412080cf0556))) (q (q (w 0x237c58843659046 0x904067829109b6 0x208c1b2818f104a 0xe9430143658f7a) (w 0xafc03d80770176 0x22543ba8a0113ce 0x22342228121118a 0x23a42f188f70bae)) (q (w 0xb4411b82ed0bd6 0x1cbc25f836516d6 0x91c3d088291032 0x1a3a1b2c7030f7a) (w 0x8ac12b88cf00e2 0xbac2f18331113e 0x20a416880cf0522 0x63c41282410f42))))) (q (q (q (q (w 0xacc12388211046 0x1f5c38183651042 0x20a440c87a11036 0xe3a198c7bd048e) (w 0x200427e868f011e 0xe541cf83a5075a 0x208c11b82ed0eea 0x11144a2881f147a)) (q (w 0x63c168855b102e 0x90441482471032 0x1a40a543658f42 0x127c0d382970442) (w 0xb0440f8929021a 0x178c44f85d70a62 0x209406782d105d6 0x63c21682411052))) (q (q (w 0x1e841b2882103ba 0x183c10d418f848e 0x2084159818e8483 0x1f5c123833106ca) (w 0x20a440c87a11036 0x134c160418f8f7a 0x972123c121118a 0xd9641383318a9a)) (q (w 0x139e02881f50445 0x19721b2c365031d 0x17ac4748471088e 0xb8c36f82cf05d6) (w 0x13d41a08547072a 0xa445b2871b09e6 0x33c3d087d90542 0x13f62a689448683)))) (q (q (q (w 0xd041b24579903e 0x63c3de88191046 0x171e07788e48683 0x6dc25e854d0859) (w 0x153c44380cf1506 0x1d8c1a084e5031e 0x251c28a84ec8bfb 0x15342f483ad085a)) (q (w 0x8ac5a282ef0d1e 0xeb42304603819e 0x15c4048868f047e 0x282c2c5854714fe) (w 0x81c2a6842d11c2 0x180c11382231596 0xa841488579036e 0x17f42a780cf0f42))) (q (q (w 0x1ef440c87630682 0x75c4f84341831e 0x17f62a7818e88c3 0x11dc5588a130c8d) (w 0x6cc279849f099a 0x14a42de46038962 0x13ec29e460f846e 0x2f424f857d085a)) (q (w 0xb0415e81a7003e 0x227c2eb8aaf0436 0x124c17689690bc6 0x180c398465d83ba) (w 0x197411588df09be 0xa2c3d0872f0fae 0x33c25682a10a7e 0x47417146039042))))))) (q (q (q (q (q (q (w 0x137c448846313ee 0x10b44f9849d0e62 0x180c16786df0a9a 0x15e425682a10a9e) (w 0x33c3d087d9103a 0x1c6e14880ce88c7 0x20426481210699 0x16d42c685ff0a0a)) (q (w 0xe7c1d6857b0aee 0x13b400f80bd09a2 0x86c16082bd09d2 0x175c33b8aaf128e) (w 0x178c2f484a7113e 0x8dc17689690cba 0xbba040c49303ba 0x134644f834d8bc6))) (q (q (w 0x8dc24f81a70436 0xb8a2bbc4631046 0x1f642bb84b30a8e 0x15de45884e885c7) (w 0x86c0d3849f094e 0x10b417184cd09a2 0x20416786df0a9a 0x20840ee85790e36)) (q (w 0x118c41182370bfa 0x1f5c1a083650a7e 0x33c14587a10e5e 0x2060c787bd1032) (w 0x20920c7c1210fd5 0xb8e41385290aaa 0xd061dd809f169d 0x1e845b682331261)))) (q (q (q (w 0x8ce06780810f7a 0x29fc1b2c50b0535 0x8cc049809914a6 0x205c12387030682) (w 0x6dc16880810aae 0x278c2f185d7111a 0x8ce3d080cf0f7a 0x1c0c1608b6f1329)) (q (w 0x1440c781d903ea 0x155c11588170446 0x6dc40e8a110466 0x209c1718529104a) (w 0x278c2f1888d0bae 0x1ef41688887019e 0x63e04087a11052 0x8ce12381ab0dbd))) (q (q (w 0x155c4c38817089a 0x14a4412818f1046 0x175c33782e31042 0x278c2f185e5111a) (w 0x20a41688081110e 0x33c41387bd0f42 0x2db4381418f8ec6 0x2042ab88170242)) (q (w 0x8d45b142478f42 0x1f5c26685bd0456 0x204067828b0e5e 0xb8e3de87a105a2) (w 0x25ec33685111561 0x176c2eb8231045a 0x77416882c11272 0x183c41182e3048e))))) (q (q (q (q (w 0x1f5c27d85551042 0x33c145872f1036 0x209c3de87a105a2 0x20a40c788870926) (w 0x8ca0c7c82704ba 0x19bc2ad88170792 0x179444685d711ee 0x251440f89e30bc6)) (q (w 0xb440408555104a 0x33c3de87a11052 0x8ce03f88c4845b 0x2a212ec5551625) (w 0x1a3c26a8075006a 0xf3411588010ad2 0x2604337858f072a 0x17942f4889109e6))) (q (q (w 0x136c21f84490896 0x256c17586b903ee 0x152c28782ab0522 0x156c2568817144a) (w 0x206c3eb84e504ba 0xb4404087d9103a 0x63c3de87a11052 0x8b43b184bf019e)) (q (w 0x2a6595857e806b 0x205c1e486df0356 0x19bc47b85d70ab6 0x22342aa88250bca) (w 0x20411b88d30bc6 0x8b43b180351046 0xd63d087bd1052 0x15a45b284cf1045)))) (q (q (q (w 0xafc05d85d50542 0x167c3378449112a 0x1794146888d0bae 0x14fc168828b0bc6) (w 0xbac3d08121019e 0x1ef43d0882905a2 0x13ec01a8821031e 0x7de5b687a08357)) (q (w 0xbac1688b7b0519 0x15840d5870303ee 0x1e8441482d10102 0x205c01a88210f7a) (w 0x13d422685de8357 0x1a3c05483cd0dbe 0x8d42c1866d1046 0x17742eb822b046e))) (q (q (w 0xb4409082c11272 0x24e41238560845b 0x7741168703163a 0x1e8440b81ab0ec6) (w 0x208441480810f7a 0x2d2427441ab806a 0x23842538929099e 0x17a44a38531103e)) (q (w 0x63c3de88290102 0x155c21688251042 0x278c01a80cf0356 0x1e84414810f0dbe) (w 0x207a116c7630f7a 0x14c40a182c109a6 0x33c3d0888d0bae 0x91c2f189e2848f)))))) (q (q (q (q (q (w 0x1e8441482d1045a 0x1d8c2ab88250f7a 0x1d14113422d8356 0x129c494809f099e) (w 0x6dc1ec88e114fe 0x17a42988947103e 0x33c410818f1052 0x278c01a842d104a)) (q (w 0x1d8c2ab822d0e06 0x6ac3de87a11052 0x237c115865c845b 0x2d0426688231252) (w 0x207c27f85050ad2 0x19dc298866f057a 0x1f5c2f185e50bae 0x14fc168828b0e5e))) (q (q (w 0x20843d081dd019e 0x20a4168882505d6 0xd40c787bd0f42 0xd60d5822d0aae) (w 0xd20c7c8270662 0x3c13a41ab8a9e 0x225403480d912da 0x27c498422d918a)) (q (w 0xf641608a7f03b2 0x8b4381820303ee 0x10b4298881f036e 0x33c3de854d104a) (w 0x153c3d085d7111a 0x7de0408035102e 0x484054893d0581 0x8b60ee85d7111a)))) (q (q (q (w 0x1c0c1018b6d0581 0x77440b85d7045a 0x1e843de81f70ec6 0x20401a854f1042) (w 0x15c20fbc0350aa2 0xbbc1158acb0a8e 0x251440f81b711c2 0xb2416786df08be)) (q (w 0x1e8404087bd05d6 0x6ac01a854d085a 0x33c0c781f70bc6 0x13f4301881e845b) (w 0x91e17682371046 0x2414398806506f5 0x15c429185250642 0x1d9422f87d9103a))) (q (q (w 0xd1c1a584cd1002 0x207c21c8ab113e6 0xb0c4a285070a0a 0x169447e892112fa) (w 0x1b7c38180a90242 0x91c16482cf0406 0x1ef40678825085a 0x77401a88170102)) (q (w 0x20843d0822d0ec6 0x63c0fb85e30356 0xd42a880350a9a 0x1960ee8240806b) (w 0x2060ee85d9119d 0x2a622289a51655 0xda4020820100b9 0xb042b680db01be))))) (q (q (q (q (w 0x161433789bd0276 0x18b431285ad0b42 0x872020c10f05ae 0x21da02ec23500ea) (w 0x20e206fc52d0a66 0xc8c251418f8a5a 0x7de29686a08357 0x2192101c4b11659)) (q (w 0x89c0e4422d8a62 0x11bc20489dc8483 0x10143a44247938e 0x238a123c2470802) (w 0x83446f425d80e2 0x274114428d8426 0x97611a825c8523 0xb8e3c684ad0f21))) (q (q (w 0x2a1c346839f0d39 0xd0629d88c88663 0x1bda1bdc53b0f21 0x69c0d543c9958e) (w 0x38407386a688bf 0x118e0718b3881cf 0x134e0d280111619 0x13a226ac4df09e9)) (q (w 0x21542e044fd8b02 0x8d403a89688a0b 0x144611b89e88a0f 0x151e3dd80750d0d) (w 0x15e61cf876913cd 0x1a422bfc34b1381 0x1c5a2c6c6a3088a 0x44441a458f9566)))) (q (q (q (w 0x14e434c459f8dd2 0x14bc3cb45398d06 0x16b451b45b590f6 0x91e09082468b83) (w 0x20c22ecc3a113bd 0x14dc34c45db8a6e 0x200c08b86dc8bbf 0x17fe29b883e8bfb)) (q (w 0x1e12301c89712a5 0x1272075c81701d6 0x1baa307c30505fe 0x2c6232ec837088e) (w 0x237a38dc00b002a 0x4843bc47458416 0x1d8e11a8b168e93 0x21ec3b4c445048d))) (q (q (w 0x25cc43647eb9072 0x209e29488109037 0x962101c25b0405 0xb7c53940df81be) (w 0x133c407425985c2 0xb7c3984865901a 0x207c2998862916f 0x84c53d48c9928a)) (q (w 0x1114419421389e6 0x153446448d790de 0x27f249ec8df1253 0x1374448496383ba) (w 0x25ee10284d292e7 0x1a6a2e0c5c10c3d 0x25fe3d6870f1656 0x26963d981dd10d9)))))))) (q (q (q (q (q (q (q (w 0x21ec3768a311071 0x25424e3c7b310da 0x21ec3768715021e 0x77443449d58f66) (w 0x231438b49d78f5e 0x170439549dd8f6a 0x1e7c03f86f88b83 0x27c65ae87a093d3)) (q (w 0x1b224bfc97f1065 0x204a4fec52d01c6 0x2002500c6b70842 0x19e2501c8130a5a) (w 0x28041d086a10842 0x205a500c46f08e2 0x1a5c38d418f831e 0x1c6e29687bc8d2f))) (q (q (w 0x1fae29687eb10b9 0x1086365842110f5 0x2b2250cc0e31379 0x29ce239846f088a) (w 0x108650084450841 0x280636584171051 0x1c0a210c42114e5 0x204a381c68f11de)) (q (w 0x7dc3474827904e 0x5d60ba84f483ef 0x219a2edc5db102d 0x1b02477c8290a6e) (w 0x2a1e29b8a73882e 0x2a26376852d0dbd 0x14b436f8a311041 0x63c483885d138e)))) (q (q (q (w 0x22ee45d8822951f 0x219640a88650ad9 0x2aaa556c5550f91 0x37a557c1430c32) (w 0x1faa559c2a70aae 0x37a3f5cab3054e 0x2b1e1538ab38a9a 0x156406f47eb8fd6)) (q (w 0x1fac588c2a7161b 0x27764ee883a8fd7 0x2c4e3da81211075 0x2d4a031c0630279) (w 0x2a4237868f0082 0x1f5c3d08527088a 0x11a440b88290e5e 0xa9c2ab87eb01fe))) (q (q (w 0x3fe03488a28083 0x1c434881210d09 0x1023f5c1450282 0x3fc23740418ab2) (w 0x14a4295886281ff 0xa9c02080de8a57 0x218e4ea886c8083 0x1a7a451c5290d41)) (q (w 0x37a4eac8110742 0x7744374b17854e 0x8b443b4b198f6a 0xe7c452422d8a56) (w 0x14a4439452b80fe 0x188c1d08a8c914b 0x6940058afa951b 0x15340204afb8022))))) (q (q (q (q (w 0x28142ee4041962e 0x1041538910940b 0x2c5e2ab86ba8083 0x37a381c9f10e05) (w 0x155446449f18aaa 0x2d0601981be963b 0x10d41a480c1067d 0x23f449089631382)) (q (w 0x91c20d841d0b4a 0x111405481211656 0x59c3618679162e 0x1b2435386bf0aaa) (w 0xa9435786cb054e 0x1b2440484fb0082 0x2a602082a5054e 0x23a43368b5b08dd))) (q (q (w 0x114c4a885dd0bae 0x155436340c185ae 0x43c06086c30a52 0x1b2c36480a90d4a) (w 0xa9415386a70d5e 0x1ae2054c54d0082 0x2a402086c70a66 0x3062a888388153)) (q (w 0x59e4de88950dc1 0x37a054c2a50151 0x10435c433f8a7e 0x2a42ac86c70a66) (w 0x127a020c2a50082 0x872054c1b303aa 0x149c50241d591aa 0xd26234894b151e)))) (q (q (q (w 0x155c1a481510081 0x217c29b88208083 0x1b1420b88228693 0x107650f88208837) (w 0x11a637285370dbd 0x177635784170f41 0x162a352c4cf0be9 0xa9c02046b98a16)) (q (w 0xa9c06f8555054a 0xa5c49d81948083 0x14cc52946c381ea 0x1a8403a88128d93) (w 0x235652f869e9013 0x1d5a4a8c0950295 0x27c31047578a9a 0x21fe10b887e8c43))) (q (q (w 0x39a354c0f10d51 0xc6450840e78516 0xc7618e84d8937b 0x1b0a26cc485140d) (w 0x62c0b146c381ee 0x62e0d0836082c7 0xc721b0c1a10789 0x95c1b043138626)) (q (w 0xd8618b8aa0863b 0xf1607b80f50309 0x134a020cb110081 0x45c4e4420b8416) (w 0x10656380409393 0x2102502c20503e5 0x57c2d54a07899e 0x1042d54a118082)))))) (q (q (q (q (q (w 0x23f42ac886294a7 0x14b44fe81450b4a 0x2a3a431c0710aaa 0x169447e85590aae) (w 0x15643814a5f8aaa 0x24440fb886314be 0x294c0b5817102de 0xa9c5598a1101be)) (q (w 0x1c0e08b86ee82e3 0x218e3d1844d0da9 0x20dc3758071146d 0x22ca508c7130d3e) (w 0x45c51c48b38746 0x540c18a7e946f 0x28e60d2800b0022 0x294e37281171061))) (q (q (w 0x12f252fc271030d 0x10543d244bd836e 0x25c57547a18f42 0x2a86222846e951f) (w 0x2a22563c5ab0a4e 0x188c16b8ac702d6 0x2254090888d055a 0x241c42e818f1222)) (q (w 0x142c14d80d90d86 0x7d415282a3097a 0x88c028806903b2 0x221c0db8557044e) (w 0x15640e4855505e6 0x29f2156c0df02e2 0xa6a179c3c515b6 0x6dc1138a9d0d72)))) (q (q (q (w 0x48447846b9849e 0x21740c789110b56 0x364062813d087e 0x5d42b3829b01a6) (w 0x6140518273127e 0x82405782f30d72 0x13d40fa8395040e 0x88c49d8051044e)) (q (w 0x93c0db8ad51596 0x221c2ab85590392 0x37c156855502e2 0x157c41b40af854a) (w 0x5d611c88b281a7 0x28da103c2d715a5 0x1c3c3668705089a 0x6ba152c7110df2))) (q (q (w 0x16bc2e785bb0002 0x121c558400182fe 0x9e40e080010906 0x258c160822103fa) (w 0x25f42e481dd119e 0x4842d285a911fa 0xc0405083928003 0x5fe00682ff0026)) (q (w 0x8b20e0c8d10e1d 0xac2110c0af0a9a 0x9e63988ae9082a 0x111c4f388f91555) (w 0x2c3c38242ad822e 0x411942b19112 0x5c40e442f380fe 0x10b415184bc82e3))))) (q (q (q (q (w 0x8842a781710a9a 0xe2c1944415815e 0x129411384d5005a 0x93c0db829d14e2) (w 0x10b424684af02e2 0x10542a681bd0546 0x2be05782210a9e 0x5c647f88a11189)) (q (w 0x29220dec1b100a1 0x17141764221933a 0x18b444b88b4853b 0x299c27642a388e6) (w 0xd3a20ac2370a8a 0xfa621b843507d2 0x1f243df8af10f75 0x120e07a8912886b))) (q (q (w 0x19a2257c6630c69 0x92c0de44d580b2 0x151616782c0837b 0x13e02b804f0ae9) (w 0x4ca2d7c5eb05d5 0xd4c4c9413382a6 0x6d404e896c86a7 0x88604f82208b77)) (q (w 0x4f2290c26f0a41 0xc041c645c581ae 0x3c415c438d85fe 0x64c0c181870536) (w 0x123c2784197832e 0x270c21e42b9891a 0x8dc46e443d86b2 0xf8421e45cf916a)))) (q (q (q (w 0x10b447080a1001e 0xd4e18083528143 0x13a221ec0950d55 0x69c2504663846e) (w 0x19a611f85ec8943 0x6b2355c22b0445 0xe8c46d40e781ce 0x5d603a8174835b)) (q (w 0x256a35cc2dd130d 0xada450c54b0a1e 0x285a459c1a3033a 0xd741c941cd839a) (w 0x23761c5814a91a3 0x2aaa49fc9310391 0x1c0c41d44af895e 0x258e56584f48e07))) (q (q (w 0x1eec3e884cf159d 0x1f2c36b87bf0f92 0x28de53a8988942f 0x12ba533cb1f0f09) (w 0x23dc55544af8242 0x45c16b876c94eb 0x23e42364a9d8696 0x23e612281c888db)) (q (w 0x141a558c1dd1539 0x141a563c1dd05a2 0x2a342384acb83ba 0x2b3e1d08075151b) (w 0x8ca28fc51f13f1 0x2b4e0e485e3111a 0xafc46cc8d913c5 0x2ba615981c895b7))))))) (q (q (q (q (q (q (w 0x130c49583231399 0x247433b89470c6a 0x133c1cf866d0ce6 0x12ea261c34b130e) (w 0x1f7455544bb967e 0x2a5c3884673930e 0x24ae03f81c88fbb 0x210a4e6c1690d45)) (q (w 0xe7c41a4a07940e 0xd2c4db4a979006 0x45c167876c95d7 0xa8e20a82a28edb) (w 0x89a20ac2cf12bd 0x22e43e5495f84a2 0x2bc649781c89173 0x247a588c8f31665))) (q (q (w 0x6e44e8491f8696 0x274650388488373 0x612503cb11130d 0x27a410e418583d6) (w 0x14bc42c4b11846e 0x2c7e11f8940962f 0x2aa4387407380e6 0xa6c13289609553)) (q (w 0x39c37b4b2b836e 0xae41a940e181c2 0x1eaa073c3bb0862 0x11d2218c6e505ae) (w 0x22544454b4588ae 0x2c04347488b8282 0x2d2606987b09603 0x15aa5a7c5ad0289)))) (q (q (q (w 0xa3c4b04b5185ba 0x2d4e2a9887892c3 0x2d562238551106d 0x1a7a5adc14f0d3d) (w 0x7743054b5d82ba 0x73454d460b8696 0xe120e6c4ad0aba 0x227c48e821f08be)) (q (w 0x1dcc46a82ef0bc6 0x8ac1228257072a 0x10b426d88df1122 0x14144c0881113ee) (w 0x1d4451087cd0512 0x215415389f90552 0x12b459e87930fee 0x5ac0508a1088bf))) (q (q (w 0x172c12f858302be 0x69c034821f015a 0x8444f28773071e 0x287424f89cb0456) (w 0x22444d8836f11c2 0x108c1e0842d1516 0x215422f8993144a 0x12b459e87930fee)) (q (w 0xf061e089728143 0x141413484df1121 0x264c4fc82a90a46 0x215405082a10782) (w 0x28659e87930fee 0x23141e0c88f13c5 0x28605088c888bf 0x160e59e82a70f25))))) (q (q (q (q (w 0x172e4df8a191691 0x25ce16e8b53126d 0x172c36349938dd6 0x1e4c2f1888d0556) (w 0x1bac3898825167a 0x160c3e6899305d6 0x8142658aec8b07 0x24c403489408b97)) (q (w 0x11d24d8cb3d0f26 0x89c22d83430716 0x172c3b288e1094a 0x21540db89b10996) (w 0x1a7c438823f0fee 0x2cf43c980a10f9a 0x132c59d87728997 0x1f34363869f01c6))) (q (q (w 0x160c0b5816502d2 0x132e38988251192 0x1b1a039c0e300e5 0x1ce34f80730556) (w 0x2844388b3d0f26 0x160e38984cb1022 0x1bac071897311c5 0x160c0b681690d8e)) (q (w 0x1c4c265881100fe 0x20940508871046e 0x1fc07189408b07 0x79c2164973846e) (w 0x90c0dc822314fe 0x2cf4150879283cf 0x26fe15485049363 0x2cf43c981b703ce)))) (q (q (q (w 0x20944d8807303cf 0x2844388b3d0f26 0x72426588110e26 0xa9c3e640738b06) (w 0x2cf43c980730997 0x23543b940739192 0x10b448e88e1070a 0xf44177854f0bc6)) (q (w 0x215405283a3047e 0x204446480a110e2 0x2cf43c982a70f9a 0x1cc191815d0d3e) (w 0x10b4250821e8b07 0xf442f1854f113e 0x2d74052895300ea 0x160c4978773046e))) (q (q (w 0x21c442a82a70f9a 0x1cc59e87930142 0x1ca052c8111192 0x19a434f43d182ba) (w 0x57c3e644a195fa 0x129c1e884a18942 0x1cc0508871014a 0x21c425384a0814b)) (q (w 0x87a250c0730142 0x69c0db877311aa 0xe122c1cb3d0f26 0x160c40888d50356) (w 0x268454d83d891ab 0x160c46a81c9125e 0xbbc2f1889f123a 0x1a7c57e84a1047e)))))) (q (q (q (q (q (w 0x1f3405280a110e2 0x1e4c03988c902be 0x1cc0ae87f7167a 0x12861eb85d4814b) (w 0x45c2c1c55b106d 0x1ec42de82bf10d6 0x69c14d8a2b04ca 0x26c3b9862f1236)) (q (w 0x1a404f80950292 0x2cf43c9874b0fea 0x235617685e30bae 0x11344ad85d11351) (w 0x153c0378879000a 0x69c43581db043e 0xa6c2de82bf0582 0x4bc06487b1106e))) (q (q (w 0x3d40a5810d025a 0x227c3a587f5016a 0x235417685e30bae 0x8fc0a986eb1326) (w 0x1f3443883d10d3e 0x2cf43c980a102be 0x1cc4648493014a 0x157421684a480df)) (q (w 0xf64064c1bb064e 0x4b459587b083b7 0x1bc0a581c9021a 0x1bac4c988d501ea) (w 0xf4434f823f02a6 0x2840af87cd10e2 0x124c0528b3d0f26 0x24c2037c0731192)))) (q (q (q (w 0x172e0db80510b96 0xe5421e85bd10d5 0x2cf43a587f509da 0xffc22688a089db) (w 0x153c21e883710f2 0x1bac3fb88550ab6 0x57c3e681531326 0x2940ed806f0c5e)) (q (w 0x2cf43c980731192 0x7740d3829c87ff 0xffc216886b093e 0x17a44a384ed094e) (w 0x18bc2e5877305da 0x264c46a81db00de 0x1a7c11f81530dd6 0xf4424987cd10e2))) (q (q (w 0x1cc46480a502be 0x1be59e87930142 0x21e4435844d0d71 0x157c2a9855d106e) (w 0x1794337806f0f62 0x54c375899305da 0x1f341e8869f047e 0x284438807302be)) (q (w 0x156c435406f81be 0x10411b87cc80e7 0x1bc4228b3d0f26 0x37c1558aba8083) (w 0x253c1ac862e8143 0x2843c940a5871e 0x21aa050c06f167a 0x1fc1c241db8a9e))))) (q (q (q (q (w 0xffe050882487a3 0x13b61cb844308e1 0x132e59e84cb0f25 0x2cf43c980af0f99) (w 0x2440f344cb8996 0x232459e87930542 0x79c43e869e83cf 0x14144128abb150a)) (q (w 0x211415582a90542 0x1e4c14984cb00de 0x137c49e45cb967a 0x172c43846b9848a) (w 0xaa415085050d72 0x21c22e5cb3d0f26 0x8ac11f82230e8a 0x1a40f389410d3e))) (q (q (w 0x23243618a850e26 0xa84282829b01b2 0x132c59e87930552 0x1b0e0db88c88d73) (w 0x172c35c8b3d0f26 0x2140bb45cb8aa6 0xaac26582e700de 0x1d160498b3d0f26)) (q (w 0x1e4c3e6c9311191 0x172c0f28745167a 0x1e4c15482a10a0a 0x27d443845cb967a) (w 0x7943e64745875a 0x1e4c15482a10a0a 0x2dd417747cd967a 0x214049817690fb)))) (q (q (q (w 0x1e4c15582e70f9a 0x216265806f167a 0x107c5a380db0af9 0x11c40a181450092) (w 0x2754389838308e6 0x27404c80891022 0x1d2c3fa88530036 0x2234034806f108a)) (q (w 0x17ac47485e3123a 0x51407188248037 0x1e4c15586c70e26 0x178c4468069167a) (w 0x11cc55d88248113 0xaac044848313aa 0x1bc4228b3d0f26 0x107e31785eb11d2))) (q (q (w 0x4bc4ea894b08e1 0x22420f809f0246 0x23a400d862f03ce 0x1e4c15586c70bd6) (w 0x21e40378845167a 0x4aa00dc0850b96 0xac111408984e2 0xb240f180890c5e)) (q (w 0xbac11586eb0f62 0x6c17789b313c6 0x1e4c15482a10a0a 0x172c43c84cb167a) (w 0x1b810a 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,297137347494770285183347638311),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1121529359867437170),(19,109412682498185),(26,12886425686),(32,1089933789570146351),(35,827043686533867342118183862342),(39,1035941724151701638),(40,96768768655499),(42,8633913992245169840270),(46,11142189240628413808657),(49,66497856833785376934101131),(50,747785909949320968928634470447),(51,918845935957803149),(55,16242188402),(57,133055604736106),(64,32340979549718945017839630),(66,1121529359867404402),(68,6936818045461833425043),(70,1085463728873529489),(80,133048558100567),(82,599232802560817564702544609394),(84,1040455771018895529),(87,16644579511),(96,139104864895066),(100,8929264577001349898375),(102,85837127803408787347546131),(103,12483739734),(105,133053457252442),(111,2031858),(112,100066162573335),(115,75264524637605818181296335),(117,981884780364947479),(127,5276205704828227411990),(140,117570471193471488694116358),(141,122407096840658888262115334),(142,626472924550663518751311913154),(153,68010120971495980710117514),(154,8043694749126906568850),(173,122406174417886809864421391),(177,111234457600773039487164461),(179,10552519480646496935958),(184,309519165554827392302383767566),(186,37783101309046414865981457),(191,932352336927637648),(192,194621209362531),(193,873790146729820294),(194,7158178969948368552070),(195,873796743799586950),(196,124804368777350),(197,75264524556531677361733805),(199,16644784218),(200,14905419600110310195234),(201,873791246241448070),(202,873793445264703622),(203,614076899472173896322188918918),(210,107214464712872),(212,14020088509750865256508),(213,127558852329543),(214,37783101309046415268732945),(215,10847144912192706764806),(220,1040428282691068039),(222,1085468127255666827),(223,1035923583082487942),(224,747786512751789650465547075598),(228,1425454),(230,76171514199764862173143209),(232,74962256293719262832951494),(234,1771099123350428139534),(237,139104462192746),(239,163425616307353245215308726278),(240,10994736881380184383498),(246,1058448728514674830),(248,1053944579064430763),(249,1053937981860438154),(250,1053944578930204810),(251,16644177936),(255,1085495068646301872),(257,1085494517682217105),(259,11585118260681968443421),(261,1067478468093370536),(265,9298244509318241558704),(272,7637740263871517638790),(278,16644980966),(279,1292559484488859662),(281,10551947481162623344671),(285,123616834470152191827386402),(288,96768164479022),(291,3579082731498989117471),(294,4612231007314721120316),(297,264946977058585754074440089626),(298,139104932995265),(300,6973711525362110013470),(302,2398346971400487747601),(307,63145348290970494991996903881989120026),(308,8892357587952331268290),(309,11289920813158069854226),(310,8412557571359201657000),(314,8929061901822569136274),(316,9150593965844059193433),(319,517249969341432039186687935647780430217282),(326,1121528813870096557),(328,932341341542989959),(334,2398346971951317467174),(337,4464621025927287545903),(338,4868357726708106529163214493966366),(342,34156102444244244965580829),(344,981871590654828571),(345,2535581007247792759327058047754287),(348,16175112400),(354,842269348727054478),(362,36272091640008665855344691),(369,9187527987483609186358),(376,37783396483989135304392752),(377,2312459644815663563120083932143647),(390,297140974714950986839901093940),(391,14499591248083033849922),(393,8892389116998885998797),(394,123159866613912),(398,9187564032778806075537),(404,113263121064070),(405,8486439136441897910466),(408,1080977169931051089),(412,9335137988668561154249),(413,9298244509316563935374),(414,1121528813870252208),(415,1982585),(416,15436529751),(417,16108036313),(420,15705358442),(422,27649384496),(423,262473514573395310948597170186),(424,1585329197751664719),(425,75264044999738604926918859),(430,1053962173263995018),(432,1008923428546789520),(434,1094499516303065238),(435,8892357580805304238225),(439,9298244509318241714379),(443,596757225045801650684908077250),(444,9298244509318241714317),(445,131953610063959),(454,13960339651),(473,8412670175645416308881),(475,1121528813870399654),(476,136355146186839),(480,157788307726395),(481,9039931538342447481026),(482,7158160953350030549130),(483,1121528813870399686),(484,7600878300365559554063),(488,12322785372643577421855),(492,8929264565456209174663),(495,119860996235410),(496,133055135768722),(497,133055538421906),(500,470970237928200221631537325737655631298570),(501,1288112512663248927),(506,121510666330258),(511,16241279065),(522,226503757881373),(524,1117015863091470423),(525,1080947480969617497),(526,1053965468308422745),(528,871585959134056320822714048603),(533,9187505488733100589209),(534,16242262243),(536,8486340029207381065789),(538,856725237389638869256136818714),(542,1058460275534192779),(555,8412728729038447247554),(556,616559426170573551440616980560),(557,8412728729037172129949),(558,68917073725758914401157277),(559,4612095881731566198798),(560,127008761110697),(561,10551929466763308425241),(563,4169432588351825379376),(564,15436316700),(566,1562802403186245712),(572,1058442130840871051),(574,15705358563),(575,116009685147786),(592,2434178864865136788155144104992786),(597,13282196222757367775272),(599,264946977058590268120166260767),(605,9187577558973267247304),(606,74962256293718160435437736),(609,4685546137609459657245335354990652),(613,16241279040),(616,20334518320),(617,1026919682631098536),(618,114363102224523),(620,297137347494716228791800496162),(625,76171219020335037466517712),(627,8633913992795529773222),(630,1585320401255915597),(638,1445717610041507888),(640,932356186828841099),(642,1089970077414260850),(643,2914878330610391531537),(648,111225344855148633803726895),(650,1040455771018879081),(651,747804643539490373091471999016),(652,13724918087124272185396),(655,9187573055923462799541),(656,8966135550450710536373),(659,136354475475033),(661,34155733468823774910734358),(668,126456052187152),(670,15053083658781287170102),(673,4612231007314788229180),(674,11584848044703789326362),(675,7600923328665922953231),(691,8892357580805304344770),(697,14351864145614343323654),(698,1035941727305842822),(699,508966138500620336),(700,4169432588352093806640),(701,14942159955973048975366),(702,15089733908562725388294),(703,104576695564622343550132250),(704,3023169),(705,133056678477914),(706,3547451),(707,3579064711052628901902),(709,127008760782983),(710,9298140877039728304144),(711,9298140884736309698590),(712,10219946622982417875010),(715,3449113),(716,3547417),(718,3416349),(719,8855419025868774957083),(720,3547421),(721,616566985867709923647262564412),(723,9187573055923462873301),(725,16644833376),(726,3547423),(727,28723126332),(728,14794739135668052885538),(729,14462787848422581518390),(730,138555109589116),(731,7084265876919165763648),(732,963208628226785770182269026344),(733,70729798237272470224715911),(734,155186539809360769894013406615861155192866),(735,3219755),(736,37782879876059934434238478),(737,3219811),(738,4462655056206179551408873255616652),(739,6752197464743073595478),(740,3481903),(741,1139547611164172402),(742,3547439),(743,508942495175196686),(746,36272091640008663909163026),(747,3383611),(748,309514329630133965006056054801),(749,15436824666),(750,837753100084912186),(751,126453501583376),(752,80273610948675),(758,508963937866752048),(759,3219787),(760,2028448957264014187361744988487686),(761,3285347),(762,4612172460518827057181),(763,14942313105852063088706),(764,15052993570294320398402),(765,9187523510829667696793),(766,8043708243427744768027),(767,126458870366295),(768,80273610948709),(769,238048629874705),(770,3023183),(772,3481935),(773,264946674421302480245042307086),(775,15571148995),(776,3383639),(777,19260776508),(779,23287308348),(780,2842911),(782,3514715),(784,932341339932188702),(788,3023201),(789,1035908187906162790),(791,1089951383434608754),(792,1080944184179867760),(794,12322906976431257542726),(796,8855364996965891448886),(799,2974017),(800,32644945066125572801159182),(801,32342381650910976496189482),(804,13577366650333239771216),(805,702641815480746012),(807,37783101309053563100954672),(808,37783101309060161311834191),(809,16644980918),(813,5111783787106199801156788100366530),(814,8929206002163747922013),(815,1053922586415644778),(816,7674777889749484298379),(817,13577312604388730609711),(818,11585118278274758623261),(819,1026919683100868776),(820,508963937866752017),(821,175926223003677),(823,3416445),(824,4169450593402942357552),(825,309519165923766794971609792538),(827,3383659),(831,2312358119223893354409706884513798),(832,114363102478351),(837,2951834876848101343246),(843,810742502202146832),(850,37783101309056311880015901),(852,824246153117777944),(853,96218677297201),(858,9298280542513307254996),(860,616567286439196594336867369074),(862,9298212923638247186507),(865,133053189316775),(868,824246153117778035),(871,8634058125577939419334),(872,23689961520),(877,12765561280206010277917),(889,9298244509318241714380),(890,1945599024791339022),(897,9298140883638609731611),(908,136905372598441),(909,12885893184),(911,819735405792378934),(913,837749804301860922),(915,864771402066083904),(916,1292583126337929242),(917,104576695564619044209549341),(918,927840490828922958),(920,98967590600790),(922,981864992377716826),(924,1008886590141939808),(926,123617277192009961460531234),(927,64080595611984007657504902),(929,4612172457219889520669),(930,4908776455389768356583048317902865),(932,6863008500583537827867),(934,9187573055923462799573),(936,9298280542513911234761),(938,1135006073687965820),(939,133606837706953),(940,1044962121035997319),(943,37782510941183410327478320),(945,32342123274879160088256529),(946,1121523315976560841),(947,106397794988025603334725646),(948,4612122917624860860447),(949,563003285641371677),(950,27808651491859996669722653),(951,4612122915974116933661),(952,126456051949622),(954,37782510941179012280967216),(955,14020088505352482938909),(976,1008908579233275962),(1006,8855491084563197567006),(1008,10604142622),(1010,1022417731398590602),(1011,8486439136441965019275),(1013,86446239720610822038478870),(1028,9150512881256066572303),(1037,9150639005139001606187),(1043,136355683876942),(1070,16644522042),(1072,16108011632),(1073,8043618171438351753274),(1074,940910601039015841510602686524),(1086,1441248099435659329),(1087,1080969473349263407),(1088,12322934001327489499206),(1089,1026942225639678146),(1090,113813011112078),(1091,2031846),(1092,711654509138894875),(1093,10552375365460568563734),(1094,3383583),(1095,2629919),(1096,1121528814205984976),(1097,157784281153584),(1098,1288079525166702614),(1099,3547457),(1100,29058670640),(1101,19260776496),(1102,8264979067335235330075),(1103,3383599),(1105,136349106462736),(1106,136355548913776),(1107,136354878177310),(1108,3579064711049407315982),(1109,8855473062466563088465),(1110,8855148803293056737310),(1111,3579064711049407315990),(1112,24763703344),(1113,125906967773336),(1114,175929444278319),(1115,6973711527561804357718),(1116,8855301932278463569979),(1117,16644964464),(1118,932341891634380959),(1119,126456320155706),(1120,1585329197751664657),(1121,136352327458880),(1122,1288079525166702606),(1123,37782916774043986845720624),(1124,1982694),(1125,16644489303),(1126,2031798),(1127,11142315338119512449038),(1128,70730204160229230425260170),(1129,1441220604597854256),(1131,9298212975316300472413),(1132,173181470515259),(1133,37783101309046965024546833),(1134,7711671377345536802966),(1135,1121528814205984944),(1136,1044962122311065775),(1137,2398346971950243561486),(1138,80273610948694),(1139,117269494144196338226946082),(1140,3514721),(1141,2892097),(1142,176478126571600),(1143,16913318012),(1144,3579082725447916797974),(1145,3121473),(1146,3579082729848245289008),(1147,3383643),(1148,132503030833198),(1149,2842939),(1150,3416379),(1151,12987070839973862924305),(1152,1134987379708313724),(1153,67705712620638843091812430),(1154,8412728724089973891266),(1155,16913465468),(1156,16912924796),(1157,1040432131183337622),(1158,2892119),(1159,14315123807345938333762),(1160,16644292638),(1161,932341340804694166),(1162,136352328237120),(1163,136354475720800),(1164,16241918016),(1166,3383631),(1167,32342344757422828875407377),(1168,3416411),(1169,9298280537558256320614),(1170,1139547611231748312),(1171,119861331779735),(1172,2072806),(1173,95662813470735),(1174,126457260597382),(1175,1044962120432017583),(1176,1040432130981970062),(1177,1292601816894627888),(1178,1134992872366907451),(1179,8929061886975671803965),(1180,4611978784841981575194),(1181,15503745190),(1183,1040432130646196270),(1184,292760366138703886),(1185,842269899086766219),(1186,1982567),(1187,3481969),(1188,29319808829428677921341469),(1189,1135030266030686301),(1190,1080987070167130256),(1191,1040445877024571527),(1192,932332544376094859),(1193,175926222905361),(1194,292760367212576782),(1195,3023211),(1196,864788446912544912),(1198,1135037413930442924),(1199,1085463728604979342),(1200,2398346977999168159767),(1201,72846414644858892733243558),(1202,2028404384168011861222355525255174),(1203,132505110683697),(1204,2398346971951317467150),(1205,936862532081139847),(1206,8633913992245169733770),(1207,132506722107501),(1208,2398346977998698528794),(1209,34155364493402207491973145),(1210,175934544551984),(1211,3121467),(1212,1058466322848465038),(1213,1026919682966642856),(1214,3416427),(1215,708172432675303145588157923375),(1216,1085491220020134095),(1217,1080959577744744497),(1218,1080943079768596527),(1219,14020088508102268911676),(1220,13577366650333239574576),(1221,8486326530506415587462),(1222,7084252354570109820987),(1223,936862535503962271),(1224,8855301946026721869968),(1226,136352328163480),(1227,7084387452663326171179),(1228,1080969475564863632),(1229,175933739245628),(1230,113812541137055),(1231,1085491219147604166),(1232,119310837670022),(1233,3579064711052628934726),(1234,9150639005135377129515),(1235,1288077324264357913),(1237,2213875024314985824270),(1238,127007620407462),(1239,1292566082363932698),(1241,175930249584669),(1242,2951834876848101343249),(1243,13356005721448725102666),(1244,819754099772031030),(1245,3579064710499651502097),(1246,9298244509318174744777),(1247,9187568520434575310962),(1248,12765709902292852490266),(1249,114363102093451),(1250,3579082731499056414794),(1251,6369300612288459218998474782474287),(1252,3579078226249758760989),(1253,1085494518957400233),(1254,1135030811692597264),(1255,34156139369260889183813712),(1256,9298240005718076661856),(1257,563009333223759932),(1258,8929151952371149709393),(1259,8855491099955487432747),(1260,8301854575722788700294),(1261,292766963208503318),(1262,86447494243346119557873678),(1263,309514329630138468605683425297),(1264,114363102478471),(1265,175930249584699),(1267,1585329197751697487),(1268,7600896314764337471503),(1269,190771777732688),(1270,136904701657257),(1271,1288059732078313497),(1272,2031851),(1273,1121523315976364201),(1274,1085463729074946190),(1275,8560329705973794537666),(1276,1121530463808970968),(1277,936862535235461255),(1278,1116976276310319127),(1279,12765709898993713274909),(1280,1134990677303369817),(1281,16644685902),(1282,1053939631262097546),(1283,37783101309053562094321711),(1284,986402681496125579),(1285,127008761258150),(1286,932356186829086859),(1287,1585335794821431325),(1289,29058670652),(1290,23689961532),(1291,5111761502069282085085689812615227),(1293,119861331779730),(1294,75264524642109967430172866),(1295,8634085116382599127127),(1297,4746653365566657063391271668760710),(1298,616566986015765833424005963970),(1299,10883876259756947619846),(1300,70730204160228680669446282),(1301,842273746773524627),(1302,1139547611097555113),(1303,932341891634348177),(1304,94905289007702009469853725),(1305,1589821252104175642),(1306,3579082731498653745226),(1307,309519165923712745178675937294),(1308,69823878815969223959216296),(1309,190773656559675),(1310,616566985867709923647262564411),(1311,837768498281513018),(1312,2974049),(1313,9298244509318174679241),(1314,1585320400987488281),(1315,175930249584693),(1316,7158124910807975280774),(1317,72846045570359781437407376),(1318,67707557569739948162424879),(1319,72543814313632103021019278),(1320,11806479192865622056977),(1321,8486484144393913065499),(1322,100065759912075),(1323,1040445877024710791),(1324,126456722808896),(1325,927828394320977935),(1326,13577312602188029493265),(1327,7158178974346951868550),(1328,1884342),(1329,8855274911783164182555),(1330,14631223386),(1331,126458468417626),(1332,15033229408),(1333,7600923336362504347663),(1334,596757225045819665082477830289),(1335,12765583798204147130397),(1336,8412526042313250930856),(1337,8486186877131357364311),(1338,15237492540627860709402),(1339,864790096045736000),(1340,601696894284332867983982583872),(1341,9298244509318241452204),(1342,72844938756707060769087634),(1343,1040455772562309254),(1344,1094503917571063974),(1345,128655344132265),(1346,6862977020473640075402),(1347,1035911483689214039),(1348,16644276252),(1350,29319845686895725909254158),(1351,1058472370162229387),(1352,616568195236715337183682748610),(1353,2957607),(1354,127008760971369),(1355,8855419053355559501905),(1356,1040455770549117063),(1358,309517351981630540618521722909),(1359,8892141388779454971934),(1360,1585335794821455960),(1361,8892141388778314014750),(1362,16979836958),(1363,15436333086),(1364,8634058098081557733406),(1365,12765628834750780792858),(1366,133603548545088),(1367,32342160285471891861487630),(1368,309517351981630540618521763869),(1369,2072824),(1370,1058466322915647630),(1371,1013423729169260689),(1372,4746653366473757405117045034991750),(1373,8929233021562488823895),(1374,129203220398110),(1375,129203220455454),(1376,579425459663898580501503492230),(1377,15436562490),(1378,136904567423128),(1379,37782879822009044203593745),(1380,9298086833846011830353),(1381,32341680553021941620269073),(1382,837756402310529047),(1383,3579082724901046837265),(1384,4929100957977402469016370397888576),(1385,11843593371689775751199),(1386,16175112368),(1387,37783101309056312685486140),(1388,1013415479945461788),(1389,4611978785392475652122),(1390,1094475325906346131),(1391,13356005721448725102634),(1392,8486434613047034208390),(1393,58639654547857848767987850),(1394,8265069165717538734161),(1395,4624869764775942602002249773301894),(1396,3529448790201314456593888015032379),(1397,109412398870107956041179215),(1399,824246153319178382),(1400,1044962120432017454),(1401,13355924648408021327914),(1402,9298023757610624966720),(1403,15237492540077366697998),(1404,124806650757288),(1405,1026919682631073959),(1407,9150566931049000927325),(1408,711647911733485583),(1409,16242204859),(1410,86869069873182),(1411,136904432869548),(1412,8633760842366491402264),(1413,1288077326948753422),(1414,2031803),(1415,981870484633411611),(1416,6125797787819870336855373083172906),(1417,9298140900131283918875),(1418,8265123242997524987979),(1419,16644874295),(1420,9298212957725321977899),(1421,75264524642109965081100456),(1422,1925350),(1423,4169256911678044512270),(1424,15436529779),(1425,8633913996085943459883),(1426,1035926881885814886),(1427,1630414672786972714),(1428,13825368142),(1429,571983612963129057768741756954),(1430,1085495067438088337),(1431,1589814102325452822),(1432,12322780866295170981919),(1433,1441214007528095791),(1434,1621361843598065703),(1435,8265069139324829949967),(1436,1288072927291629590),(1437,292759816382890001),(1438,1982519),(1439,16711983320),(1440,1035937327380496551),(1441,100063209406518),(1442,68917073739274111866699970),(1445,411078048925814595148352666896638757109794),(1446,1040445877024596103),(1447,238046347968526),(1448,14020088509750529499165),(1449,133053457334386),(1450,9335142435085529882653),(1451,932341891634380939),(1452,1040455772562309263),(1453,1089958531535093776),(1455,623997044324487282614945054891),(1464,616567590700032066023480500418)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574811,get4 s2574811 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574811 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23fc4c48073106d 0x8ac121869f0e8a 0xaa41508505044a 0x172c43c806f108a) (w 0x251c00d8b3d0f26 0x21f42f588e90bd2 0xa8428289f510e2 0x132c59e87930552)) (q (w 0x1b0c35c401b8036 0x178c2eb82bd04ca 0x78c3d882d113c6 0x21e4042801b03b2) (w 0xaa415085050b96 0x37c2658b3d0f26 0x1c411781448037 0x1c00780f88057))) (q (q (w 0x2940a7865c80e7 0xe541cf80831022 0x2304239846f0d3e 0x2d4a041c06f108a) (w 0x211437589370ede 0x20a042c4cb00de 0x1dcc26580410da2 0x3dc31788c90036)) (q (w 0x1bc4128abb01ea 0x2cf43c9871301e2 0x23d45aa88788107 0x211437580850ede) (w 0x1bc4128abb0996 0x2cf43c9871301e2 0x97c21680a8810b 0x13dc4488211087a)))) (q (q (q (w 0x2cf43c9839513aa 0x132c173806f108a 0x11ca052c4ad0036 0x53c052812b8da2) (w 0x18bc2658845010a 0x209455d80f501ee 0x20c43880f100de 0x1e4c38980df1192)) (q (w 0xa5c2514085967a 0x1a7c1e583bf0652 0x214115823509ee 0x37c0418871095a) (w 0x1e4c38980f71192 0x6c3b984cb167a 0x204459784728107 0x211427b8b2d072a))) (q (q (w 0x36400d877300de 0xa8428240858106 0x12b4042825704b6 0x37c4648b3d0f26) (w 0x132a042c8250142 0x1dcc02080a58da2 0x2fc2f8412f8036 0xc8c1c840bf87ce)) (q (w 0x226430a41e79022 0x1dc05f81e7081a 0x5040a2806900f6 0x132c3a587f510a6) (w 0x1dcc06c852b0082 0xe941d4846f0036 0x20c050812f08e6 0x132c44d806f108a))))) (q (q (q (q (w 0x2fe00d87730082 0x2fc097c3950255 0x28404288710082 0x132c0378845104a) (w 0x1a7a042c01b0ee6 0x132c04180851676 0x20e00d877301b2 0x1bc42280a508e5)) (q (w 0x37c2568b2c810b 0x8d434f822b1192 0x286265801b0ee6 0x9f4082832f0071) (w 0x239c2c980ed05d6 0x1242b980050b12 0x50c05c8b0b0046 0x1fc59c83d10706))) (q (q (w 0x8d411880a11022 0x16b42cc891d010a 0x11cc3168623112e 0x2cf43a587f510a6) (w 0x1dcc265806f108a 0x1b4423740058036 0x10b44f985048047 0x224426b84df0542)) (q (w 0x84415089be8073 0x232406f8891067a 0x141ca8b3d0f26 0x27e2002c3ff0e26) (w 0x180c31640498a46 0xd9c239869f0143 0x37c01c8049072a 0x1e4c3fb88551192)))) (q (q (q (w 0x132c0378845167a 0xe61ff801b0ee6 0x29644882110679 0x18b444b895316b5) (w 0x1bac052839508e6 0xaa415085050ed6 0x1dcc265806f108a 0x2cf43c980050036)) (q (w 0x37c01c887907fe 0x168c43b40399192 0x211416e84530a86 0x2e646484cb00de) (w 0x1bac052812711b9 0x7341e380b90a0a 0x15742a9842d10f2 0x1446482a10fee))) (q (q (w 0x37c0418b3d0f26 0x20c5818a1c8107 0x232406f80390fee 0x2e626d88de8107) (w 0x128c0d9850504ae 0x1fdc50e89a1085a 0x37c2568b3d0f26 0x2cb412b8504817f)) (q (w 0x37c25680bf0406 0xcf40528958817f 0x2fc34f8235025e 0x37c150808307b2) (w 0x141ff80391192 0x1bc4228b3d0f26 0x6c3b984cb05ce 0x21c40208084800b)))))) (q (q (q (q (q (w 0xe600d8773000a 0x37407283ef0be1 0xaac3638103020a 0x87c10d8045104a) (w 0x1fd442981cb038a 0x10459e87930e96 0xe41d283a910ee 0x23a423785e70b2e)) (q (w 0x1443888b50bd6 0x2114265801b0ee6 0xb645a9408380de 0xea43a5808309b2) (w 0x1443884930072 0x21603788450996 0x18da05fc56516a5 0x21425581fb0b72))) (q (q (w 0x11bc05f84e90106 0x2cf445a85eb11d2 0x6c3b980410996 0x211424980390752) (w 0x22c4002887100de 0x6c3b980410996 0x132c268800510e2 0x21c400d87730082)) (q (w 0x13442654083800a 0x1dcc00288710082 0x164406840858036 0x41441280dd07de) (w 0x2d2c10d81c30206 0x153c2cb886b03ba 0xaac45a86c70bce 0x1d2c3fa8853010a)))) (q (q (q (w 0x1dcc0208b3d0f26 0xe41d283a90036 0x21c403788450926 0xb2c16682cf000a) (w 0x20c3d882d110f2 0x132c01188770996 0x211400d87730082 0xe6002887100de)) (q (w 0x76c43c875f0b05 0x104265806f108a 0x774435800510e2 0x19fa041c01b0ee6) (w 0x25a402180bd003e 0x20c16082bd053a 0x10459e874b0fea 0x132c59985e30bae))) (q (q (w 0x6c3b9800510e2 0x2f400f8a26810b 0xa744b485170086 0x63404182c1057a) (w 0x2cf43a587f5010a 0x178c2eb889f0082 0x1443884cb1666 0x34a021c01b0ee6)) (q (w 0x1ec42a98879088a 0x211401c88f50086 0x21c402084cb00de 0x124c00d8773000a) (w 0x502002c3ff067e 0x6e06d8101016e 0x27d2002c0051191 0x53c36b40398126))))) (q (q (q (q (w 0x10e22284328083 0x1be1488097030d 0x222041ca290725 0x113456c408585c2) (w 0x2a3205bc4450f82 0x6dc25240bd8742 0x346162814a817f 0xf4a069c3bb0149)) (q (w 0x18644f740db8162 0x3960b4868681bb 0x3b62568a2513f1 0x2b9a082c0e50dad) (w 0x2b82093c0110016 0x7c40fa8007012e 0x6ce256860e831b 0x12b40e1c60f13ed))) (q (q (w 0x27b4516842c8397 0x23120e6c4b9124a 0xe0a0edc1210e52 0x10fc3048475072a) (w 0xd2c0a18aaf0b52 0x10b4032880c83cf 0x227c2a9854f0f3e 0x9143b089530bc6)) (q (w 0xc7446f868d0456 0x1243dd872d09be 0x14940e684ad0c1e 0x1cfa032c9f90a36) (w 0x4400584dd0eca 0x2944488af9002a 0x124429280650ace 0x124256860f039a)))) (q (q (q (w 0x14c4592404993f2 0x73604a8a0880cb 0x1e8a024c0491251 0x4720b3c1671116) (w 0x3dc13a411d8922 0xcdc24e41f18012 0x8fc27541fb93ee 0x84620481408407)) (q (w 0x22da112c34b146d 0x12c427b422f85c2 0x208429d878e8463 0xb742268a0684af) (w 0xa462ac8b3c84e3 0x10da067c0cf0f06 0x17cc2e842bd888e 0xb6629980ce858b))) (q (q (w 0x17e2173c53b019d 0xaf2197c4110826 0x9f44b242bd822e 0x4040e3801d03fa) (w 0x51408182ef0036 0x94085803a8037 0x128c1c881cf0156 0x109c2598325068a)) (q (w 0x962c58930803b 0x208a00dc01b05d5 0x1134373403b8a66 0xa9438b40ab90de) (w 0x6540c982608217 0x20d409087ae838f 0x98611b821a83fb 0x9f659985810a21))))))) (q (q (q (q (q (q (w 0x253a152c0f30b8d 0x9143334337872a 0xd162998004867f 0x6a617688f30351) (w 0x1ef21e3c2371311 0x1f7427443d18a66 0x19a1e9c7110e2e 0x8240f9406786e2)) (q (w 0x7ac11441f38166 0x274433141eb812a 0x210a104c7c11086 0x8a40e443718836) (w 0xfbe2c7870687cf 0xffe1988ae51085 0x1a2a20dc2ab1589 0x2014420841f8696))) (q (q (w 0x120e222891e884f 0x21244028ab10dc5 0x252c3d2882b1082 0x44410889fe8923) (w 0x1f72108c8f7111a 0x19bc2b682110aaa 0x11341a285e30bca 0x108c13484f08947)) (q (w 0x27e42568707099a 0x143c25185a30ada 0x1bfc3868b5105ba 0x19bc38a86fb0e16) (w 0x14dc2f185e50422 0x40a211c44d0a5a 0x103c35880e3006e 0x133c3e589f90556)))) (q (q (q (w 0x19642d885550f92 0xa042878519061a 0x15ac100836907e2 0x113409d81390ada) (w 0x1f0c3db87250f9e 0x15643cc40378222 0x19b401b82d70207 0x1f1c10885950b36)) (q (w 0x108c4d9877b0df6 0x14dc29983450a76 0x120c3e040378a5a 0x159c13486870f76) (w 0x4e63dc87c506ce 0x11142ac82470f31 0x224409c85a70f82 0x4e626684cf0f96))) (q (q (w 0x18740a084090871 0xd1409c8aac8403 0x1f1c37d852d0f9e 0x15541a241398a6e) (w 0x19142d682008423 0x50a100c4c70c8e 0x3921b4c1210002 0x14cc29b836900e2)) (q (w 0xaa413140e58a76 0x2adc44286610776 0x164100834b0f76 0x25b411381d903ca) (w 0x14b43e787c91262 0x1f1c29d877b036e 0xb1413542018a6e 0xb0c56f82d30302))))) (q (q (q (q (w 0x14dc299853b0582 0xe5400e845a858b 0x8341078989027a 0xb140ec82230456) (w 0xa8400a80d30f96 0x242c06180c50552 0x25c39380b504e6 0x14b43e78345013a)) (q (w 0x1dec0db87b90f8a 0x30e29b87c70a76 0x10d41a58407070d 0x251c30480c30f76) (w 0x16a447e892112fa 0x80403481430b4a 0x1da43e080e50eb6 0x1f2421782bb0242))) (q (q (w 0x1bec09c82110206 0x30e01b83450dae 0xada062c2430391 0x67c18e874d084a) (w 0x2dc405240e58332 0xe8c1c241038342 0x6662f188b48273 0xd120cfc145111a)) (q (w 0x5a43d242018ab2 0x6c02284c4856f 0x16b42cc8677028a 0x11bc3168623112e) (w 0x1e6c39084450bba 0x19a2022c6af0f4e 0x5a422e8685072a 0x133c02287a5058b)))) (q (q (q (w 0x12cc25685490f5e 0xb4e3d4879d094e 0x2cec0e4850b1215 0x1143d281690d0a) (w 0x1de41558acd099e 0xd1423d87ad0a76 0x1be429687b308ee 0x14dc3d580370daa)) (q (w 0x6a18ec0c30402 0x47c44b85ad0b32 0x177423888f10c5a 0x40c1ca87a5088a) (w 0x1e6c390879d014a 0x2a1200dc6af0f4e 0x22d40a281c900d2 0x7221c2c8970b5a))) (q (q (w 0xfc61e389890d56 0x5a40348b1f0d09 0xd1c1f88395071e 0x13144db879f03b2) (w 0xe14323865715d6 0xc7402280730f4a 0x2b3400d87af099e 0x11dc37c80c30556)) (q (w 0x1ecc583847b0f5a 0x1eac01b86d50a5a 0x80429d87790a6e 0x11415b431d868a) (w 0x2cec3d78685099e 0x30c1558acd0036 0x11ec3d684770df2 0x1b5429687b3160e)))))) (q (q (q (q (q (w 0x6dc0e48345006e 0x1eac29d8779063a 0x28fa00dc5370402 0x1e740fd82a1014a) (w 0x4ba022c9cb095a 0x1d3421585dd046a 0x159c1d887a50d0a 0x28fc0528103077e)) (q (w 0x23840e480450542 0x1ea43ce84ad1396 0x4be2aa87ac808b 0x8dc15bc4450045) (w 0x1143d788e10392 0x14dc3d5852d0f66 0xc761a2853b0ef2 0x2b343428071033d))) (q (q (w 0xc743d2842902d2 0x1143d786f9081e 0x7241a2852d0f66 0x1de429b87ab11c2) (w 0x2a4422e43858a76 0x17ec2ee43f18a96 0xe141f887a5063a 0x1de43d4879d11c2)) (q (w 0x1ecc3b283450a76 0xc7629b87ab0a5a 0x15f41aa80b50e45 0x1ec03b894f071e) (w 0x1014197819f00d2 0x1eac3d3879b0e42 0x8dc011835f0a6e 0x177407f8a848047)))) (q (q (q (w 0x6dc3308a3f159a 0x8c0e482a10556 0x1ea437c879d0642 0x1d941a280450f5e) (w 0x1de429687b313e6 0x111429b87ab0a76 0xf942fb40238f4a 0xe541d283a90046)) (q (w 0x1e9422285dd139e 0x1143d787a70f36 0x14dc3d5852d0f66 0x129c1a2853b0ef2) (w 0xb4c0c08633058a 0x2b342aa87ad099e 0x1e7429982ab0a92 0x1143d787a90df2))) (q (q (w 0x14b43d98765068a 0x14dc3d588e1094e 0x1aba011c53b0ef2 0x1de43cf89730556) (w 0x72418e87b30df2 0x1eac02287af11c2 0x1de429687b30a6e 0x15da07fc3450a76)) (q (w 0xb163d7819f846e 0x722097c4cf025d 0x1ebc09782c50046 0x1eac07f84a7008a) (w 0x1de429687b30a6e 0x2a12011c3450a76 0x6dc53f80070b16 0x724097819e858b))))) (q (q (q (q (w 0x12d451f8023058a 0x1ebc15080ff094e 0x1b543d9801b008a 0x14ec10087790f56) (w 0xdc2968537068a 0x12842b5401b8186 0x1134066820713fe 0x14ec15d84690862)) (q (w 0x167429685370a66 0x1694337892111fa 0x1b040b58121134e 0x14dc3b4883f02de) (w 0x4841e089a68047 0xdc23481650d82 0x1da441f80230f8e 0x1fca011c5370e1a))) (q (q (w 0x7bc49840458366 0x27c4ce8ae3151e 0x13e003804e819b 0x3fe53881b109cd) (w 0x14dc2ed802310cd 0xe4c1b583908047 0x67e534883e825f 0x6c60df8b4113f5)) (q (w 0x52a0dfc0e31045 0x12e427b41ef8136 0x82e247820a840f 0x122162c31b0625) (w 0xed400e425584aa 0xe60f28038803b 0x2a72081c1b30205 0x6cc07642d3889a)))) (q (q (q (w 0xc4e15c84e281db 0x1f9c18ec38d0655 0x7ee30781fa8657 0x392093c1a5024d) (w 0x27c51140e58366 0xd7e24483e8834b 0x130a1b5c1b31439 0x224c0a14385888a)) (q (w 0xaa1f2c071046a 0x3944ae43e9846a 0x722072c8df067a 0x1be21f8c22b117a) (w 0x153442a44078c82 0x108e07186ba8813 0x1b02215c0750d39 0x15341a244318a6e))) (q (q (w 0x2c5409089b4886b 0x2ba250c37d1056 0x8c45f40af854e 0x128e0a78698854f) (w 0x1a4a255c5370c55 0x111435d44a18942 0x11cc23884171402 0x20ec17987b48963)) (q (w 0x12ce40a871710de 0x1a1c35187750d21 0x1dd437d44b58d0a 0x12e638286f90e2e) (w 0x201442084a10f49 0x3c05144a18e0e 0x1af441d44c38012 0x1c1c213882a8997)))))))) (q (q (q (q (q (q (q (w 0xfbc4da858c884f 0x1344519847089a3 0xcc425a44d18696 0x8fc33e43318d26) (w 0x12e425ac6fb0e22 0x135e59b87068973 0x203a26cc4451029 0x1ed226dc71100fe)) (q (w 0x137649a86d505ba 0x1efa26cc4d91005 0x92c19f44e395ea 0x1be0378228867f) (w 0x1352275c2d1118d 0xf0c23a44f78776 0xb140768a25003a 0xdda076c4ad0776))) (q (q (w 0x33a162c3fb1106 0x72201ac035015e 0xe7c3dd4377846e 0xe7c3d743c38f96) (w 0x81e12582068a0b 0x143e2b689770581 0xc4a288c0e71689 0x1b3228bc4f10ade)) (q (w 0x222436a4519806e 0x146e58787a30222 0x1eea291c5330069 0x2032292c6dd059e) (w 0xd1401a452b83ba 0x15b629687fa8acb 0x80a2b7c7490f09 0x53c35042038746)))) (q (q (q (w 0xcf435045738dda 0x724127852f0a72 0x134403f839507fe 0xdf433e81110b82) (w 0x1a0c21786930ac6 0x1564002442f815e 0x7e410c81de89a3 0x262401081150226)) (q (w 0x251c31a8aab098e 0x189c48e88f70cee 0xffc26789e70c46 0x114c1be86890d3a) (w 0x1d42010c34b0d26 0xa44342411389f6 0x1a0c1a58693057a 0x25bc13f4115815e))) (q (q (w 0x14bc25683950736 0x11c4276846f0a6a 0x23dc311866d0842 0xdf434a8689022a) (w 0x1a0c34984530ac6 0x2bda08ac0af0a72 0x279c15686230042 0x114c1be869d07fe)) (q (w 0x55c08a40218d26 0x1caa010c021085e 0x19f433c811101ba 0x1a0c010815f02de) (w 0x26cc3434021815e 0x45c555861f112e 0x1a8a010c021089a 0x2bc34382d10a9a))))) (q (q (q (q (w 0x3742ac868481bb 0x237c1ba833c81bb 0xb042eb84148223 0x14a43e74115859e) (w 0xef41dd887e83bf 0x155c2a684e283f3 0x6ec1b284a48433 0x155c1ae427f864e)) (q (w 0x9fc0148393025e 0x1f1c19381bb1502 0x1ef448c80af0a6e 0x10e213fc0af0e4e) (w 0x21fc4c442918242 0x3dc0f742ad8f96 0x7ce50281f283df 0x3262ac80c91191))) (q (q (w 0x278427a84e106b9 0x106c00542bd800e 0x6d400380c9150a 0x6d411381d3013a) (w 0x27821b2c2a1013a 0xa9c01a436d86da 0xdb61b9836c86eb 0x20fc3d582b310cd)) (q (w 0xd2429b87e91096 0x1d621b9c03510c2 0x10d401a439b895a 0x72220dc0c9082b) (w 0x1a404e89830102 0xc9c1d7812f169a 0xe4c034845e8103 0xc9c003808106ba)))) (q (q (q (w 0x206168883510d2 0x21d404087691085 0x2413f81fd0836 0x6ec1938a81000e) (w 0x3243d78035068a 0x20a040c39b106a 0x1c04087110136 0x6ec1938a810736)) (q (w 0x2060648035068a 0x106e2ab855f0ac9 0xd0e3ac839b0685 0x8dc3ac84a70bd9) (w 0x724003800904fe 0xcde19b842186ca 0x5144bf81dd1599 0x1a4045821d0382))) (q (q (w 0x178c446889f066e 0x10841ca8a57116a 0x2413f80c9046e 0xc9c0dd8a81000e) (w 0x106c15583650392 0x1b3a0e0c41b0102 0x20210ec47506da 0xe4c04e89830bda)) (q (w 0xe541de83af06ba 0x2a041a181c1043a 0x1d6425383270376 0x106c003800904fe) (w 0x32401a83450736 0x2042a682a68103 0x223c44a41bb806a 0x20446441c193c6)))))) (q (q (q (q (q (w 0x7ba0ddc1bb043b 0x2400381bb0266 0xd42ab83448267 0x4ce06481330377) (w 0x6ea153c02912d5 0xb442de43278192 0x1eac3f4874110ce 0xaf411585370692)) (q (w 0x13ec2a685550016 0xcc0f882a10552 0x204145809b0722 0x1c004827f0572) (w 0xd940e480c9006a 0xdd2019c3270266 0xaa40d882750a9a 0xd9406480090102))) (q (q (w 0xa9c01983270266 0x225c4a985de8067 0xcc1df80810c5a 0xd4003800904fe) (w 0x4cc1b281c90192 0x6c454384728363 0xcc1ca80810bfe 0x4cc15580c9006a)) (q (w 0x85c4c1812a8067 0x4ae04080331156 0x20401a82ab14e5 0x4ae064812b0363) (w 0x14dc4a285590069 0x2ad42ed412b8256 0x153443383731542 0x6c44748473072a)))) (q (q (q (w 0xd445a85370bd6 0xcc09980c910c2 0x874095808b0102 0x22e09983648067) (w 0x7240998033033d 0x2413f80810116 0x101c3874009800e 0x1a1c46087ca8067)) (q (w 0x1c2dd40818f82 0x4ae11b84668117 0xd5403084d500b5 0x1b7a030c0871386) (w 0x24c0e440878a66 0x4ce0cd89908127 0x66e07a80f70c95 0x67e45a88eb06a1))) (q (q (w 0x13cc122824b1371 0x9dc13d8569099a 0x232c1a0826b095a 0x17520d8c0350a66) (w 0xfb411f84e90a82 0x133c4c3856909fe 0x15ec2e981b10f22 0xafc035806d0176)) (q (w 0x175c33789470286 0x178c2f285e9111a 0xb441f281c90576 0xb44175877d0e3a) (w 0x502035c2d113b6 0xb44035861312c2 0x1b62ab800480d7 0x1ecc436881b04a5))))) (q (q (q (q (w 0x6c62aa80048177 0x120f8c8eb13c5 0xa2c173421d8a9a 0x2bec57c83b684a7) (w 0x22541478ada84d7 0x1a8a13ac2d10782 0x278c1778875047e 0x197c159872684ef)) (q (w 0x240431886010bc2 0xffc46d869284f7 0x8433d428f829e 0x29cc41f40218d22) (w 0xc406883d88573 0x6dc05f8a7f005a 0x62404c896c81a3 0xafe20b89c4857b))) (q (q (w 0x221a173c60514b9 0x257c52543279262 0x12b40fd4337844e 0xa0c4854341814a) (w 0xd162568b5e8687 0x12721b2c1b71455 0xdb619e84ad0716 0x12b419e81ff03f5)) (q (w 0x6dc51783288737 0x1ca1ecc1b9125e 0xfb6485829f853e 0x101e05782110f79) (w 0x2b42210c0af1231 0x2bc1118a9903ae 0x3bc4ca442f836e 0x3be05781f5032a)))) (q (q (q (w 0x1f420fac2e70271 0x155c3df42e78a9a 0x1ef42a687d10186 0x2bc3ad809f0842) (w 0x91414f80108187 0xa43e280a300a2 0x2bc53c429f815e 0xcfc285842e886b)) (q (w 0x75c14f890b0506 0x108421a80c30f8a 0x75e057875b036e 0x914008826f07d9) (w 0xb405181bd00a2 0x10d43e281d7125e 0x30c3ad81b70842 0x255c32441d7815e))) (q (q (w 0x24bc25382e715be 0x1c9c54c802d08ee 0x6dc111805103b2 0x108420387c90eb6) (w 0x1ef2016c0af0f96 0x7d432b85ad1616 0x1f2c37d84a714ba 0x262417341f58d0e)) (q (w 0xc8c09c891d0c9a 0x1f2411581f5125e 0x6dc2108435080e 0x75c3e583a30eb6) (w 0x2bc34380c30f76 0x108421a84c3005a 0x1f2c1d1875b036e 0x1a1c06187bb03ae))))))) (q (q (q (q (q (q (w 0x8144cc402d815e 0x6dc01682271262 0x1f3a061c0af0eb6 0x75e53b82a10e36) (w 0x24c410280c30496 0x1d6c0db802d044e 0x2bc38d402d815e 0x2bc1508a768187)) (q (w 0x81406187cf03a6 0xb403482271262 0xb6057875b036e 0x1d6c121824903ad) (w 0x3ba061c02d015e 0x2d3c32340ef8ab2 0x1f2c3e884cf098a 0xa8410588df0a9a))) (q (q (w 0x1a40ec87c901de 0x36420384350df6 0x9cc53f84771216 0x88c02884210e4e) (w 0x6dc11380910f72 0x1d6c01680c30372 0xaa4461402d815e 0xb605787bd005a)) (q (w 0x60008121028d 0x1b5a061c28d05c9 0x21fc46740ef822e 0x13d444b899a828f) (w 0x45c21b84cd0c3e 0x6e6168844d0e86 0x75e127898f02e5 0x120fac2511659)))) (q (q (q (w 0xeec1c742059502 0xc044cf87d48417 0x57c37b424f85fe 0x29428f826a84df) (w 0xa7e50b87988507 0xb02173c8db10d9 0x10ac407430185a2 0xfb62868004867f)) (q (w 0x10b2203c47b0009 0x142c002442189f6 0x10b628480048857 0x121edc3db0009) (w 0x13ec1f043dd87ba 0xf8e27d83e287c3 0x12217c4fb0ac1 0x9cc00244358a3a))) (q (q (w 0x10de27d86b484e7 0x1222fc74d0009 0x1d5c00244678b4e 0x37e27d80de88f7) (w 0x8b224ec4fb1191 0x13ec413422d89f6 0x131629080048987 0x12266c4fb0ca5)) (q (w 0x39400244e1924a 0x40e081800481cb 0x1206ec0dd0009 0x13ec06842198432) (w 0x138e56e800481a3 0x1eba002c2830009 0x77413042839172 0x13b63d188351066))))) (q (q (q (q (w 0x45c22682d704cd 0x924121801084cf 0x35606a813c8487 0x1f243dd82d30dad) (w 0xb5e29d803485a7 0x3ae06c890b01d5 0x1bb2279c5530829 0x72227ac84714de)) (q (w 0x2bc0db87bf09da 0x83417244ed834e 0xb9603a860a841b 0x48427dc06d0f09) (w 0x142610e879689ff 0x5ac3bd84ff00d6 0x1a0c16c81530dee 0x1de40d8878f02d2))) (q (q (w 0x13fe16c84d105b2 0x1efa285c1e516ad 0x45c41c40ef81de 0x8dc27e450d8dda) (w 0x12340e144fd9666 0x2bc16c41c38632 0x7b60f684208633 0x14763d789c90dd1)) (q (w 0x9aa0e1c48b0385 0x92c12289f90512 0x92e0a78086848b 0xaa41508b071471) (w 0xd940c241c38386 0x32449881eb078a 0xb6404f899d036e 0x29fc2ae8420830b)))) (q (q (q (w 0xb620f5c099030a 0x44a0f5c1eb036e 0x342089c1cb06d6 0x7ac16c81b703da) (w 0x1f42068c1c9030a 0x1cc20c2c4dd131a 0x67426881cb8a66 0x72a0f5c1a10346)) (q (w 0x72e0ce81a30342 0x7b647b866f04cd 0x8d427c83cd0d2d 0x6840ce81a30456) (w 0x8dc428848f091a 0xb442de884e8513 0x13443aa81b10f52 0xa2439885330812))) (q (q (w 0x122c24988e10392 0x29dc3f1873b091a 0x68c0d0819d0516 0x2c9429b881c8513) (w 0x6840ce81a30512 0x22cc2148b3e8513 0xa26144878b162e 0x14d43c588e100c9)) (q (w 0x6840ce848d0916 0x8ac15b40658346 0x213421b88df081e 0xc7c294853110b2) (w 0x20f453b848f091a 0x6840ce87550512 0x13442af882f0346 0x103c59f8278856f)))))) (q (q (q (q (q (w 0x234c2f588e908e6 0x13c456a83950456 0x20f453b848f091a 0x6840ce87550512) (w 0x9e615b87a90346 0x9e613c81cb0439 0x278a0e5c1cb0361 0x261c15bc675112e)) (q (w 0x20f4036882f088a 0xb4413c88510512 0x67453b84f30eaa 0x213c3d481a10346) (w 0x2072032c0650396 0x2ba218fc78b0a76 0x1d540e5884f00ca 0x1f8c24087a909e6))) (q (q (w 0x6840d1819d14ee 0x9e44288289107a 0x2bc18f406583d6 0x157c1f1406580ca) (w 0x24488419d89a2 0x24420d0c0c701f2 0x1ca20d0c1a10556 0x1a143f581a38242)) (q (w 0x68c44a41cb8d22 0x221a0d1c7bf0f32 0x7ae06380f90012 0x7ac07984ab0549) (w 0xf6c19040f3818e 0xa9c0978421135a 0xa4252830312f2 0x814468412f80ca)))) (q (q (q (w 0x4bc1ef83e30636 0x3cc25281890052 0x8a2079c47f018e 0x3cc0298059052e) (w 0x1b840ee854480a7 0x10e43df88330f46 0x146c2d288fd1242 0x9740d141eb82ce)) (q (w 0x4f40b082c90396 0x15c02981c903d6 0x3641a3835b009a 0x68403980af07aa) (w 0x6741ef83f907ea 0x1a12029c0c701e6 0x7243cc85011676 0x43df4057941a))) (q (q (w 0x1c40ee83e90a6e 0x87443740018392 0x72400087c914a2 0x644685e3141a) (w 0x77409080dd0581 0x23f4000869b0d22 0x2bc14587eb0b4a 0x15c50681c9006a)) (q (w 0x60d88161015e 0x14b410e82ab138d 0x169447e8a0d0392 0x14c00081b102ce) (w 0x1cc1f1819d006a 0x3640d080f3018e 0x67401a853300da 0x41c07c4001818e))))) (q (q (q (q (w 0x606380010062 0x14e0c284dd0f31 0xbc097800114c1 0x406380fd0062) (w 0x3761028a6080af 0xbc003839306ba 0x407e80290062 0x15c1ef831b07c6)) (q (w 0x6c44684001818e 0xebc0ac814914aa 0xc0c48283db0002 0x56407d803100ca) (w 0xf8a003c001018e 0xb6400340578ab6 0x3ce06389d8800f 0x40798a5714c1))) (q (q (w 0x10ec1fa4007800e 0x1b2079c0c708ea 0x286c1f980f987c2 0x24e2079c0c701e6) (w 0x2174483881b0a1a 0x3f61f1821d0a5a 0x3f20acc53307b5 0x54c0ac83e309a2)) (q (w 0x31c0ce803481fb 0x248c5188834830b 0x8741ed85d70f5e 0x1ba429985e3033a) (w 0x129c2f682ef10d2 0x3f425d854b0926 0x7241f9815307ee 0x15e02b81b081fb)))) (q (q (q (w 0x14c3e880b70c9d 0x54c1f187bf043a 0x6740ac87cb0f92 0x2bc0e481f901fa) (w 0x24141dd83b5072a 0x63205bc0650606 0x3f6113850b036e 0x15d402c84bb064d)) (q (w 0xc0c52483f307ee 0x7944cc822682b3 0x29240ac8931036e 0x5240c28057016e) (w 0xed41de89050776 0x1c05780f701e6 0x19400080c70606 0x27c07e88bc800f))) (q (q (w 0x3ce07c83de816f 0xc5c18d80db0cc1 0x3340ce80b701e6 0x31c181809f1492) (w 0x36e00080f7000e 0x251c47484b10411 0x20d207cc5e90bd6 0x2ccc52683710a3a)) (q (w 0x1a943e840fd85da 0x1f043e487cb0f32 0x14b42a589c682b3 0x178c07c85d7094e) (w 0x3f40ac86d681f3 0xf6c10e805301f2 0xe540e4818507aa 0xfdc1f980c7033a))))))))) (q (q (q (q (q (q (q (q (w 0x1c0a783030766 0x36c00080f1015e 0x15c0c2853300ca 0x25340794057818e) (w 0x15e00380c700ae 0x129c29b849f0c55 0x1ce431884170256 0x11fc35487e504fe)) (q (w 0x407b8007018e 0x3e606d81c9030a 0x3f6239890d0819 0x1acc35f82b30d61) (w 0x105c20e85dd1402 0x25d4040415986e2 0x252c0a7813d10fe 0x184444b862308de))) (q (q (w 0x8740ac840d0c2a 0xf7c1fa804d07f2 0x270c1c7832307c6 0xf5406c8391039a) (w 0x61407880af000e 0x31c0ce80950392 0x36c0008057087a 0x131c31f88d28103)) (q (w 0xd1c10e89d11092 0x2540e6838f07c6 0x210c05787c1046e 0x31c0ce87a503ba) (w 0x20442080db0392 0x1c0008057087a 0x2cc0a780668103 0x23c1c8838f004e)))) (q (q (q (w 0x71c07c83ad0032 0x1ce40ca81930c62 0xc0c06d80570102 0x3c40578007018e) (w 0x66a013c00101ee 0x40400c8137029e 0x188c23782eb12a6 0x185430888970b32)) (q (w 0xf5406c8323081a 0x61420b82210392 0x407b86a904fe 0x12942554057818e) (w 0x11fc3f2818500ae 0x15e063800101ee 0x149c20b89f90861 0x159c23983f307ee))) (q (q (w 0x19e0328303072a 0x149c2ee846b1479 0x10342588a010656 0xf7c191821d062e) (w 0x19c0e6839107c6 0x178c2f5861111d2 0xbbc0ce809507aa 0x27e434c4067846a)) (q (w 0xfcc1fb853703ee 0x19418183bf0ace 0x252c0a7858c8103 0x1034308862308de) (w 0xfdc19589f90832 0xf7c191821d062e 0x7341c8892707c6 0x31c1ea80d90102))))) (q (q (q (q (w 0x9c0c280f1000e 0x2060008057012a 0x2ce49782a1110d 0x24b407e89f90a4d) (w 0xe5427780b30646 0xc5c1f983f70cc2 0xe405b812701e6 0x19c0e480cd037a)) (q (w 0x3c400383d501b2 0x254013818501ee 0x31c0008057033a 0xafa01cc0650102) (w 0xf8c3df821d15ea 0x2bc1ea834706b2 0x20619180fc80cf 0x19c1c78393072a))) (q (q (w 0x25401c86b1082e 0x31c1ea80d900ae 0x61400080f1015e 0x8ac06680b68073) (w 0x225c4a982ef0392 0x27e420c840d0c2a 0x159c34983f307ee 0x3641c78575077e)) (q (w 0x9c0c283d50606 0x2bc3e0837d1206 0xe439c819d01e2 0x31c000800701ee) (w 0x27e42d5405780ca 0xf7c18b83f70656 0x9c1c48359124e 0x3dc06380390e72)))) (q (q (q (w 0xc8c02b80070002 0x16ac4fc85fe80af 0xe442b383f307ee 0x9c01c890300ae) (w 0xc0c1be80f7030a 0x1940038001018e 0xf8c01880dc804f 0xd5c01380c701f6)) (q (w 0x1e5201cc35b08fe 0x18a447f40578546 0x4bc51440679312 0x26c017802714c2) (w 0x295401c80310002 0x41c01380c701f6 0x9c16c806c805f 0xe3c1ca84588073))) (q (q (w 0x1c7c22284cf012a 0x8743c387910f2e 0x299429d825713f2 0xfdc49681b11196) (w 0x33c1f183df062e 0x1c00080c70062 0xe4493802f004e 0x1c0a48392800f)) (q (w 0x19a000c001005e 0x11f41f64007875a 0x19419040278362 0xc603281d0805f) (w 0x5201cc06504d1 0x194008401580ca 0x2e032800a8023 0x2892033c0650cb5)))))) (q (q (q (q (q (w 0x19422e409b80ca 0x2de03285668167 0x134a063c06504d9 0x1941a940db80ca) (w 0x3ce0328a6c81bb 0x116a07cc06508ad 0x1941b340fb80ca 0x41e032897a81fb)) (q (w 0x3fa093c0650765 0x19457d40ff80ca 0x4de0328510825f 0x3b20a4c0650589) (w 0x19413540ed80ca 0x16032800482b3 0x9120c2c0650485 0x12d4176406580ca))) (q (q (w 0xefc0bb418d8df6 0xbec17c82908327 0xbec17c8042832b 0x66e10e87fc8087) (w 0x1fb20cec15d0d11 0x54c36c41a18362 0x1bf40e3c1170347 0x1f5a0e5c1950872)) (q (w 0xe8c0ce41cd8a76 0x1f5a0cec6090702 0x14b43eb41d18a6e 0x10c22289ea83d7) (w 0x1408183950fbe 0x138415487fd02b2 0x7343be84ad0542 0x28d20fcc06d0fb6)))) (q (q (q (w 0x66a102c2fb05f2 0x1b43ed8205088a 0xbe417b8380840b 0x68e0d186fc8413) (w 0x82430389210395 0xeec3e984d10f36 0xbec17c82050fbe 0x72e1ca806d0fb6)) (q (w 0xb44036824d0fb5 0x7343be80af0f6e 0x3ec0dc86d8840b 0x8143ef8475137a) (w 0x1e6c0d8821d0ffa 0x1edc17a82f909a2 0x1f6c0e6877d015e 0x72c0fc87f900da))) (q (q (w 0x1bf40ca879a81f7 0x1b6430e815309a2 0x111422686450fbe 0xbf417c86430992) (w 0x1b43ed87fd05f6 0x1d740ee81b10fda 0x13443cd81b10fda 0x6540d187de8397)) (q (w 0x23dc337804304ce 0xba42f185e50bae 0x72c0db89630456 0x1edc268879b05a2) (w 0x1ff40e6877d015e 0x6c43f6806d0fb6 0x10c222846c8347 0x1f7c23380388397))))) (q (q (q (q (w 0xe540f587f90396 0x1f6c17a87fd0346 0x87407d840f00da 0x68e0e887e881f7) (w 0x105c4d140fb81f6 0xbe417b87df073e 0x72e35980fb0fe2 0x138c03481db0df9)) (q (w 0xbe40e8c5e112da 0x1e6c03687db05f6 0x7343be800909a2 0x24c40f2801083b7) (w 0x27cc15081db012e 0x76e0e6877d036e 0x25c49881e5160d 0x7343be85370fd2))) (q (q (w 0x6dc0d881db03a2 0x1b43ed82fb05f2 0x1df400484d10f36 0x1f5c29b87e9039a) (w 0x13a4267819a83a3 0x1734326821b0006 0x77426486470cee 0xc1c18482fd05f2)) (q (w 0x8dc268879b0616 0x7343be80af0f6e 0x1d740d080fb0fe2 0x14b43fc853703a2) (w 0xc020d0c7d30fae 0x87449887fd03b2 0x161409080af0f6e 0x1824598875d0c3e)))) (q (q (q (w 0x1b43ed81950c36 0xbdc0d084d10f36 0x68c0e6877d05f2 0x1f5c0a681ca8347) (w 0x181c4908a6f0db2 0xbe417b87df1102 0x1f6c268879b05f6 0x3ec3f881a100da)) (q (w 0x1f6a0e5c1a30dfa 0x13443cd806d038e 0x7360e581a30dfa 0x73421c819d0c35) (w 0xbdc0d186fd0396 0x1b43ed82fb05f2 0x3ee07d87f10342 0x1bf417d81c70871))) (q (q (w 0xe1c3038921032a 0xbdc0d080fb00d2 0x1e6c03687db05f2 0x10c0cd419589a2) (w 0x181c49081950fbe 0x68407d8069070e 0xbe417b806d0fb6 0x10c29987d68087)) (q (w 0x1e408f81428087 0x3ee10e87d080f3 0xd208fc445159d 0x66e3e381958a6e) (w 0x12fc0ee82d301f5 0x226c0a1419d86fa 0xac44d781668287 0x26bc0a041678576))))))) (q (q (q (q (q (q (w 0x68e45684b88343 0x21d20d0c1210341 0x19dc57941c7843a 0x73615c881e8397) (w 0x1d9a0e8c52d0069 0x242c0e441db8c1a 0x7e601d806c83d7 0x8163c8853b1045)) (q (w 0x82610282ab1175 0x278a10dc1b709c5 0x1d7a110c44511da 0x54c4c1884306e2) (w 0x8240fc8835029e 0x21a2104c0af0f96 0x175c33781b104ce 0x16bc2f185e50c3a))) (q (q (w 0xb4410486e90cd6 0x14cc10e821b10ea 0x7e441a80af0f96 0x208c1bd88611046) (w 0x82410087ae8413 0x6fc4ed42019046 0x80438882d1037f 0x13443d781fd038e)) (q (w 0x1b14100871103f2 0xec0b587cb02ca 0x82601d821c838f 0x5bc104803710e9) (w 0x71c37488351046 0x812104c1f90402 0xa0c0df4205815e 0x1b1410287cb09a2)))) (q (q (q (w 0x1c440e3859f0412 0x6fe01d81f90402 0x243a0e3c0430af9 0x10c2fc41f98086) (w 0x826021830e840b 0x46a121c0430619 0x10c2de411b8086 0x95e02182b2848b)) (q (w 0x4620adc04302b5 0x10c19741198086 0x9760d888688087 0xd2134c0970c61) (w 0x8bc01a426b8576 0x9b609f851a845f 0x9aa0cbc0af032d 0x281c3d640238046))) (q (q (w 0x9ae3cc87af0f6a 0x1c3c34d83e50f91 0x9fe057899884f3 0x1b2144c49d00d9) (w 0x49402942919642 0x14c40d842a38262 0x1be423186ae854b 0x1f7401942a78f3e)) (q (w 0x265c3e440339552 0xae629988e48567 0x8c215dc1950c55 0x4843cc423184b6) (w 0xe8c305425b8f7e 0xb164b681c8857f 0x89c11481d3020d 0x89e0ce87c883a7))))) (q (q (q (q (w 0x9a046c08d0391 0x2440e44229886a 0xb4e26b84268123 0x2a820f1c1e30391) (w 0x1da400d42e983e2 0x81c0e442f5827e 0xbde44e882a840f 0x212217cc4610979)) (q (w 0x7d217dc2f71272 0x235c12341f5895a 0x2c53f42fd9066 0x101420585868017) (w 0x6dc1a181d28603 0xb4412689168607 0x93648a87950b6a 0xc1e3d2857f0f59))) (q (q (w 0xb440e080d91655 0xc260e481c18242 0x5fa185c16d13f9 0x150a0bfc38d077e) (w 0x241a186c81509b2 0xc3e10b802d0382 0x1da40d0830b0b55 0x1d8c0fb890705a2)) (q (w 0x7241dc88c303ba 0x6c442e8035061e 0x63c46680df1566 0x22341f583028343) (w 0xbbc0a185e300d2 0x10c29e430b8242 0xbac165834d0476 0x22bc44684430bc6)))) (q (q (q (w 0xa2c249889511e2 0x722187c39f0242 0x87440a43178606 0xc7e4e680528637) (w 0xc0e03480d90605 0x4ae1d484a90255 0xc86242848709d1 0x1f2204ec09d04d1)) (q (w 0x114423842698362 0xbe40e44323872e 0x2fe05f81c885f3 0xc9e498805912d9) (w 0x68606f806d0341 0x1d1a074c0e90289 0x1b9a197c17b04c2 0x111c3b6434382d2))) (q (q (w 0x22e04581c886a7 0x15a20d0c1a1110d 0x26ea1abc489090e 0x212440a86a31626) (w 0xcf4032895886b3 0x12b40fd834106d6 0x14c47a849080cb 0x1c6400243419296)) (q (w 0xabc15a8158800b 0x68409f80a502ee 0x27e421681fa82ef 0x6842918177095a) (w 0x1e7c24187ac83f7 0x8ac46986850f46 0xbc3168111112e 0x103c521835908e6)))))) (q (q (q (q (q (w 0xe541b084a103f6 0x6cc09f821d02ee 0x5de0d085230362 0x4340a182530791) (w 0x145c1bc8341027a 0xa84142821d050e 0x9440ac840f0392 0xcf411880050456)) (q (w 0x6c4256813f014a 0x7ee0bb81a10a46 0x252c02985a30921 0x22bc17a84228463) (w 0x8c409e810d05a6 0xf6410a81c90966 0x237c53d82130516 0xd410e80b101ca))) (q (q (w 0xfec21283fd081e 0xe5407e83cb08be 0x148c0d8817703f6 0x68409f84ad0366) (w 0x2b4c17540e58926 0x20ac42482d10382 0xbba07ec7a5100a 0xc0c4544177847a)) (q (w 0x1da401a41fb915e 0x856282879e8427 0x7040e482f304b9 0xa2c249880f10ea) (w 0x95c0d8880c847b 0x201c40a81c10392 0x2a5c10a823d073e 0x15e428a81c884a3)))) (q (q (q (w 0x1eb411d8b11080e 0x2bac52382db03c2 0x16b433b82eb00f2 0x188c0c088970b9a) (w 0x11c42e185bf0c5a 0x111400d85b30a7a 0x1c843da879f0f5e 0x68429f813f0f4e)) (q (w 0x1dd203cc28b0926 0x24aa0c0c1c106ee 0xd4202830103f6 0x205442d8753061e) (w 0x1e411e81210302 0x11a03cc1a10a7e 0x82419683350c92 0x4640a040478bde))) (q (q (w 0x104c202807d03f2 0x113c02385b303b6 0x23a423984710646 0x225c446891d128e) (w 0xbac2f185e90bd6 0x200c41d883505a2 0x1e43d18733105a 0x14fc14580fd04a2)) (q (w 0x394291821d0926 0x28ec4e040478342 0x21d41e088c506fe 0x219203cc121073e) (w 0x205416881b1056e 0x2a5c10a807909b2 0x6440b182ea80f3 0x3f6523811b0c76))))) (q (q (q (q (w 0xc1a03ec07d01d1 0x5dc03e80fd0362 0x225c2d688f7128e 0x11c431686230c4e) (w 0x1e7c3d78779088a 0x124c3d387210f6a 0x1f4110890880fb 0x299410e80790a7e)) (q (w 0x11c0d080e50a46 0x212413a878680f3 0x1e43d2882b05ee 0x11e291821d008e) (w 0x127410e813f06e9 0x65441f4047808e 0x1f60dd804680f3 0x1422023c06d008d))) (q (q (w 0x5bc3c380e58ed2 0xd407081bb0f0a 0x2bc3bc8523027e 0xd4072877881d3) (w 0x1422072c0af0f0a 0x6c4369878f04ce 0x19bc072878702d6 0x22542d288fd1242)) (q (w 0x1de429181bb0f0a 0x39616b80e9015e 0xc1418882ff0061 0x69c25381aa8063) (w 0x3a610f8a5d0272 0x1a14003c239000d 0x114c3bb40fd8f46 0x27c19b4119899e)))) (q (q (q (w 0x2aac42f411b8392 0x20ca09fc83114a6 0x50643786e70cca 0x4dc23a84b70625) (w 0x722073c3bb01ce 0x2640e44137836a 0x58e11181c88133 0x7220b5c21704bd)) (q (w 0x25c0e4416f836e 0x27e04f81c8812f 0x7220bbc2490391 0x85c4ac418183ca) (w 0x6d623c81c88357 0x7220dbc2171315 0x2a7c0e441c1933a 0x78653e81c883b7))) (q (q (w 0x7220f2ca830391 0x1440e441f9956e 0x7ee31081c880a3 0x722104c9130391) (w 0x23840e441a5834a 0x87e10b8b1a842b 0x7220dec1bd0391 0x940e440f381e6)) (q (w 0x88e10b8a04804b 0x72207fc0ff0391 0x250c0e440cd819a 0x1be03781c88473) (w 0x72205dc2170175 0x85c0f9423b857a 0x8f61b281c883e7 0x7220ebc1d70391)))))))) (q (q (q (q (q (q (w 0x6140e440eb81d6 0x92628581c8830b 0x72202ac0550391 0x86c0e4425189ce) (w 0x7d60fa81c88437 0x5fa0e9c1d30391 0x2740e4417f842e 0x85e19381c8813b)) (q (w 0x2a0e4c30b0391 0x148c0d8400b95f2 0x94c057878f04bb 0x33e20b80ce84bf) (w 0x188c312858503d9 0x1e140678a0f0c5a 0x1de420a87970376 0x1ab40a886d30f0e))) (q (q (w 0x94c07286f702ae 0x19ca067c25f015e 0x9ba0a8c117089a 0x2bc07280cf04a6) (w 0x3960ec83f0819f 0x26120abc14f00a5 0x67c3cf41ed82ba 0x68c383425f8f5e)) (q (w 0x111451e41a3819e 0x1c5c168818c84df 0x5f60be832e831b 0x1f2c34383ad0559) (w 0xe8c260838284eb 0x80e02e820300ea 0xa1e56b806d07dd 0x1ba2156c5e304ed)))) (q (q (q (w 0x1a8a157c98502d2 0x82215ac86f0406 0xba15bc09f00aa 0x73c10f42bd864a) (w 0x62a0e7c4ad093e 0x54c0ce418b91f2 0x12c4212845e843f 0x13940228395016e)) (q (w 0x6240c183b6808b 0x33c0d088a68313 0x68455f871485a7 0x33418b42d7819e) (w 0x221c16b809f119a 0x108417c84cc819b 0x2442066c887019a 0x1e1216bc0cf0342))) (q (q (w 0xb6e10e806d049a 0x94c06780cd0ef2 0x2c409981d285e7 0x24fc162824109aa) (w 0xb5c04f82f302de 0x33c44380cd0362 0xbce20d842e819b 0xdd207fc24901fd)) (q (w 0x92624e821d00da 0x240439c81710031 0x244034809d0e6a 0x11144e94019812e) (w 0x2d0c3cb82d1099e 0x1e1c0368785043a 0x33c3bd87790f22 0x5c624e809d84a6))))) (q (q (q (q (w 0x5e421a84650b89 0x40788299004e 0x824106818507ce 0x3fc02c804d06aa) (w 0x15d40d2800f009e 0x87420d81b10542 0x92404f81710012 0x3e06680cf093a)) (q (w 0x60426a80b104fd 0x5bc49f82c50482 0x136291809c804f 0x33c3da801b0f45) (w 0x27615580728037 0x6c40b8c317058a 0x148c007804d02de 0x22341564185819a))) (q (q (w 0x9cc0f580d9028a 0x1a404881a30032 0xb4004801b030a 0x148c10e806d006a) (w 0x66007804d019a 0x5e406b820d0279 0x2c44a68133149e 0xb1410b84d50096)) (q (w 0x86c02a83e70482 0x6c400c809f0556 0x148c026816f043a 0x3e06780cd001e) (w 0x7e200cc2a50f19 0x299c3a18683068e 0x1e5c267806b0522 0x13fc369810f043a)))) (q (q (q (w 0x1de43c8878f1642 0x3c58e80cf0ef6 0x133c275404d84a6 0x1a0c3cb844d047e) (w 0x1b40ae821d0f0a 0x1b4c590804d0dee 0x1de43c884ff0f1e 0x3c12980cf0ef6)) (q (w 0x2b04041404d963a 0x82414b83e68107 0x15d40d2804f00b2 0x22c124809f0836) (w 0x6c2026cb1d009a 0x3e423a40b185b2 0x1e140fc83bd01ba 0x1e5c03580370d06))) (q (q (w 0x7401a8523043a 0x13437b81a1021e 0x3c27f86d30efe 0x1e3c3bc80cf0ef6) (w 0x13aa035c2530162 0x45c226850f01ca 0x1b43cb8785099e 0x1e3c0358523043a)) (q (w 0x13fc36982cf0162 0x33c3bd87790f22 0x108a035c00f04a6 0xbe2066c145118a) (w 0x24412040d78842 0xb44178822b096a 0x35c10e87170fba 0x68438a86f90e22)))))) (q (q (q (q (q (w 0x1ac016816f019e 0x5ca06bc25d009a 0xe2c15585490166 0x9c05f82150122) (w 0x5bc49d80cf0842 0x35c00e806b04ba 0x5c2013c04d001e 0x8fc0e440dd82de)) (q (w 0xb443a883b0d46 0x8fc07588e281cb 0x20d439a869104e6 0xb4072830905a2) (w 0x103c140810081cb 0x15a405982430d4e 0x1b3422482ab01b2 0x165c1ca83a70756))) (q (q (w 0xb4427581eb0cde 0x17942f388db006e 0x1c1438b84cf04e6 0x7ec0c6867d096a) (w 0x25c072870f0e22 0x6c06e80690122 0xd4013806d043a 0x33c06b853f003a)) (q (w 0x5bc49d802d001e 0x1ac12e808b009a 0x7e40f28262803b 0xb1412082170302) (w 0x97400e809f07ce 0x3c067806b02de 0x9bc27d400f809a 0x1054013c797003b)))) (q (q (q (w 0x29843bc877b001e 0x94c37b81a10a46 0x10a40eb404d819e 0x7fc10e800506de) (w 0x1343c383bb09fe 0x1bdc0d082e303ea 0x94c00784e5019e 0x148c53084930162)) (q (w 0x1de4067824c809b 0xd1c0dc406b84a6 0xeec27f820b0da6 0x1e1c137806a8123) (w 0x8743c287970122 0x148c026809f00da 0x33c3bd877914c2 0x3fa026c00f04a6))) (q (q (w 0x3c0de801111f2 0x2461ee822880d7 0x2dc0c582070029 0xa8400b82730122) (w 0x540118722802b 0x6c403682a100d6 0x127410e82d30012 0xba00ac04d001e)) (q (w 0xd5423d8001098a 0x1ac02785750412 0x22c23e841b0106 0x70404f800f0362) (w 0x6026849d002a 0x56421088f90171 0x37c15082a9076e 0x134000816f001e))))) (q (q (w 0x23a423785aa802b 0xbbc06a85eb087e 0x2dc14285270236 0x13dc02580f10456) (w 0x85c1c781d3058a 0xf9c02a82b70482 0xb40d882d7013e 0x400a816f1276)) (w 0xac04d001e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,126457730252846),(1,297137347494770285183347638311),(2,9187564043225643221106),(3,37783101309056312618115089),(4,136903090692231),(5,8523323602544641769638),(7,131955288391726),(8,98967590600843),(10,136353334902830),(12,129208052793398),(13,9298140900133566079034),(14,41377110001503295483540800785214824502),(16,539789010548616072404778049552),(18,8523413676186322133038),(19,41875732783973080379169829119091761206),(21,1771099123350428106769),(22,127005874454574),(24,136355549864131),(25,326709956585003488761982289980815722135566),(26,1523798),(27,7084261361771176714269),(28,1085491219483205826),(29,16107069552),(32,864778549360853020),(33,15052993577442018517068),(34,479159448357465329638139210568796849578071),(35,67707446821770992806273055),(36,9335174030109896605774),(38,113811937214510),(40,96768164454446),(41,1135012671697158205),(42,8633913987296629211182),(43,614073269779742135784455979055),(46,11142189240628413808657),(48,936862535705043083),(49,66497856833785376934101131),(50,75264524642109966691860624),(51,623997044324487271618218393794),(54,1794162),(55,62569069307995462026018862),(57,86871620378763),(60,126458871103584),(62,8265069192110716493855),(64,60147638590542702562639894),(66,6899906537418346700947),(67,10469924892),(68,6936818045461833425043),(70,1085460979356147758),(73,87420772114478),(76,87420772081710),(77,75264524660127665011499202),(78,1121496923133632651),(80,194068164763665),(82,1121528813870252205),(84,1040455771018895529),(85,9298212941231439978587),(87,1581239),(88,1925302),(91,1085484072456282306),(93,41210814413729612334257904226591432730),(94,3579082724901046591502),(95,1040455772025577518),(96,139104864895066),(97,623997044324473749823011897524),(98,97318390079534),(99,842273747646120104),(100,113812004331655),(102,86446239567457099431796750),(103,1581242),(104,1040434328931033134),(105,9187564043226247192749),(109,98967590625448),(110,616564870247800364906906239022),(111,2031731),(112,100066162573335),(115,5111783787106199810171134986019010),(116,61151262878699353175269125449089949710),(118,75264524660127115255603394),(119,8043645193032022056987),(121,72846340934458086419210286),(125,105561438699584),(126,4422025850816620014993429206876207),(129,9187564043226246914162),(130,1013415473569824784),(131,98967926169768),(133,5111761502069281994995005567393822),(136,1121528813870227632),(137,76171514199764864320782451),(138,292766414190911514),(140,114852565058373787259985949),(142,76473745672688416541237442),(143,37782510941178463129034769),(147,954878033860771985),(149,34155733468820477583941673),(151,98967590600871),(153,1080969475833340048),(154,8043694749126906568850),(155,100616522227758),(156,12322933991431280402446),(159,7018293148323141635529339782684731),(160,777502515631912631258514415666),(161,292760366138736654),(163,747788326361744865268194467854),(164,8892375600152152965314),(168,309519165923762284773637578781),(171,9298023806543322030141),(172,9187564043223227007144),(173,14942074387581001416719),(177,96768433111086),(179,539789615453954977121853235222),(181,7084346956007787855919),(183,127005875298350),(186,37783101309046414865981457),(187,97318121644078),(190,1360219033223684131),(191,1085481322737287215),(192,95119232557102),(193,873790146729820294),(195,873796743799586950),(196,75264524642092370478841990),(199,16644784218),(200,14905419600110310195234),(201,72846045714492564115275928),(202,1523815),(203,74960558977053760920043654),(204,226506979156015),(205,126456723619904),(206,3894608915651711632163347192307759),(207,4169401058206027358255),(208,136352328269855),(212,37783211944481458322112560),(213,864788446778097711),(214,37783101309046415268732945),(215,10847144912192706764806),(216,1925234),(217,136905372786883),(218,1058437182568620078),(219,8486326530504804843567),(220,596749967690269139898234003485),(221,1794234),(223,131956496031856),(225,1121523314634186924),(227,1841990940500246534),(229,15237492543926395592746),(230,1035951069798907993),(231,9187564043226314096687),(232,1523833),(233,98967187734574),(234,1771099123350428139534),(237,8892141388778313203742),(239,136352327688256),(240,72844938747696012753780782),(241,102815948431406),(243,557138303620693416452764680206),(245,1040432131183132718),(246,8855450552712280023087),(247,932345738851205255),(248,194072191443003),(249,579418808837617502599097942063),(251,16644177936),(254,8855419042361449373723),(256,131952066846832),(257,7464753769368126177029977337618449),(258,1837523629186318408),(259,1121528812326428718),(261,1085491219147604110),(264,1925207),(265,6862751798705795850271),(266,1044962122311065646),(267,579425761341856577560853463086),(268,864753807128240192),(269,8523220008206661992494),(270,2072690),(271,37388431997794050872764018566971744303),(272,4612122917624391147579),(273,1053939631060500527),(274,309519165923762285324668370958),(275,4746559263381889697719562751402031),(278,16644882547),(279,103915124400214),(280,188591534561771719399357041503238314765090046245085231),(281,10551947481162623344671),(284,842269897073451054),(285,579424551788757579237524848686),(286,8523238035799512604718),(288,96768164479022),(290,18943669410322057190275957681589444642),(291,3579082731498989117471),(292,15436562590),(293,87420906135580),(295,132506252238926),(296,8633913992795328397358),(297,55),(298,1139547611097399374),(299,309519165923802827066224107567),(300,6973711525362110013470),(301,8043645209524696244251),(302,1925306),(303,594273485399318378320759308335),(304,11142342363015744405542),(307,940939013525403961419945697309),(308,105560767545408),(309,5111761502068322764266882344632367),(310,981886983817388059),(311,616566985867709923647195455547),(312,37783101309053012338401309),(313,100617327632498),(314,7464521003396424265348752593125423),(315,11807051246231269941307),(316,579413972654719174769878884378),(317,41875550224943698609341980537870835759),(318,34156139337725794375401519),(321,8855301948774091194429),(323,343041847445118185660863488057382273515550),(324,1884379),(326,1121528813870096557),(327,326708294806552993308968402850947722125371),(334,2398346971951317467174),(335,5111761502069282085085691826634816),(337,9298023791699646570557),(339,708163969013848118374596821039),(343,72543850716149815462715420),(344,981871590654828571),(345,8633941019883402027051),(346,500951145502357131265859124032465132855343),(348,80273610948723),(349,1035930178675622022),(350,8523350638987960705218),(351,2292177231887023076820097089806350),(362,36272091640008665855344691),(363,16644522142),(364,1491059),(365,74961665822243222375063606),(370,264946674421302480245042307089),(371,5030616975427359413593165831561233),(372,4612122917624928018491),(377,138554170097779),(378,7084112727590310699039),(381,41875225666774143691750395262588502047),(382,623992510003536965385897599007),(390,623987673857604203093976162364),(394,123159866613912),(395,1040432129304018990),(396,1581171),(397,113258020094030),(398,1035942277397692616),(399,76170628535348198663233552),(400,202317723639856),(404,113263121064070),(405,1035942277397676171),(408,41875550200192758055314381945004490768),(412,9335137988668561154249),(413,9298244509316563935374),(414,1121528813870252208),(415,8855364976076176875535),(417,1053966017594474524),(418,76171514199766513923522731),(420,15705358442),(422,27649384496),(423,262473514573395310948597170186),(424,1585329197751664719),(425,29319808766378283138105373),(427,208915598712892),(431,57491484122092335728539755907505143818),(436,2312459644815663473045342135771150),(438,75264524642109966758838415),(439,9298244509318241714379),(441,623994323983120713867791441967),(442,1135033564565815454),(450,571966081251154743316013768764),(461,9187564043226314449072),(475,1121528813870399654),(481,8855365002463449587776),(483,111225787599529898595065903),(488,12885844032),(489,911200040096166688525549699102),(494,117112149532786),(495,119860996235410),(502,1099002567986659442),(511,1080987069696835665),(522,2072762),(524,1117015863091470423),(525,219),(526,1053965468308422745),(527,32342123342444148541308942),(528,15705333875),(533,15235178610),(534,16443531378),(538,136905641074802),(559,9187564043225643262066),(561,10551929466763308425241),(563,9187564043226247241842),(564,15436316700),(573,132505044328562),(584,5111746643766496111482519551737903),(590,1884275),(593,1035915336006549520),(599,264946977058590268120166260767),(600,106394770266968805148909648),(601,343043510197258061073494111458076421177391),(609,136353267212366),(613,9298212975317508284491),(614,16644489331),(616,1532018),(621,8855364983772758269967),(625,824250001945419890),(629,4612172457769041354800),(630,6125881982252345275668867631603802),(633,253),(634,856729468851143229779579912251),(638,4169450606597081890863),(639,123707273224246),(643,2914878330610391531537),(644,100063880560694),(646,9150566931048664883227),(647,37782916774041237999403034),(652,58034269215259760058359838),(657,1523827),(658,7600923335263932358715),(659,136354475475033),(661,8634004010904221769771),(673,4612231007314788229180),(674,11584848044703789326362),(675,7600923328665922953231),(694,16644595799),(695,8043618185727237677083),(697,1116980126815584272),(698,1035941727305842822),(706,3547451),(710,9298140877039728304144),(720,3547421),(721,616566985867709923647262564412),(725,16644833376),(731,7084265876919165763648),(740,3481903),(742,3547439),(743,508942495175196686),(747,3383611),(748,309514329630133965006056054801),(749,15436824666),(750,837753100084912186),(762,4612172460518827057181),(766,8043708243427744768027),(772,3481935),(773,264946674421302480245042307086),(779,23287308348),(789,1035908187906162790),(792,1080944184179867760),(796,8855364996965891448886),(808,37783101309060161311834191),(815,1053922586415644778),(817,13577312604388730609711),(823,3416445),(824,4169450593402942357552),(827,3383659),(832,114363102478351),(868,824246153117778035),(877,12765561280206010277917),(889,9298244509318241714380),(890,1945599024791339022),(897,9298140883638609731611),(913,837749804301860922),(915,864771402066083904),(920,98967590600790),(924,1008886590141939808),(926,123617277192009961460531234),(929,4612172457219889520669),(943,37782510941183410327478320),(945,32342123274879160088256529),(946,1121523315976560841),(948,4612122917624860860447),(952,126456051949622),(954,37782510941179012280967216),(976,1008908579233275962),(1006,8855491084563197567006),(1008,10604142622),(1028,9150512881256066572303),(1070,16644522042),(1072,16108011632),(1073,8043618171438351753274),(1087,1080969473349263407),(1091,2031846),(1094,3383583),(1099,3547457),(1100,29058670640),(1103,3383599),(1105,136349106462736),(1106,136355548913776),(1114,175929444278319),(1117,16644964464),(1120,1585329197751664657),(1127,11142315338119512449038),(1129,1441220604597854256),(1131,9298212975316300472413),(1132,173181470515259),(1133,37783101309046965024546833),(1137,2398346971950243561486),(1138,80273610948694),(1140,3514721),(1143,16913318012),(1147,3383643),(1148,132503030833198),(1149,2842939),(1155,16913465468),(1166,3383631),(1172,2072806),(1177,1292601816894627888),(1180,4611978784841981575194),(1181,15503745190),(1183,1040432130646196270),(1184,292760366138703886),(1187,3481969),(1188,29319808829428677921341469),(1189,1135030266030686301),(1192,932332544376094859),(1194,292760367212576782),(1203,132505110683697),(1204,2398346971951317467150),(1208,2398346977998698528794),(1215,708172432675303145588157923375),(1216,1085491220020134095),(1218,1080943079768596527),(1219,14020088508102268911676),(1234,9150639005135377129515),(1237,2213875024314985824270),(1243,13356005721448725102666),(1249,114363102093451),(1251,6369300612288459218998474782474287),(1253,1085494518957400233),(1256,9298240005718076661856),(1259,8855491099955487432747),(1262,86447494243346119557873678),(1263,309514329630138468605683425297),(1268,7600896314764337471503),(1272,2031851),(1273,1121523315976364201),(1276,1121530463808970968),(1279,12765709898993713274909),(1280,1134990677303369817),(1281,16644685902),(1283,37783101309053562094321711),(1285,127008761258150),(1287,1585335794821431325),(1289,29058670652),(1290,23689961532),(1295,8634085116382599127127),(1304,94905289007702009469853725),(1312,2974049),(1313,9298244509318174679241),(1314,1585320400987488281),(1318,67707557569739948162424879),(1321,8486484144393913065499),(1324,126456722808896),(1325,927828394320977935),(1327,7158178974346951868550),(1328,1884342),(1329,8855274911783164182555),(1333,7600923336362504347663),(1335,12765583798204147130397),(1338,15237492540627860709402),(1343,1040455772562309254),(1348,16644276252),(1353,2957607),(1354,127008760971369),(1360,1585335794821455960),(1361,8892141388778314014750),(1362,16979836958),(1363,15436333086),(1365,12765628834750780792858),(1372,4746653366473757405117045034991750),(1374,129203220398110),(1377,15436562490),(1379,37782879822009044203593745),(1380,9298086833846011830353),(1381,32341680553021941620269073),(1383,3579082724901046837265),(1399,824246153319178382),(1400,1044962120432017454),(1407,9150566931049000927325),(1408,711647911733485583),(1410,86869069873182),(1411,136904432869548),(1412,8633760842366491402264),(1413,1288077326948753422),(1414,2031803),(1417,9298140900131283918875),(1418,8265123242997524987979),(1420,9298212957725321977899),(1422,1925350),(1424,15436529779),(1425,8633913996085943459883),(1427,1630414672786972714),(1428,13825368142),(1430,1085495067438088337),(1433,1441214007528095791),(1434,1621361843598065703),(1441,100063209406518),(1452,1040455772562309263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574811 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2bc40e9838b0149 0x12b415083b7160e 0x134000816f002a 0x9cc0db4001801e) (w 0x33c159400f81ea 0x1a40478146802b 0x1de429182da8047 0x13d2017c253019e)) (q (w 0x149c0a689c711f6 0x14b416b80010802 0x12c50a8aa08097 0x1b4483818f05a2) (w 0x217429687cf043a 0x97406f80350b56 0x2c9c1c7404b819e 0x178c03483950cee))) (q (q (w 0x133c46989690ce2 0x8dc10e890705a2 0x136436887301be 0x143428789671271) (w 0x241c0a982d115fe 0xeec06f821d00da 0x1f3c4f889a5009a 0x33c02581d10f66)) (q (w 0x1e5a025c2d70002 0x1363c78257082a 0x1e243bc877b04ba 0x41298791019e) (w 0x25c412e8b22809f 0x13fc36982cf021e 0x1e4411b804f0f0e 0x94c37b87790ef6)))) (q (q (q (w 0xb02027c0cf0002 0x1b4168856f11b2 0x1dec3b8821d0f2e 0x45918779019e) (w 0x9a035c2530162 0x1dec03582d9043a 0x12c1298779019e 0x1dfc0768018804f)) (q (w 0x94c01387870096 0x6459181148033 0x1e1c27f86d3021e 0x1de437b804f004e) (w 0x412980cf0ef6 0x9e03881048033 0xd7a027c0cf0335 0x6a41d483a511ee))) (q (q (w 0x1dd401f81210bc6 0x235c41988d305a2 0x1ae420886f0cbe 0x1c3c12b821d0e2d) (w 0x1c2437d87110e0e 0x33c1e840838df2 0xd417a80fa8117 0x1f04045806d0f7e)) (q (w 0x6c01a408b819e 0x6e291806d082a 0x95a048c27b0e71 0x25e0908b13105a) (w 0xe4c1ca80e30101 0x4d44e18a010d96 0xf7c1fc813d02c2 0x17e02f803507aa))))) (q (q (q (q (w 0x49c1c880610579 0x290425840618026 0xd1c1ca84c902c2 0x1ca040c3930722) (w 0x126414d854b0212 0xfb423b80810936 0x18421a80350032 0x175c0cc40618096)) (q (w 0x17c03082650586 0x14c12386a3087e 0xd403480710592 0x24e40ea89711076) (w 0x2440ee82fb012e 0x241be80cf00d6 0x1b400082370096 0x22c291801b082a))) (q (q (w 0x17e00c825d0492 0x812030c2fd1081 0x110c22080430256 0xb3412381c70322) (w 0x1ec03b815b0596 0x25c43a9885b1076 0xbec04b893903aa 0x2d401a806103ba)) (q (w 0x6c20a806d00be 0x22c000825d046e 0x84c41a40438a46 0x87443a87af0836) (w 0x10e29180431086 0x1c3c12b8aa50e2d 0x1c2437d87110e0e 0x97406780430df2)))) (q (q (q (w 0xd0c4bf40438002 0x17e021825d0002 0x1efc1b48037004d 0x94c06787c90fa2) (w 0x124c12e821d0002 0x148c124806d006a 0xc7a013c01b0086 0x2c6443789710ec6)) (q (w 0x40678b131076 0x20cc01b805e80d7 0x1b401a825d019e 0x227c0be82450a46) (w 0xb4446985e3111a 0x97410e825300d6 0x148c124806d0926 0x9c11b801b0086))) (q (q (w 0xdc157405f8002 0x7f441a88751272 0x6c013805f13ae 0x148c10e803500da) (w 0x10c000825d019e 0x2cd2013c7e10037 0x7c24b81af1526 0x25a414e81c50666)) (q (w 0x1f7416884fd0ce2 0x774013821d0e2e 0x1bec388870f046e 0x94c067801b0df2) (w 0x412e804b0a7e 0x111459987c08037 0x175c2f184cf0a1e 0x15c200fc1dd0582)))))) (q (q (q (q (q (w 0x137c052828d023a 0xedc4f98027825e 0xce40a4854f0842 0xdf402482a10aa2) (w 0xbd43d14043895a 0x12606787a50f6a 0xefc02fc36f071d 0x1d8c034858d00d7)) (q (w 0x212441d8369048e 0x412980cf0fa2 0x1efa039c04900c2 0x64a03bc7c10ed2) (w 0x19c379845f084a 0x148c0d880cf043a 0x12c256800102fe 0x25a2033c2490036))) (q (q (w 0xec4115836f0d02 0xb4403384ad0222 0x1840ee807300ee 0x6c4036821d0092) (w 0x92424984ad006a 0x6c00080cf0a46 0x18655380498096 0x874382826f0e2d)) (q (w 0x1c1c03087e100da 0x33c02486f90df6 0x5aa024c01b0096 0x1084054820b015a) (w 0x3b419e804306de 0x33c24e84ad01a6 0x12c000817f0032 0x10e00d80490776)))) (q (q (q (w 0x12c0d880e706e9 0x5fc021821d0092 0x562021c01b0002 0x10c06982a10552) (w 0x6c024804b0032 0x46402082748033 0x1e643e587c90fa2 0x6e00c8001019e)) (q (w 0x2c7410e83730001 0x1e42020c04f093a 0x1de43c48787009a 0x97412980cf0ef6) (w 0x24439140438002 0x3bc00f4049819e 0x1c343814f00a6 0x1f243e087d10f7e))) (q (q (w 0x106c06787990f96 0x412e84150032 0x136029826a803f 0x1e8c07e8445029e) (w 0x33c3da87ad00c3 0x19e20d80190002 0x1ce08682a312e1 0x2304316889704ed)) (q (w 0x2524377814f0d46 0x1cc4a880f11402 0x106c067883b1632 0x640338001046e) (w 0x10441a7843280e7 0x1d7c1d483a50802 0x95c41988d70eea 0x179447b866f06ae))))) (q (q (q (q (w 0x1cc16888d30bc6 0x41be823700ce 0xfe01a841b007e 0x18b45378401141d) (w 0x53c50986e90c3e 0xb4412282d1130a 0x1ebc41a887510d2 0x4129803f0e8e)) (q (w 0xd4299841b0032 0x19e1998002807f 0x19c427e844b0892 0x774168829d09d6) (w 0x21044158849046e 0xfc3d2884313a2 0x1054024841b003e 0x104249853f04a6))) (q (q (w 0x10c004800104ba 0x19b400d401f8096 0x14c160401b8c9a 0x8c577810d0246) (w 0x5400d889f0bae 0x406787990f92 0x6ec030401b8032 0x406787b50f5a)) (q (w 0x7c20a80190402 0x1074550402384ba 0x98427681dd1632 0x178c2f5889f11d2) (w 0x138c15581a7116a 0x6c01181bb0a66 0xd420a82010002 0x10412e8043003e)))) (q (q (q (w 0x91200dc04b0032 0x8dc299802385a2 0x1cdc3e088411092 0x105401a801b0f4a) (w 0x124c12e801f0402 0x412980cf0082 0xb6410e401b8032 0x298416c801c803f)) (q (w 0x1de43c3801f0f2e 0x6c12980cf0ef6 0x524013401d8096 0x6cc1db89f30542) (w 0xce42108929095a 0xdf412a821d0aa2 0x974025801d0036 0x7c12e82f2803f))) (q (q (w 0xefc4ef8698804f 0x1eac315832b072a 0x296429b85db11de 0x11ec0368009019e) (w 0x7c01380350002 0x3c025801b003a 0x7400480190002 0x18a007c0270096)) (q (w 0x4451886d7024a 0x18b415483fb0b0a 0x2dc022845f07fa 0x1b43df87d10366) (w 0x1f2439385b700be 0x24000837d0f32 0x7c06780c3095a 0x97401380190542))))))) (q (q (q (q (q (q (w 0x6c0078035003a 0x284237403f8096 0x53c0a686850bba 0x1e8c22285a300a6) (w 0x7c00080cf0f6a 0x3c00c802700da 0x10601f804b0036 0x1a8a021c1b30311)) (q (w 0x7c41df80450142 0x10c04a805f008a 0x24000803f0082 0x9c036801f04ba) (w 0xd4256801d0032 0xfe025801b001e 0x1f443df8a310dad 0x14c17587990f92))) (q (q (w 0x32c44b85850246 0xf7422f83fd0c5a 0x4bc05280b7008a 0x3d427182730552) (w 0x3c0d98035007e 0x7c013806d0542 0x6400d8001019e 0x3e12e804b003a)) (q (w 0x293419e401d80f2 0x8c424401f8456 0xd400f8533043a 0x1f04420801d0926) (w 0x97400787a50e6e 0x412980cf0036 0x1154001400f8096 0xa74372833306c6)))) (q (q (q (w 0x8dc27e867109d6 0x133c16881dd02a6 0x14dc47787ab0f8e 0x87401a834910c2) (w 0x94c067849d163a 0x64025853f0002 0x15244c0401b801e 0x11ec18e8ab906de)) (q (w 0x2410e81b100da 0x93c1dd849d14c2 0x12c007837d0036 0x3bc226850e8037) (w 0x54c26786d700a6 0x1f443e480150f7e 0x406787990f96 0x218c02640158032))) (q (q (w 0x406787b502a6 0x148c03681b1043a 0xa7200ec00f0032 0x13f4225844900ce) (w 0x133c4c383c703ba 0x8dc37786e10dce 0x2c643818970803f 0x6c403680150002)) (q (w 0x148c10e8053003a 0xb52011c0cf001e 0x2ac36d856b07ae 0x914013c8330282) (w 0x251c0be801f0046 0x227c2eb88f70cde 0xbac2f185e50bd2 0x14fc0008253046e))))) (q (q (q (q (w 0x1b400a80350926 0x54c029801d0362 0x6c2918019043a 0x8e067804b001e) (w 0x275c08b81ed1271 0x8c43a88350dd2 0x1b400a800102a6 0x148c00c821d0362)) (q (w 0x6aa00ac01d001e 0xeec069833d02ba 0x33c007801b002a 0x600c804b0002) (w 0x33c3bd80470ded 0x1efa007c00104a6 0x43dd825b083e 0x12542574015819e))) (q (q (w 0x1b43df84450ca2 0xb43e3821d0fa2 0x1eec3e087c90786 0x33c03e87990f96) (w 0x148c007800104ba 0x1c5c1688286801f 0x1c44383870f043a 0x3c37c86fb0e02)) (q (w 0x148c000825d019e 0x29ac0368014801f 0x1f43e087c90786 0x148c000825d019e) (w 0x148c0078083001e 0x1e7a007c0cf04ba 0x25c200ac0010a56 0x1e7c2fe80150a4a)))) (q (q (q (w 0x1bd200cc001019e 0xb40cd401b9132 0x7612980cf0ef6 0x1e143cb82d10709) (w 0x1e3c530806d043a 0x94c3bc87810362 0x8e00e85230002 0xd4443681cb0c45)) (q (w 0xfe501852d031e 0xc5c0f5842b16b1 0x76401f404182de 0x10640498477127e) (w 0x3dc078819714fe 0x86c018806d0082 0x444381b102de 0x148c0118035001e))) (q (q (w 0x236c25184688063 0x202c267839f0bea 0x14dc1a488ef0f56 0x87401a801d0002) (w 0xfe12e800f0a46 0x7ac04c8093030d 0x6045834043862e 0x29fc11d8093127e)) (q (w 0x6c4022c04301ee 0xfc0b7821b1276 0x3c00080230062 0x1b43df40238a46) (w 0x94c31c80568063 0x151c305403f8002 0x11e0ce814f10fe 0x201c40682570635)))))) (q (q (q (q (q (w 0x1e62024c0010f3e 0x33c00087bb008e 0x8c291804784d2 0x3c06780010786) (w 0xc629180cf0062 0x280a01fc023007e 0x1e8412f404b8002 0x8c01880010f66)) (q (w 0x15cc0868544809b 0x233c02e80690296 0x21b41a6889f0bae 0x6c411b852d134a) (w 0x3c01a8523009a 0x13601180310096 0x1340788419033d 0xd4007803f0096))) (q (q (w 0x2d0a01fc0230062 0x1e2410e879704ae 0xc429182530ef2 0x6c4024404b8046) (w 0x12601180310a46 0x14c522814d0d5d 0x133c32a827d11d2 0x1ed40d887ad078e)) (q (w 0x13610e839f019e 0x15e11b891d0699 0xaac13e8b090d95 0x1a40a5812900a6) (w 0x33c20b84030036 0x6c410e839f046e 0xfc0258049001e 0x148c01180350062)))) (q (q (q (w 0x8c0188049033e 0x287c35f8256807f 0xad202ec4171402 0x251c59988d302ae) (w 0x18b431388970b9a 0x33c078805d06a2 0x15c0d8821d046e 0x12c024800f009a)) (q (w 0x148c01180350062 0x1d40aa83308097 0x33c201805d0036 0x6c410e839f046e) (w 0xc4024800f009a 0x148c0118001006a 0x1240cf804b007e 0x22ec00dc0230062))) (q (q (w 0xc600d88608047 0x24c49f81810385 0xc402180f70c62 0x8043f980010046) (w 0x94c00d8791001e 0x21fc19f860a8047 0xd4c374814f07fe 0x20d443489d70696)) (q (w 0x33c3e5806d0362 0x148c000880f0f5e 0x6e011800f0036 0x2c543a1828f0dc5) (w 0x21240d8884113a2 0x1b4421882b043a 0x406787c10f4a 0x3e291801b001e))))) (q (q (q (q (w 0x18c200dc2370489 0x80402882410132 0xc60ae800e8047 0x2184010c1ad0041) (w 0xd2447785371016 0x33c14f815d006a 0x54c000821d1586 0x127414481b10492)) (q (w 0x54c141403f801e 0x5a427980528093 0x1eb2025c00f019e 0x1e5a026c6850406) (w 0xb3c3c7878502a2 0x1b4c0d8806d043a 0x1de427f8781099a 0x412980cf0ef6))) (q (q (w 0x14b41d182e680a3 0x280c42e81f7120e 0x37c0d8821d006a 0x4028802d0062) (w 0x22ec16b803f001e 0x1b3416782448063 0x19f2028c6f102d2 0x1c140288a5b057e)) (q (w 0x14a40368237160a 0x1c4437c86fb0e02 0x3c00082530e2a 0x33c0d0803f0926) (w 0x11c3df40518062 0x57434383a300da 0x406787bb03be 0x11e007803100a2)))) (q (q (q (w 0x574451880901d1 0x17a444f891d128e 0x8dc43d88d30bc6 0x14a43d980010986) (w 0xe8c30580c080af 0x57443688a31012 0x130c3d980570a9e 0x15e11b80010a52)) (q (w 0xc402880470362 0xa7202ec00f007e 0x77411b801b02f6 0xb3c0a98a8880bf) (w 0x14b43a7886d0036 0x15c42e805d006a 0x124c0078253008e 0x11e0288031007e))) (q (q (w 0xcfc4eb804912d1 0x22940ae81b110fe 0xc402880470f96 0xc60078001019e) (w 0x1e1401a80370a11 0x13fc369852300da 0xde0078253019e 0x5144ee85190e09)) (q (w 0x10406e80d900d2 0xbac2f1888d006a 0x406781690096 0xc403681b1005a) (w 0xdc01f8523043a 0x2740514047801e 0x11c02080dd0052 0x401b85230362)))))))) (q (q (q (q (q (q (q (w 0x79a014c031007e 0x27a43d187ad04da 0x20ca01bc0010df2 0x774446870f0466) (w 0x8dc59989710bc6 0x33c10e80528083 0x1a34071802a808f 0x5600080150d6e)) (q (w 0x183432b85c90405 0x1a143d688990b52 0xae00a8001054e 0x19e444c860d0271) (w 0xad2025cb0b08c6 0x18242f188d3043a 0x16a444689470b92 0x296c00a802b0096))) (q (q (w 0xda43e440158002 0x1e6437d8a6b0f7e 0x12e0008253019e 0x223415382b10081) (w 0x640238b330bc6 0xd4000816902da 0x6c40dd804b046e 0xfc2498523001e)) (q (w 0x9b413c40418052 0x42c02980370042 0x12c11b80cf0032 0x410e84b30082) (w 0x148c0d882530926 0x6ec014800f007e 0xac49980cc806f 0xae0008a5b046e)))) (q (q (q (w 0x59401580330e01 0x94c10e84b3006e 0x6ec0258237006a 0x124c291800f0362) (w 0xa40208a5b007e 0xafc387402b8002 0x1be438087050cfa 0x10a400a800114b6)) (q (w 0x12c11b80410056 0x148c01a81b10376 0xfc249800f0052 0x5a453140158062) (w 0xb4428389ab0d3a 0x6c410e89d710ea 0x33c3e5800f0a46 0x136c388880f0f5e))) (q (q (w 0x5600080150052 0x1f42014c00f02ba 0x1eec34387c902ea 0xae00080cf0f32) (w 0xce000804d0f3d 0x1e045a180210f2d 0x33c3bd877909fe 0x112010c00104a6)) (q (w 0x874010816f0436 0x52010c1b10002 0xd201bc00f02a6 0xad400d801f004e) (w 0x19bc4a3817d0066 0x227c2eb891d11ee 0x2ccc2f185e50bd2 0xac01b80530032))))) (q (q (q (q (w 0x14fc2498253043a 0xc401080cf10fe 0xfc29181bb0362 0x6600a800f0052) (w 0x83c10b805500b5 0x2c04981b5020e 0x3dc09986310552 0x33c0b780430046)) (q (w 0x6fc018803f0002 0x94c00c8791001e 0x141a005c029002a 0x148c0d889d70092) (w 0x203c014869d0016 0x33c00a80190f96 0x1ffa005c00f0002 0x14cc02f821d05a2))) (q (q (w 0x2fc01a82110fde 0x1dfc3dc879d0fe6 0x124c005830505fe 0x2e12980cf007e) (w 0x3e00080cf00f9 0x94c067802d0ef5 0x12a00cc00f002b 0x3c03684930362)) (q (w 0x3e12485230032 0x5cc0ac82a109fd 0x94c06780f3040e 0x142148103095a) (w 0xb5c00584670072 0x1e5c16881668033 0x13fc070806d1646 0x94c067877b0ef2)))) (q (q (q (w 0x26c10e80190386 0x40c01c80050852 0x4007852308ce 0x2c12482d7095a) (w 0x58a007c7e1000b 0x5bc0ed821d068a 0x1c1200cc2a1157a 0xf34383806d04de)) (q (w 0x141c33e8aa3067a 0x77410e871705a2 0x3c58282a10032 0x1bdc37c86fb0e02) (w 0x94c0678249000a 0x1616b800b0002 0x8d4172400f829e 0x6e1d082208033))) (q (q (w 0x241c0c7885d03ee 0x401685ab1406 0x3c4438523043a 0x9a200fc02f0376) (w 0x151c22280bd0696 0x1f043df87d10d0e 0x87400080cf0f76 0x7c0dd800f0a46)) (q (w 0x2054168830c8043 0x8e000879f1026 0x1ed4342834b023d 0x62014c7a30f5a) (w 0x20ec43786a31592 0x235c565858c8033 0x20e42ec86a08057 0x64168802b0a86)))))) (q (q (q (q (q (w 0x6600080230052 0x21243498ac71081 0x6c400c87a5100a 0x4007801f0042) (w 0x660dd8523043a 0x217429389491511 0x16ac078822b031e 0x6c402181e104a2)) (q (w 0x148c10d802d02de 0x9a200fc0050016 0x1e643dd87bf033a 0x862918001019e) (w 0xae3d985430f69 0x20ec2658b1906a5 0x143405d40318dde 0xac01885431072))) (q (q (w 0x8412e84910046 0x64029894b003e 0x33c017821d0376 0x6644385230002) (w 0x543df821f0f91 0x406787990f76 0x221c00c81b100da 0x6200ac0050a46)) (q (w 0x9a00cc00502a6 0x23dc337852d04ce 0x63c42e8a890bae 0x178c2f28035120e) (w 0x1b40d8825305d6 0x87400c8053002a 0x1efa00ac0cf0a46 0x33c3cc87bb044e)))) (q (q (q (w 0x6c34140198002 0x1410e8797029e 0x1de4067877b0a46 0x1e143c380010f02) (w 0x1a0a00dc2530376 0xbb409d8471014e 0x225c2d08623011a 0x187c47b81d91646)) (q (w 0x1e3c1a58aab06a6 0x1e14223811704ba 0x6c36982cf0376 0x1dec002800b0f0e) (w 0x43c08779019e 0x119c530401b84a6 0x6e43cb401f8072 0x1de4067877b043a))) (q (q (w 0xd2c00281530da6 0x6ec3c2825d0f1e 0x7c12980010f02 0x2c29180150036) (w 0x1a1c10c8ace8037 0x1efc00c834b029e 0x1f043e4801d0376 0x6c400080cf0f76)) (q (w 0x70a00cc0050a46 0x7610d816f03c2 0x6c410e814f0051 0x1e9429180050376) (w 0x7200fc0010f3e 0x6c00a85230002 0xba200ec00b000a 0x23bc41f814d039a))))) (q (q (q (q (w 0x14dc00e87ab0bb6 0x6ec00c821d006a 0x7c010c523000a 0x202c28384a2803f) (w 0x23bc29b81dd05a2 0x148c0d880350692 0x8420a801f0032 0x29200fc0050002)) (q (w 0xaac0e18315079e 0x19421689f91486 0x33c20a801f001e 0x6c00a81b10002) (w 0x4fa007c00b0a46 0x14dc40587ab0c2e 0x252c00c8001006a 0x33c007841500a6))) (q (q (w 0x7e29181b10376 0xc440a401d803a 0x124400f82310f6a 0x6ec0078415003a) (w 0x6c400080cf0032 0x3e0058523002a 0x202c529844d14e9 0x176c1a484690bc6)) (q (w 0x54c02982eb032a 0x23bc00081b1019e 0x13c561800f043a 0x6002852300da) (w 0xaa4000810302b1 0x148c00d80150542 0xaea000c00f0016 0x40068013002e)))) (q (q (q (w 0x140d9856c800b 0x6000800b006a 0x1574000400585be 0x3609880008017) (w 0x2007c12d0001 0x13440004013858e 0x5e0f18000802b 0x200cc1e90001)) (q (w 0x31c000401b85c2 0x7e12c8000803b 0x2010c0890001 0x8e40004023810a) (w 0xa60648000804f 0x2015c23d0001 0x344000402f961a 0x652f80008063))) (q (q (w 0xaa400b82a101b5 0xce24e8014802f 0x760bb80c50039 0x9c0b181370001) (w 0x14097401d803a 0xb6400a40058036 0xa6c0378328804f 0x282c05f80250056)) (q (w 0x5c00a800b0842 0x9c019802f02de 0xb24471801e804b 0x9406c82950026) (w 0x58c1158069005a 0xa840e980170552 0x9c019802f02de 0xa6c00e8172803f))))))) (q (q (q (q (q (w 0x251c1e9894101b2 0x129c00f82ef0bd2 0x540058421042a 0xaac01680af09e6) (w 0x5c0b1822b00d2 0x5bc01782a103a6 0x1f8200ec0270066 0xb400a80690286)) (q (w 0x43400b81630456 0xbc15081d3003a 0x76019802702de 0x58c00e88f902b1) (w 0x5bc15482a1002e 0xc4019802f004e 0x77a00bc0150066 0x2bc1e8401d815e))) (q (q (w 0x15a2012c2d9003f 0xc31e85130e7a 0xe741cc8b35038a 0x133c1e385cf0cc6) (w 0x2084414872f0007 0x226432b86750642 0x1fc01282370a66 0x13cc249853f0516)) (q (w 0x2ca400b82d90016 0xb6400e8025893a 0x13cc001887a803b 0x19d4436874f10ae) (w 0x1fc44c85290cae 0x7426182370516 0x2c00b82d90926 0xec012822d004a)))) (q (q (q (w 0x13cc08940038fc2 0x1274001800b0842 0x2a54331400381be 0x20842e784cf034e) (w 0x8dc44c86571052 0x108400f8533002e 0x76299882309e6 0x26dc043850313fd)) (q (w 0xe3c0f983470046 0x19dc4a383c7072a 0xf42f185e911ee 0xa8415588b50e62) (w 0x20a421087650552 0x106c40b882109e6 0x26004853311ca 0x8bc503844d010d))) (q (q (w 0x1a3a011c5330592 0x14cc41180710012 0x5c00f801d00d2 0x127c14980128013) (w 0x198c1ca84a71386 0x17a400c8947078e 0xaa415088b50022 0x205c0118009099e)) (q (w 0x208c41488210836 0x108400f8533002e 0xc27982a90016 0x2cb4347400985b2) (w 0x2c0200cc22b046a 0x644aa806900d6 0x2425683b7034e 0x7c299801709e6))))) (q (q (q (q (w 0xb64001800b0842 0xe3f080df093a 0x92a004c41b102d 0x1c503868f05ba) (w 0x208c222800b1042 0xf4441488171032 0x5c279841b0a66 0x73c00b40078006)) (q (w 0x1c00584211642 0x44c24e4019899a 0x2c2798421003b 0xa00fc0df000e) (w 0xa5c1db40238d92 0x4400d8178804b 0xa8415483bf0026 0xcec2ba832b00b2))) (q (q (w 0x13cc06f8295004a 0xc0788023012a 0x7c0058421000e 0x14010401185b2) (w 0xaac1b681790446 0xa6c0c180df1396 0x52c000808f036e 0x2c210801112a2)) (q (w 0xb640038003002e 0x7c16c81ef003e 0xa415c40018006 0x34007801f0032) (w 0x618c80030002 0x1d41d182250011 0x208c41088290d1e 0x7443f85331002)))) (q (q (w 0x13cc06f80170842 0xc000800b02ba 0x208c1388828800b 0x14cc0438821102e) (w 0x272c0b5400787a2 0x1c24e839b01a6 0x5c279815d0842 0x400181530836)) (q (w 0x2c00282d901be 0x40af8002800b 0x14cc3ec8015000a 0x2a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  intro h59 h80 h92 h107 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574811 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4103 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1095 18),(R u59 Z2173 59),Z3668⟩,⟨Z322,(R u18 Z1308 18),Z2541,Z3900⟩,⟨(R (R Z588 u16 16) u28 28),(R u98 (R u65 Z1692 65) 98),Z2922,Z3969⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1979 u47 47) u55 55),Z3335,Z4038⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4119 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1155 u31 31) u55 55),Z2242,Z3756⟩,⟨Z347,(R u92 Z1424 92),(R Z2644 u123 123),Z3916⟩,⟨Z634,(R u98 (R Z1745 u66 66) 98),Z3001,Z3985⟩,⟨(R u82 Z912 82),Z2020,Z3458,(R Z4054 u107 107)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4136,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1210,Z2330,Z3803⟩,⟨(R u1 Z426 1),(R (R Z1471 u31 31) u61 61),Z2710,Z3934⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1837 98),(R u59 Z3073 59),Z4005⟩,⟨(R u18 Z971 18),Z2051,Z3524,Z4070⟩⟩,⟨⟨⟨Z277,Z4154,Z277,Z277⟩,Z1230,Z2374,Z3854⟩,⟨Z518,Z1534,Z2795,Z3951⟩,⟨(R u80 Z814 80),(R u34 Z1910 34),(R u125 Z3175 125),Z4022⟩,⟨Z1048,(R Z2114 u107 107),Z3613,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1108 82),(R u59 Z2186 59),Z3684⟩,⟨Z332,(R u92 (R u82 Z1329 82) 92),(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨(R u92 Z601 92),(R u34 Z1715 34),(R u125 Z2943 125),Z3973⟩,⟨(R u82 (R u65 Z866 65) 82),Z1985,Z3351,Z4042⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4123 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1181 u95 95) u119 119),Z2268,Z3762⟩,⟨(R Z378 u16 16),(R u92 Z1429 92),Z2666,Z3921⟩,⟨Z648,(R Z1794 u107 107),(R u63 (R u59 Z3019 59) 63),Z3991⟩,⟨Z922,Z2028,Z3464,Z4058⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4140,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1214,Z2335,Z3816⟩,⟨(R u65 Z449 65),Z1500,(R (R Z2726 u55 55) u61 61),Z3938⟩,⟨(R u80 Z755 80),Z1860,(R u92 Z3117 92),Z4010⟩,⟨(R u18 Z983 18),Z2055,Z3540,Z4074⟩⟩,⟨⟨⟨Z300,Z4158,Z300,Z300⟩,Z1247,Z2435,Z3866⟩,⟨Z529,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z3957⟩,⟨(R u80 Z818 80),(R u34 Z1924 34),(R (R Z3199 u61 61) u64 64),Z4026⟩,⟨Z1057,(R u34 Z2125 34),Z3617,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4111,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),Z2224,Z3716⟩,⟨Z336,(R u59 Z1361 59),(R u98 (R u82 Z2587 82) 98),Z3908⟩,⟨Z622,(R u98 Z1730 98),Z2966,Z3977⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2009 u111 111) u119 119),Z3417,Z4046⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,Z2281,Z3771⟩,⟨(R u80 Z399 80),(R u92 Z1438 92),Z2680,Z3925⟩,⟨Z658,(R u34 Z1810 34),(R u63 (R u59 Z3029 59) 63),(R Z3996 u107 107)⟩,⟨Z948,Z2040,Z3489,Z4062⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4146,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1218,Z2343,Z3829⟩,⟨(R Z484 u2 2),Z1504,Z2756,Z3943⟩,⟨(R u80 Z806 80),Z1877,(R u127 (R u125 Z3153 125) 127),Z4014⟩,⟨(R u82 Z1000 82),Z2060,Z3559,Z4078⟩⟩,⟨⟨⟨Z308,Z4162,Z308,Z308⟩,Z1273,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3875⟩,⟨Z544,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z2906 u119 119) u128 128),Z3961⟩,⟨(R u80 Z823 80),(R u98 Z1938 98),(R Z3229 u128 128),Z4030⟩,⟨Z1071,(R u34 Z2137 34),Z3632,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4115 u107 107),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1132,Z2233,Z3735⟩,⟨Z343,Z1381,Z2623,Z3912⟩,⟨Z630,(R u98 Z1737 98),Z2989,Z3981⟩,⟨(R u82 Z906 82),Z2014,Z3439,Z4050⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4131,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1192,(R (R Z2302 u47 47) u61 61),Z3794⟩,⟨(R u1 Z417 1),(R u92 Z1446 92),Z2691,(R Z3929 u107 107)⟩,⟨(R Z694 u16 16),(R u98 Z1827 98),(R u63 (R u59 Z3036 59) 63),Z4000⟩,⟨Z962,Z2044,Z3498,Z4066⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4150,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1225,Z2357,Z3847⟩,⟨Z512,Z1513,Z2782,Z3947⟩,⟨(R u80 Z810 80),Z1893,(R u127 (R u125 Z3163 125) 127),Z4018⟩,⟨Z1023,Z2088,Z3591,(R Z4082 u107 107)⟩⟩,⟨⟨⟨Z315,Z4166,Z315,Z315⟩,(R u18 Z1293 18),Z2512,Z3895⟩,⟨(R Z560 u107 107),(R u34 (R u1 Z1666 1) 34),(R Z2911 u128 128),Z3965⟩,⟨(R u80 Z829 80),(R u98 Z1950 98),Z3323,Z4034⟩,⟨(R u18 Z1077 18),(R u98 Z2152 98),Z3641,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4104,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1100,(R u59 Z2178 59),Z3670⟩,⟨Z328,(R u92 (R u82 Z1316 82) 92),(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨(R (R Z590 u16 16) u28 28),(R u98 (R u65 Z1694 65) 98),(R u59 Z2926 59),(R Z3970 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1982 u47 47) u55 55),Z3337,(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4120 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1177 u95 95) u119 119),Z2261,Z3758⟩,⟨Z348,(R u92 Z1425 92),(R (R Z2645 u119 119) u123 123),Z3917⟩,⟨Z645,Z1746,Z3003,Z3986⟩,⟨(R u82 Z914 82),Z2021,Z3460,Z4055⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4137,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1211,Z2331,Z3806⟩,⟨(R u65 Z434 65),(R (R Z1473 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3935⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1839 98),(R u59 Z3074 59),Z4006⟩,⟨(R u18 Z973 18),Z2052,Z3527,Z4071⟩⟩,⟨⟨⟨Z281,Z4155,Z281,Z281⟩,Z1234,Z2375,Z3856⟩,⟨Z519,Z1546,Z2804,Z3952⟩,⟨(R u80 Z815 80),(R u34 Z1916 34),Z3177,(R Z4023 u107 107)⟩,⟨Z1051,(R Z2116 u107 107),Z3614,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),(R u59 Z2190 59),Z3686⟩,⟨Z333,Z1341,(R u98 (R u82 Z2577 82) 98),Z3905⟩,⟨(R u92 (R u80 Z608 80) 92),(R u34 Z1716 34),(R u125 Z2956 125),Z3974⟩,⟨(R u18 Z890 18),Z1991,Z3375,Z4043⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,Z2269,Z3763⟩,⟨(R u80 Z384 80),(R u92 Z1430 92),Z2671,Z3922⟩,⟨Z650,(R Z1796 u107 107),(R u63 (R u59 Z3023 59) 63),Z3992⟩,⟨Z934,Z2030,Z3465,Z4059⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4141,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1215,Z2337,Z3823⟩,⟨Z455,Z1501,(R u125 Z2744 125),Z3939⟩,⟨(R (R Z776 u95 95) u111 111),Z1866,(R (R Z3118 u123 123) u128 128),Z4011⟩,⟨(R u18 Z986 18),Z2056,Z3542,Z4075⟩⟩,⟨⟨⟨Z302,Z4159,Z302,Z302⟩,Z1259,Z2446,Z3868⟩,⟨Z531,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R Z2883 u55 55) u64 64),Z3958⟩,⟨(R u80 Z819 80),(R u98 Z1932 98),(R (R Z3200 u61 61) u64 64),Z4027⟩,⟨Z1063,(R u34 Z2131 34),Z3618,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4112,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1120 82),Z2228,Z3719⟩,⟨Z340,(R u92 Z1369 92),Z2594,Z3909⟩,⟨Z625,(R u98 Z1731 98),Z2971,Z3978⟩,⟨(R u82 Z901 82),(R (R Z2010 u111 111) u119 119),Z3427,Z4047⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,(R (R Z2297 u47 47) u61 61),Z3773⟩,⟨Z402,(R u92 Z1439 92),Z2681,Z3926⟩,⟨Z669,(R u34 Z1811 34),(R u63 (R u59 Z3030 59) 63),Z3997⟩,⟨Z952,Z2041,Z3493,Z4063⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4147,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1222,Z2345,Z3830⟩,⟨Z492,Z1507,Z2762,Z3944⟩,⟨(R u80 Z807 80),Z1880,(R u127 (R u125 Z3154 125) 127),Z4015⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2063,Z3560,Z4079⟩⟩,⟨⟨⟨Z309,Z4163,Z309,Z309⟩,Z1277,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3877⟩,⟨Z546,(R u92 (R u80 Z1649 80) 92),(R (R Z2907 u119 119) u128 128),Z3962⟩,⟨(R u80 Z824 80),(R u98 Z1942 98),Z3317,Z4031⟩,⟨Z1072,(R u98 Z2145 98),Z3633,Z4096⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4116 u107 107),Z88,Z88⟩,(R (R Z1151 u31 31) u55 55),Z2235,Z3738⟩,⟨Z344,(R (R Z1393 u95 95) u123 123),Z2636,Z3913⟩,⟨Z631,(R u98 Z1739 98),Z2992,Z3982⟩,⟨(R u82 Z907 82),Z2016,Z3451,Z4051⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4132,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1197,(R u125 Z2308 125),Z3799⟩,⟨(R u1 Z420 1),Z1447,Z2696,Z3930⟩,⟨(R Z695 u16 16),(R u98 Z1828 98),(R u63 (R u59 Z3037 59) 63),Z4002⟩,⟨Z963,Z2045,Z3500,Z4067⟩⟩,⟨⟨⟨Z244,Z4151,Z244,Z244⟩,Z1227,Z2368,Z3848⟩,⟨Z513,Z1515,Z2783,Z3948⟩,⟨(R u80 Z811 80),Z1894,(R u127 (R u125 Z3164 125) 127),Z4019⟩,⟨Z1037,Z2096,Z3594,Z4083⟩⟩,⟨⟨⟨Z317,Z4167,Z317,Z317⟩,(R u18 Z1297 18),Z2525,Z3896⟩,⟨(R Z562 u107 107),(R u34 (R u1 Z1668 1) 34),Z2912,Z3966⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,Z3325,Z4035⟩,⟨(R u18 Z1081 18),(R u98 Z2154 98),Z3661,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4105,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1103 82),(R u59 Z2180 59),Z3680⟩,⟨Z329,(R u92 (R u82 Z1325 82) 92),(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨(R (R Z591 u16 16) u28 28),(R u98 (R u65 Z1695 65) 98),(R u59 Z2927 59),Z3971⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1983 u47 47) u55 55),Z3339,Z4040⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4121 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1179 u95 95) u119 119),Z2265,Z3759⟩,⟨Z353,(R u92 Z1426 92),(R (R Z2646 u119 119) u123 123),Z3918⟩,⟨Z646,Z1778,Z3004,Z3987⟩,⟨(R u82 (R Z916 u66 66) 82),Z2025,Z3462,Z4056⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4138,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1212,Z2332,Z3808⟩,⟨(R u65 Z443 65),(R u125 Z1493 125),(R (R Z2722 u55 55) u61 61),Z3936⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1850,(R u59 Z3079 59),Z4008⟩,⟨(R u18 Z974 18),Z2053,Z3536,Z4072⟩⟩,⟨⟨⟨Z293,Z4156,Z293,Z293⟩,Z1235,Z2376,Z3857⟩,⟨Z521,Z1548,Z2859,Z3955⟩,⟨(R u80 Z816 80),(R u34 Z1917 34),Z3197,Z4024⟩,⟨Z1052,Z2117,Z3615,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4109,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1113 82),(R Z2192 u47 47),Z3688⟩,⟨Z334,(R u59 Z1356 59),(R u98 (R u82 Z2583 82) 98),Z3906⟩,⟨Z618,(R u34 Z1720 34),(R Z2962 u123 123),Z3975⟩,⟨(R u18 Z891 18),(R (R Z2005 u111 111) u119 119),Z3385,Z4044⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4125,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1184,(R Z2271 u107 107),Z3764⟩,⟨(R u80 Z387 80),(R u92 Z1433 92),Z2678,Z3923⟩,⟨Z656,(R u34 Z1801 34),(R u63 (R u59 Z3024 59) 63),Z3994⟩,⟨Z935,Z2031,Z3467,Z4060⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4142,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1216,Z2339,Z3826⟩,⟨Z460,Z1502,Z2753,Z3940⟩,⟨(R u80 Z804 80),Z1874,(R u127 (R u125 Z3151 125) 127),Z4012⟩,⟨(R u82 Z997 82),Z2057,Z3543,Z4076⟩⟩,⟨⟨⟨Z305,Z4160,Z305,Z305⟩,Z1262,(R (R Z2456 u47 47) u64 64),Z3873⟩,⟨Z536,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z3959⟩,⟨(R u80 Z821 80),(R u98 Z1936 98),(R (R Z3201 u61 61) u64 64),Z4028⟩,⟨Z1064,(R u34 Z2134 34),Z3619,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4113,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1121 82),Z2229,Z3724⟩,⟨Z341,(R u92 Z1370 92),(R u59 Z2602 59),Z3910⟩,⟨Z627,(R u98 Z1735 98),Z2972,Z3979⟩,⟨(R u82 Z902 82),Z2011,Z3432,Z4048⟩⟩,⟨⟨⟨Z159,Z4129,Z159,Z159⟩,Z1190,(R (R Z2299 u47 47) u61 61),Z3774⟩,⟨Z406,(R u92 Z1440 92),Z2682,Z3927⟩,⟨Z670,(R u34 Z1813 34),(R u63 (R u59 Z3031 59) 63),Z3998⟩,⟨Z960,Z2042,Z3495,Z4064⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4148,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1223,Z2348,Z3831⟩,⟨Z504,Z1509,Z2776,Z3945⟩,⟨(R u80 Z808 80),Z1882,(R u127 (R u125 Z3161 125) 127),Z4016⟩,⟨(R u82 Z1009 82),Z2064,Z3561,Z4080⟩⟩,⟨⟨⟨Z310,Z4164,Z310,Z310⟩,Z1286,(R (R Z2482 u111 111) u128 128),Z3879⟩,⟨Z550,Z1659,(R (R Z2909 u119 119) u128 128),Z3963⟩,⟨(R u80 Z825 80),(R u98 Z1943 98),Z3318,Z4032⟩,⟨Z1074,(R u98 Z2148 98),Z3637,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4117 u107 107),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1153 u31 31) u55 55),Z2240,Z3739⟩,⟨Z345,(R u92 Z1421 92),(R (R Z2641 u119 119) u123 123),Z3914⟩,⟨Z632,(R u98 Z1740 98),Z2994,Z3983⟩,⟨(R u82 Z909 82),Z2017,Z3452,Z4052⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4134,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1200,(R Z2324 u111 111),Z3800⟩,⟨(R u1 Z423 1),(R (R Z1469 u31 31) u61 61),Z2699,Z3931⟩,⟨Z722,(R u98 Z1829 98),(R u59 Z3042 59),Z4003⟩,⟨Z964,Z2046,Z3505,(R Z4068 u107 107)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4152,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1228,Z2370,Z3849⟩,⟨Z516,Z1516,Z2793,Z3949⟩,⟨(R u80 Z812 80),Z1903,(R u127 (R u125 Z3165 125) 127),Z4020⟩,⟨Z1038,Z2100,Z3595,Z4084⟩⟩,⟨⟨Z318,(R u18 Z1305 18),Z2537,Z3897⟩,⟨(R Z564 u107 107),(R u34 (R u1 Z1669 1) 34),(R u59 Z2915 59),Z3967⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,Z3327,Z4036⟩,⟨(R u18 Z1087 18),(R u98 Z2158 98),Z3663,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4106,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),(R u59 Z2184 59),Z3682⟩,⟨Z330,(R u92 (R u82 Z1328 82) 92),(R u34 (R u18 Z2560 18) 34),Z3903⟩,⟨(R u92 (R u80 Z597 80) 92),(R u34 Z1714 34),(R u59 Z2928 59),Z3972⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1984 u47 47) u55 55),Z3341,Z4041⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4122 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1180 u95 95) u119 119),Z2266,Z3761⟩,⟨Z369,(R u92 Z1427 92),Z2647,Z3919⟩,⟨Z647,Z1791,Z3016,Z3988⟩,⟨Z917,Z2027,Z3463,Z4057⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4139,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1213,Z2333,Z3809⟩,⟨(R u65 Z447 65),(R Z1494 u95 95),(R (R Z2724 u55 55) u61 61),Z3937⟩,⟨(R (R Z750 u31 31) u47 47),Z1852,(R u92 Z3112 92),Z4009⟩,⟨(R u18 Z982 18),Z2054,Z3538,Z4073⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4157,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1236,Z2380,Z3861⟩,⟨Z522,Z1606,(R (R Z2880 u55 55) u64 64),Z3956⟩,⟨(R u80 Z817 80),(R u34 Z1923 34),(R (R Z3198 u61 61) u64 64),Z4025⟩,⟨Z1053,(R u34 Z2122 34),Z3616,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4110,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1114 82),Z2223,Z3697⟩,⟨Z335,(R u59 Z1357 59),(R u98 (R u82 Z2586 82) 98),(R Z3907 u107 107)⟩,⟨Z621,(R u34 (R Z1729 u2 2) 34),Z2965,Z3976⟩,⟨(R u18 Z894 18),(R (R Z2008 u111 111) u119 119),Z3395,Z4045⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1186,Z2276,Z3767⟩,⟨(R u80 Z388 80),(R u92 Z1436 92),Z2679,Z3924⟩,⟨Z657,(R u34 Z1803 34),(R u63 (R u59 Z3025 59) 63),(R Z3995 u107 107)⟩,⟨Z941,Z2039,Z3488,Z4061⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4144,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1217,Z2341,Z3827⟩,⟨Z471,Z1503,Z2755,Z3942⟩,⟨(R u80 Z805 80),Z1875,(R u127 (R u125 Z3152 125) 127),Z4013⟩,⟨(R u92 (R u82 Z998 82) 92),Z2059,Z3553,Z4077⟩⟩,⟨⟨⟨Z306,Z4161,Z306,Z306⟩,Z1265,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3874⟩,⟨Z541,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z2904,Z3960⟩,⟨(R u80 Z822 80),(R u98 Z1937 98),(R u125 Z3211 125),Z4029⟩,⟨Z1065,(R u34 Z2135 34),Z3620,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4114 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,Z2230,Z3733⟩,⟨Z342,(R u92 Z1375 92),(R u59 Z2603 59),Z3911⟩,⟨Z628,(R u98 Z1736 98),Z2978,Z3980⟩,⟨(R u82 Z903 82),Z2013,Z3434,Z4049⟩⟩,⟨⟨⟨Z161,Z4130,Z161,Z161⟩,Z1191,(R (R Z2300 u47 47) u61 61),Z3793⟩,⟨(R u1 Z411 1),(R u92 Z1441 92),Z2690,Z3928⟩,⟨Z690,(R u98 Z1826 98),(R u63 (R u59 Z3035 59) 63),Z3999⟩,⟨Z961,Z2043,Z3496,Z4065⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4149,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2356,Z3832⟩,⟨(R Z509 u66 66),Z1510,Z2781,Z3946⟩,⟨(R u80 Z809 80),Z1892,(R u127 (R u125 Z3162 125) 127),Z4017⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2065,Z3589,(R Z4081 u107 107)⟩⟩,⟨⟨⟨Z314,Z4165,Z314,Z314⟩,Z1288,Z2488,Z3881⟩,⟨Z555,(R u34 (R u1 Z1663 1) 34),(R (R Z2910 u119 119) u128 128),Z3964⟩,⟨(R u80 Z828 80),(R u98 Z1948 98),Z3321,Z4033⟩,⟨Z1076,(R u98 Z2151 98),Z3639,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4118 u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1154 u31 31) u55 55),Z2241,Z3741⟩,⟨Z346,(R u92 Z1423 92),(R (R Z2642 u119 119) u123 123),Z3915⟩,⟨Z633,(R u98 Z1742 98),Z2995,Z3984⟩,⟨(R u82 Z910 82),Z2019,Z3456,Z4053⟩⟩,⟨⟨⟨Z194,Z4135,Z194,Z194⟩,Z1202,Z2329,Z3801⟩,⟨(R u1 Z424 1),(R (R Z1470 u31 31) u61 61),Z2700,Z3932⟩,⟨Z724,(R u98 Z1836 98),Z3071,Z4004⟩,⟨Z966,Z2047,Z3519,Z4069⟩⟩,⟨⟨⟨Z275,Z4153,Z275,Z275⟩,Z1229,Z2371,Z3852⟩,⟨Z517,Z1532,Z2794,(R Z3950 u107 107)⟩,⟨(R u80 Z813 80),Z1905,(R u127 (R u125 Z3166 125) 127),Z4021⟩,⟨Z1044,(R Z2112 u107 107),Z3596,Z4085⟩⟩,⟨⟨Z320,(R u18 Z1306 18),Z2539,Z3899⟩,⟨Z565,(R u98 (R u65 Z1689 65) 98),(R u59 Z2916 59),Z3968⟩,⟨(R u18 (R u1 Z838 1) 18),Z1962,Z3328,Z4037⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3665,Z4102⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
