import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 11677491246) (lf 155659) (lf 155659)) (lf 102266259734699) (lf 132506252353743) (lf 712759)) (node (node (lf 5570207763) (lf 117661569302606) (lf 5570207763) (lf 5570207763)) (lf 133603213615283) (lf 66526963769417) (lf 3162407)) (node (lf 85231410240267290920763402) (lf 103366643826842) (lf 1585320401054597152) (lf 3514795)) (node (lf 123705863954585) (lf 15638012103) (lf 68727060930637) (lf 102264782405656))) (node (node (node (lf 11342585993) (lf 113261912113206) (lf 11342585993) (lf 11342585993)) (lf 15906218155) (lf 120410953392339) (lf 16980549869)) (node (node (lf 47832447000599) (lf 128657222615126) (lf 47832447000599) (lf 47832447000599)) (lf 12148170901) (lf 1558295504352788506) (lf 3211577)) (node (lf 86322065875085) (lf 103916399599773) (lf 893029) (lf 3285391)) (node (lf 1417385) (lf 129207314784459) (lf 9298240007367613317292) (lf 100066027552796))) (node (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 14832804051) (lf 3350935)) (node (node (lf 31337759301653) (lf 128657893703776) (lf 31337759301653) (lf 31337759301653)) (lf 100617327796375) (lf 53332555767837) (lf 3195205)) (node (lf 88521357615247) (lf 680003) (lf 127558852591782) (lf 3449251)) (node (lf 15503581351) (lf 15906513101) (lf 64329148424243) (lf 95668115193886))) (node (node (node (lf 13892968591) (lf 15704342592) (lf 13892968591) (lf 13892968591)) (lf 62126769446953) (lf 119311441748119) (lf 3375389)) (node (node (lf 7969822190145161576596) (lf 16913309820) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023577) (lf 123709890863261) (lf 3342675)) (node (lf 53328528793617) (lf 14430052551) (lf 59930564976683) (lf 9664200720)) (node (lf 12416524425) (lf 53331750412365) (lf 68727597867061) (lf 138549069316126)))) (node (node (node (node (lf 1368201) (lf 123156980039726) (lf 1368201) (lf 1368201)) (lf 3288703019) (lf 123709085556881) (lf 8121131065)) (node (node (lf 3422773267) (lf 15369617486) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 123709622509781) (lf 3244331)) (node (lf 120409073885339) (lf 35738222026805) (lf 15101272225) (lf 3228003)) (node (lf 123705863938193) (lf 15638143177) (lf 110016824881924623227781164) (lf 117657945423896))) (node (node (node (lf 110511187435657) (lf 12214640694) (lf 110511187435657) (lf 110511187435657)) (lf 12684992653) (lf 119861130461395) (lf 1139544861982818492)) (node (node (lf 10256777044238889312274) (lf 138552827412566) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 16443187381) (lf 120960977617098) (lf 3506491)) (node (lf 121508719763613) (lf 139100905906333) (lf 1941733) (lf 3457393)) (node (lf 1876141) (lf 128657491853515) (lf 1657386792527724592) (lf 113260167282716))) (node (node (node (lf 43433863553039) (lf 126456320278586) (lf 43433863553039) (lf 43433863553039)) (lf 96768768655502) (lf 16443449557) (lf 3547567)) (node (node (lf 84628054252200188107194376) (lf 138553498501216) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 828762948696850582) (lf 105181121517887267174711324) (lf 3342661)) (node (lf 87971601793166) (lf 1679561) (lf 66528037642313) (lf 3391869)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 134706483585203) (lf 10603749406))) (node (node (node (lf 82209907429036952849072136) (lf 16912449600) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524493969) (lf 118761685926038) (lf 3359007)) (node (node (lf 1269787) (lf 15436021862) (lf 1269787) (lf 1269787)) (lf 101717040857256) (lf 9298167940976811344076) (lf 3359067)) (node (lf 53328528777241) (lf 15503843527) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 1400875) (lf 53331750412305) (lf 134706483601589) (lf 13825064995)))) (node (node (node (node (lf 1630351) (lf 128654538260526) (lf 1630351) (lf 1630351)) (lf 3288702989) (lf 132505178546321) (lf 66528306077785)) (node (node (lf 99516339658901) (lf 133054732320846) (lf 99516339658901) (lf 99516339658901)) (lf 4094107701) (lf 119311441666201) (lf 3408175)) (node (lf 119859250954395) (lf 68723570860085) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 319523) (lf 1663051) (lf 139104127639757) (lf 126454038577176))) (node (node (node (lf 2885902347) (lf 131953610063926) (lf 2885902347) (lf 2885902347)) (lf 1433647) (lf 5973385299) (lf 16913400032)) (node (node (lf 12282175639) (lf 126458467762266) (lf 12282175639) (lf 12282175639)) (lf 1499191) (lf 1810525) (lf 3375425)) (node (lf 8117414157133615939732) (lf 35737953509409) (lf 7047274535) (lf 3309941)) (node (lf 10847144912192706764834) (lf 7315529805) (lf 16175177905) (lf 15369207836))) (node (node (node (lf 10671497359) (lf 138550948364346) (lf 10671497359) (lf 10671497359)) (lf 35737416622121) (lf 1761367) (lf 3178773)) (node (node (lf 119307817394325) (lf 15705350250) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558581) (lf 139103053766869) (lf 3342667)) (node (lf 18144022470681) (lf 1876173) (lf 108807751456828358694338600) (lf 3539325)) (node (lf 3825541129) (lf 1504246261309030414) (lf 134156727763122) (lf 123155906297886))) (node (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030800529) (lf 1777753) (lf 3490079)) (node (node (lf 50031738724379) (lf 138554169589866) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272303001642) (lf 9298154428528259072156) (lf 3539291)) (node (lf 35736342700049) (lf 7047028807) (lf 129758144512202) (lf 131951059927056)) (node (lf 58827831894059) (lf 53331750363153) (lf 991335) (lf 15435874339)))) (node (node (node (node (lf 891803995751956616) (lf 138550143057966) (lf 891803995751956616) (lf 891803995751956616)) (lf 7315234829) (lf 1728595) (lf 1711436585663037532)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 7852236853) (lf 1794139) (lf 3162419)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 133056343867619) (lf 3506539)) (node (lf 434211) (lf 58829174300683) (lf 132507057627309) (lf 10201530392))) (node (node (node (lf 112710479126669) (lf 12482773050) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899384334) (lf 5973385237) (lf 3227907)) (node (node (lf 14429708439) (lf 14630715482) (lf 14429708439) (lf 14429708439)) (lf 3691405351) (lf 53332555816989) (lf 3506497)) (node (lf 1288047087694594070) (lf 1441187618644951072) (lf 127008828350631) (lf 3309943)) (node (lf 127005875314855) (lf 14832738507) (lf 16174948529) (lf 133051376877596))) (node (node (node (lf 113810124972175) (lf 14630469696) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688721) (lf 5839151127) (lf 3424537)) (node (node (lf 119309428072601) (lf 16242221170) (lf 119309428072601) (lf 119309428072601)) (lf 35737953542169) (lf 139103053766813) (lf 3490127)) (node (lf 18144022437905) (lf 118211393167559) (lf 1049465172316979368) (lf 86871082516496)) (node (lf 15637749927) (lf 114363102478478) (lf 68727597867123) (lf 128653464518686))) (node (node (node (lf 7674638256168252850312) (lf 16107044931) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878454323) (lf 53332287348761) (lf 3227941)) (node (node (lf 50029859659787) (lf 16241328242) (lf 50029859659787) (lf 50029859659787)) (lf 103916399648939) (lf 53332555800609) (lf 3408225)) (node (lf 88521357631641) (lf 5436416009) (lf 1941613) (lf 85772107743256)) (node (lf 102816082665643) (lf 114912858316945) (lf 942167) (lf 983075))))) (node (node (node (node (node (lf 1161964990027153418) (lf 113261375242286) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 128654538801323) (lf 123709085573265) (lf 13798705061769037660214)) (node (node (lf 1812127763) (lf 119860592590926) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 53332287234073) (lf 3211559)) (node (lf 85232590957988797898440714) (lf 103366643761306) (lf 15101305049) (lf 3539297)) (node (lf 123705863954577) (lf 13490512009) (lf 68727060930605) (lf 10201071640))) (node (node (node (lf 13490069641) (lf 117659958689846) (lf 13490069641) (lf 13490069641)) (lf 12685025453) (lf 133605092925651) (lf 16980549853)) (node (node (lf 30238650327059) (lf 131955757547606) (lf 30238650327059) (lf 30238650327059)) (lf 16443154611) (lf 121510733439131) (lf 3359035)) (node (lf 121506572230805) (lf 139100906021037) (lf 958565) (lf 3375473)) (node (lf 1482921) (lf 129207314800843) (lf 1974385) (lf 102265050841116))) (node (node (node (lf 17043571204107) (lf 123157785346106) (lf 17043571204107) (lf 17043571204107)) (lf 96768768688294) (lf 16443416787) (lf 3449251)) (node (node (lf 84628054144109948558278664) (lf 131956428636256) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 828762948696850582) (lf 68725987057741) (lf 3227973)) (node (lf 720663361889681550) (lf 811075) (lf 127008761233574) (lf 3187075)) (node (lf 15503646887) (lf 14027432077) (lf 7718330419) (lf 100066161770526))) (node (node (node (lf 113811198828687) (lf 16107044928) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446929) (lf 119311441649815) (lf 3391773)) (node (node (lf 7969822186296669536392) (lf 128658296356966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94300641405253634983526424) (lf 139103322218653) (lf 3359063)) (node (lf 53330676293663) (lf 15503794375) (lf 1630362445917470794) (lf 9664225296)) (node (lf 15637881001) (lf 53331750412361) (lf 112434528969722038816768052) (lf 11677319203)))) (node (node (node (node (lf 1630345) (lf 11677769774) (lf 1630345) (lf 1630345)) (lf 4094009387) (lf 132505178579089) (lf 8121032793)) (node (node (lf 5570256915) (lf 126457662455886) (lf 5570256915) (lf 5570256915)) (lf 3825639475) (lf 119311441764505) (lf 3309867)) (node (lf 120409073901723) (lf 35738222026797) (lf 1013430876934635680) (lf 3309923)) (node (lf 123705863905425) (lf 14564270217) (lf 139104396091627) (lf 119856968712216))) (node (node (node (lf 900812294652559497) (lf 15369420854) (lf 900812294652559497) (lf 900812294652559497)) (lf 15906349229) (lf 133055538430163) (lf 2072817)) (node (node (lf 10671562903) (lf 123159932829786) (lf 10671562903) (lf 10671562903)) (lf 12685058197) (lf 120960977617050) (lf 3522875)) (node (lf 121506572181645) (lf 1135011022429913260) (lf 2007269) (lf 3482023)) (node (lf 1876149) (lf 128657491869899) (lf 1657386792259289136) (lf 117658213859356))) (node (node (node (lf 25840603750411) (lf 128655343566906) (lf 25840603750411) (lf 25840603750411)) (lf 96218677297294) (lf 16443482325) (lf 3383707)) (node (node (lf 101715094462613) (lf 15435874405) (lf 101715094462613) (lf 101715094462613)) (lf 101167352037526) (lf 123709890978005) (lf 3162439)) (node (lf 87971601760398) (lf 1745097) (lf 66528037642281) (lf 3416479)) (node (lf 7046766631) (lf 1695823) (lf 133605898215603) (lf 113260301500446))) (node (node (node (lf 82209907429036952849055752) (lf 13825065027) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030849705) (lf 972895731106496662) (lf 3408159)) (node (node (lf 17044376608779) (lf 138553901154406) (lf 17044376608779) (lf 17044376608779)) (lf 101716906541208) (lf 8265136760400524181660) (lf 3391835)) (node (lf 35736342732817) (lf 15503909063) (lf 130307900334251) (lf 123154966773776)) (node (lf 32438747504683) (lf 62127843434513) (lf 1103514964915290292) (lf 14362001443)))) (node (node (node (node (lf 1368215) (lf 131953073193006) (lf 1368215) (lf 1368215)) (lf 7315267629) (lf 8855446076609906966728) (lf 66527500640313)) (node (node (lf 117108525703317) (lf 13825409102) (lf 117108525703317) (lf 117108525703317)) (lf 3825639445) (lf 123709622493337) (lf 3457327)) (node (lf 119859250970779) (lf 68723570860061) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 352291) (lf 50033081294923) (lf 139104127639725) (lf 128653061865496))) (node (node (node (lf 5033385995) (lf 133053121708086) (lf 5033385995) (lf 5033385995)) (lf 26941189349391) (lf 7852433491) (lf 3162371)) (node (node (lf 14429659287) (lf 128657491050586) (lf 14429659287) (lf 14429659287)) (lf 3825655859) (lf 53332555817045) (lf 3408193)) (node (lf 8117414157133615939724) (lf 1441187618913452080) (lf 6912794663) (lf 3342709)) (node (lf 100617059377319) (lf 5436448781) (lf 16175145169) (lf 126454307012636))) (node (node (node (lf 11745239183) (lf 548928) (lf 11745239183) (lf 11745239183)) (lf 62125695688745) (lf 5973401683) (lf 3211543)) (node (node (lf 119307280490633) (lf 16107044965) (lf 119307280490633) (lf 119307280490633)) (lf 35737953558553) (lf 121510733455517) (lf 3359055)) (node (lf 18144022470673) (lf 125358554317000) (lf 132506789404873) (lf 3383707)) (node (lf 7046897705) (lf 1504245711217672206) (lf 1099011914909499570) (lf 10604027934))) (node (node (node (lf 7674566190327676371080) (lf 1876035) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1080961229026328744) (lf 53332287348821) (lf 3522847)) (node (node (lf 32437673615379) (lf 133057014022256) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272303001626) (lf 9298167940976408625308) (lf 3244381)) (node (lf 53328528744465) (lf 4899528713) (lf 129758144512170) (lf 133050571571216)) (node (lf 58827026554891) (lf 62128917192721) (lf 991319) (lf 15704342563)))) (node (node (node (node (lf 40133852274697) (lf 102266795671606) (lf 40133852274697) (lf 40133852274697)) (lf 11879686315) (lf 50033618231379) (lf 1711436585663037500)) (node (node (lf 17044108140563) (lf 14362124374) (lf 17044108140563) (lf 17044108140563)) (lf 93091568025198314593337364) (lf 1558296054712647754) (lf 3309875)) (node (lf 85837127663781805736280076) (lf 95509714816837451367415836) (lf 133056612303075) (lf 3539307)) (node (lf 434217) (lf 99739700883462732043010058) (lf 9298240007368016167116) (lf 138548666662936))) (node (node (node (lf 112711552966797) (lf 12482797626) (lf 112711552966797) (lf 112711552966797)) (lf 1360112928808026126) (lf 6241820693) (lf 3260675)) (node (node (lf 118209782210711) (lf 138553095848026) (lf 118209782210711) (lf 118209782210711)) (lf 3691405335) (lf 68725718605909) (lf 3522881)) (node (lf 1288047087694594062) (lf 11806208974138999439392) (lf 127558852821190) (lf 3342711)) (node (lf 15503532199) (lf 15906480331) (lf 1085497268139327664) (lf 10469965852))) (node (node (node (lf 113811198713999) (lf 15033172032) (lf 113811198713999) (lf 113811198713999)) (lf 35737416605713) (lf 5839052823) (lf 3490073)) (node (node (lf 119309428007049) (lf 983141) (lf 119309428007049) (lf 119309428007049)) (lf 66524816023605) (lf 139103322218709) (lf 3539279)) (node (lf 35736342749209) (lf 127007486189767) (lf 1080992018976014504) (lf 95667175669776)) (node (lf 12416589993) (lf 114363102445710) (lf 68727329415253) (lf 131951999451166))) (node (node (node (lf 7674638256168252833928) (lf 16241279043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92487031301390908245950482) (lf 66526426882073) (lf 3260709)) (node (node (lf 50031738740763) (lf 138554706460786) (lf 50031738740763) (lf 50031738740763)) (lf 103916399583387) (lf 1585320401323098192) (lf 3440993)) (node (lf 88521357631633) (lf 7047159881) (lf 68727060930667) (lf 86871619387416)) (node (lf 129204361732267) (lf 123709085573321) (lf 942135) (lf 100067235512366))))) (node (node (node (node (node (lf 1171593) (lf 117659421818926) (lf 1171593) (lf 1171593)) (lf 128655344107691) (lf 132505178595473) (lf 8121131113)) (node (node (lf 3422740499) (lf 123159127523406) (lf 3422740499) (lf 3422740499)) (lf 102266796671155) (lf 66526963769369) (lf 3309863)) (node (lf 102815008792731) (lf 102816283967642) (lf 15101304993) (lf 3162467)) (node (lf 88521223381137) (lf 14564335817) (lf 110016382146554406048989228) (lf 10201096216))) (node (node (node (lf 13490135177) (lf 119858981978166) (lf 13490135177) (lf 13490135177)) (lf 11879686285) (lf 133605361361107) (lf 16980549821)) (node (node (lf 47830836371475) (lf 133055269191766) (lf 47830836371475) (lf 47830836371475)) (lf 12685090997) (lf 121510733373595) (lf 3391803)) (node (lf 103914386186381) (lf 139100906021021) (lf 1876195) (lf 3408241)) (node (lf 1876137) (lf 119860593524939) (lf 1657386792527921232) (lf 10469507100))) (node (node (node (lf 25840603766799) (lf 12483076154) (lf 25840603766799) (lf 25840603766799)) (lf 792729753094504590) (lf 14295916693) (lf 3482023)) (node (node (lf 84628054252200188107210772) (lf 133055940280416) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101167352135846) (lf 53332555702301) (lf 3260741)) (node (lf 720663361889681550) (lf 696393) (lf 1908841) (lf 3219847)) (node (lf 1384489) (lf 15906611405) (lf 134706483716307) (lf 102265185058846))) (node (node (node (lf 1187857) (lf 16241279040) (lf 1187857) (lf 1187857)) (lf 97318524526737) (lf 118211661586583) (lf 3490077)) (node (node (lf 7969822190145161576584) (lf 131956831289446) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974297) (lf 139103053717661) (lf 3211609)) (node (lf 18143888220177) (lf 127008023109831) (lf 1630362445917470762) (lf 113259361976336)) (node (lf 15637749897) (lf 62127843434569) (lf 139104664576213) (lf 12214255651)))) (node (node (node (node (lf 1237135) (lf 15369355310) (lf 1237135) (lf 1237135)) (lf 7315234859) (lf 132506252353737) (lf 8121032761)) (node (node (lf 5570453523) (lf 128656685744206) (lf 5570453523) (lf 5570453523)) (lf 4094074931) (lf 123709622509769) (lf 3326251)) (node (lf 102265185861787) (lf 35738222026781) (lf 1859683) (lf 3342691)) (node (lf 1008894837821472912) (lf 15638012041) (lf 132507057873101) (lf 123155503644696))) (node (node (node (lf 1812045835) (lf 126456051843126) (lf 1812045835) (lf 1812045835)) (lf 15906218125) (lf 133055538446547) (lf 2072801)) (node (node (lf 100615985504407) (lf 14630559834) (lf 100615985504407) (lf 100615985504407)) (lf 16443220149) (lf 120960977551514) (lf 3277117)) (node (lf 6936696433977169445004) (lf 1135011022027194524) (lf 1892455) (lf 3506545)) (node (lf 125356406571176) (lf 6241755211) (lf 16175177961) (lf 119857237147676))) (node (node (node (lf 43432789794827) (lf 131953878499386) (lf 43432789794827) (lf 43432789794827)) (lf 1450033) (lf 14832803989) (lf 3178761)) (node (node (lf 119307817394327) (lf 15436914790) (lf 119307817394327) (lf 119307817394327)) (lf 100617260679318) (lf 123709890977997) (lf 3211591)) (node (lf 87421510402190) (lf 1876169) (lf 62129453998121) (lf 3473789)) (node (lf 3825606697) (lf 1504246261309063238) (lf 134156727894226) (lf 117658348077086))) (node (node (node (lf 114908697059465) (lf 14362001475) (lf 114908697059465) (lf 114908697059465)) (lf 132503030849681) (lf 118761685827734) (lf 3440927)) (node (node (lf 32437673631771) (lf 131957099724906) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 9298167940976811344028) (lf 3473755)) (node (lf 53328528777233) (lf 1646665) (lf 130307900137643) (lf 126453501706256)) (node (lf 58827026571307) (lf 62128917192781) (lf 1135041811574325428) (lf 14630469667)))) (node (node (node (node (lf 1630359) (lf 133052584837166) (lf 1630359) (lf 1630359)) (lf 4094009357) (lf 8265082710607389065360) (lf 13872496542763149099064)) (node (node (lf 116560313385109) (lf 138552290541646) (lf 116560313385109) (lf 116560313385109)) (lf 7852204085) (lf 123709622395033) (lf 3506479)) (node (lf 1286173) (lf 68723839311925) (lf 133606435250403) (lf 3391851)) (node (lf 417827) (lf 58829979639883) (lf 130307900154029) (lf 131951596797976))) (node (node (node (lf 24740957921293) (lf 12214796342) (lf 24740957921293) (lf 24740957921293)) (lf 1360113478899417126) (lf 6241853525) (lf 3187075)) (node (node (lf 118209782161559) (lf 131956025983066) (lf 118209782161559) (lf 118209782161559)) (lf 3825655847) (lf 53332555817037) (lf 3440961)) (node (lf 8117414157133615890572) (lf 1441187618913452064) (lf 128108608643271) (lf 3252619)) (node (lf 127005338443943) (lf 7315628109) (lf 16175145137) (lf 128653330300956))) (node (node (node (lf 13892722831) (lf 13825065024) (lf 13892722831) (lf 13892722831)) (lf 35737416622097) (lf 5973401671) (lf 3277079)) (node (node (lf 119309428007061) (lf 16108003440) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023607) (lf 139103053766861) (lf 3408207)) (node (lf 35736342749213) (lf 1630279) (lf 132506789404841) (lf 83572547584016)) (node (lf 11879653543) (lf 114912858300615) (lf 133605831098546) (lf 15369224222))) (node (node (node (lf 7674638247921714299016) (lf 15435874371) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1080961228892078224) (lf 53332287348809) (lf 3178789)) (node (node (lf 50029859659795) (lf 16107110512) (lf 50029859659795) (lf 50029859659795)) (lf 1414163272302936090) (lf 1843297) (lf 3318163)) (node (lf 53330676293657) (lf 5973352521) (lf 129758144315562) (lf 9664659472)) (node (lf 58827831861259) (lf 123709085573325) (lf 991287) (lf 16107044899)))) (node (node (node (node (lf 1188989886728896521) (lf 12214337590) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12684992683) (lf 50033618214931) (lf 1711436585662906428)) (node (node (lf 30238650343447) (lf 15369683030) (lf 30238650343447) (lf 30238650343447)) (lf 12416622771) (lf 1558296054712647706) (lf 3326259)) (node (lf 103914654638235) (lf 103916399665309) (lf 827491) (lf 3244397)) (node (lf 434221) (lf 120410416455883) (lf 9298240007368016167084) (lf 86871887822876))) (node (node (node (lf 94568470151309) (lf 113262180548666) (lf 94568470151309) (lf 94568470151309)) (lf 97318524510375) (lf 7852433429) (lf 3293443)) (node (node (lf 14429905047) (lf 15369764960) (lf 14429905047) (lf 14429905047)) (lf 3691307031) (lf 68725718605853) (lf 3547567)) (node (lf 1288047087694561294) (lf 581699) (lf 127558852821158) (lf 3375481)) (node (lf 12282355879) (lf 13758980237) (lf 1990771) (lf 138548935098396))) (node (node (node (lf 11745353871) (lf 1876032) (lf 11745353871) (lf 11745353871)) (lf 62126769446957) (lf 12617969311018801217558) (lf 3522841)) (node (node (lf 6789122479188201341064) (lf 1876088) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953443865) (lf 123709890928797) (lf 3162451)) (node (lf 53328528793625) (lf 13893181639) (lf 1925227) (lf 100065222246416)) (node (lf 11879653513) (lf 113813011087502) (lf 68727329415221) (lf 133051511095326))) (node (node (node (lf 1543675923) (lf 983107) (lf 1543675923) (lf 1543675923)) (lf 102816619602099) (lf 66526963769429) (lf 3309861)) (node (node (lf 50031738707987) (lf 16912449656) (lf 50031738707987) (lf 50031738707987)) (lf 102816351084699) (lf 1585320401323098144) (lf 3473761)) (node (lf 123705863954589) (lf 14027399367) (lf 62129722712141) (lf 95667712540696)) (node (lf 129205167038635) (lf 132505178595529) (lf 843863) (lf 102266258800686))))) (node (node (node (node (node (lf 1237129) (lf 119858445107246) (lf 1237129) (lf 1237129)) (lf 1417261) (lf 132506252353741) (lf 8121131097)) (node (node (lf 5570224147) (lf 13825253454) (lf 5570224147) (lf 5570224147)) (lf 133053390684339) (lf 103972048106303450790821912) (lf 3326247)) (node (lf 120407194837147) (lf 1548349) (lf 15101272273) (lf 3195235)) (node (lf 123705863938201) (lf 15638077641) (lf 110016824868412175078228012) (lf 113259898847256))) (node (node (node (lf 92919001391241) (lf 123157516910646) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 133605361377491) (lf 16980484317)) (node (node (lf 47832447049751) (lf 14362280022) (lf 47832447049751) (lf 47832447049751)) (lf 12416622741) (lf 120410684874907) (lf 3473723)) (node (lf 121506572230797) (lf 139100905971869) (lf 1908965) (lf 3441009)) (node (lf 1482925) (lf 128656686547147) (lf 1657386792527921200) (lf 10469531676))) (node (node (node (lf 43432789811215) (lf 15369453626) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688270) (lf 14832836821) (lf 3514795)) (node (node (lf 84628054252200188107210760) (lf 15033368672) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101167352135830) (lf 68725987057693) (lf 3293509)) (node (lf 87971601793174) (lf 11953940565911115726914) (lf 66528037642343) (lf 3375485)) (node (lf 3288670247) (lf 14832738445) (lf 134706483716275) (lf 10603724830))) (node (node (node (lf 82209907429036952849072140) (lf 983104) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030849709) (lf 118761685926086) (lf 3522845)) (node (node (lf 7969822190145161560200) (lf 133056342933606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107875993) (lf 139103053652125) (lf 3293529)) (node (lf 35736342732825) (lf 14430101703) (lf 1630362445917274154) (lf 117657408552976)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 139104664576181) (lf 12482723875)))) (node (node (node (node (lf 1368207) (lf 126455514972206) (lf 1368207) (lf 1368207)) (lf 4094042157) (lf 123709085524113) (lf 8120901689)) (node (node (lf 10182981059645553156114) (lf 131955220676686) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852171315) (lf 123709622509721) (lf 3359023)) (node (lf 119857371906203) (lf 68723839311931) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 1008894837687255184) (lf 8560262142083443769480) (lf 132507057873069) (lf 15369175064))) (node (node (node (lf 1812062219) (lf 128655075131446) (lf 1812062219) (lf 1812062219)) (lf 8707709976289488486540) (lf 1744981) (lf 1974497)) (node (node (lf 118208171548823) (lf 15369715802) (lf 118208171548823) (lf 118208171548823)) (lf 9002857885867424759956) (lf 120410617757850) (lf 3350935)) (node (lf 8117288054694580748428) (lf 35738222010417) (lf 7047274567) (lf 3539313)) (node (lf 1368103) (lf 6241787981) (lf 16175177937) (lf 123155772080156))) (node (node (node (lf 43433863667727) (lf 12483231802) (lf 43433863667727) (lf 43433863667727)) (lf 35737416622125) (lf 9003002018649834406036) (lf 3522833)) (node (node (lf 119309428007063) (lf 15704342629) (lf 119309428007063) (lf 119309428007063)) (lf 1515577) (lf 123709890977949) (lf 3342663)) (node (lf 1318945) (lf 1745101) (lf 108807456308923179341512744) (lf 3506557)) (node (lf 3288670217) (lf 1504246261309063182) (lf 134156727894194) (lf 119857371365406))) (node (node (node (lf 114908697043081) (lf 14630469699) (lf 114908697043081) (lf 114908697043081)) (lf 132503030833297) (lf 118211594469526) (lf 3473695)) (node (node (lf 50029859676187) (lf 15704457322) (lf 50029859676187) (lf 50029859676187)) (lf 33539064422427) (lf 9298167940976811278492) (lf 3490139)) (node (lf 53330676293661) (lf 5973286983) (lf 129207851638955) (lf 128652524994576)) (node (lf 58827831877675) (lf 62128917192777) (lf 991347) (lf 1876003)))) (node (node (node (node (lf 1630375) (lf 11677925422) (lf 1630375) (lf 1630375)) (lf 7315365933) (lf 8855446076609772716176) (lf 2072701)) (node (node (lf 116560313417877) (lf 119861129461846) (lf 116560313417877) (lf 116560313417877)) (lf 4094074901) (lf 1008925627771322520) (lf 3522863)) (node (lf 51131384569877) (lf 68723839311917) (lf 128658297356515) (lf 3457387)) (node (lf 811043) (lf 50033081278475) (lf 139104396091597) (lf 133051108442136))) (node (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417102) (lf 7852466261) (lf 3195139)) (node (node (lf 12282224791) (lf 133055537627226) (lf 12282224791) (lf 12282224791)) (lf 3825655831) (lf 68725987057755) (lf 3473729)) (node (lf 1302559) (lf 1441187618913386528) (lf 128108608413863) (lf 3277175)) (node (lf 12282306727) (lf 14027432139) (lf 132506789224625) (lf 131951865233436))) (node (node (node (lf 96217938927759) (lf 14362001472) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446959) (lf 5973401623) (lf 3375385)) (node (node (lf 119307817394313) (lf 16241279077) (lf 119307817394313) (lf 119307817394313)) (lf 66524279136281) (lf 121510733389981) (lf 3457359)) (node (lf 53328528793629) (lf 12027736550504451858498) (lf 128108608430249) (lf 85771570872336)) (node (lf 12416524455) (lf 114363102478534) (lf 2007157) (lf 126454441230366))) (node (node (node (lf 7674638256168252850316) (lf 15704342595) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 66526963769431) (lf 3195173)) (node (node (lf 32437673615371) (lf 138554572243056) (lf 32437673615371) (lf 32437673615371)) (lf 1414162721943142426) (lf 53332555800657) (lf 3375457)) (node (lf 53330676293649) (lf 7047094345) (lf 129207784521898) (lf 138548129792016)) (node (lf 90068884478223274941366282) (lf 132505178595533) (lf 942183) (lf 16241279011)))) (node (node (node (node (lf 10268844169) (lf 12214362166) (lf 10268844169) (lf 10268844169)) (lf 11611234445) (lf 102158438002440724053245970) (lf 1711436585126035516)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 12685058227) (lf 1558296054712582170) (lf 3473717)) (node (lf 121506840682651) (lf 139100906021045) (lf 860261) (lf 3309933)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 8855504637150434525356) (lf 95667980976156))) (node (node (node (lf 112161730035853) (lf 117660227125306) (lf 112161730035853) (lf 112161730035853)) (lf 97318524510351) (lf 14564368595) (lf 3326211)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 101717107957911) (lf 68725987057749) (lf 3178821)) (node (lf 88521357615255) (lf 614467) (lf 1044962122311188646) (lf 3424633)) (node (lf 127005875364007) (lf 14832771277) (lf 7852679267) (lf 10603487262))) (node (node (node (lf 13892837519) (lf 15435874368) (lf 13892837519) (lf 13892837519)) (lf 35737416572945) (lf 119311441748167) (lf 3244315)) (node (node (lf 7969714099905612644488) (lf 16912449637) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023593) (lf 139103322218701) (lf 3277139)) (node (lf 35736342749201) (lf 127008023060679) (lf 59930565173291) (lf 102264245534736)) (node (lf 15637815465) (lf 1712209) (lf 68727597867093) (lf 10604183582))) (node (node (node (lf 1812111379) (lf 16912449603) (lf 1812111379) (lf 1812111379)) (lf 133602945179827) (lf 53332287332377) (lf 3326245)) (node (lf 50031738707979) (lf 103366643826858) (lf 1585320401323032608) (lf 3490145)) (node (lf 88521357598865) (lf 14564270279) (lf 68726792478765) (lf 100065759117336)) (node (lf 129205167055019) (lf 114912858284177) (lf 843831) (lf 11677466670))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202247fc42708cd 0x161a480c76b04b2 0x98c3ff49038a42 0x95c3b0490584b2) (w 0xf32482c9050eb6 0x231c449890787ce 0x17c4472490991ea 0xe141a9490b91ea)) (q (w 0xf741ed839f121b 0x24462fe88a6921f 0xd64489c0b308d9 0x16aa48ac39f06a6) (w 0x17fc41a4917920a 0x19a248dc8e91233 0x247e358891d8ea6 0x151c46349218272))) (q (q (w 0x12143c84923917e 0x249e3a986b0924b 0x1e52494c91f066d 0x24ae47a88c3090a) (w 0x58c496c0fb0271 0x24be45c87df109e 0x231a498c5f10f21 0x24d645f89338be2)) (q (w 0x1aea49bc3f907b1 0x24ee19c89398c92 0x24964748925117d 0x19c419c86470d71) (w 0x24bc0748300927b 0x1ac432586690272 0x58c16982630672 0x20d43ef87990eea)))) (q (q (q (w 0x25063a0873e927f 0xffc49985f1127d 0x2e42a183db124a 0x24ac00980bd001a) (w 0x15c41cf891506a6 0x11b42e485c50132 0x11c41b388ff08ce 0x1884316862b0a56)) (q (w 0xce2492c5e50c4a 0xffc0ad876b04c6 0x3405c83db0fa2 0x250e07d88429267) (w 0x25161cf893306a5 0x119c4a3c385092d 0x18b42b883d70b8a 0x24ca4a4c5e50c42))) (q (q (w 0x14ac1cf835305c2 0x252e28a853a9267 0x18b446185451246 0x3423649238c56) (w 0xe244a7c3db129b 0x241411b4951870e 0x10403080551012 0x7a4499846d121e)) (q (w 0x18ac46186210ae6 0x1ad439e864b0d1e 0x248c30a873f0c86 0x24943c682e10bae) (w 0x14ac2f2862d118e 0x2514237473d9292 0x190c35a873d0b8a 0xb844a486150e7e))))) (q (q (q (q (w 0x17942eb852b0f1a 0x231c31588c3124a 0x11ba39ec9230c5a 0x12441a949238166) (w 0x15c41cf89151267 0x188429589230b8a 0x1d4c34749158bca 0x18542a3880e9247)) (q (w 0x190c347873f046e 0xce435886b50c96 0x2516498817505c2 0x1f7c3cc809d127d) (w 0x242c4828945106a 0x15402f800f059a 0x243c230804100c2 0x14024a2c5d70a56))) (q (q (w 0x98c2d5495382c6 0x254c3eb87590a8e 0x185237dc6fb0e4e 0x1f5c3bd854705c2) (w 0x22c407d88488e4f 0x3a418089558be2 0x1bdc32586690272 0x1cfc393816312a6)) (q (w 0x242c49f86fb0c86 0x2e41c783df07fe 0x11b404c8007017a 0x18ac2eb85c9128a) (w 0xe8c39e89250c4a 0xe7c1a989510a76 0x24544a4852b0bca 0x190e310857303d2)))) (q (q (q (w 0x119c237800d121d 0x179429586430df7 0x1c9e48e86f68c87 0x1cfe4a9873d827a) (w 0x20b2487c5f11231 0x243e48788e90bea 0x14ac32185c50df5 0x1d4c35146438bca)) (q (w 0x23941f9876c8d47 0x1f6c1f987588df7 0x1b1c37a867c922b 0x24961a38919833e) (w 0x190a49fc5f1117d 0x3c1ed464386ce 0x150c29d8387128b 0x17c444f894986b6))) (q (q (w 0xe7c1a98643114e 0x14ac2f286210ae2 0x255e2f8889e92a7 0x12a24acc9270d1d) (w 0x14544ab495b8746 0x190e32188a712a6 0x156a4a9c2cf058d 0x14ec1eb81b9070e)) (q (w 0x17c447183650a86 0x255e477862b0a56 0x20ba4aec1d90ab5 0x228447789570bea) (w 0xedc48649578c86 0x344b0c3db12bf 0x238a4b1c46708de 0x258c1b289658be2)))))) (q (q (q (q (q (w 0x228447785e50a56 0x25924b3c9570c86 0xedc1ed800f0a86 0x25ae3a9872292d3) (w 0x109c1b389690751 0x2284477895712ce 0x5dc39f49578c86 0xfe4057876f0fb2)) (q (w 0xf7c1c28353092e 0x258c1ee83d70082 0x119c23784710132 0x255c28b85c506ca) (w 0x14ac32188c11142 0xd4a321c5e50c5a 0x23ba39fc3f907fe 0x258e32189578be6))) (q (q (w 0x171c16685f31235 0x541a9839f0ae2 0x14ac1b4835d002e 0x19ca48dc6210bca) (w 0x1cd438e46738c92 0x161e1a385870d86 0xc0a4b3c1ff0495 0x17f4474496983d2)) (q (w 0x248c391496d8c86 0x190c2f9896c92df 0x7644a4855a92db 0x25b428a853b0a86) (w 0x258c315852b1236 0x95c19c46438c86 0x22d425c87b69237 0x1a4c395866e9293)))) (q (q (q (w 0x25b618687b692c7 0x25c619a830d0f59 0x25ce42485f1109d 0x231a4bac5f311e9) (w 0x17cc43349778be6 0x217a4bdc64312f3 0x254429d897d8be2 0xd4c4bd885706b2)) (q (w 0x18842958571073e 0x190c43088670bca 0x254428a897c92a3 0x190e321886110ce) (w 0x25462f885f3113d 0x24464a8891111d1 0x58c4bdc0fb0275 0x26062f9880492ff))) (q (q (w 0x180441a4983902e 0x17d441149858be6 0xf724c3c985114e 0x78c162496192c2) (w 0x245a4c4c1b90a82 0x7c411b49178a8e 0x58c0af876a9317 0x140430985aa931b)) (q (w 0x1ac437b87230672 0x263e0e085408c27 0x52a4c8c40307b5 0x145445849938306) (w 0x26562f785f1116e 0x19d434cc7430d31 0x5324cbc19f04f6 0x11242e649998176))))) (q (q (q (q (w 0x15624cdc42308d2 0xcca29bc3810a6e 0xaa42f6499d861e 0x1784188861a933f) (w 0x94c2a585a68623 0xdf41c2846c84a7 0x268e4b1813a9343 0x26960ae809d0279)) (q (w 0x1ac24d3c29d0509 0xcd417889a98d46 0x8e24d5c163061e 0x4f433786450d26) (w 0x26be21f895e935b 0x4f24d8c1bf0a79 0x26d619b89b3923e 0x26de3a4874b0df1))) (q (q (w 0x52a4dcc3250601 0x2bc41149bb815e 0x22a24dec147015a 0x1bfa4dfc8370c02) (w 0x270e35c89c18e02 0x271e19b89c589fe 0x8e236bc72b0dad 0x1a3e358864b0d1e)) (q (w 0x1b4c1e849c9866e 0x1b624e5c6f70c96 0x273634a86d98e02 0x1f0a4e7c23907a2) (w 0x13fa4e8c7df0bea 0x1d2c35949d38e4e 0x275e19b89d58e92 0x1bfc32386b9066d)))) (q (q (q (w 0x276e3a986e893b3 0x191c35449dd8dee 0x27863a586a493bf 0x277c37749e38cd6) (w 0x27964ed874693bf 0xd4a4f3c36507ad 0x1f3226dc4df09b6 0xe7425644df8bf2)) (q (w 0x24ce245893293d3 0xd4a349c6450d25 0x9dc17949eb87ea 0x1b8e3a986e293db) (w 0x27be45485f311f9 0x1cba334c96b0cd1 0x1aee35d85ab0c92 0x27c644985f51041))) (q (q (w 0x229a34bc6490d2d 0x27ce42b882305aa 0xd4a4fac1bf0599 0x1b8c37b49f789aa) (w 0x1d263a587488dc7 0x19da323c6470ce1 0x19c60cf86a10e8a 0x20da350c9771131)) (q (w 0x22740d649778c5a 0x27ee35f834693f3 0x213a4fec8e10359 0x1f7a4ffc83f0be6) (w 0x261a500c7cd0be6 0x190433f4a03891e 0xa4c48c4641833e 0x18b44f74293868e))))))) (q (q (q (q (q (q (w 0x246629585ce8cff 0x248c37b4a058a4a 0x28260ff8242940f 0x2192505c1ff0ae9) (w 0x219a506c8670bde 0x231a507c81d0bea 0x284e4138a118bea 0x285642b85f910c9)) (q (w 0x92250bc5150ae5 0x1d4c3694a19837e 0x1baa50ec6f71437 0xd941ed4a1f8e96) (w 0x288e36b866e9443 0x15542a04a2587a2 0x17cc44e4a27836a 0x6fc2a04a2991ba))) (q (q (w 0x28b60df824a9457 0x28be187830d0f79 0x28c6424830d0f65 0x28ce3cf83191031) (w 0xb8a51ac93d0279 0x25a171c8db0ce2 0x135c09742a18542 0x149429585cc8ce3)) (q (w 0x17f42fb88a4946f 0x1f5c07687b29473 0xedc20b4a3b9092 0x105e1ed83dd070a) (w 0x16ac51ec6450e51 0x201423b8816947f 0x232425e88aa9483 0x1d4c3894a438f5e)))) (q (q (q (w 0x29161b483da8ea7 0x291e18981f105e9 0xce2524c2550671 0x25bc2d34a4b8d1e) (w 0x293e1db83a8949b 0x1c4a528c3db07ba 0x294e2b285a712d6 0x2bc52ac179028d)) (q (w 0x1c4e493871294af 0x249e0d081a705d1 0x12ac25783b9074d 0x296e4ea833494b3) (w 0xe3a52ec7530e8d 0xa941804a5f83c6 0x26a41794a61853a 0x1d0c3194a63866a))) (q (q (w 0x67c001867514cb 0x29a60f681f314cf 0x29ae08580510ed1 0xcda536c1f10475) (w 0xa537c23712b2 0x1c92319c6350c66 0x541ed46358e92 0x29ce10d820494e3)) (q (w 0x1a9453ac74b0d21 0xb4c16a879894ef 0x29ee4d482f494f3 0x29f642781f1102d) (w 0x29fe3fd82d50ffd 0xd4a540c10b0955 0x19243554a8387fa 0x146629285188c93))))) (q (q (q (q (w 0x52a355c6a30e8d 0x15e42b94a8580be 0x216a543c61b03d2 0xe8c1ee4a898632) (w 0x2a3618688549517 0x1b4a2c5c58b0ae5 0x25ae2d586d392d6 0x91a322c6450d6d)) (q (w 0x19143944a8f83fe 0x16a4394c3390c8b 0x27de26889f69523 0x1c5a526ca4d046d) (w 0x2a563538a938e56 0x2a5e10e8223048d 0x159a54cc1d5048d 0x2a5417a4a9b83e2))) (q (q (w 0x1d2c38a4a958ace 0x2a7e1fe83da953b 0x1c524b7c96f046d 0x1d0c36e471594ea) (w 0x9543b846dd8d7e 0x29d611882571026 0x219a550c57b0c3d 0x12241a942d785ae)) (q (w 0x2a8e237846906b2 0x2a96246835908d9 0x16a2553c427095d 0xd941ee4aa98af6) (w 0x2ab626683529557 0x11ba557c3130f49 0x2ace0098ab1802e 0x11a455ac44706a5)))) (q (q (q (w 0x215255bc3bf1342 0x26bc2364ab980be 0x12242468352935f 0x2af61b3846e9577) (w 0x51a55fc2770599 0x6841754ac18a12 0x2b1622083529587 0x1b52563c4cb1559)) (q (w 0x27aa352c6a50e96 0x25bc2d449eb87f6 0x192c3a3861e9593 0xc53286be8c97) (w 0x10341a946bf868e 0x2b2e14182cc94cb 0x145a566c2830609 0x276427e45178a4a))) (q (q (w 0x13b41a784ee93b3 0x13be1f9850089db 0x11a2567c7010e59 0x24cc4894ad1884e) (w 0x2b4e22585cc9227 0xf5a56ac4250956 0xdfc2344ad78746 0x1c9c27e4ad988de)) (q (w 0x12bc1dc84aa95b7 0x2b7e04f813895bb 0x19aa570c2830ba9 0x278c09d4ae38e96) (w 0x2b96187815f05e6 0xe4e1c983970d7d 0x1afe1c3837d0a81 0x12a2573c9e305e9)))))) (q (q (q (q (q (w 0xc6419a43a7874e 0x192e32586e895d3 0x287427d46e98936 0x158a575c3e7079e) (w 0x2b8c3754aed8af6 0x3ec24f892d0dd7 0x1254249835295c7 0x101e2038a648927)) (q (w 0x12561ca80ef093d 0x1c5e38b872b0dd9 0xe54395c5690936 0x2bbe393850094cb) (w 0x11c1f48af18276 0x2bd6076813895e7 0x2bde03d800500ed 0x127a57cc36508dd))) (q (q (w 0x2a641254afb896e 0x2bf6316832c9533 0x127457fc9dd09f9 0x2c0e14187fc9603) (w 0x52a582c5910ae1 0x16602c8b0782fe 0x169a37fcacf0dfd 0xa0c2e74acf84c2)) (q (w 0x2b3e2a58ace9613 0x156a585c1070291 0x2c362f481ad0b1e 0xf32587c1630ffd) (w 0x1ffa588c501143a 0x4e2589c75b02ee 0x17c44074b1595de 0x14f258cc817162f)))) (q (q (q (w 0x2c760dc8b1b8aaa 0x13f258fc3e30a01 0x17d43fd4b218df2 0x2c960ba87fe9647) (w 0x2c9e0db82e70595 0x372364c6c9068d 0x6ec58d4b29803e 0x14f258dc1ad0b42)) (q (w 0x2c34595c53b002e 0x17a42f28b1b0342 0x2c361a785150b9a 0x187a58dc0b50ef9) (w 0x1c9c09c4b2d93aa 0x1c0c49c8ae88e4f 0x119c00a8468965f 0xf6400883d69663))) (q (q (w 0xd9c00683dc9667 0x2cbc27e4b35957a 0x169437f84fa965f 0x2ce636985a4966f) (w 0x2c364068b0d1631 0x5c59dc0150595 0x2cfe1f385a8967b 0xb145a0c013058d)) (q (w 0x175415185ec9687 0x2d1e28a8b458b9a 0x2c341a985911632 0x277427f4591901a) (w 0x2d260ed82ca961b 0x2bc5a5c0510295 0x5dc3e0877d0eb6 0x2d360a7816302ea))))) (q (q (q (q (w 0xd1a5a7c1b90a79 0xda42a146c38d86 0x2d4e211898296a3 0x257629d895d0a85) (w 0x186a5aac5450b49 0xdac4c14b578c12 0x203428a8b5992ba 0x2d4c1a94b5b9632)) (q (w 0x16444068b5b0b1a 0x7a41c885748b23 0x2d7607d82f696b7 0x12a25afc01f00e5) (w 0x127a5b0c3a1099a 0x2d424b4b6381f6 0xd1a5b2c46708de 0x2e45a546c78d8e))) (q (q (w 0x2da6315881896cf 0x2dae1e78a1d09fd 0xfa40b08b6d808e 0x1b7636e834696df) (w 0x1bba4e5c9cb0a01 0x2ba43cf46ef8e02 0x113e049844e96e3 0x15c25b9c4891661)) (q (w 0xb8458d4b75874a 0x16aa53fc7ff14fe 0x2cc44c14b1b87be 0x119a5bbc5cd0892) (w 0x2dee4c18b7986ca 0x2dde58c851516ed 0x2d125acc80d16b1 0x20345bb8b590c56)))) (q (q (q (w 0x4ea5accb190a2a 0x5c1664b77808e 0x2dfe1aa83d096fb 0x4ea5c0c2d30671) (w 0x17aa512c047144a 0x149c29b45eb8a56 0x267e295899e8a6f 0x167a2f6c52b0bd9)) (q (w 0x149c2ad459f8a52 0x168629485a08ab7 0x16722cdc5290b35 0x149c2ac459d8a52) (w 0x7de0c981f68ab3 0xd5a2a7c51f0a9d 0xcfc1cd4357867a 0x154628f85508737))) (q (q (w 0x9ea2f1c5230bc5 0x14842c4427b832a 0x161629085848b13 0x6c220fc341083d) (w 0x65c28841b18322 0x143e0cb850e8a23 0x2c9a289c1970a25 0x6544cb4b278162)) (q (w 0xb8e3fc82e2932f 0xe4a534c19314d1 0x18f40014393867e 0x18fe31f80028c7b) (w 0xa31bc6370005 0x18ec00146398c72 0x18ee33a819e8007 0x67a33ac677033d)))))))) (q (q (q (q (q (q (q (w 0x19ec0cf46778cf2 0x67e33e819e8cf3 0xd1a14dc69f0535 0x1b141a3467b8d82) (w 0x19f639b8602868f 0x180a34fc7390c05 0x1d2c33146038e76 0x19663a086588cc7)) (q (w 0x199232dc7010cb5 0x1af432746658e02 0x197635e865c8c9f 0x1c12333c6bd0ccd) (w 0x1d0c36546bd8e86 0x1a063a186808d83 0x18da362c7450e0d 0x1d1433a46378e8a))) (q (q (w 0x19ee3a2867a8ceb 0x18e2365c7350e11 0x1cd433b46398e6a 0x1b0e39a86c28cef) (w 0x19e2001c7210005 0x1c841a346798e42 0x1b9e37a86e6868f 0x1b1a31ec6f50c79)) (q (w 0x1abc34346c78dea 0x1a36357868c8d0f 0x18fa34ec6af0d39 0xd0c288463f8d5e) (w 0x143e1a1850e8a23 0x1442289c3430a25 0x147428745118a3a 0x144e28e85128a1f)))) (q (q (q (w 0x14da28dc5250a35 0x584579453783b2 0x18bc1b4895c8d5f 0x1bd61a98425074a) (w 0x2574380c36b0851 0x1bd41a783a10c5e 0x14542b88b59101a 0x1b5237acb190b22)) (q (w 0xafc4d34705943e 0xbcc355861a857f 0x1c2600782cc8e0f 0xce2390c30d0669) (w 0x874101473585c2 0x16a239bc3050602 0x1a6a39cc3370c8a 0xb2a39dc27b0c7a))) (q (q (w 0x11045694741835e 0x173c22185d48e87 0x1d16511813a8887 0xea41eb474b87a6) (w 0x2b4e37584a0934f 0xe5430f8a5d15d9 0x1d0c4038a330a1a 0x15ec25884cb09ba)) (q (w 0x6245b84a5d9032 0x1df4285875b02b6 0x2d41ef83eb0f82 0x1b643fd83cd0176) (w 0x1c6c38c85f51272 0x2064317881315da 0x29fc3ff88110c5a 0xc3c3834af3902e))))) (q (q (q (q (w 0x2ec3fe87c101f6 0x175c2fa87fb15c2 0x143422185cd04ee 0x119c234835515e6) (w 0xe9c40383951306 0x297440c857b102e 0x1ffc31788131006 0x204440683530c5a)) (q (w 0x12244c147078dea 0xd4c5a9870714bb 0xc5c3204707901a 0x2d4c52e8b7a95e7) (w 0x20341a98b190e0e 0x187c4f2849e8e0f 0x297618984bd01e2 0x2de25a9c35512b9))) (q (q (w 0x15244924b718846 0x12f424a4b7b8a96 0xd54286895c9707 0x286c3a983cd0ac6) (w 0x102448285a90e46 0x14342b14b8587be 0x1d1c5c3cb450ea6 0x28cc374861f0832)) (q (w 0xd3c40684b109c2 0x192c24a4b898c2e 0x185c3cf8a33097a 0xb841f58a908c97) (w 0x6243be875b120a 0x2a460a787ff030e 0x60c49c8905066d 0x12f430f87c10ea2)))) (q (q (q (w 0x2a443cf8a330c96 0x2e145c4850b029e 0x1ffc40988170af6 0x2c6440683950c5e) (w 0x185c37a88110e0e 0xee44f389828c97 0x106457c4a9187ea 0x12744c18a7f170b)) (q (w 0x1d1c49c89db15d2 0x12f4077861f0ea2 0x1ffc30b879f1466 0x25142a04b89902e) (w 0x260c2d383650a8a 0xb8419c86b7147a 0x61c0c4877d120a 0x205c3ff87c11712))) (q (q (w 0x2cb419b4b89829e 0x24143cf8a33097a 0x53c5c4818302fa 0x204c2bd8a910a16) (w 0x200c1fa862f0ffe 0x20443838b190c96 0x1752325c6170dea 0x18fc3864a338a1a)) (q (w 0x18d430d4a918a22 0xb840b38ae88c6b 0x24e44c1848f0efa 0x12f418c861f0ea2) (w 0x200a5c4c8170ffe 0x2e2e1c8839513ce 0x14343fd85d71611 0x1d2457685f50c36)))))) (q (q (q (q (q (w 0xcd435886b30ea6 0x87c1e44b8d8af6 0xbfc10183ab0442 0x12645c683070506) (w 0x13439d4b8d9022 0x4ec17983110136 0x247435187490272 0xc3c19a86b10d66)) (q (w 0x1fec5c687fd01f6 0x1f8c400815b0bea 0xb84409857b0b7a 0xf2c4088b8b102e) (w 0x2e3605c8ac08e77 0x106457687170941 0x2e44ae846f0a1a 0x20345c680e906d6))) (q (q (w 0x2c642838b8b1026 0x4ca5c6c6f51022 0x4ec5c7c30701d2 0x1c6c49c8673066a) (w 0x2574020850d15da 0x279c1b283bd07b6 0x1f040ad873b1006 0x1df41708b8b171a)) (q (w 0x2e243cf8983091e 0x142428187ff102e 0x1c1c58c880d0a0e 0x2044409857b0c96) (w 0x10642e8464b8dea 0x192e317864a8e77 0x28ca3a2c745079d 0x4ea519c2770832)))) (q (q (q (w 0x18b440c4b198082 0x9dc4a9464b8c96 0x2e262bd8a5c92a7 0x1ff25c6ca9d0ac5) (w 0xcd43cf830f0212 0x41c3e04b9195d2 0x2e440b3815b0f3e 0x2d42344b9185c2)) (q (w 0x1fec5c8877d091e 0x158c38d85f51272 0x12a45a283910a1a 0x15ec4c1842715ba) (w 0x18bc3ff88191026 0x204440688170c5a 0x201c266834f0dea 0x11ba325c7070c96))) (q (q (w 0x24e419a46f586d6 0x2e46377849c8e0f 0x20545c9c5ef102d 0x2e365c686d4972b) (w 0x2e5e2bd83950dd1 0xf4a5ccc6eb0939 0x24e419d4b9b8dae 0x247c19a4b9d8ea2)) (q (w 0x275c30e4b9f8272 0x5ac2ec84bd0632 0x2e8611085a093af 0x2642364ba38aee) (w 0x1614363871e974b 0x26ee0c089ba974f 0x16062c185811249 0x16925d4c7490c35))))) (q (q (q (q (w 0x3a42564bab8af6 0x10642344bad8722 0x1aee35d8338975f 0x2ec607784bd0939) (w 0x11ba5d9c0950269 0x12ec3634bb58022 0xd5c1a2841e976f 0x22c31f86cf0dc2)) (q (w 0x241c24d849f005e 0x158c10685889773 0x20340d645898ad2 0x2ef60b789d89777) (w 0x126a36ec6dd083d 0x2f0620c8bbf872a 0x1df25e1c357120d 0x1ffc0ba8469015e))) (q (q (w 0x2f1627e8b0f0f82 0x11a25e3c63f0d9d 0x139c1a94bc9815e 0x106424d4bcb89ca) (w 0x15c41c8849a979b 0x2f3e5ac85150832 0x17c43058b391785 0x15e42c88811072a)) (q (w 0x1b6a59cc4770902 0x108c2274bd19272 0x22c31f444f8bca 0x127c5e9c0310d9e) (w 0xe542b38bc30936 0x164459b88110a92 0xf9c3f188010af2 0x2f0c2888b8c97ab)))) (q (q (q (w 0x19ec36386cd0e16 0xd541ca8b10971b 0xf3436683569787 0x2f5e24084f70cf6) (w 0x184a5ecc1750669 0x1df40c287ff120a 0x140425c84850f3e 0x119a5edc14f09fe)) (q (w 0x126c5eec3550832 0x10ac2334bdf920e 0x2f8e38e858497c3 0x2f961af85530a75) (w 0x2f9e28a835f0a75 0x20425f4c34916e9 0x14545f24beb872a 0x11a25f7c59117db))) (q (q (w 0xb941634bf18846 0x2fd61af846c97e7 0x2fde1b581c30a85 0xd5c1e64bf98a2a) (w 0x2ff61b5846c97f7 0x17d440787fb016a 0x2904242877d0be2 0x300640b8bff88e2)) (q (w 0x126c24f8bd317f5 0x252c40883950ace 0x2cdc1b6835f0a8a 0x1f8c400857917aa) (w 0x2f3a59bc80f07ce 0x2f4e24c851517d2 0x20441ca8bb915d5 0x276c3a98b3717a6))))))) (q (q (q (q (q (q (w 0x17cc37b880f1436 0xf9c27d85f11306 0x205c1e587e31002 0x2cde6008b93102a) (w 0xd4c30c85971031 0x15e4406842f0866 0x2d365a687fe9773 0x158c017808b1521)) (q (w 0x1d4c1e7849f0936 0x13ec37b8a1b13b6 0x165c5c34a91872a 0x10bc5dc83530e8e) (w 0x126c04584190dba 0x2004405880d093e 0x13f22cbc579102a 0x287c37c8b87969a))) (q (q (w 0x203c5fc88110b2e 0x27045c34597902a 0x2f9428685630e32 0x2a441f183e10b2e) (w 0x30043f188010af2 0x2fe440883950be6 0x17c440785f50ff6 0x2cdc4098983102e)) (q (w 0x2fea2cbcb93102a 0x1b7c366841f068a 0xbc04580030c6e 0x276c1e7849f0936) (w 0xd1627d86f71436 0x2c3c24b89bd0f81 0x13d427e814f178a 0xc1c4b487fc8dbf)))) (q (q (q (w 0x143430e830f0ad2 0x18ac5a287ff1032 0x1bdc37c87530e92 0x1b7421784330dbe) (w 0x126c074808b0832 0x2004405880d093e 0x1fec5fc8811072a 0x29fc19c4433902a)) (q (w 0x16ec126846f0ffe 0x10cc20c855306be 0x1bdc49c89db0936 0xf845a684fd0e06) (w 0x165c1a283df07c6 0x1fec5fc8811072a 0x17d44c185f3101e 0x300459b88130be2))) (q (q (w 0x205440b87e31002 0x14542b843459726 0xe441ca88110867 0x2004405880f17ae) (w 0x165e23b84b3096a 0x13dc2388bf51671 0x202c240867b0d9a 0x203c25984b51002)) (q (w 0xe45c784a08dbf 0x1ffc4828419066a 0x13e4406835308d2 0x2064242877d089e) (w 0x1e7c40a84b1096e 0x2fd440984710972 0x16ac1098903072a 0x1bf43918bdb0b4a))))) (q (q (q (q (w 0x1b5c50d8939143e 0x1b7c2cb86db0daa 0x13dc23884b71026 0x1204361871d102a) (w 0x12cc25a88011016 0x2a742c4444f901e 0x20441ca8bd70daa 0x2d422785a317f2)) (q (w 0x182c40785110ff6 0x1c2c2f885f50c1e 0x1b0c363877d0e3a 0x29042408477090a) (w 0x205440b88011016 0x12cc25b84b51726 0x2f9c2c8444f868a 0x1b345fd83951022))) (q (q (w 0x16942a285490cf6 0x1144400880b0af2 0x2d4c48344f9901e 0x15c45ba83910692) (w 0x2fac2c4c3cb0a2a 0x203440784f917f6 0xf9c2288499102e 0x202c33d86cd1026)) (q (w 0x108c2e644f99002 0x2d423645978bca 0x1f8e1af85408dbf 0x1ff61a284b716d1) (w 0x286c4a5872316a9 0x20545c68bfb1022 0x19ec36683e7101e 0x173a481c8011016)))) (q (q (q (w 0x25a613f85e78bce 0x252c2c985571776 0x240c1ca88110a2a 0x203c40a836d06be) (w 0x2d3428049038af2 0x15242d2872d1382 0x16444088395171a 0x200440585791206)) (q (w 0x12cc25a8b93102a 0x113c1a284b71032 0x1fec2f989830be2 0x204c1f388170bea) (w 0x28f427c45918ffa 0x140437b86fd1436 0x204c1f3836d169a 0x29fc0dc82ca89f3))) (q (q (w 0xc9c19a8bbb059e 0x16963ff83070652 0x1794396c5c516c9 0xd544ae85a50c52) (w 0x162440883951622 0x1c0c37b89391436 0x164427c8b4d0a02 0x1fec3fe881307ce)) (q (w 0x17c42fa8983101e 0x12e440c879f089e 0x12c425a84b70966 0x12645c98815068a) (w 0xd1627a8817101a 0x113e36186f30991 0x13262c683a10ae1 0x1bd227cc3bd00e5)))))) (q (q (q (q (q (w 0x20542138589817a 0x17d42f7880f0ff6 0x260c2c8c8170be2 0x158a1a2c345100e) (w 0x2cc21d6c3b5075a 0x190438846c3884e 0x1c461af84668de7 0x1ff630e89b709f9)) (q (w 0x202e19a89c309f9 0x240e18787070e05 0x150a0f3c02703cd 0x29060e189bd86c6) (w 0x2ef253fc99f1685 0xee45ba4a91861a 0x4e2587c5150866 0x3a44f64b3793a6))) (q (q (w 0x2d4e25585d11673 0x2d5613082df1339 0x160416f82610665 0x187c30e85e10bbe) (w 0xd2c1af8be08b03 0xd7c05e846c96d3 0x17c42fa880f0ff6 0x2e54325848d102e)) (q (w 0xd144048b8d9306 0x2e3e14182c4868b 0x1cca5c9cb990271 0x134c1a94b998c82) (w 0x51a5dcc4d709a7 0x41c0a4c149001a 0x15dc1e28ba0978b 0x1a240fb4ba18ae2)))) (q (q (q (w 0x2e45fe46898cee 0x14045eac47117a7 0x2f6e05c846c97af 0x16a25f0c36108d9) (w 0x187a5f3c3cf0da6 0xc4c27f89b7936e 0xa741434be9898e 0x70c5f5c2cd0596)) (q (w 0xce2600c0b717f3 0x16342b84c03859e 0x301e05e8bfc980b 0x243622383bf1219) (w 0xcd2604c24d15ed 0xc3c19b4c0b861e 0x2c161d08b04981b 0x2eea013c02701c9))) (q (q (w 0xb1a193c3270652 0xc3c4ec4bbb84fa 0x304620c84a0981f 0xbfa52dca5b0c39) (w 0x15a2609c28303fa 0x276c5ef4c1585de 0x305e37b8bdf9436 0x4e2383c3070e0d)) (q (w 0x2642374c19813a 0x30764e085009837 0xc0260fc3bf06a5 0xf9c5d54c218506) (w 0x308e01b80709757 0x18ea612c2831685 0x14ea289c5130d7a 0x10fc4ad4c2786ca))))) (q (q (q (q (w 0x30ae11082009853 0x12b24a7c367129d 0x111c6144c2d9772 0x30be04c813c9853) (w 0x11ba602c39f1809 0xd2c2754c318832 0x97413086409867 0x30de074813a986b)) (q (w 0xf6261cc28b132d 0x1cc42f14c3b8722 0xd9c23647318d8e 0x30fe1dc8ab4987b) (w 0x2be4620c0bd1645 0x311640384271887 0x2cd621383a31669 0x25741c38389129d))) (q (q (w 0xd9440685151296 0x126c05e8b84988f 0x2c0c2e84b859716 0x1f042f28b25125a) (w 0x2d405d8b650efa 0x2de457c83850132 0x2c6a581c3651012 0x15448283390c1a)) (q (w 0x2d341c887ff07ba 0x2e1458184190936 0x24e433989db147a 0x202438186f70dfa) (w 0xd144018365172a 0x20245c385f50ff6 0x204c6238811188a 0x200c5ca8631102e)))) (q (q (q (w 0x205c58b8983068a 0x2c6e5cc85e29023 0x186414c84370e61 0xd9436f42998c3e) (w 0x17c42fa880f0ff6 0x2042407c4850efa 0x204640b880917fe 0xf5a49bc39f126d)) (q (w 0xfdc5414b4d873e 0x2de42e28c269507 0x24ee49d8702970b 0x13f25c3c3a913cd) (w 0x1f043ad86f902c2 0x126c02f8055143e 0x2cc4038af90832 0x279c4b08391073a))) (q (q (w 0xd3c238880d06ca 0xd241a78497162e 0x205c1a288031012 0x2fb45e788068eb7) (w 0x2be259acb3517de 0x2cd45c38427001a 0x2d6259ac36507b6 0x2d6640683530846)) (q (w 0x1bdc4ed8b35162d 0x24cc3be8b2509fa 0x2e54404880d0eb6 0x205c1a288031022) (w 0x310c28b475b88e2 0x2d6421184490b9a 0x1d6c1fb83fd06a6 0x200c4088b95101a))))))))) (q (q (q (q (q (q (q (q (w 0x1d6e4c18817068a 0x2de44a784231505 0xd644d34b25901a 0x200c5928b16966b) (w 0x2e543ad8981068a 0x2b123adc8171022 0x9dc2e748118772 0x2b1623b85009303)) (q (w 0x201a592c1f50ad1 0x1d6c40c84b70b22 0x29041a945919012 0x2d660e18b509033) (w 0x2e2e0e183690a81 0x24122c8c5911305 0x10fc21543ff87fe 0x14ec1c4895c9733))) (q (q (w 0xf041dd89e6979f 0x172c4c483270c52 0xd241a7895d16ca 0xc9e1b2862b101a) (w 0x15e41a983ff0b51 0x169458186290846 0x1bf449c8673147a 0x2e1c1ef85010e06)) (q (w 0x1e7c258880d064e 0x20243ad88070972 0x2e546238813102e 0x164431583451006) (w 0xffe396895c864f 0x2e1c1c283871709 0xc9c2f283ff0692 0x18ac6238365101a)))) (q (q (q (w 0xd144018591172a 0x203a193c8171646 0xd14401832708e2 0x2c5c4c188171012) (w 0xf7c58a4327902e 0x343e083db07ff 0xd9457c80990172 0x310423745a581d2)) (q (w 0x145c2cb849706b2 0x205c1ce89330b4a 0x11c425484ab12b6 0x202440686c3084e) (w 0x16445ca875b0962 0x260c1a28803064e 0x164637f85aa864f 0x16aa2d2c3f309de))) (q (q (w 0x2ac02c45e58a8e 0x5d40b1877d0f82 0x200c40483270ffe 0x20241938b13068a) (w 0x277c17a4059971a 0xd161ac88fe864f 0x1ff237fc2770589 0x1402396c4c702da)) (q (w 0x2b40a545918b22 0xe240ef855a8eb7 0x1e7e078849c8efb 0x25723e0c445012d) (w 0x70428b48038a2a 0x20d2403c1ff0492 0x179441648098bde 0x20b42fe88228bcb))))) (q (q (q (q (w 0x20361ed836906ce 0x93412b82490ff5 0x204e2a0882c901f 0x18ac3d084c7106d) (w 0xf9c3ae883102f6 0x12dc607481787d2 0x261c1b2890e9307 0xb8449d850093bf)) (q (w 0xecc21c82929607 0x46c08c81cd0422 0xa4e31588368423 0x1dfc02880ab0295) (w 0x58c0ba875d0f86 0x20ba1d9c14f02ee 0x10e62bc857b0aea 0x261c589c48f08d9))) (q (q (w 0x2c5e055814b0022 0x1402591c2551039 0x2cba22ac3d108aa 0xb8441a4b2f898e) (w 0x1c0c49c8ae9170b 0x1e8440e84c709fa 0x2e360bf817b0efe 0x204a5cac5f71059)) (q (w 0x28f42d589170a8a 0xfac0b883390d6e 0x1dfc410875d05c2 0x17c028800f0022) (w 0x20d41188141162e 0x2074317883104ae 0x44560846c8283 0x26144118141001a)))) (q (q (q (w 0x1b0429983568283 0xa440e483730c76 0x8e403483d10416 0x286c19b8339046e) (w 0x1bdc49c86970c9e 0x1f941d985010e06 0x1b0659183e91052 0x20843ae8471103a)) (q (w 0x17c028801108da 0x1040a08827001a 0x272a0a0c9851046 0x11a4237847106aa) (w 0x245e0ff83049027 0x5060a0805d0ff5 0x20b437e8547147d 0x11bc238836b0a02))) (q (q (w 0x28f42f24a3f9662 0x140400c86fd0382 0x53c238845f01ae 0x76c3e080e281af) (w 0x92410d82750346 0x11b400b800b0496 0x53c4188a3f01ae 0x11b206bc1410296)) (q (w 0x184c2388a1b16fe 0x35c3fd80490d82 0x209c40e818f04c6 0x18ac31688351062) (w 0x1940a0814b029e 0x303440e40d788a2 0x1274412810b1036 0x6b2071c0e90832)))))) (q (q (q (q (q (w 0xbec2eb826b055e 0x92c12482fd03f2 0x2acc40d872d0c62 0x303418c80d901a2) (w 0x1243fd881d031e 0x38c234881308e2 0x1c0c37b893913b6 0x20ac41384c709fe)) (q (w 0x1940a0814b029e 0x34606b88370f42 0x16ac2a3836b1059 0xb8419d86b7147a) (w 0x20c43bf846d0632 0x604284881d106a 0x52c0a780d10c5e 0x35c41b87a10282))) (q (q (w 0x109c2fb883281a3 0x209c2638b01104a 0x11b441684710a12 0x2acc00b81c10832) (w 0x93459187fb0492 0x1e8406b883701a2 0x5040a5814f01d2 0x9240e0890e81a3)) (q (w 0x35e1268b230ff6 0x38e25b89c51819 0x35c41a84851605 0x5e4413881d0efe) (w 0x52c0a780d102fa 0x4c12440d18282 0x93459187fb01af 0xabe05c8986831f)))) (q (q (q (w 0xcee05c89851045 0xe441ca83dd1041 0xf741fc83a88bcb 0x25dc41346c187b6) (w 0x187a396c4b9097a 0x2e1419a47c18626 0x5fc3bf814f1272 0x5ec3d0881b061a)) (q (w 0x50419d814b103a 0x121441a4a3f8eba 0x2082581c5011583 0x121427e8817101a) (w 0x1dfc58183df106a 0x53c4c9882702fe 0x1d740a0833b0296 0x28fe0858a3f0e06))) (q (q (w 0xd9c236843f12c1 0x2a3c3fd4b17957a 0x1b04202883104ae 0xa4a360c24d07b6) (w 0x5c4078831171a 0x2c5c41184790d82 0x1dfc40e814f1056 0x264c413814b02fe)) (q (w 0x12145c642938282 0x1b063158837106a 0x53c0a0880f1062 0x203e0bf877f103a) (w 0x5fc3bf814f0d81 0xcec0a58993104e 0x127a360c75d0282 0x7fc4ed882f0bca))))) (q (q (q (q (w 0x1fec58182470dee 0x1b04418825707ce 0x4441498821002e 0x1dfc40e814f01d2) (w 0x1e84396824d02fe 0x28fc412880f02f6 0xcec0a58993104e 0x1dfa149c75d0282)) (q (w 0x264c413817f1582 0x1d740a0833b0296 0x24e439a88348bcb 0x1cb42f284fd0e06) (w 0x5ec3d0817f0efe 0x264c413881d0526 0xcec0a5814f0eba 0x2b0454845e58282))) (q (q (w 0xf7c4068821102e 0xcdc35c89c11606 0x2094085881b061a 0x1e840bf877f0bca) (w 0x209c40e829302f6 0x52c0a7875d1326 0x342149c1410676 0x261c58b882107d2)) (q (w 0x4fc14981411056 0x4fe49d84ee81a3 0x42c3d08a911035 0xa4c0a5818f1616) (w 0xd40cf433b8282 0x30c16c82dd011e 0x6c328806b018e 0xe5c1c9863d0c66)))) (q (q (q (w 0xe441ee882107d2 0x2c0424f841d0836 0x19744ed833b104a 0x13f438186f70c9e) (w 0x3a441487e5103e 0x54149818f0132 0x1dfc05c882308f2 0x504068814b0156)) (q (w 0x20c4170813e8037 0x12dc41b862b106a 0x208c23c8293031e 0x52c055877f0172) (w 0xd600d814101a2 0x1ae441889c109dd 0xc3441b83370c56 0x42c3d0881b098e))) (q (q (w 0x6c01a88251616 0x2ac411877f08f2 0x3440a5818f0172 0x6e40e82930282) (w 0xfac25384390b51 0x2c5c28488211662 0x50441580b90296 0x20c4131862d106e)) (q (w 0x261c40e82930c5e 0x1a8c51e82f503d2 0xc3460686b10d6e 0x42c083881b0f42) (w 0x98c316883701d2 0x2074149862f1062 0x174201ac01b104e 0x10642eb843905fa))))))) (q (q (q (q (q (q (w 0x127430e861f0722 0x20cc4ed8749093e 0xcdc4eb86b10d66 0xc64396826301d2) (w 0x20dc41a81150222 0xa4c31788310c5a 0x209400d8827103a 0xabc0a54035806a)) (q (w 0x50401a87a102fa 0x207200dc01b104e 0x2ac3bf403582e2 0x6c0a7814b006a) (w 0x53200dc1410526 0x6e0a0801b055e 0x185201ac6451551 0x84c30f406b8a9e))) (q (q (w 0x30e0448996811f 0x34624282e11015 0x18fa09fc959046d 0xcd20a0c0f301ee) (w 0xa4e16d818f862a 0xc5419a82950c39 0x93c128863a852b 0xc3c53d8c0c855f)) (q (w 0x150c2b7824a8677 0x3e431e43938382 0x13741a9439781ea 0x12e4548441b89c2) (w 0xc2416c8334883b 0x93c128819e8873 0xc0c14f83048a9f 0x185616f86408bcb)))) (q (q (q (w 0x1126224843f0b99 0x38a328c0530491 0x1122360c17704aa 0x10fc214472d8a2a) (w 0x20362238aac8e6b 0x203e1248a730495 0x126a40bc1b50a79 0xe9249dc4fd13ba)) (q (w 0x275e2bb85730776 0x6b251fca1d079d 0x2c0394a739056 0x10cc28a8ba2951f) (w 0x18463088618955b 0x2b060a5801108d9 0x90a581c1b50485 0x4ea585c247001e))) (q (q (w 0x7840154b2381de 0x1aac550402b81b6 0xf6a355c313148e 0xf5a523c36700aa) (w 0x4c2364b7f87fa 0x2aa40f8896e971b 0x2e8e1db841492df 0x2fbe1a984470955)) (q (w 0xcb253dca7b066d 0x2e642364bff853e 0x12b42208c1e981f 0x6841024c1f895e) (w 0x173415182849883 0x293c1ed4c438baa 0x26be4d783da949f 0x1752622c57f0c35))))) (q (q (q (q (w 0xa8c2ea4c47884e 0x299a151c4270b9a 0xa142ea420b8416 0x2fba624c4270546) (w 0xd46064bef95ba 0x6fc165403584c6 0xc3c180883e9897 0x5d43c54c4d860e)) (q (w 0xc340b58336989f 0x2af421f846c98a3 0x10143b54c5386ce 0x315612b82551186) (w 0x15c262bca7705e1 0x159a615c5771856 0xe242a04c598e2a 0x31761b2854298b7))) (q (q (w 0x169a62fc35f06a5 0x309c46646358c6a 0x2e02630c5250a4e 0x26bc57c4b8184ae) (w 0x25824d7c3651556 0x8d2631c43f08be 0xe442b4495992b2 0xe241c0846c98cb)) (q (w 0x31a662b823a98cf 0x31ae00780110a85 0x2cd2636c30714dd 0x30324d0c3491342) (w 0x2dc0a64b3584aa 0xbc40d786fe98df 0x1bfe34b8649046a 0x2a7a638c0b70595)))) (q (q (q (w 0x17c5224a9f86ba 0x31d61ad8c5a98e7 0x15da55fc1af157d 0x29321ddc5730776) (w 0x13c3ac4a4d84ae 0x1143b24c778092 0x222a63bcc770f96 0x22fa63cc8210bfe)) (q (w 0x16aa63dc8270bfe 0x28fc2804c7d87d6 0x5843b04a3f87ce 0x12b263fc85b0f8e) (w 0x208a640c3a1099a 0x20b2641c5fd0bfe 0x320e641889f0c02 0x169a642c105028d))) (q (q (w 0x131c27e4c87947a 0x322e2c785729913 0x31fa394c2570e51 0x32360a7807b131a) (w 0x323e47585ff106d 0x1f1a648c3e7079d 0x6b2649c855009e 0x211c0d64c9591b2)) (q (w 0x326602e814a992f 0x1c141e74c9b8156 0x32763ea81ac8e0b 0x2a8264fc6d3079d) (w 0xc640b584bd173a 0x32860fc81ac973b 0xb32651c85d0359 0x267a652c1bd0162)))))) (q (q (q (q (q (w 0x9224cfc5cf0886 0x32a61338ca780ba 0x32ae5e480d90295 0x150a656c3690031) (w 0x145429e4caf8a2a 0x32ce15282fe9963 0x32d60ed81d70485 0x10a265bc17f1695)) (q (w 0x9406f4cb98882 0x92c0fd880e804b 0x32f62c985729977 0x2a5e0fc8a970605) (w 0x902659c29d1965 0x223a120c1db03ae 0x1ef265fc3e907e6 0x52a660c4b70972))) (q (q (w 0x2b46554cc38302 0x22e4242878a9957 0x15666338558998b 0x1e8a663c29d0599) (w 0xf3a664c8430972 0x1c342884ccb9436 0xe541e64ccd8c82 0x333e1ca83ce879b)) (q (w 0x334605c805d0299 0x126c1aa8b9b0dd9 0x334e0de82cc9737 0x1402015c38b0055) (w 0x131c45d4cd587d2 0xbfa660ccc10f5a 0x7fc4eb4cd7863e 0x1cee2eb873a93af)))) (q (q (q (w 0x33661a4834b09e1 0x922521ccc11485 0x336e6358cc18382 0x3376204840f06a5) (w 0x322a06bc00d01ad 0xd3c20a4cdf83f6 0x338e1f384fe99c3 0x33960d082051969)) (q (w 0x339e13782711939 0x127a674c3950f9d 0x10441a94ceb872a 0x33b608484aa8823) (w 0x78c677c3890ab5 0x6c40cd827a99e3 0x22431e86850d36 0x1a8c11a82f105ea))) (q (q (w 0x7c419986b11246 0x8dc01782f48337 0x66c35889230d46 0x15920cdc1f10666) (w 0x12dc3e74cf383e2 0xe241bf894a99eb 0x33e61b58a0099ef 0x17b267dc62f0fa1)) (q (w 0x274267ec5cf0886 0x33e428a85430386 0xe1e1c3855a99f3 0x17405b81bd0031) (w 0x11dc23d878c99ff 0x1e6423c88c688f7 0x12143c44d0188f6 0x12143bd4d039132))))) (q (q (q (q (w 0x340468188a69a0b 0x342614382c49a0f 0x1f5c685ccf90fb9 0x922686c5f10bde) (w 0x3062687c1df03b2 0x1a040d84c1982a2 0x1d640bb87d09a23 0xf9c410498d931a)) (q (w 0x7a42ba4d139062 0x345e02788209a2b 0x271a68cc3e70a01 0x20324e3c30d02de) (w 0x118439a480d891a 0x26364c68c7e8e6b 0x32da23dc47b1a05 0x2f46694c7f8156))) (q (q (w 0x2d1651b8b44996f 0x1cc236ec3410db9 0x4dc64647318a46 0x334e0068bb4991b) (w 0x2e72068c17501a1 0x8842cf4b9d84c6 0x340e0de8bea8b3f 0x13f268dc1110299)) (q (w 0xfa43bb4d1d9382 0xe5452e4d1f912a 0x348e1db83a49a43 0x1e92692c57b0ac9) (w 0x26f42ad4d2782d2 0x2b40a34d298a7a 0x34b610085729a57 0x31c22a8c6f30aa1)))) (q (q (q (w 0xfac44246f3837a 0x15c4c94d2f8ed6 0x15cc1dd85a09327 0x34ce46e81ac9a63) (w 0x15a269ac3950941 0x17a42e94d37872a 0x2ec44f2861c8ba7 0x92429b83da8bd3)) (q (w 0x34e605a82c68a6f 0x15a269dc283133d 0x6e428b47178e2e 0x34f61418b8f19fa) (w 0x6b269fc4e11575 0x9f40d64d418a4a 0x1dcc1f588909a87 0x19e633c86ac9a8b))) (q (q (w 0x12b2356c4270b99 0xc846a14d478212 0x92a6a4c3050606 0xa0c17f4d4b80a6) (w 0x2d065a08b8e9a9b 0x11a4237837f1569 0x353e1b58540956b 0x341654d518a2e)) (q (w 0x6f41254d53801e 0x355e05a877a9aab 0x356669882270ae5 0x350a6adc1bf0589) (w 0x357616382cb0372 0x1cee24e873b0c39 0x1f626afc0bd0595 0x312a6b0c7dd19f2)))))))) (q (q (q (q (q (q (q (w 0x32d46a04d638176 0x116c09e4cb59966 0x359e07687ac9acb 0x262a6b4c13b12f6) (w 0x2a5262cc1f118b2 0xe544554a9583e2 0x3ec6b34d6b910a 0x2b8e1ca8ae29acf)) (q (w 0x22426b6c1e90485 0x2743c44d6f8092 0x7c44174d71814e 0x3ec3ce4d739036) (w 0x27c4114d7581e2 0x2082411cd710efe 0x1daa6bbc82f199e 0x25ea6bcc15902ba))) (q (q (w 0x8da6bdc23712c6 0x27341e74a07940e 0x1146bd49cd846e 0x2b7455a84aa9afb) (w 0xe2447f4d7f884e 0xe1447f43818702 0x30fc361437d86fa 0x109c2558aa70702)) (q (w 0x360e02783d29b03 0x32f26c2c2810bcd 0x95c19b4cbd83fa 0x362620285ba9b0f) (w 0x362e169815b0669 0x16c62b985b11ab1 0xbc4179803103ed 0x363602789ac9ab3)))) (q (q (q (w 0x363e12a80451469 0x9ec2f1869d0e65 0x2414431469d851e 0x2cb44ce4a7594ea) (w 0x36460ed8272965b 0x1dc03981dd04e5 0x1e440ad87d683bb 0xc6425e85e89b27)) (q (w 0x365614185d08bd3 0x127a561c1a71585 0x17cc44b4d97864e 0x366e4f682cc9b33) (w 0x17c418482db0335 0x1da6cec5ef0bea 0x34a26cfc22d044e 0x80411a81a1035e))) (q (q (w 0x145450b8da183d2 0x11409d4da38462 0x7c46be4da581f6 0x369e05b81469afb) (w 0x14b44884da9820e 0x14dc2b68d889b57 0x101402d824707b2 0x17642f085128a6f)) (q (w 0x187430f82130a27 0x362625f86c68427 0x225a6d6c2e117b1 0xc545794daf8746) (w 0x7fc2d88b0a95e7 0x58c64d87cc9b63 0x36ce0ba8789029e 0x5dc3e68c7f0ecd))))) (q (q (q (q (w 0x4140a44db582c6 0x225c6d487aa9b6f 0x1cca6d4c4b7098e 0x36dc3d54733986a) (w 0x53c0b1816f0f9a 0x27ca6ddc3391b73 0x1e226dec2cf184a 0x30346dac1751b6a)) (q (w 0x130c25f86c89b7f 0x26062eb89809b83 0xbc410381e91a61 0x2c43c44d319ab2) (w 0xb3c4f982e11896 0x229c6d5889f133a 0x18bc6d085729ab3 0x15241d786c69b43))) (q (q (w 0x187c2d385a90bbe 0x28f46d085790c36 0x1acc35b89230e92 0x267c1624da18d62) (w 0x201469881bf04ee 0x1a34450889f0a1a 0x1a366d5850f0e1a 0x1a8c34682311b41)) (q (w 0x143444d886d0d62 0x1c2c4508617113e 0x18bc4518dab0a1e 0x1d42698c83f114e) (w 0x7ac6d0c61b0dfe 0x182432088050b06 0x2d546ac82cf05b6 0x20fc1878d31133a)))) (q (q (q (w 0x143c38687eb1136 0x261c31788a31b56 0x34c645385ef114a 0x34c46accd3b1849) (w 0x229c4c385ef114a 0x2c7a698c6170a1a 0x130c6c44b1f8902 0x150c00882489b13)) (q (w 0x26c40df85b51b87 0x14344028631130e 0x371630b8dab113e 0x170c2df8a8705e1) (w 0x1d2435886a30a1a 0x7144fc45bf8d66 0x7a40f58c8b0a26 0x173c13b827f05e2))) (q (q (w 0x14343f5889b0bae 0x81c10045139142 0x15e41da85730b0a 0x168c289861b0c3a) (w 0x22944538631130e 0x1d246e282310b7e 0x143435886b30d46 0x1b2c38e88a10c2e)) (q (w 0x81e41f8dab0a1e 0x36fa289cc570469 0x226441f830f040e 0x2c416542079a62) (w 0x356445245c38386 0x2a1e45389870bde 0x81e30b850d040e 0x37144c3862f0d19)))))) (q (q (q (q (q (w 0x229435886a30c2e 0x16122dfc8a10b7e 0x229c10983110986 0xabc451862f1132) (w 0x16fc12b8251049e 0x1af43f5889b061e 0x36ac28786cb0e3a 0x84e3598749040e)) (q (w 0x227c28681bf1b85 0x31fc3e645bf9b56 0x22646d681630f12 0x228c3b382930c5e) (w 0x201412b8255055e 0x84c45389870b7e 0x934543883f061e 0x226c28786bd040e))) (q (q (w 0x185c6d5850d0fd6 0x17642f08ccc840f 0x143e0e08b508427 0x17666948c410485) (w 0xcd41678d5b13e5 0x35c625468d9b66 0x1c760d882348d97 0x176240bc555102d)) (q (w 0x26c40df8d2903be 0x36ac44f850d130e 0x36822ecc2070aba 0x17bc0cd82cf0c12) (w 0x7c445389870bea 0xc3c2ec880504ae 0x36ac3f5886d107e 0x2a1c10388a30af6)))) (q (q (q (w 0x16fa2ecc6170a1a 0x227c28689b10b6a 0x1d4462245bf9b56 0x182416f86ff0c82) (w 0x17d46ce819b059e 0x1bfe0f8830f0bde 0xcd430e814f1b51 0x1a8c3e686b10e8e)) (q (w 0x33f413b82f11356 0xabc14482db0bc2 0x21b418781f10dfe 0x81c28687eb1136) (w 0x1af4386862f1132 0x16fc4028dab0a22 0x261c45385ef114a 0x20fa103c6170bb2))) (q (q (w 0x17bc45282071ab2 0x143430b88a7130e 0x77c0f186ca840f 0x16fe4d881bf1a52) (w 0x36ac44f85d98a1a 0x71469446ff8c56 0x2cea620c1af16a3 0x6e42a1853d03c6)) (q (w 0x18842e7827f13f2 0x14344918da30b26 0x201412b88a5113e 0x18ac45189870dfe) (w 0x81c45488a70bde 0xc2430a45939b56 0x95c19b891b0616 0x8d4620871c8c2b))))) (q (q (q (q (w 0x248c2c988a103e2 0x226c41f86150d62 0x95c44f850d0fd6 0x228c4c386ff100a) (w 0x144438686870c56 0x17d46da8dab0bde 0x22a43168899114e 0x70c5a84593840e)) (q (w 0x1ac40f489230e3a 0xa0c19c862505fe 0x36d42c98dbd1612 0x201438682570d0e) (w 0x17bc37f88a50a22 0x228c45389870bea 0x22a4316862b1132 0x36ac44f850d040e))) (q (q (w 0x14f46878d28840f 0x184630884fa8b27 0x34a40f18b3b0a85 0x81c42b46158a7a) (w 0x18862df8910840f 0x2dea37fc1c10a79 0xc442d381ef0bbe 0x28f42b283ad0c36)) (q (w 0x1acc35b87530e92 0xc3c4ce8b2d0d62 0x36bc44043118af6 0x31bc3e6804f01f6) (w 0xcec53780e90082 0x10dc27e43ad861e 0x18560e186148e1b 0x18d630686090c69)))) (q (q (q (w 0x261c2d186151221 0x18ec340871c9677 0x2dee04c813896a3 0xc6462681090f55) (w 0x22942f788a69883 0x313628a8910988b 0x31be4508c57988a 0x2cea666c2cf1849)) (q (w 0x33346dd4c6f98de 0x34c602a8a44999b 0x267430d8609114d 0x1cbc39289390e92) (w 0x36862bd830f1552 0x27042d5860b0a01 0x368e35b86b9147a 0xce4306860f0b21))) (q (q (w 0x22644538db51b46 0x36866d088a90c5a 0xc3c2bd86350621 0x226c43688a70623) (w 0x203a31ac2070fd6 0x22046d4c1bf00b6 0x36ae1f9876707ce 0x262c2b480411875)) (q (w 0x22046d5880503e2 0x18b444c898707ce 0x36841ef86351152 0x18d62ae8207107e) (w 0x24e43a48b570665 0xcca392c72f0e4a 0x1814306861b13aa 0x353418387250b4e))))))) (q (q (q (q (q (q (w 0x15940f488a7130e 0x157428d82070af6 0x229c6d18ccc8acb 0x1c964c388991b72) (w 0x1d9a4eac1e918c9 0xf9c1f988811a62 0x22643928c3b87be 0x18d42b288a90c5a)) (q (w 0x31bc2ae851b0a2e 0x2cec42b89230ea6 0x225c5db819e8acb 0x31041d78315062e) (w 0x152414186190c36 0x169c41f86050a96 0x21b42bd8aa90622 0xc4610387eb1136))) (q (q (w 0x22646da8c3b0c25 0x261c18888a90c5a 0x157428d8517114e 0x1594391874718de) (w 0x161a188c8571676 0x70432843af876a 0x152e0df86508a93 0x145a2b2c621130d)) (q (w 0x31bc2ae85650a92 0x95c13188050ece 0x168c42b8311049a 0xe4c1b183528623) (w 0x12dc44b84c918d6 0x110c2e785d70c3a 0x15c40f482f104ee 0x18bc44c889d142e)))) (q (q (q (w 0x18ac4548857061e 0x1bfa1b1c3111146 0xc4445183630b5a 0x120436e849a86c7) (w 0x12dc07e83b108fa 0x225c19d80e31306 0x15cc1c883a303d2 0x226444d85790ae2)) (q (w 0x1ac44ed88a70c5e 0x215c31588a9181a 0xd4a1c9c3111146 0x225c2128c6b153e) (w 0x187c2eb84b70b9a 0xe4c35987490c36 0x18bc44c889d181a 0x22a442b830f0b7a))) (q (q (w 0xc444518c050c56 0x215c31788991b6a 0x203a1c9c3111146 0x15960e0847d80c2) (w 0x177c1d883f1174d 0x1d2430e861f09fe 0xfc635c89c10d66 0x256c2128a831665)) (q (w 0x12c425b88970746 0x22a43178899113a 0x6f412445878c56 0xcd44f985cd80c2) (w 0x1d9c12d858707e2 0x226c43688a10a6e 0x22a4187824d114e 0x18bc44c8db30c56))))) (q (q (q (q (w 0xfc618888a310ae 0x1acc351874906c5 0x2cca1b1c5150d62 0x181c30e45378746) (w 0x109440c458793b2 0x24444c3889d16a6 0x229425886b10d46 0x12dc44b84c90bde)) (q (w 0x303435987490b0e 0x229c6da8a87107e 0x22a4317889910ae 0xc444518c570c56) (w 0x10cc0f583ac8bbf 0x175c30d85790b0a 0x130c6c4871f0bbe 0x27044028b1f0b0e))) (q (q (w 0x1ae41b188810e92 0x21b460683930d66 0x24444c388a91136 0x215c31788991b6a) (w 0x20fc45385ef114a 0x18ac4508c57150e 0x2caa1c9c3111146 0xbc40f485730b5a)) (q (w 0xcd413b86b10d46 0x24442eb86090b9e 0x215c31788991b6a 0x20fc45385ef114a) (w 0x18ac4508c57150e 0x34c21d6c3111146 0x9543b38573880a 0x244442b83f1100a)))) (q (q (q (w 0x20fc45385ef114a 0x18ac4508c57150e 0xfc61c983111146 0xd8c4fc827f0d19) (w 0x18bc44c8cdf102e 0x2294488898710ae 0x2a1c41f88a70bde 0xc44451862b18ae)) (q (w 0x1d3c3078d1c86c7 0x2e9a2c2c61d14b6 0x1d244e0861b163e 0x170a2efc6b30d72) (w 0x36b419a8789059e 0x130c25f85df0b87 0xd8c402824f0b0a 0xe4c1d683f11102))) (q (q (w 0x22a444d886d1142 0x36d448889870c56 0x229c42b862f1132 0x24421b1c3111146) (w 0x4ea1c9c55d0aca 0x17402087cd0282 0x36d43f5886d101e 0x20fc42b862f1132)) (q (w 0x228c4c38911037e 0x220458f8dc10622 0x36d444d886d0726 0x2264453855d10ae) (w 0x228c31588a90c5e 0xb7c06143938622 0x66c2bf833b05e2 0x20146798d9d03e2)))))) (q (q (q (q (w 0x226c436883f0726 0x17bc2f882070fd6 0x1d4c351891d06c6 0x161c35c89c10d62) (w 0x36d419b86b30e92 0x22a442b88a70bea 0x228c31788990c56 0x275425640c38622)) (q (w 0x30c1418109060a 0x12dc26388970f56 0x1d4c3a485870962 0x81c19b86b10d66) (w 0x36d44c3862b1152 0x229442b862f1132 0xc4445188a70bde 0x181c40540c386c6))) (q (q (w 0x26aa1c9c5850c12 0x32943e683ad84ee 0x7a41028ca91586 0x6fc3658243059e) (w 0xd8c2ae8911130e 0x22a442b80c3049a 0x228c31788990c56 0x15a21f8c83f0622)) (q (w 0x1a8c3a982f5175a 0x159435885c28acb 0x20fc1f8880503e2 0xd8c4888987040e) (w 0xe4c25b88970962 0x226442b88a71b6a 0x228c31588a90c5e 0x4451342078622)))) (q (q (w 0x80c0e089f90492 0xc04182821d063a 0x1eac10382830212 0xe4c25b84c7112e) (w 0xd8c2ae80c3049a 0x24444c3862b1152 0x215c31788991b6a 0x228c45385ef114a)) (w 0xc38622 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(13,12215115830),(18,7969898751338826875028),(19,65288783422205408773849233),(21,119309427933321),(26,309519165923712737481087778833),(44,1425454),(53,62481017768964913116192491671568973864),(71,14020088496554242351149),(97,14362001468),(104,4464548965583463874585),(107,11812593815),(113,309514329630138468605683433504),(159,1445681871819456526),(160,15089733922307694649371),(164,10738720922),(199,11806479192865420779552),(205,1271288134118283426971757827006145081196797986),(207,14905419600110310195234),(216,1324114369164148775),(238,594274089419844137426158207116),(243,70124486732194071539032209),(251,10994736874783114616842),(261,2028404386888390116774549011972106),(264,212523165492200682788326650029407069528578917757329434),(265,2535600817310809674953263623241762),(288,833262149740863630),(297,13577348635934796931113),(317,11289920813158069854226),(329,11806479223652350337056),(330,114859759342597481028821024),(332,517249969341432039186687935647780430217282),(333,128150416794022560659816468),(336,116560246309013),(337,1094498968963571893),(343,117269494144196338226946082),(351,102266997989527),(363,35188197744665),(369,36269877760486248263516184),(392,14362222678),(403,1562782060006162458),(413,37781330205425513064038426),(418,8966104026902922125513),(419,14794739153262386675778),(427,1468229559387750471),(446,1094495120404390089),(448,1094502817254269129),(451,131957033410728),(457,37783396411922745173442592),(459,14942272563556993196059),(461,12175256455500821782538),(467,8634067138824709456076),(470,443220316574990212290379595807),(471,2515288693821595332952751874785324),(473,819708462857895969),(477,129207784546474),(486,12322906976431257542726),(511,63169953139549035506647062),(515,1085492869623087313),(520,8892357580805304320145),(523,72543814295617704243101838),(525,1026944424931295389),(526,29319808829428677921341469),(527,12470512451469814947858),(537,1094504467595583690),(540,11806208973589042167833),(545,133605831123122),(548,133605831155925),(551,2515266406971510306941989988876316),(554,871610736541905742518072639502),(573,1008923974476701785),(574,1053956124741853350),(585,1026944424662892697),(586,104576031414278396255133725),(612,1085496717980950733),(617,8412710713539419504797),(621,1139536065151606984),(623,117658348314654),(630,1135030266232520860),(631,12987016787981636993041),(636,62871706699349633019265160),(647,127008761307311),(648,194621209362531),(649,18136064235226508149735462),(651,15705358563),(652,16242229475),(653,16242262243),(667,129207314809039),(676,127005405601937),(677,1040432131049119889),(679,122105197422654854925770786),(680,2434149150677748454006948261855266),(684,1049465171444301974),(685,131957033337000),(690,1022604971449958754996294475818),(697,132506654990481),(704,4237577169922119083631047376055497164277121058),(708,127008023134391),(709,1139543212648317098),(712,34155991763778153507848224),(713,8855477611151066710158),(715,1139544311555875029),(717,1135039063399416012),(718,1135039063399415980),(719,1080994218401956011),(720,1135039063399170220),(722,34155991763778151360233489),(728,1135036313881682090),(735,1080990919330029743),(742,113811735838895),(745,8966135550450710519986),(748,1080990916444282979),(753,13724918087124272185396),(754,102816485294234),(755,1139544311555596466),(756,37783211917454912755327005),(757,134706416484532),(758,138554908508340),(769,15053083658781287170102),(776,7708187196958688130282974519984208),(777,1020099166546597742856454406176),(778,131956899332279),(793,1751936541212688394),(795,1769950939722170378),(796,1787965338231652362),(797,14315123789751604543522),(798,1823994135250616330),(799,1842008533760098314),(800,15089887040847405711394),(801,1139545412208287850),(802,3023169),(803,3514655),(804,3547451),(805,1094498417932353582),(807,3547409),(812,3449113),(813,3514649),(814,3547417),(817,3416349),(818,3514653),(819,3547421),(820,3023135),(824,66196252509633430609363084),(825,3547423),(826,14499591230488700059682),(827,14647165183078376472610),(828,11695686131284848214050),(829,14499591248083033849922),(830,14757935753601934344246),(831,15101247612),(832,3186983),(835,3350823),(836,2150183021712667094620374800023562),(839,1445681871819423758),(841,3481903),(843,3547439),(844,3186995),(846,36272091640008663909163026),(847,14905509706191610757174),(848,15034138720),(849,3383611),(850,2744635),(853,309519165923766777377276010522),(854,1099011914909573335),(855,3579064710499651502097),(861,34155991687204313848217632),(862,3187043),(863,127007620407462),(864,309514329630138468605683425297),(865,133605361385687),(866,3219811),(867,14942313105852063088706),(868,15052993570294320398402),(869,1040432681274704047),(873,3023183),(875,3481935),(876,3514703),(878,282280555275775397087943393298),(879,972895730301067417),(881,2892119),(883,3318105),(884,37782916774058281973399612),(885,2842911),(887,3514715),(889,101167352111263),(890,127008023134358),(893,8855473062466563088465),(896,1040451374918820039),(898,1562793056464879630),(899,1950162546862784544),(900,100617260548239),(902,12987034802380415344672),(904,1040450275608510665),(905,2974017),(906,2973999),(907,1562807901146923050),(910,747804643539490373091471999016),(912,11806208973589243494429),(915,1589788262728417302),(916,13614206068893428342816),(917,32342381650910976496189482),(918,1094503917571219669),(920,297140974714950986839901093940),(921,112736502093620529255030818),(922,119861331779735),(923,1053945129088696474),(924,34156139261156903793066016),(925,7708172377343631389729685710012442),(926,1589788262728384526),(927,1026937277300465809),(928,101167351906343),(929,133605831188693),(930,24181431311140196295327758),(932,3416445),(933,23879015370781403396653070),(937,3383659),(941,824246703410585742),(958,131957033476273),(975,12765561280206010277917),(992,14020088505352482938909),(1009,1044962121573015718),(1022,37783211944482009621430304),(1025,73451099037217024275710150),(1027,8375664079363223412878),(1028,12214755382),(1030,8412728729038447386839),(1031,1053944579131490446),(1032,1026942225236975816),(1033,532377691032703401500782886926),(1041,963870386016215063),(1151,1094495120471548102),(1152,8264925050529462878257),(1153,13023964301730452537376),(1154,95667176218673),(1155,12322934001327489499206),(1156,100954161383896490955063366),(1157,16108011632),(1158,125359158403281),(1159,1884342),(1160,1884374),(1161,1026938926232289433),(1162,8855148803293056737310),(1163,1058448728716075162),(1164,133606032556210),(1165,11806425149669892284448),(1166,3383583),(1167,2629919),(1168,1445673074652561430),(1169,3383599),(1170,2028448957264014187371642338213922),(1171,12416630957),(1172,1292568831210160160),(1173,1080987066072694873),(1174,10551947470165694996502),(1175,708167595791306944670606041110),(1176,126454038732824),(1177,1026940026482163865),(1178,15436873824),(1179,1058459725644046478),(1180,3547457),(1181,29319845736440270149992480),(1182,1292568830941724704),(1183,126458870571104),(1184,3449209),(1185,8264979067335235330075),(1186,114363102445735),(1187,1008925627771396248),(1188,8855419025868775497821),(1189,1094503917638443206),(1190,118761685827727),(1191,118761685909711),(1192,15436791929),(1193,100615380738099),(1194,8486484160887862321179),(1195,15704342615),(1196,1445681871819456550),(1198,8855477612254001168582),(1199,1026940026280878283),(1200,8412692695292820635790),(1201,2482463),(1202,128658296479850),(1203,1058448728514674830),(1204,1139544311555612853),(1205,1508768004556062768),(1206,8855139778499468304443),(1207,309519165923712734181814820878),(1208,792347517355601883927392223264),(1209,15436562490),(1210,16107044951),(1211,123707272953910),(1212,712768),(1213,10551947470165694996494),(1214,15436030016),(1215,86441775180659589822799886),(1216,133605830336563),(1217,309514329630174497402702397472),(1218,1491031),(1219,1753270),(1220,1040440377856114857),(1221,11142315338119512449038),(1222,123155906691105),(1223,127558852591791),(1224,1013423728900579470),(1225,1013406134097330321),(1226,1058470721632542810),(1227,282280554095039643588122443794),(1228,968374535870169230),(1229,1094498968695120022),(1230,11806479192865622130736),(1231,1135040711928258738),(1232,8634058129426230091926),(1233,1364608281359892494),(1234,10551974489564368805902),(1235,8634058125577939419334),(1236,2629947),(1238,14508844000472858901004302),(1239,8523422700980246069390),(1240,1044962122311065775),(1241,1445673074652528654),(1242,19647258394216945615552526),(1243,1589839395187032124),(1244,1139513522008596634),(1245,1013428124329910414),(1246,127008761258150),(1247,138552827887740),(1248,3514721),(1249,2892097),(1250,1445708812874547232),(1251,29319845686888028321480733),(1252,19647258394225192422604814),(1253,29319698112943135964528654),(1254,24181431311148993462222862),(1255,24181431293134594952708110),(1256,12215107614),(1257,1292586425543950368),(1259,8670987648019868377263),(1260,29319845722916825407553568),(1261,3383643),(1262,2892123),(1263,13893165238),(1264,3416379),(1265,2580767),(1266,3121499),(1267,1040449725382910154),(1268,990912328437964954),(1269,1026944424327389391),(1270,1414228693312036890),(1271,16913186940),(1272,13825917006),(1274,1040432131183337622),(1275,1139536064883155144),(1276,963869287847886934),(1277,14315123807345938333762),(1278,1135006073687965820),(1279,14362820666),(1280,14362591262),(1281,123709622239385),(1282,16309330098),(1283,1589797059895312398),(1284,1058448728581857446),(1285,1062978718233223343),(1286,1982528),(1287,1491008),(1288,15033172023),(1289,15033876576),(1290,16242098240),(1291,1094504467595583658),(1292,1040432131049119886),(1293,3383631),(1294,2892111),(1295,3416411),(1296,1040449725382910094),(1297,2744607),(1298,24181431293125797785845777),(1299,1085494517078286505),(1300,1876182),(1301,1044962120432017583),(1302,1040432130981970062),(1303,1134992872366907451),(1304,8486340029205837258813),(1305,133597307232307),(1306,19647110820264355939139598),(1307,16309330130),(1308,16242098279),(1309,8486340030308973068315),(1310,3481969),(1311,34155733468823776722681870),(1312,127008761258167),(1313,1135030266030686301),(1314,127007553347726),(1315,118211460325521),(1316,11806208971939372072977),(1317,19647110820272602746191886),(1318,34156139369243293977493518),(1319,8634058125027915120782),(1320,1053962173465280654),(1321,34156139382775536758947882),(1322,716158662750707862),(1323,968361341596418201),(1324,1053962723422486682),(1325,37783211921949166198521888),(1326,4612172457219889520669),(1327,65289669010057027776749704),(1328,102816753819802),(1329,19647258443769736931311642),(1330,32342381650910976496230442),(1331,247607957051759260403119570954),(1332,264949393987766175309473579026),(1333,6899798441129872670736),(1334,11142315338119445266446),(1335,19647258394225192691040270),(1336,114363102060686),(1337,819754099772031030),(1338,1080959577744613423),(1339,2580783),(1340,83567246254135),(1341,19647258443765338347929626),(1342,837765196256469035),(1343,1135041810500346034),(1344,990912328639144095),(1345,1085492868750647503),(1346,113810192195734),(1348,1008875042450677789),(1349,1058466322848465038),(1350,927784408285929501),(1351,7674741838959682371724),(1352,29319845722916825340444701),(1353,3481963),(1354,32644945066126123295170586),(1355,842269349196808334),(1356,96218677321870),(1357,13355929156954310008879),(1358,3416427),(1360,14020088508102268911676),(1361,68917073721256414755258518),(1362,1013428127551529110),(1363,1094495120404332698),(1364,13577366650333239574576),(1365,1040449725315760270),(1366,76171292834334579537576138),(1367,702630265642000443),(1368,118211594215574),(1369,14430126247),(1370,8412710711340798935190),(1371,8412710711340798976150),(1372,87420771614784),(1373,1026944424662982860),(1374,118211594543254),(1375,100615380688935),(1376,972895727750733974),(1377,12416557208),(1378,12987052816778589241376),(1379,1026944424931451080),(1380,34156139261147557071765518),(1381,1094477526070509718),(1382,1094477526070542490),(1383,13577348635934797078569),(1384,1094495120471548054),(1385,1292583126337929242),(1386,1094498968963555482),(1387,1058466322915647686),(1388,118211594494102),(1389,1292586425544015904),(1390,120410617782426),(1391,10551929440923711389721),(1392,1094498968359362743),(1393,264946977058585753522872246294),(1394,309504657042854804172140847118),(1395,1292566082363932698),(1396,11806479192865420607517),(1397,34155733486843123370377230),(1398,13356005721448725102666),(1399,1292586425275514912),(1400,29319698112917294823981070),(1401,123617277192009961460531234),(1402,10551803340134145040406),(1403,936845490254913676),(1404,1040449725517127830),(1405,12765709902292852490266),(1406,1013413832088191132),(1407,1562802403186245664),(1408,29319845736440270149648410),(1409,1040428282691272873),(1410,1139539913509396685),(1411,716156463458951310),(1412,1099011914909311159),(1413,11812593834),(1414,1562802403186180128),(1415,73450951463264434129682638),(1416,29319698112943136233275424),(1417,1013428126947156118),(1418,29319698112917294823981078),(1419,1026938926433222798),(1420,1288108110657085466),(1421,2434178864865468816020628893401122),(1422,1085494518957400233),(1423,12987052816778052313120),(1424,1873550777474809888),(1425,10551947455322220896270),(1426,13355924648406880313355),(1427,12282306713),(1428,6789122479188201341073),(1429,15571149026),(1430,309517654212968340240143417392),(1431,37782510927659966457446429),(1432,14497276114),(1433,13960339658),(1434,96718677547955175890878481),(1435,29319845686869884500394006),(1436,1414228699687387195),(1438,13356171447),(1439,13577312604388260962352),(1440,1094477526137757874),(1441,12349530290),(1442,1135040711928479954),(1443,76171292811814382176207058),(1444,824256049930616982),(1445,87971601760401),(1446,1058460275534569670),(1447,1044962122311065769),(1448,411078048925814595148352666896638757109794),(1450,96718677800186443045756969),(1451,14020088512500382269497),(1452,127008761307319),(1453,129758143275051),(1454,11584965138294637936671),(1455,7674566194725924225164),(1456,1058469622188753101),(1457,12765561280205473407007),(1458,67707778953249512037597367),(1459,118208238706833),(1460,8929264583050610270409),(1461,29319845686895725909377038),(1462,240188175867049786649616834577),(1463,3579082724901046706193),(1464,8966158070098450620623),(1465,123709488275666),(1466,8707921672962785788108),(1467,10551893412126692425745),(1468,1040450275608510671),(1469,1288112508703596570),(1470,109413689344150),(1471,1085481323207401670),(1472,96718234826095207838384153),(1473,104576695564619044209549341),(1474,819690870134980633),(1475,70730683825120790760251596),(1476,37783101309053012942479389),(1477,127558852665527),(1478,118761685827751),(1479,1094477526137757862),(1480,1932094823784398874),(1481,27808651527870649867649046),(1482,126456051949622),(1483,309519165923766794971811274812),(1484,133055538471123),(1485,60147454136610015368790030),(1486,309519165923762277076787503121),(1487,19647258430245742634549270),(1488,9298240006267967611082),(1489,8265082710607321956496),(1490,118761685827607),(1491,2271899778577775247328590166507564),(1492,1878069771875745852),(1493,111225787599529900205940815),(1494,120960976511003),(1495,118761685434451),(1496,12765709898993713274909),(1497,544757697290793403921059741836),(1498,118211594076303),(1500,1026942225773822109),(1501,842274297670443158),(1502,29319845722916825407553565),(1503,12765628834750780817487),(1504,12766097217358431739983),(1505,492732477980334266989899538464),(1506,120407261962397),(1507,1472713364315717642),(1508,972895731106177177),(1509,1139536064882999453),(1510,1558361475721683018),(1511,8855477612254001307846),(1512,2744641),(1513,127008090284191),(1514,127008022716505),(1515,106393995490210758756270112),(1516,11806353092076122865689),(1517,118761685827743),(1518,118761684885575),(1519,8377170021389043374715695199281226),(1520,118761685852310),(1521,14610325769466728251436),(1522,1085494518957662409),(1523,34156139261164601313984526),(1524,37782916796570231252451357),(1525,1089973376687325334),(1526,8966203116541158547657),(1527,8412701705241055789210),(1528,1094493471136981142),(1529,824258249557745814),(1530,1040450275608436886),(1531,127008761372855),(1532,1089998115900416150),(1533,827042477460455760500823244872),(1534,127008090284182),(1535,1135011021960085660),(1536,1089998115900416159),(1537,1441253589946597408),(1539,127008090284215),(1540,936836693155217457),(1541,11806479192865622130720),(1542,11806479192865622065184),(1543,8929206034605851328662),(1544,1558361475654434842),(1545,8966176069101918019757),(1546,109411734719749163661615131),(1547,7160225445169943149278860122120266),(1548,10551785325185745502233),(1549,118211594469399),(1550,1932097572362125344),(1551,8412701700842472407194),(1552,1094478076094898330),(1553,53199119357155448965939336),(1554,133603213639863),(1555,1044962122311327951),(1556,1058466323519676623),(1557,1058470170803519662),(1558,8412701696994047139994),(1559,1288112508703596558),(1560,118210788769875),(1561,8265136760399987286172),(1562,123616834470152191827386402),(1563,1288114707726852110),(1564,282280554205729115229634494482),(1566,118761685901462),(1567,1026942225639629000),(1568,542282421638229936092956074045),(1569,1094498968359354550),(1570,16242098262),(1571,1094498968963571890),(1572,8966135553749580988598),(1573,1040432681274695830),(1574,133606435217622),(1575,8043465016613079097377),(1576,11806208973588706598929),(1577,118211795869846),(1578,67707557569739948162424879),(1580,32644945066125572801159182),(1581,1040450824424702118),(1582,1040455773166624934),(1583,8523422700980582056135),(1584,125908511481958),(1585,8412692696942356586638),(1586,1630414672719790122),(1587,128107534688406),(1588,18136064235225958058344462),(1589,15503999119),(1590,57124143269719434202447886),(1592,101167352037535),(1593,127007553347743),(1594,1040450824827379878),(1595,927828394320977935),(1596,126457663111246),(1597,126458871070816),(1598,13577312602188029493265),(1599,10671562897),(1600,1058469622188712090),(1601,15436791990),(1602,842261101920100502),(1603,1914091971288039472),(1604,12987070831177165439005),(1605,1085496717980573866),(1606,67707520536664406315245599),(1607,138553901629564),(1608,12322934001327489499150),(1609,927828388952268815),(1610,1089970077414260850),(1611,837768498281513018),(1612,96218006151318),(1613,96218006151321),(1614,810742502202261534),(1615,1661872248267030542),(1616,8412557569709665771688),(1617,98967590600768),(1619,96768768655519),(1620,1085463729074913439),(1621,64987511270063823201181838),(1622,8523328098446211137672),(1623,1094503917571063974),(1624,1094503917638443174),(1625,102816753819818),(1626,8375664084311025746090),(1627,118209782366383),(1628,121510666354899),(1629,837765749569536142),(1630,1139539913509134509),(1631,1080977166776803345),(1632,127005405601934),(1633,1013397337601654926),(1634,981868288160776281),(1635,833266548525547670),(1636,8264979100320718872634),(1637,1860030631871332366),(1639,12322906976431257542670),(1640,118209245339802),(1641,14430126223),(1642,12986944725439192760337),(1643,1139513522210095274),(1644,1135028616763613340),(1645,127008761053359),(1646,1026944424327389329),(1647,1085496717980590253),(1648,8265100726655300206736),(1649,12987016787981905813536),(1650,1053944579802652841),(1651,8892141388778314014750),(1652,8043492043707663343646),(1653,12765628834750780792858),(1654,990912328639144093),(1655,131957033476264),(1656,131957033476281),(1657,13355929156955920621615),(1658,8043492053604476100638),(1659,1094503917571219657),(1660,1094503917570736158),(1661,132501755133982),(1662,1135040711928217778),(1663,891813343278653576),(1664,123155503587415),(1665,1089973376687399062),(1666,5829855740962542395422),(1667,123159664853081),(1668,8929061902373466046630),(1669,1058472916629209118),(1670,129203220455454),(1671,128104850071694),(1672,1751956333764345895),(1673,8855364996965891448886),(1674,129758144315435),(1675,7600878243190485016591),(1676,12987016787981637378080),(1677,8043618173089700036750),(1679,9298086833846011830353),(1680,37782916841612276182507549),(1681,119860794867915),(1682,13356005721448725102634),(1683,702614872478982169),(1684,1080990919329906854),(1685,824246703410593945),(1686,8707921672960638042284),(1687,8265069165717538734161),(1688,127007553347729),(1689,98967590600824),(1690,12765628834200420999194),(1691,13355924648408021327914),(1692,968375087236792473),(1693,9298253512116429856951),(1694,623995230677291748065262600361),(1695,8412728729038313152669),(1696,124806650757288),(1697,8412557571359201657000),(1698,8929151952371149840465),(1699,990912328102273181),(1700,68915671624569631903293594),(1701,96218677297297),(1702,1094478076094898346),(1703,127558852731046),(1704,1053969871388991654),(1705,12349530255),(1706,100617059385486),(1707,7932924197298468274200),(1708,1135040711928275127),(1709,1040432681274720431),(1710,69823878640316744065187990),(1711,118209849516198),(1712,1040418382992457758),(1713,8523364137141049614495),(1714,10551929462364255281166),(1715,981870484633411611),(1716,86446239585456102966550542),(1717,8265123242997524987979),(1718,96768768655403),(1719,8929151935873978343439),(1720,963853886832238615),(1721,8633913996085943459883),(1722,711654509138894875),(1723,827014676003959742973000204302),(1724,1008885483583037465),(1725,225322920576877649162462814222),(1726,264946673646399610962649014289),(1727,8966144560948835467414),(1728,8966167083895043580058),(1729,12322780866295170981919),(1730,1139544311555645621),(1731,11806425149670160719904),(1732,122408351372412926619615298),(1733,11806208974138932191257),(1734,23878056036510077672480790),(1735,19647110815760756311769105),(1736,1080965627274182828),(1737,8486213926217247629345),(1738,1099011913835569335),(1739,27808651491857247890653210),(1740,119861129715802),(1741,94907429095759373452927002),(1742,2454436501159933558788927737159714),(1743,8744693534779314937998),(1746,86441553675605619815735313),(1747,100616052662426),(1748,70730683775565250262589585),(1750,11806461196059701379097),(1752,1135036313881764015),(1754,963823652343128097),(1755,102815075917981),(1760,123315045737123898500644930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c409c847b15b5 0x1f340e18acb0132 0x225c0748105096e 0x1eac1418c410602) (w 0xc1c1878319107e 0x17bc6da88a50186 0x215c45389871222 0x18bc31588991152)) (q (w 0x2b2a061c3111146 0x3dc3194207801e 0xd8e33b8be28623 0xfc62c6839f0ae9) (w 0x11ee2c683a10ae9 0x10a22bfc26318f9 0x1cea2c2c5d50886 0x9222c3c749143e))) (q (q (w 0xadc19a45c38082 0x3ec25b8b368bab 0x188637584948bbf 0x247409d463596ee) (w 0x19de25c879e8ca3 0xbca346c0ed05e5 0xbc237fc3350566 0x248c35182350572)) (q (w 0xacc15a85128573 0xc3c15c86b1133a 0x3ce07983108567 0x1f3215cc0a30c65) (w 0x258c11b43119046 0x12dc07d85868a27 0x1c961ca8d968e3f 0x153a39dc99f058d)))) (q (q (q (w 0x27b438f474f9b12 0xe545b1471f81f6 0x19ec37284868f9b 0x86c11385748cf7) (w 0x1a76046869c8dcb 0xbc2208c40b0821 0xa3c5d387eb83e2 0xec421b8731033a)) (q (w 0x1a8c3a4861f0c3a 0x260c35886b306ea 0x12dc187833701c6 0xbc40448c3881c7) (w 0x264496408985ea 0x10de01b80768763 0x25a2398c1e3169d 0x18342d348058a2a))) (q (q (w 0xa7c15282c49017 0x205e027897a853f 0x2a6a40cc4bd0b0d 0x14c411c4897872a) (w 0x262c53b82f49133 0x2b6c6d2489b83e2 0x12411b489d896e 0x17e447c48a984aa)) (q (w 0x12dc45c495b8be6 0x17cc449496391fa 0x260e1aa854092d3 0x34ca4d5c5f30ee9) (w 0x197c08149d58be6 0x92402c41038c72 0x29de12a8a6e93e7 0x1c9a543c0611981))))) (q (q (q (q (w 0x1c9e58084fd08b2 0x1c9c22984571725 0xc6e33c831a8e4f 0x26d233cc4b70c39) (w 0x16542ba4a9b808a 0x2a5e54b80588b2b 0x165254fc1ff1a95 0x184125459583fa)) (q (w 0x2a6e12a8a9a95b7 0x32fc3b283e70ee1 0x2d3e68b87c29677 0x2d4e53c8b850efd) (w 0xb5e53c82d70f05 0x1dea081c7ed0205 0x28622888230142 0x27c53cc04f0279))) (q (q (w 0x9a40d98248970b 0x1e642f787969727 0x2ede2f788dc974f 0x2f8e13782710359) (w 0x23621cbc3970a9d 0x1245374c05946e 0x95c59f4c3b84aa 0x21540248760967f)) (q (w 0x2bee1ca8afa9883 0x315e3bb84b70ed1 0x8e2637ccf50fc1 0x32963588923057a) (w 0x32fe3db831911ed 0x338c660c9c31235 0x33d62fa8774999b 0x345e45c85f51049)))) (q (q (q (w 0x347647e85f5106d 0x1b22310c6211645 0x1eea6a5c4c50982 0x12c427f4da18bea) (w 0x36ae3398b229b47 0x1c9a6d7c5ef0f71 0xfa4360472781f6 0x220c07887a88d83)) (q (w 0x34260dc8d089b67 0x1c9a6dac5f30f75 0x7c44304db98972 0x33d667a875c9b77) (w 0xce40d782cf0595 0xc3c38f4dbd8472 0xcdc11982f49b7f 0x1e82119c6b90d52))) (q (q (w 0x26ac3b34da19b42 0x18cc0e8863a9357 0x10de137843683a3 0x2c402a81c31959) (w 0x256c6224cad803e 0x370e01b8132988b 0x32fe19a891b197d 0x1eaa4eac9d513f1)) (q (w 0x17bc3ba49f99b6a 0x37026e2c7731b6b 0xc1c1174dc795e6 0x372e07d881a9b93) (w 0x370a6e6c039025d 0x24406e4dc38652 0x374612a8d7c9b9f 0x1c9a6e9c09907fd)))))) (q (q (q (q (q (w 0x29f44774dd5896e 0xad415b8d8c9baf 0x376e6528a349bb3 0x22426eecdd90672) (w 0xb9c0134ddf8bde 0x378632980a8804f 0x8ea6f1c4b70725 0x1bfa6f2c1930322)) (q (w 0x19ac48e89e10d62 0xb9413f8d388dff 0x37a61c884329bcf 0xdc0fe858f045d) (w 0x163e2f788c6845f 0x22c31c865f0201 0x5bc0bb87568117 0x18e60e185168203))) (q (q (w 0x23aa32fcd0d0fbd 0x1440a14deb896e 0xc7464e4ded8156 0x15ec4474def8642) (w 0x24c0734df1911a 0x227c2fc88e69be7 0x17c43eb489f9472 0x5bc3d44a398fbe)) (q (w 0x1fb443789249beb 0x21e44924df7915a 0x22ca469c7f511a6 0x4ba492c8f1096e) (w 0x219a6fcc32b0452 0x55c3d2497d92fa 0x2d760f88b5c9bf7 0x215a6fec4b90f49)))) (q (q (q (w 0x38064338dff8be6 0x2d8a701c4b90929 0x6b238bc1f10e2e 0x17ec5ca4e058436) (w 0x36ae6d586f0972b 0x23ba703ce0302ae 0x23b2704c84f03e2 0x1f82705c84d03e2)) (q (w 0x2e0a706c85112f6 0x13c3e24dab9b56 0x7c46344e0f907a 0x55e0ab8af498d3) (w 0x384640d85f5109d 0x2b260f485791591 0x1e0a44ec1611139 0x1dea709c16302ba))) (q (q (w 0x23d270ac16302ea 0x1e4270bc8310bea 0x1e6270cc77f0bfe 0x6b270dc5f3013e) (w 0xf9c5774e1d91aa 0x1e1c24288929c3f 0x388e242884e9c43 0xfa43ba84850ea9)) (q (w 0x389627e84ff1c42 0x389e3cd848511f9 0x1eea711ce230f01 0x12dc68f4e29898e) (w 0x389a715c50109fa 0x23f2716ce25096e 0x38b47154e299c52 0x38841f3892a9c57))))) (q (q (q (q (w 0x24ae27a84fd09fe 0x38860b081730ef5 0x38843ac815d0ea9 0x22064b488809c43) (w 0x228a4b4cd991171 0x5a43db497592ea 0x37c430f41698f2a 0x1bac6754d99912a)) (q (w 0x2b2a717c13b1c5b 0x2ac41654e31801a 0x383670688ba9563 0x22ea719c53908dd) (w 0x11b271ac85101f6 0xd3c24b4e37979e 0x17bc2f888e69c73 0x17de2fb88f891cf))) (q (q (w 0x38ee44883e90ee5 0x38de1b28c611c6d 0x38f642881f111e1 0x34a21c3c38707b5) (w 0x14b471b4e3f8026 0x34260d18d089c6f 0x23a2618c3551861 0x14ea2fbc8e70bee)) (q (w 0x17bc47a48e78a4e 0x377e6ef88929c83 0x332e37b83e91995 0x220a721c36508d9) (w 0x4e40278e0f01f6 0xdfc24b4e45827a 0x2582723c46908de 0xd7c5d24e4986ca)))) (q (q (q (w 0x332666488409c97 0x39363d180ef1081 0x11a407084450541 0xf42070c0b51a72) (w 0x1a5c50d82390a66 0x31f4150c72f0e46 0x6e40d64e4f84b2 0x394605a8de70596)) (q (w 0x394e57a892d0f59 0x23324d1c9a3046d 0x11e44514e558be2 0x2a8445a48a38f2a) (w 0x1ecc2fe87aa9caf 0x39666a9814a8f57 0x367a72dc1c318e1 0x166e2ce859b0782))) (q (q (w 0x52a2cec0b71695 0x367e0288b4b8176 0x397645885f11171 0x224a72fc5cb0a7d) (w 0x1dca730c7750092 0x8c453a4d6f9ade 0x36062938d8094eb 0x8ba050c2b10141)) (q (w 0x147c2a8422f84de 0x84e0cb82128aa3 0xeba1b1c52106c5 0x21bc08143af8a42) (w 0x2a6e0af8a9a8207 0x36726c7c15f1b1d 0x68c69e41998332 0x8be190822e9a7b))))))) (q (q (q (q (q (q (w 0x2cb2109c5230425 0x5bc5974b2d861e 0x36761f483ce965f 0x303a670c34b19c1) (w 0x6b2607ccd30022 0x151c2d242218442 0x1dd42f8876c8b4b 0x346e5da8d1a9cc7)) (q (w 0x3962732c5f10f65 0x2dc5424e598176 0x39a60a88af49ccf 0x22c24b7c3eb12dd) (w 0x2822735c7b301e2 0x6fc6944a098366 0x20fc23b88429cdb 0x39be2f888ea907f))) (q (q (w 0x2e921cdc6d10735 0x276c5d846d186aa 0x2d8455d8b30974b 0x76471f4b61884e) (w 0x7666138c5d1c6e 0x12a271bc25912dd 0xc4c3464e3f884e 0x33c472f82cc9ce3)) (q (w 0x334c5fe81c306d6 0x397e05d8e590296 0x2eba388c71106a5 0x19cc1d84e7388e2) (w 0x39d63a18b448763 0x65433a86830361 0x14742908cf2832b 0x83c14681c7032a)))) (q (q (q (w 0x262c5ae82f50476 0x2a74349819583e2 0x3ec335866f13c2 0xa3613b8b5c838f) (w 0x1d6233ac2050485 0x16963ef87d10b4a 0x338c341c9dd19d5 0x39e60788e778972)) (q (w 0x39ee6ba8d670f9d 0x262a73ec0f119d5 0x71c40b4e7f8092 0x5842774e81809e) (w 0x384c70a87c689df 0x3a160b987609d07 0x3a1e41c81750f01 0xf32583c057160d))) (q (q (w 0x7a46364e8987ce 0xcda636c3050602 0x24e448d495992b2 0x14042c887030c1a) (w 0x1ca42d54e8b84ae 0x1ca612b860b0c1e 0x30aa742ce850f05 0x37ec3e34e8d8746)) (q (w 0x11dc23480c29bf7 0x12e46714e8f88e2 0x10bc05f8e469d23 0x1b8432a841f0152) (w 0x24b4043863f0006 0x2c0438184190ce6 0x10be07d84f509fa 0x391e19c860d0b55))))) (q (q (q (q (w 0x1e726fecdfd10b1 0x37ec749c16f02c6 0x21540b187ca9bf7 0x3a5e26c84aa9d2b) (w 0x3a6642f81630fad 0x34d442a4e9b8be2 0x34274ec86110b2 0x375c17a4e9f861a)) (q (w 0x14bc29889ce9d43 0x14c60bc8d2a8a5f 0xe4a4e7c5f11161 0x3a9625b8ea3861e) (w 0x13f421783b10e05 0x9ac0d982428763 0x3a9e027898a885f 0xbd23a7c2930e9d))) (q (q (w 0x3a8c4754ea9861a 0x25cc755c5f110be 0x3abe54183d69d5b 0x3ac643484c70f49) (w 0x17c47568deb1161 0x5dc0ba87549bd7 0x1f6467587ca9d5b 0x3ad63a184e89d67)) (q (w 0x4043d2816d0ec1 0x1f540b1885c8203 0x36fe4f08dbe82db 0xbca75bc3910e95) (w 0x1ae4354833512a6 0x3ae613b87ea92a7 0x307e1d18c1f15ad 0x328223ec1bd08f9)))) (q (q (q (w 0x3aee124824b03b6 0xa1a75ec01708d9 0x68c0d082c91aba 0xa1e293855b19e2) (w 0x3afe629842b1579 0x172c2a08cf10591 0x28bc3f54ec198ba 0x23f44278b351352)) (q (w 0x9fc2e94ec38eea 0x27ac2118aa28ba7 0x111406f4aa387ea 0x246c12b868e888b) (w 0x239e4738bce8d1f 0x257622f851b12b9 0x2aea5e7c7311a11 0x2841884d09873a))) (q (q (w 0xc4604c8af88143 0x3b1624688dd06a5 0x7644f383a30a35 0x279c1dc8b869d8f) (w 0x2d144088ba09d93 0xfac01a4ecb8e86 0x20bc3ae881b1d9b 0x3b3e41888371042)) (q (w 0x52271bc0491c6d 0x5ac3aa4ed18216 0x22cc35588409da7 0x3b560578b068d57) (w 0x3b5e1a78425074d 0x3b660b381710ead 0x1de276dcb5315d1 0x2ac5424ed39da6)))))) (q (q (q (q (q (w 0x3b7e18c8aa09dbb 0x20c2770cc5f11fd 0x3b8e410875d0afe 0x2142772c57b0acd) (w 0x1e8c425884d1dbe 0x3ba61d483dc9dcf 0xd4a775c0b91581 0x19141994eed91aa)) (q (w 0x39415380968c8b 0x28b402c409781be 0x3b4e76c8ed29ddf 0x22ea76cc2d71039) (w 0x3bc6478889519d6 0x22ca779c0bb141d 0x7c44e64e579cae 0x444a64ef5872a))) (q (q (w 0x175649c85d4929b 0x1e743ed857b1a41 0x34863e787cb0fb2 0x3bde0af81550ead) (w 0x23ba77cc5f511b9 0x3ec24e4efb8bea 0x224c2f8888a9dfb 0x24b43758efc9117)) (q (w 0x98c1708b2c8dd7 0x1d9444988550f0e 0x2aa2596cdf1111e 0xc3c0684c9f993e) (w 0x218447787931be3 0x25344cc4eff9182 0x20942ff88b09e03 0x3bee77d882e9e07)))) (q (q (q (w 0x13fa782c1f10565 0x3c1e464886902ee 0x1f1c3ef8df10ef5 0x35e43e84f098fa2) (w 0x238a6bcce210f1a 0x2212471c82f0bfe 0x58c5074e219d2a 0x3c2e0b188589d2b)) (q (w 0x22e442c8df10f15 0x5dc3b24df19156 0x1dba786c88510aa 0x2144cb4f0f82ee) (w 0x26437789529e23 0x15ec18789b69e27 0x3c2e78587ce936f 0x276c3a38aa11c2d))) (q (q (w 0x1f3c0aa87ac9e2b 0x1e0c0a887c69e2f 0x56c3bc41518f4a 0x3c41898d969e33) (w 0x313c42c4f1b872a 0x21641878e56989f 0x3c7e02489cc9e3b 0x1f3645a87cd0fb5)) (q (w 0x3a1c0bb8c7f0ebd 0x99c02c4f219072 0xf143a184f09e47 0x23ba792cb0f0a2a) (w 0xc3c61d496592ca 0x2744904f2783e2 0x27b42c34f299b16 0x38e75280e293db))))) (q (q (q (q (w 0x3cae1a4834b09d1 0x5e4796c0af1581 0x224c06887871e5f 0x12c44428855061e) (w 0x30ea798c62f09da 0x28cc24d4f3383e2 0xe540f887eb0ad2 0x1fae3a989db0d46)) (q (w 0x1fac460887701c5 0x1acc3a4861d0a46 0xc3c2de8c0d0d62 0x28ce78788c081c7) (w 0x124665cccb09fd 0x287c5e64f0f87d2 0x36743c186d51792 0x231a5e6c04902e6))) (q (q (w 0x1ae44e085f51c56 0x38ae00d8b531816 0x326279ac11f19a1 0x3cd464d8e2b0176) (w 0x5e464d4c9989da 0x2e40a54f3589da 0x5ec02bc0571e6f 0x326631784ed1932)) (q (w 0x3ce63b58ea50ee9 0x302c0a380af16a5 0x1fac6cb86b101d2 0x1fae187839503e2) (w 0x367c3f58c7f1dfd 0x38c12a8f3902f6 0x168c2588c9900b2 0x38e798862f09da)))) (q (q (q (w 0x38c45583931171 0x38e187862f0962 0x3ab43c681710ed5 0x53c79a80570fd7) (w 0x53c79687ea9933 0x3bfe0a781489d5b 0x17d44778dd70e49 0x31fc6f8472585da)) (q (w 0x6c77f80e90e4a 0x53c64c8ead1b3e 0x18bc258830f01c6 0x301c6f540e39e62) (w 0x219c42d82ed141e 0x1e0c79a80589933 0x21642588173179a 0x367c5074bcd90b6))) (q (q (w 0x32640a78bcd0ec2 0x38c42c8861072a 0x2df2071c62f1e62 0xf141dc85710b96) (w 0x11a4236844109d2 0x38ac6f84b7d8176 0x2df427684b11e5e 0x2f340bd8eea979b)) (q (w 0x2f36071862f09da 0x2f365e6814f1dd5 0x38c5e68b7d141d 0x17fc47540e38c5e) (w 0x126c05d8bae979b 0x3c1c37b89db1a3a 0xe544648d1f0eee 0x2f4c5e64baf912a)))))))) (q (q (q (q (q (q (q (w 0x2ebc0bd8d9f106e 0x23c45be8d1c975f 0x18bc27684b1175e 0x224a071c0e31176) (w 0x2dda5bec8850726 0x3a943ef4baf9c5a 0x3c2c4554bcd8fa2 0x14541e28eb49933)) (q (w 0x1a8c4f64df1961e 0x302a4f6c6b10d66 0x2dda4d4c2f31352 0x33aa4e9c3e913a6) (w 0x23045098ae31e26 0x254c41a4e2b81f6 0x302c04c82b70dde 0x23bc3598ae319d6))) (q (q (w 0x2df471583931b7e 0x2f361878bcd01f6 0xf4c02084371939 0x13a437683bf0dae) (w 0x106422083550936 0x379c234846d004e 0x3c241ca89d1016a 0x26340a784ed0fb2)) (q (w 0x3ab62588bcd1c42 0x284c2f88c07117d 0x2f347568163118e 0x301c42f4bcd8962) (w 0x2f344338a0f0be2 0x3ec1938efc979b 0x7a44be830f1472 0x13a41e283b90aea)))) (q (q (q (w 0x37c459884190882 0x18bc07184b1179a 0x3c2c75188b8864f 0x12c419388ab10b2) (w 0x39d2193c0e30c5e 0x28646f54bcd8a1a 0x16413688fd1a3a 0x19cc70688170082)) (q (w 0x1ddc1768ef10de2 0x3ec434816313a6 0x232444a87e11176 0x17c447e4a198962) (w 0x28646f88e0d91d6 0x38e19380e30c5e 0xc9e42a830f1b31 0x397c0c081831659))) (q (q (w 0x1f2c44985f51042 0x23bc76687749433 0x283c70b8ecf0bea 0x141472f4b2d85da) (w 0x33aa596cb2d1b33 0x5ac3b78e759e2a 0x1c42756c30f01e2 0x2e5c77d4711946e)) (q (w 0x137427087110832 0x385c1878ead1b42 0x2cb40a78e5f141e 0x2cb625880e31432) (w 0x119c26e84e118bd 0x297420c8da1146e 0x3bec1ca857b172e 0x12c45078e17061e))))) (q (q (q (q (w 0x2cb40c18e5e98bf 0x38c2588a1918be 0x2e5c20c8710965b 0x1f6426e84e1061e) (w 0x2cb469087db0f8e 0x286607184b11432 0x265c22582890bd9 0x9dc04684190ba2)) (q (w 0xbd41798efd03de 0x24e432489db16aa 0xc3c2fa87510e8e 0x223442a8893064e) (w 0x16f42588887111e 0x301c62f432781f6 0xc9e0718a19064e 0x2b0250cc1111e01))) (q (q (w 0x2cb605d8a1902fa 0x260617989810c39 0x1d1c4c0830f12f9 0x3bf437889db0c92) (w 0x2cb45aaca3901f6 0x1d0c5a28419121e 0xbb425883270a2e 0x2640df82c8864f)) (q (w 0x2bd413b8059059e 0xbcc355815515d2 0xc3c1768d670f5a 0x56c1708c0a8593) (w 0xd7c23680b50f16 0x36643e782c90836 0x192468b85f11162 0x22e43a889390ce6)))) (q (q (q (w 0x22bc45a88591e3a 0xb2607184b1064e 0x18c2193c11f1581 0x1ba2164c0e30592) (w 0x302a355c4190722 0x24e40aa85e90c12 0x1e7c59686f11a1a 0x243c3d9885f0832)) (q (w 0xbb42588f251662 0x1aaa2f4c2c90be2 0x2d1c355caad0af2 0x218c472830f161e) (w 0x1c42374c4b111aa 0x1aae2588b0f0d56 0x26405a8d931259 0x276c24e841908d2))) (q (q (w 0x16043a887470ce6 0x3ec3f888751196 0x343407d89ed10be 0x233420d8b2d06da) (w 0xbb425886ab121e 0x17a426e84e10dd2 0x160607182c90be2 0x11b40d382c119f9)) (q (w 0x14541af85a1137a 0x217c20d82c1961e 0x1604187885d141e 0xb242f885e909c2) (w 0x304171458181c6 0x303414a8583039a 0x1f047298c0b0232 0x19cc333874702aa)))))) (q (q (q (q (q (w 0x2cb437889db0fbe 0x106415889ed0f3e 0x1eec598890f01e2 0xb2417684b11e4a) (w 0x219c18780e311ea 0x191c49640c18b02 0x1e64179815b0d52 0x174404c80b504ee)) (q (w 0x3c422f4c0fb08d2 0x302c606892d039a 0x2d41b08b128ccf 0xa3c333815b0f32) (w 0x1bc4339864905e6 0x175c2f484191dfa 0x237420d88db0b7a 0xc3c07d89ed0562))) (q (q (w 0x2d6c24f428f8962 0x1d1c32489db05ea 0x160c147861d0ea2 0x3ec18784b10af2) (w 0x24b40ad8798851f 0x10642348099016a 0x1d1c33989db093a 0x3ec147861f0ea2)) (q (w 0x1aac4878b2d0fbe 0xc3c06084dd09c2 0x12c42c088f510ce 0x30616480e305da) (w 0x53c74c8d9f0ed9 0x22fc42f8deb02ee 0xa3e176890f0be2 0xc9e78080bb064d)))) (q (q (q (w 0x36fc0b186f919c5 0x219c48783270fbe 0xa3c463889311ea 0x12c406084ed1be2) (w 0x33f2060c2c901c6 0xe92147c1ab0a4a 0x22c45878ba1078a 0x30445c89950be2)) (q (w 0x1b72060c0e30592 0x38e21883e107c6 0xb2655089e519d5 0x19ac2c0c9e10e3d) (w 0x192414685ce8b07 0x33ac38b86f10a1a 0x2d7a146c0fb072a 0x301c68e45e9929a))) (q (q (w 0x2c345b146678182 0x32dc02c46ab82c6 0x3043338e0c8dd3 0x3c62333c5030183) (w 0x395446e471782aa 0xe4c0288f0c8e3f 0x22140bc80af0296 0xe4a3cfc855061e)) (q (w 0xc3c442879f1c42 0xb323cfc89310aa 0x31ac00787c18b96 0xc3c392485f99a6) (w 0x217c00d8c9b141e 0x2bc0a3814b01d2 0x38ac3e8472582f2 0x284a4cac30f0726))))) (q (q (q (q (w 0x9b46b643b38766 0xe5402c8d97037e 0x1f4446080fb051a 0x6bc634805893cb) (w 0x34e41658c4b04ee 0x1dc03d804101b6 0x27940b187d919ce 0xecc05a8de70bda)) (q (w 0xc3c4ca814f131a 0x32321d9c5f50c62 0x13f4625826d01b6 0x1d8414686f700b2) (w 0x2d8c35785ed13b6 0xe5407d80b51bce 0x216c43087c7103a 0x18c423885f50766))) (q (q (w 0x36fc0b18b2081b7 0xa3643388c70fbe 0x1e7c238872501b6 0xf1c1df84ed0962) (w 0x111c24b8df109d2 0x36e06086671e56 0x2bc0a5885f1a2d 0x3c2c1c943b382f2)) (q (w 0x2164455830f0766 0x12c424b80db1172 0x3042238f2b09da 0xc3c6dd40db8cce) (w 0x9dc4c0805905ee 0x1cec324874700ba 0x127448786f113b6 0x5e40a3814b01d2)))) (q (q (q (w 0x145c5aa43b38a2e 0x106439a8e5d0766 0xece24b8517168a 0x80406e82cd124d) (w 0x172c02e8005001e 0x51c0a58123176a 0x2bc0bc85710aea 0x48e223849705da)) (q (w 0xa3449f8e9b1d55 0xf1423884b10246 0x12c41d98e5d0772 0x111c2748f2b09da) (w 0x36e06d86670182 0x1f62091c0411695 0x47c0a54201977e 0x225a146c0bb1332))) (q (q (w 0xf9c45a43b38af6 0x1f3447643c79106 0x1c961ca8aec8bdb 0x2bc0a5885f1a39) (w 0x2bfc5b1473582f2 0x1cd43f0479f82c6 0x225447883950f3e 0x383445d88c910d2)) (q (w 0x1cd46f88e6e8e6b 0x11c4258849711fa 0x3042238f2b09da 0x310a060c66701b6) (w 0x1eea06dc4690176 0x28c418686678be2 0x243c17689530e6b 0x220c37587ca8f9b))))))) (q (q (q (q (q (q (w 0x1bbc04c87cc912f 0x1d924c0c49d0dd6 0x265642a87cb02be 0x244a4f2c62d0181) (w 0x39f477d49ed86c2 0x28c64ed8d171b42 0x284c507816f1b41 0x286650c890e9583)) (q (w 0x2bfe29285271655 0x2e6a586c62b0181 0xa341ca846d0082 0x12c448789650176) (w 0x284a590c88b1cba 0x385c6d08efb1cf2 0x6fc3e085be9657 0x3c41868d96965b))) (q (q (w 0x1ebc6b581f11697 0x1ca47454b559182 0x1e9473c886296b7 0x2f4c50c4b5f90c2) (w 0x305c6714b6385da 0x385c77d8a13072a 0x10645908b62977f 0xbb45e9851701b6)) (q (w 0x222c60389f081b7 0x1f441868e2a9643 0x1e4a5b1c85b0f5e 0x33ac3da88ef1d3e) (w 0x305e49586f713b6 0x23d4186860f0669 0x24e437b8ce30f6e 0x127458086f113b6)))) (q (q (q (w 0x305c05a84690832 0x35d45958b6316be 0x1ebc0aa87d09657 0x2c825afcdfb10b6) (w 0x345a590cb5f1656 0x2cdc4e0809912a6 0xc346b383e719c6 0x1eb445587cf116a)) (q (w 0x2d7c590888310b2 0x36c4f284b1161a 0x2f2c7258ae29643 0x22f444288c10fa2) (w 0x392c5e54b2b8962 0x225e2588889112e 0x3bb2100cefd0401 0x24ac67180b517ea))) (q (q (w 0x2efc10089db0dee 0x1c4420c8b2b112e 0x12c406084e709ca 0x22fc48388e489cb) (w 0x1b5c1aa89090be2 0x33ac04c86ed08da 0x259407d839515c6 0x12c4272888b1472)) (q (w 0xd7c36f878c89cb 0x216c3e88bcb02b6 0x274244bc8bd1426 0x11b405a88e59d2a) (w 0x5b47418bcb06be 0x58c49a416d912e 0x5b444bca3912fa 0x36c4f280c109ca))))) (q (q (q (q (w 0x22c206dcb0d1642 0x22e468b85f1180e 0x2d44a940db81b6 0x33ac06886ef0ef6) (w 0x1f7c3ec89d1061a 0x3466ba879d0f8e 0x25f20b6c26d0491 0x2c3a272ca3902c6)) (q (w 0x26437549098c4e 0x1c441af841908da 0x2e443e646eb99f2 0x3c43338e6a8f9b) (w 0x2ec23484190f9a 0x12c4484890f12fa 0xd4a333c0db0182 0x14a41e285970dd6))) (q (q (w 0x3042588b0f0a2a 0x1cd617687348dd7 0x25f44c084191661 0x199c6ba86eb1472) (w 0x24fa333c0db0962 0x138c46380db1212 0x13aa333c6670182 0x2c3c28a83c50b2e)) (q (w 0x199c31688aa8dd7 0xd2461946678182 0x1bac1768a188f9b 0x199c27a80c101b6) (w 0x25f44c08a3893cb 0x10644f28e5d1aea 0x30425886eb1662 0x199e33384f501b6)))) (q (q (q (w 0xc9e4848327121d 0x1f6a4c0c9090181 0x18ea4f2c7cb07ce 0x2f45f04b2185b6) (w 0x243c38f8bcb1657 0x36c06086671302 0x242431689348ccf 0x28624c0c0db0182)) (q (w 0x36c3338dfb1212 0xc9c4c082ed0182 0x242427280c101b6 0x30406d86671302) (w 0x1fac742885a81b7 0x13965c689bc864f 0x260628a866786be 0x3fc07e8bc717f5))) (q (q (w 0x1f6475985f1072a 0x8041a087df0f7e 0x2d5442d420187ce 0x2d566fa88549433) (w 0x27c427e8a310ded 0x9341994a319582 0x7a416782431272 0x365c62581bf0de2)) (q (w 0x16405a88bf19d6 0x17c46b580f1061a 0x1ebc50c8a13092e 0x231c460888510b6) (w 0x140c22384b10f9a 0x27044a94a1981b6 0x1ea45aa830d09fa 0x346a5aac8551b66)))))) (q (q (q (q (q (w 0x32aa5b1c9651782 0x2d8c6258b2d10be 0x2cec27d86f713b6 0x2cb605a8471160e) (w 0x33ac02687f30761 0xd0433989db1ad2 0x2c0406887030dee 0x2cb45af8d7509fa)) (q (w 0xac417685bd08a2 0x11c451880b516aa 0x2664028875681a3 0x33ac78780e901e2) (w 0x95c20e43b1872a 0x107643087b511da 0x13f437b89db0761 0x365c4b688628763))) (q (q (w 0x34ac02080e915d6 0x2d41d8814f0296 0x13f21d8c1f1072a 0xec45af8d750d06) (w 0x2d540688059083a 0x12c450c8a31016a 0x1f3424b8b0d08e2 0x34606d8503088e)) (q (w 0x2c9c2ba81fb0359 0x18343dd41fb9bce 0x95c4e383330b56 0x24e451e81fb00b2) (w 0xf9c27d87030dfa 0x25f4485888b0e6a 0x3443758935121e 0x125c58684710962)))) (q (q (q (w 0xee41e283510f9a 0x111c060850309d6 0x6f416540d181b6 0xb3c16a8825016a) (w 0x1c0c02c8939066a 0xc3454884fd04ae 0x22ac3d688b502de 0x125c06888b910b2)) (q (w 0x11c425885030f9a 0x34658680db088e 0x1040288d2f1399 0x3a020fdc885051a) (w 0x7c40fd87d102b6 0x22fc515805904ae 0x35ac50985f50be2 0x231c3c688851182))) (q (q (w 0x7ec67b893e83f7 0x2f2c499838906fe 0x22f4463885b1186 0x139c2718b0d01b6) (w 0x15a20fdc0c101a2 0x1b1431b85110326 0xcf436680ff01fa 0x1d4c4838bfb19d6)) (q (w 0x13ec37b8a1b13b6 0x385c296839507ce 0x3f64878efb13e2 0x28ac27e8cc100b1) (w 0x1e1c445817505c2 0x3fe42a8893111e 0xe5467f879f1471 0xec6515896512fa))))) (q (q (q (q (w 0x13ec4ec82ef140d 0x29d459d87eb1602 0x2ad402080510832 0xf1625880bb051a) (w 0x276c40b82010bd9 0x1c0c37b86731436 0x11441e28e1509fa 0xa3464942018962)) (q (w 0x218c1ca8aeb0082 0xec402c820110c2 0xe2c1bf80fd01fe 0x125c1a6836d0712) (w 0x11c42de84b108a2 0x117c47340fd888e 0x24cc2928a370e3e 0x138c58680db01fa))) (q (q (w 0x7ec06080d109ce 0xf1467f805881fb 0x10644ed8efd1472 0x2f427d8ab50dee) (w 0x25f4485888b07ce 0xe2c1bf8cf7121e 0x11c42588497069a 0x2c3c38f40ff888e)) (q (w 0x3f407f89330a52 0x138c58680db03f6 0x3f606080d109ce 0x22c402c8a2b1a2d) (w 0x1e2c17085f1199a 0x24cc1c4837f189e 0x216445588b51796 0x3f445788831172)))) (q (q (q (w 0x2c3406884e309ce 0x30606d80c10962 0xce2068ca2b00b1 0xa0c53f40db96a6) (w 0x3bc31a40fd9612 0x212c3d187c50ebe 0x18bc27640ff907a 0x2d14286872483f7)) (q (w 0x2e5c3a384190ea6 0x20e442683191dce 0x20f442588510f46 0x385c76f8da08403) (w 0x1acc3a48d1d1df6 0xa365078b53066a 0xdb63bd81670f39 0x2e40a580511da5))) (q (q (w 0xdb21d8ca0f0717 0x34720a8c1510e2e 0xa341b6cda10632 0x301c146c4b1141e) (w 0xf16276850303f6 0xf1428b8d590519 0x12c406081fb0402 0x1d846cf83b0851b)) (q (w 0xe2c3c187a502ca 0x13b4282828d02a2 0x123c4a689ba851b 0xf1628284ec8763) (w 0x27c468e8e751df5 0x10740778da0883b 0x12c4507836d13a2 0x11b429c873a86db))))))))) (q (q (q (q (q (q (q (q (w 0xdb414180b5059a 0xdb627683b1091e 0x145c4878d3b01c1 0xa3424783c506da) (w 0x13b40fd80c10402 0x11045b940e18962 0x38627680e10403 0x38479280c112e5)) (q (w 0xdb675e8aca851b 0x243c05d82070295 0x29845a1890e840f 0x172c087830115fa) (w 0x18bc5988ba10b2a 0x80427883b9051a 0x140c07084ed1e4a 0x384792828d040e))) (q (q (w 0x268a070c3c509da 0x554434420183d2 0xb3c36542078f7a 0xcd468b824d051b) (w 0x33646c3864b066e 0x395c3a8893909da 0x216445d87ad0632 0x51a1d8c8b50962)) (q (w 0x1e2c4dd80af14d6 0x5540b3816b0f9e 0x10741d889ce883b 0x210427681fb078a) (w 0x21643d688b90182 0x3c944e741fb81c2 0x38607088b903f6 0x210c0fdc3951e1d)))) (q (q (q (w 0x20f442580590ebe 0x3cac22384968763 0x18bc0bc8bd3078b 0xa04650441d81c2) (w 0x13c61f48b6c89db 0x63427dc0b317f9 0x141606b8bfc831b 0x1074317818d04da)) (q (w 0xdac51381ac8aeb 0xc0c18081f90502 0xce41cb813a8bdb 0x13f438189390ce6) (w 0xe4c71182e1062a 0x383c4218781109e 0x211441d88390f8a 0x18bc0c646358fce))) (q (q (w 0xa54157418d883a 0x24e43a383390c97 0x144437889db0d7a 0x299424d81970a3a) (w 0x10645a98efb072a 0xa0c5988a0f13e2 0x18d4181830103d2 0x16f4258818d030a)) (q (w 0x4a40a7852d0182 0x164070862f023e 0x345a0c6c575083a 0x6340cbc8411842) (w 0x38408f81290182 0x3042f68e10831b 0x312c1a8811f0252 0x13a41e280cd01b2))))) (q (q (q (q (w 0x634070862f088e 0x147627e8a12819b 0x33d22bac6951382 0xc0c0f4823704aa) (w 0xec46108a0f0aea 0x65c02c84710962 0x614066805918ee 0x53c060818d078a)) (q (w 0x384317811f0252 0x308468e40cd883a 0x4a408f80cd10a2 0x22a066c0e10182) (w 0xf3c24d8ceb005e 0x13fc37b8a1b13b6 0x1d7a045c39507d2 0x45409b808b00ae))) (q (q (w 0x152a02bc83b0fce 0x1d7c708812984da 0x15c3e284f1031b 0xe5431788430962) (w 0x3b543af40579096 0x3a1c0b181770f8a 0x20f441c884300ae 0x304070862f019a)) (q (w 0x1efc045875880af 0x3bea045c7d90f92 0x22c67a84f1072a 0xc020cbca1313e2) (w 0x65a1e2c30309da 0x15c6db81150962 0x304070862f019a 0x13b61418cb6883b)))) (q (q (q (w 0x152220ec057083a 0x107620e84f184da 0x36dc20e84f11319 0x38431780cd00ae) (w 0x21042768d1680af 0xec202bc0570182 0x2eba1d8c4b10c5e 0x9541418c6d01d2)) (q (w 0x216c3b587d1032e 0x107663b88851182 0x31b46a680e90401 0x1d945be8255060e) (w 0x8061418c770f96 0x274c09d8e2d0edd 0x9541c987748a97 0x3a46108c6d060e))) (q (q (w 0x31dc100808b0a96 0x7ec3b0408b8506 0x1dda100c85510c2 0x22c44a88f103f6) (w 0x16420e81970402 0xec431781151b6e 0x33407080c10962 0x367c708408b80ae)) (q (w 0x325c1738e50832f 0x10da0fdcde7108e 0x113427483bf10be 0x2d40fd8037025a) (w 0xc1c40d8e2f01d2 0x383c31a83930bea 0x12c442781970f8a 0x15c02c808b019a)))))) (q (q (q (q (q (w 0x20e4428883d1096 0x304070862f1086 0x7ee01b8202832f 0x113427483bf15ed) (w 0xa045f181fb025a 0xe4c18383010606 0x13c77d8e2f01d2 0x13f2096c4b100b2)) (q (w 0x1bdc24d83cf01c6 0x19bc48e8a1f0dae 0x10645cd40e38cd6 0x192a0fdc46908da) (w 0x1be411c89390e92 0x11c427e85750e06 0x26415e82b903f6 0x236c41a80e314f2))) (q (q (w 0x3d409687f910fa 0x3bec1ca8e2f01f2 0x11444f889d1009e 0x1645098aff0b7a) (w 0x18bc066808b1b6e 0x12c40708057032e 0x2b2a02bcd1d141e 0x15c045c1c3017a)) (q (w 0x22c68b4057832e 0x30402b80e39082 0x58c79087c480af 0x284a07ac8391086) (w 0x3346db412d8c5e 0x3d409688e501c2 0x22c02b80c10c5e 0x304317805701ea)))) (q (q (q (w 0x25cc6ac890f00af 0x15e02b85170182 0x295a066c4191275 0x2b3c1094197820a) (w 0x2a4c3a387250c32 0xc5c37689db147a 0x15ec1ca8b970936 0x138469f87108403)) (q (w 0x18445d5421389ba 0x1d4c4e087230e8e 0xaf61f3857b0e32 0x210c15e8bcd0e49) (w 0x213c10084190426 0x212c4288839109a 0x14b42588847107a 0x1bb45498724857b))) (q (q (w 0x3bec1ca849b1c2e 0x12c428689f11a3a 0x199c20d43b18832 0x80446e441d8a06) (w 0x806468885d11aa 0x1494109808b0761 0x3474100841d0427 0x106429684b113e2)) (q (w 0x22c26e8213168a 0x38402b82bd0c62 0xdac4c740578182 0xdac0e085428403) (w 0x2cec4e28b808427 0x5240bd8787029e 0xaf64478105032e 0x15e060805701c5))))) (q (q (q (q (w 0x243a071c0b3092d 0x15c28b89731ab2 0x2f41b640578182 0x15c6f889728763) (w 0x2fb44b9441d8182 0x25cc1608056886f 0x34fc20d8e11086e 0x211c02b80e109c2)) (q (w 0x2c2a160c41d0182 0x58c671441d849a 0x3b2c69f8980886f 0x15c487851515fe) (w 0x106a226c62f01c2 0xa0c1478d3f1656 0x38616080e1089a 0x113622084471661))) (q (q (w 0x15c0708df1121d 0x209c21b87c28a97 0x8da21bc8211062 0x379c6a0457598ee) (w 0xdb45658497036e 0x3f41dc8595017a 0x15c795844d09d2 0x11042258d9480af)) (q (w 0x38402b854a81fb 0x30470840578582 0x1f147078e0681c3 0x242402b42c1907a) (w 0x1e9431088608897 0x13a63168056889b 0x30c22a5c62b00ad 0x2c4449d8595815e)))) (q (q (q (w 0xf9c2388447092e 0x385c5608bbf072a 0x27c468b8a131df6 0x152c27487cd0962) (w 0x18462fa88b88bdb 0x274467189dd1c05 0x284c77d8e171b42 0x17b45af89f10c22)) (q (w 0x152e27484b10a96 0x12542f6c01b0f85 0x20c467186f713b6 0x20bc40e816f0c56) (w 0x209441087a1104e 0x13a402b84b10a96 0x126c2ca84968a97 0x286c4ed8bdf079a))) (q (q (w 0xe541f38ce30dee 0x15c31686ea8b2b 0x1d622a5c54b121e 0xce2308c79d02d6) (w 0x3764666441d883a 0x18d647a87df04ae 0x192e46381630fbd 0x199e41381630f85)) (q (w 0x53c6db864b0bea 0x49c03982748d07 0xf14125821b023e 0x155c1c6894d0a0a) (w 0x70410086bf0712 0x17d466688f48a0b 0xaf60cb82bd05ae 0xaf42fa86351125))))))) (q (q (q (q (q (q (w 0x2f2c28280591422 0x138c19284b11df2 0x3a2a15ec0570c56 0x14145ef805908e2) (w 0xe545e583e70dee 0x20bc00d8831086e 0x208441a882b104e 0x12c458782bd104a)) (q (w 0x152c27180e1064a 0x243c02b86270c56 0xaf434180e0857b 0x38602b854b09c6) (w 0x139c31383a51415 0x3860708a0e857b 0x213221bcce90fb1 0x1bdc67189730252))) (q (q (w 0xb0424a805913b6 0x20f442587c501fe 0x3fe41c87a302de 0x165437b844717bd) (w 0x3fc315884d19c6 0x18b442187cd02de 0x38402b84b10f46 0x210441e83951072)) (q (w 0x212207fc0c11096 0xb842f88ccd01a2 0x12441c4837f0f02 0x18ac07a884d1656) (w 0x3fc2718bcb1086 0x211c41e884f1072 0x38402b80c10962 0xe54382849a81eb)))) (q (q (q (w 0x2c24045851681ff 0x38402b80f50c46 0x3d4225897281eb 0x247c6c340c18182) (w 0xb0624b83b08253 0x6b21d8c3231825 0xb046f38d3905ce 0x13a43e684eb06a2)) (q (w 0x15c1d880fd0506 0x3f607080c101ea 0x268c3eb85a50fb5 0x1c44c68c7714ea) (w 0x3644004800f08e2 0x7a402c8acb06da 0x47c09380bd184a 0x30846a680e9020a))) (q (q (w 0x138c19282bd0116 0x3041d8862b01fa 0x15e02b80e101ea 0x23e2060cef70c21) (w 0x20ca070c5f50bf6 0x2da207ac0e11012 0x298a07ec41b1a7e 0x47e16682cf04ee)) (q (w 0x3552093c1bf1896 0x91c02c42bd801a 0x208c05087c2848f 0x212c31087a28143) (w 0x4f2160c841107a 0xe744f34351808e 0x112e0068c0e86db 0x125612b8ddb1235))))) (q (q (q (q (w 0x1252273c25710c9 0x125602782571bb2 0x298a274c3190c39 0xd42275c2bb056e) (w 0x329419c45058ce6 0x155e36883d08a97 0x3f22cac7070e05 0x1b2207ec8d9099e)) (q (w 0x302a23fc47f0906 0x162241c97b123e 0xb3c12685a58d96 0x184619b8d87066a) (w 0x6fc40a8d6f0471 0x18860708833035e 0x22446b7898307a1 0x28f42bf85450c42))) (q (q (w 0x1ac435b89231436 0x1dcc1318d451122 0x236402f89ae8c43 0x38441980bb0bee) (w 0x60c6cf4623988a 0x311407088330c4f 0x1a0e02e80588c6b 0x52c16783330c42)) (q (w 0x2ec43285f71cb2 0x188c62280e11066 0x188631a862f11e6 0x17dc310850917f9) (w 0x311407088330176 0x188e31788f28c43 0x188a31ac86504c6 0x264c40a862384ae)))) (q (q (q (w 0x2ec43286350ee6 0x18d662280e11066 0x51c5fc810b181d 0x311405d85f70296) (w 0x23ea362c0e11066 0x1ee418c86cd8c5a 0x18d431086c502fa 0x7140d8462190ca)) (q (w 0xb343428ac31a86 0xc40d7863d0596 0x248c09d8239046e 0x1ac404c809b123a) (w 0x11412a83391b1e 0x282428d41c582be 0x2b0c6a181db0e62 0x18d60df8c4b059a))) (q (q (w 0x18d2342c0411469 0xb840e28059017a 0x1fdc43d88d90f2e 0x21942fb852d11f2) (w 0x1f740708833188a 0x123c5fe41c58c42 0x38441986c5816a 0x254a368cc450bee)) (q (w 0x2b0c33a46eb8c8e 0x1c1e0df8bea8ceb 0x248c11c81af17d5 0x11412a8a490d62) (w 0x57c2fb8707102a 0x1e5c17086210fba 0x23e4070883310ca 0x37140e280bd1b8a)))))) (q (q (q (q (q (w 0x1b140708833188a 0x3844198c450bee 0x188e3118a4a838b 0x56c1b28891009e) (w 0x219417086210fba 0x20540d788f9188a 0x38441985f7037e 0x13c4c888908d8b)) (q (w 0x1b1431187078082 0x17dc0d781bf102a 0x18843ee815b038a 0x2194368879705c2) (w 0x188e47c80e11066 0x4bc099829f0129 0x16214fc13b01d2 0xce448d824d0a92))) (q (q (w 0xe414f891d0d62 0x3f428584891576 0x7142fb88d90312 0xb8431087dd02b6) (w 0x311443286d10f2e 0x188c47c80e11066 0x2fd207ec62f11e6 0x26445b8ac7091a)) (q (w 0x17dc46c813d1646 0xa7e31087dd188a 0x1f740ad8ae90d99 0x23e443282e10c42) (w 0xf4c1f283568d8b 0x1b3c4488391079e 0x22dc31f8ec7095a 0xa7c074808301d6)))) (q (q (q (w 0x286c09d813d1646 0x1ee436286b1123a 0x256c3fb887b01fa 0x1e5c0ad85f70a5a) (w 0x219431087dd0da2 0x3f631788f3188a 0x247450d85570279 0x3374244894c853f)) (q (w 0x71446c804101fa 0x9344f94357988a 0xa7c35883391236 0x337420184891122) (w 0x18bc07e88f307be 0x1f740ad81c511b2 0x1b443cb82e10c42 0x188c47c8c4510ca))) (q (q (w 0xd9444840fd86ae 0x2fe214fc04f0e0e 0x34a428d8967017a 0x1645c9824904da) (w 0x188c1ab80fd053e 0x31142fb80e11066 0x3f60e286210fba 0x1040278a211121)) (q (w 0x10c422986dc838b 0xd5e05e8c3c853f 0x13fa1f2c04f07a1 0x4ea229c3e1096a) (w 0x26c31f462181da 0x1b160848d488c47 0x3a0c3cb82e11469 0x358c04c80b50fba))))) (q (q (q (q (w 0x219407e88c51896 0x28b402088f9188a 0x17dc0df8243049a 0x28d2366c0e11066) (w 0x2ec05a87dd1d06 0x231407088330132 0x3072367c86501fa 0xce435d86b90c16)) (q (w 0x23cc3b9817707e6 0xa7464a826704ca 0xb3c36782cd03b6 0x90c020824d0d9a) (w 0x219407e88c5145a 0x17dc0df88f9188a 0x2faa366c0e11066 0x18d45f546cf83f2))) (q (q (w 0x6fc16588d905ce 0x18d607088330bee 0x1b3431a86cf1929 0x6fc16582cd053a) (w 0x2f407088330bee 0x18d60708833188a 0x1402289c5130279 0x387c53c46cd8dee)) (q (w 0x1b460e482348d9f 0x20ca36ec95b1149 0x1b7636e80e1017a 0x20c016821503a1) (w 0x4f403380690276 0x82a016c291008a 0x8dc04180310392 0x1a5c09e813b0472)))) (q (q (q (w 0x23e2033c2910ce6 0xd9c1ed406985be 0x10140e8ca45113e 0x19c020804f1122) (w 0xce419b802d0ee6 0x21943fb887b11ae 0x19cc49c8635102a 0x231428087030c9e)) (q (w 0x26bc622402d81fa 0x1b7446c85f700aa 0x2054105c2550ee6 0x7210ac8650c6a) (w 0xcd414b80c906e6 0xabc32a80a905b2 0xcc31980030c9a 0xf3c09d80831aca))) (q (q (w 0x22440278a7907ca 0xb412a8251042a 0x24e4339865d1436 0x235c28087030dee) (w 0x231407087f710f6 0x18d440a886501fa 0xb631588fa803b 0xf4a064c865062a)) (q (w 0x370429984fd143a 0xcc11d831b0362 0x3cc31e803101d6 0x29e40418697009e) (w 0xabc34086410ce6 0x235c19a80c90a9e 0xf8c07087f710f6 0x94407e88c5003a)))))))) (q (q (q (q (q (q (q (w 0x18d440a8865049e 0x1d0411d40339122 0x235c2a7863d0062 0x38441987f710f6) (w 0x20c31a88150dba 0x23e2064c865059e 0x29e401980c905b6 0x13c43286970ce6)) (q (w 0xce4488635102a 0x13f447c874f0059 0x21ec46b80330e06 0x18d440a88650fee) (w 0x231400e889107c6 0x1784035403381fa 0x3624320870f05b6 0x14b431588fb1b82))) (q (q (w 0x21ec46b85f711f2 0x168c07e88c50fee 0x18d440a824f04a2 0x2704035c4fd10ca) (w 0xcc35a86b91282 0x231400e889107c6 0x1bdc035403381fa 0x4ec336891d1282)) (q (w 0x18d440a804f0066 0x231400e889107c6 0xc431f403381fa 0x29e409d82370106) (w 0x1ae027891d1246 0x1fdc46b806915e5 0x37044328339066e 0x21ec46b862b11f6)))) (q (q (q (w 0xb2034c0fd118a 0x1a4358806b1b82 0x20543fb887b11ae 0x7444883e30c6a) (w 0x1a601980fd118a 0x1c0c49c80670671 0xcc03484fd13b2 0x21ec46b8891009e)) (q (w 0x219407e88c50fee 0x742019c635102a 0x276419c80670082 0x13f43818939042a) (w 0x23143fb887b11ae 0x18d440a886501fa 0x1a6019801d07be 0xe7445b84b70059))) (q (q (w 0xb8423687971266 0x311447c89e706ca 0x1b7407e88c511b2 0x1a4019801d07be) (w 0x17dc43283390fba 0x146c1f88352805b 0x7a421f8c5d18ea 0x8e411b846d035e)) (q (w 0x23640e28af906ca 0x311436e8635102a 0xb435889230bee 0x1f74019801d07be) (w 0x205443280330416 0x2ff200ec7dd0c6a 0x22942fb84710dba 0x79a00ec01d12b6))))) (q (q (q (q (w 0xb60dc855505ce 0x11c400e8bd31889 0x300441940338bee 0x1a600e85f701c2) (w 0x1ae082817b028d 0xc64263839311f1 0x32643280fd118a 0x14041ef8c731c75)) (q (w 0xb8419c86b91382 0xcc07e88c511f2 0x1dcc12a81970f2e 0x23ec06487b900d6) (w 0x7403485f70c56 0x219431a88150dba 0x74c2a8401d988a 0x1a63688b508067))) (q (q (w 0x31d417081af1495 0x24cc21f83530f2e 0x390c28d8041169a 0x7644d78af906ca) (w 0x31141ef83e71122 0x231446c88f91d16 0x139c36e886501fa 0x18d440a801d11e6)) (q (w 0xf9c721889080d7 0x3f44628729188a 0x1b7431a881510ca 0x1ac238801d11e6) (w 0x19c19b401d91f2 0x4e2033c9390672 0x1ae04d80c500fe 0x1fe49c86971b79)))) (q (q (q (w 0x1dca00ec01d0bed 0x5dc3ee879718fe 0x219400e816302ea 0x1ea00ec0fd118a) (w 0x32601c812f01a6 0x2b5a069c3e71395 0x3212070c38506fe 0x12dc24d40eb82fa)) (q (w 0x7161f48cca81fb 0x1dac4608d7d0fa1 0x85c10682f483a3 0x79e5a98ed883a7) (w 0x25ea105c5050db5 0x3ca210ac0fb15a6 0x95c35d421782b6 0xdce0ff841c8637))) (q (q (w 0x4e21c2c2630b51 0xe5464f43f188b2 0x29241b98058883b 0x11662708dcc86e7) (w 0x2dba270c4b709f9 0x24f409d44e7872a 0xe4205807a8a0b 0xb0666482c08817)) (q (w 0x15464508601105d 0x37722a5c2b70a95 0x69c1394555809e 0x13c09f45e18346) (w 0x127a09fc2571236 0x70456d46358972 0x193e10182fe8c9b 0x128e22084a30851)))))) (q (q (q (q (q (w 0x30a36ecee31039 0x25c442c47078bf2 0x11cc23a86c88e1f 0x18d6078863488eb) (w 0x73c107829714cd 0x31c19c806b018a 0x10362068ac68e23 0x1c5e0f380a11469)) (q (w 0xcd412d825f1641 0xdfc61f4729866e 0x12aa39dc3d907b6 0xb9c70e4741821a) (w 0x1c4419a474f85ca 0x1d9678b88588e23 0xf6a3b9c039151d 0xef402a8403151e))) (q (q (w 0x106c01f47978926 0xf6c039835d044a 0xfe2018055003e 0xd7642087650e1d) (w 0x1e5c28583b9007d 0xc3c44d403f8806 0xfc2018b328e1f 0x219c0aa87ba807f)) (q (w 0x21323cbc5f30ecb 0x216a3cfc8b501f6 0x2a243d747b99c26 0x8d612b82348f7b) (w 0x30d23e6c26b1605 0xedc27c47dd8612 0x1fce00f80de89f3 0xc0a3fbce231a31)))) (q (q (q (w 0x2912404c325020a 0xb945dd481587be 0x93412b89f29047 0x98c4948b769067) (w 0x217e13381ac9093 0x9f613e842f0486 0x1ee22baca750ae9 0x3a0c3c687d102b6)) (q (w 0xa0c05e8c448f73 0x21ee2fc885690cb 0x162448c8a31185 0x288c6c1489f8496) (w 0x34bc46148a194f2 0x12dc27348a39676 0x1f1c649844c89cf 0xfc45d848a590aa))) (q (q (w 0xfc64ed891d01de 0x22de2f986b10fbe 0x93c21ec43d1635 0x16408c84e9052a) (w 0xfc436586610e8e 0x20d446d87f901de 0x17cc2fc86010fbe 0x73412682cf097a)) (q (w 0x23165748319066e 0xa5430f82190879 0x1d1c08d811909d2 0x232c07783f10cc2) (w 0x73446287f10fae 0x17e418c8ae9066e 0x219c25e85f30bfa 0x216a08dc5f3116e))))) (q (q (q (q (w 0x101c3b0885509ce 0x86642e84111506 0x71e07d81c70275 0xc8460985170b09) (w 0x256c14184510f56 0xbac0588aca87e3 0x12641f88c250386 0x6840d3895b0236)) (q (w 0xfc61f583d08237 0xdde2d383770065 0x17cc300811b1069 0x3a448e8ade8237) (w 0x1f7c53087990d62 0x3aec172824d0672 0x6fc5c78249059e 0x1612203c5250a2e))) (q (q (w 0x6f44b3443d8506 0x101e4ad85f3080e 0x13a64ad84511899 0x19864ad82830e6d) (w 0x26419a89210fbd 0x1eae5c78acb059e 0xc1c33080e90386 0x101c274864f0a2e)) (q (w 0x256c14185f30082 0x17f40e188e8880f 0x35c10144e98be6 0x28d46a68515049a) (w 0x26418387df11d2 0x2e3c56587ab059e 0x17cc2fe80e909d2 0x11444ad843d080e)))) (q (q (q (w 0xcd44d987de89d3 0x2e3c56582cf0132 0x75c53081ac8c9f 0xc1c3278b410cc3) (w 0x149420384e91842 0x46c4c28283087a 0x12642f9895b08a2 0x10439e411b92f2)) (q (w 0x17cc08d884e880f 0xf741db83da8237 0x1cf600b894489d3 0xbcc77e85c10cf1) (w 0x19ac4f08a1f0e92 0x170625b897b01f6 0x222a33cc8650595 0x30a3f8c8810116))) (q (q (w 0x12c08148658be6 0x1eac54584e100d6 0x16468387df0c9e 0x2f400a80b7001a) (w 0x19644e08acb1412 0x6dc0ed8115123a 0xcb435886b50d72 0xc1c1528bd9035a)) (q (w 0xb3c141828f05da 0x2fc56188fd10ce 0xd5c683406b984a 0x1ae44e0850108e2) (w 0xf7c202877506e6 0x1ac6a6856f1666 0x30941678d59017e 0x2c5c488406b90ce))))))) (q (q (q (w 0x1ac3cc80b10e12 0x3564141828f0a2e 0x342d98a4480d7 0x70c1b48acb0a82) (w 0x192c2ce87748207 0x219c035814f02ee 0x2c9c6f78d4c80d7 0x2ccc70a8e930ade)) (q (w 0x58c0a784050b3a 0x1d5476e898c86e7 0x53c0bb817506e6 0x53c733898c86e7) (w 0xb941178ca28c9f 0x16747418dfb164e 0x30940a783730c9e 0x5c00a8aca86e7))) (q (q (w 0x14042ca8d4c8c9f 0xf741ef856f0b2b 0x2f40068d0707b6 0x193c61282cf0162) (w 0x15bc23b85948d6b 0x2c5c1ee83df0186 0x1ad4166800f0e7a 0xa3c035837312fa)) (q (w 0x145c61282cf0506 0x193c3158d590206 0x18bc3f88103126a 0x150435f855a80d7) (w 0x189461041039312 0x2b842e78d3b094e 0x309414183a90a2e 0x51f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134346),(13,12215115830),(14,1982578),(18,7969898751338826875028),(19,65288746528717261354746001),(21,119309427933321),(22,72846303851798961763590289),(25,297137347494716231541116469282),(26,309519165923712737481087778833),(31,68917073685209472639901841),(43,1094496220117393614),(44,1425454),(51,71946493676246668789299004826024402958),(52,411078048925822023393198867443441444667426),(53,1094507213153034318),(63,1072111387911702669827462397966),(68,52174511276858908223245567086349860904),(69,1094501717473976503),(71,14020088496554242351149),(75,65289816399338940839149704),(80,963870386419859479),(96,711654512695713825),(97,1753174),(100,36558171682014199202284711022618157201),(102,63774416067403188022100000),(104,1044962120432017454),(105,34155733468823776454246414),(107,11812593815),(109,11806735945873540644896),(112,1058466323519627465),(113,8265118744352747225239),(117,1013412731167154326),(121,14351864159359312584731),(122,1982646),(126,12765709902292852555850),(127,32342160285473544417697806),(128,85771571437601),(129,72544072514000990349181094),(141,5829734127279257632800),(143,3752698912905893307607043270770714),(145,968374535937318927),(147,4685689757393953241241532473016346),(148,10588940040805330313248),(150,16174727264),(159,279798327561762288056119066655),(160,15089733922307694649371),(164,10738720922),(168,86871888822305),(171,10551974491763392094230),(180,8855139800492855271457),(182,1085463728604979342),(198,8892371077308252373008),(199,11806479192865420779552),(202,4036862325767422798603513190283196426281500686),(203,968376734893449369),(204,299613830707999702000601530415),(205,1271288134118283426971757827006145081196797986),(207,14905419600110310195234),(216,1324114369164148775),(226,29319845682389374684241934),(227,2170470394863982308192167309598734),(232,38884462527692584542482336373040078880),(233,1414190210337841178),(236,1080990919330291919),(238,594274089419844137426158207116),(243,12215058489),(251,10994736874783114616842),(253,534855082268526168386226962446),(256,127558852731055),(259,1134992876326101023),(261,12359674331350228451345),(264,212523165492200682788326650029407069528578917757329434),(265,127008761372847),(266,27506087995559712257204238),(267,2398346975798534291481),(268,596751179715294899441630707743),(272,1067478468093370536),(279,8892389092256384262289),(281,1059696320886729280101571313679),(282,11142342363015744405542),(288,833262149740863630),(291,96768432914478),(297,13577348635934796931113),(317,11289920813158069854226),(318,596756014607177867081553363110),(323,4908937405731013590832472214782102),(326,1040432131049119801),(327,73450877653755296539435191),(329,11806479223652350337056),(330,114859759342597481028821024),(332,517249969341432039186687935647780430217282),(333,128150416794022560659816468),(335,34458075608697675058839570),(336,111527207249060129654824974),(337,1094498968963571893),(343,117269494144196338226946082),(345,37781330205429361757511722),(348,117570471175457090184601610),(350,100617059385495),(351,102266997989527),(352,38884462676264130927638662805811617806),(356,309519165923766794971609792538),(363,10201014327),(369,36269877760486248263516184),(392,1040449725517127703),(397,34155991687204313848209440),(403,123155504037921),(413,37781330205425513064038426),(418,8966104026902922125513),(419,14794739153262386675778),(424,10551893412126692392977),(427,118761685901495),(430,96722109187342873920225336),(433,277331515939561726010775109666),(438,8523382168583667310797),(443,500915584819737903047902408737638804979746),(446,1094495120404390089),(448,1094502817254269129),(450,13577312604387119996945),(451,8855486607906504507534),(453,64985666478548018056929313),(457,37783396411922745173442592),(459,16617195810013112862227187352484438043),(461,15052948530999511834634),(467,8634067138824709456076),(470,443220316574990212290379595807),(471,307042076882487431396084695084),(472,9335147005211651268781),(473,896306371543924372040243961903),(477,129207784546474),(482,73450656103665879947215002),(483,8855419053355559501905),(486,12322906976431257542726),(498,12322785372643577421855),(504,12322933991431280402446),(511,63169953139549035506647062),(515,1589849285690908694),(517,72845344589573134576918664),(518,8892357587952935330001),(520,1085492868750647441),(523,72543814295617704243101838),(525,1026944424931295389),(526,309519165923762285324668370958),(527,12470512451469814947858),(535,1085468127255675049),(537,1094504467595583690),(539,8634058098081557733406),(540,11806208973589042167833),(542,8966135553199758074039),(545,133605831123122),(546,65289853522512868277403784),(548,133605831155925),(549,133055538454671),(550,4746470112355399432226868566417422),(551,2515266406971510306941989988876316),(553,12986944727088460570656),(554,871610736541905742518072639502),(556,68009641239055374371422353),(570,123314123386405015691821122),(573,1085496717511073962),(574,1053956124741918895),(575,123314123386405014953541657),(577,309512515282083774287235506190),(585,1026944424662892697),(586,34155069282441135797829663),(593,121510397894811),(612,1085496717980950733),(617,8412710713539419504797),(621,1139536065151606984),(623,117658348314654),(624,12987070831177367224352),(626,8523413694331284431046),(627,37782879903088132489469969),(628,113813212414094),(629,19647258443769185967489047),(630,1094492919501873327),(631,12987016787981636984849),(632,132506654728337),(636,7564079388915934544008),(637,127008090284185),(642,19647110820264355939172366),(647,127008761307311),(648,194621209362531),(649,14508844018487257410486286),(651,15705358563),(652,16242229475),(653,16242262243),(654,12987516734269788192800),(663,31738103154494604124217358),(664,824246153520562329),(667,129207314809039),(676,127005405601937),(677,19647073926784454924361742),(679,122105197422654854925770786),(680,128657223237738),(682,23878683261842879380979743),(683,100953275899579284265820174),(684,1049465171444301974),(685,131957033337000),(690,1022604971449958754996294475818),(697,132506654990481),(698,91282754745888277596069930),(703,13577312602188029632529),(704,1032515439619671655611281924127),(705,710651029405472784137509625887),(706,1094498968896454834),(707,1032515441575152628765896966170),(708,127008023134391),(709,1139543212648317098),(711,15033327712),(712,34155991763778153507848224),(713,8855477611151066710158),(715,1139544311555875029),(717,76171182140358783877128334),(718,100616052662417),(719,1080994218401956011),(720,1135039063399170220),(722,1040432681274703918),(728,1135036313881682090),(735,1080990919330029743),(736,2535585955985303143781221217329166),(737,96768768655375),(742,113811735838895),(745,8966135550450710536373),(746,15975173134797290864663),(748,1080990916444282979),(751,309514329630138465305336471574),(752,131953543487662),(753,13724918087124272185396),(754,102816485294234),(755,1139544311555596466),(756,65289927295978364233457804),(757,134706416484532),(758,12214255646),(763,1982694),(769,15053083658781287170102),(776,96722588789153246367678496),(777,1020099166546597742856454406176),(778,131956899332279),(784,10551803340134145040398),(785,123615100178952994213257226),(787,1013428125940572305),(793,1751936541212688394),(794,12765583798203610259485),(795,1769950939722170378),(796,128658095661223),(797,14315123789751604543522),(798,1823994135250616330),(799,1842008533760098314),(800,15089887040847405711394),(801,1139545412208287850),(802,1661864000654606384),(803,3514655),(804,3547451),(805,1008893186003181601),(806,127007485976746),(807,133604018970807),(808,1860004240370647054),(812,3449113),(813,3514649),(814,3547417),(815,15771877406),(816,8412557572458243481754),(817,3416349),(818,3514653),(819,8264961087019841667105),(820,3023135),(824,66196252509633430609363084),(825,3547423),(826,70729023469513926505709720),(827,12765583798204147130397),(828,842274297670426790),(829,2434136767347830231678982132613144),(830,14757935753601934344246),(831,15101247612),(832,3186983),(833,10671480878),(834,43221496380180544797007894),(835,3350823),(836,2150183021712667094620374800023562),(838,11584825526706189361181),(839,34154552733070276633559054),(841,3481903),(843,3547439),(844,3186995),(846,36272091640008665855344691),(847,14905509706191610757174),(848,15034138720),(849,3383611),(850,2744635),(853,240188176272882659873069162527),(854,1099011914909573335),(855,3579064710499651502097),(861,34155991687204313848217632),(862,3187043),(863,127007620407462),(864,309514329630133965006056054801),(865,133605361385687),(866,68916852234211894783967389),(867,14942313105852063088706),(868,15052993570294320398402),(869,1040432681274704047),(870,1855536378696826912),(871,279803768576604364068803043350),(872,11142090152090762821673),(873,3023183),(875,3481935),(876,3514703),(878,111230030769542853118722102),(879,972895730301067417),(881,2892119),(882,129206173704365),(883,3318105),(884,118209782366254),(885,710632896440371636154793197594),(887,3514715),(889,101167352111263),(890,127008023134358),(893,8855473062466563088465),(895,86742825904327642453377050),(896,1040451374918820039),(898,1562793056464879630),(899,1753203),(900,100617260548239),(902,12987034802380415344672),(903,309517350985362228406894411790),(904,239478555724302879372056982676053456799775627191435274),(905,2974017),(906,2973999),(907,4340886313113935326881401366896654),(910,747804643539490373091471999016),(911,1884389),(912,11806208973589243494429),(914,109412398870107956041179215),(915,29319845736439718850330655),(916,7870367244415686452791706793541649),(917,32342381650910976496189482),(918,1094503917571219669),(920,1040455771153162409),(921,112736502093620529255030818),(922,1035913680564756539),(923,1053945129088696474),(924,34156139261156903793066016),(925,8412710712440176369806),(927,1026937277300465809),(928,8117553796211801309340),(929,133605831188693),(930,24181431311140196295327758),(932,3416445),(933,23879015370781403396653070),(935,8855270421928506237040),(937,3383659),(941,824246703410585742),(946,85769960300575),(953,62871706681335235315114126),(958,131957033476273),(971,85767745708063),(975,8855419042361449373723),(988,123155906756641),(990,1008892086827352125),(992,8966140052949014200470),(998,1085494515534741673),(1006,1012669107979486760398422941730),(1009,1044962121573015718),(1013,1008889889078911009),(1016,1094487971699548238),(1017,7969714099905612644497),(1019,871566008315838952282819870752),(1022,37783211944482009621430304),(1025,73451099037217024275710150),(1026,9335147005214604058805),(1027,8375664079363223412878),(1028,1139513521471742109),(1029,13577348635934797013040),(1030,8412728729038447386839),(1031,1053944579131490446),(1032,1026942225236975816),(1033,532377691032703401500782886926),(1034,127007485706321),(1035,86441553765684210439553055),(1036,1032515441575152628214060523546),(1041,842273747780182166),(1049,747675611052908593),(1055,8265105217604838694970),(1060,279798327561780294207553093649),(1071,8892357563210970554536),(1074,1753209),(1085,14362239040),(1088,14362984526),(1093,15436726350),(1096,8855446079355061403737),(1099,126458870874145),(1100,11142306355109513519118),(1101,32340979549718945017839630),(1102,309514329630174494103362068497),(1103,93469629595694),(1104,23879015370789649801011222),(1105,1080987069696835665),(1106,4746593926309002129186962813607968),(1108,11142189240628413808657),(1129,594245071879327059109264850984),(1137,128658296979562),(1139,1080990919330308294),(1151,1094495120471548102),(1152,8264925050529462878257),(1153,13023964301730452537376),(1154,95667176218673),(1155,12322934001327489499206),(1157,16108011632),(1158,125359158403281),(1159,1884342),(1160,1884374),(1161,1026938926232289433),(1162,8855148803293056737310),(1163,1058448728716075162),(1164,133606032556210),(1165,11806425149669892284448),(1166,3383583),(1167,2629919),(1169,3383599),(1170,9298212975316300472413),(1171,12416630957),(1172,1292568831210160160),(1173,106394327491067840591265824),(1174,10551947470165694996502),(1175,708167595791306944670606041110),(1176,126454038732824),(1177,1026940026482163865),(1178,15436873824),(1179,1058459725644046478),(1180,3547457),(1181,29319845736440270149992480),(1183,126458870571104),(1185,8264979067335235330075),(1186,114363102445735),(1187,1008925627771396248),(1188,8855419025868775497821),(1189,1094503917638443206),(1190,14497276047),(1191,118761685909711),(1192,15436791929),(1193,1059731987518848873676346228762),(1194,8486484160887862321179),(1195,15704342615),(1196,19647258394225192691089440),(1198,4908937406033245095285073406222536),(1199,1026940026280878283),(1200,8412692695292820635790),(1201,1135026960918650973),(1202,15705358442),(1203,1058448728514674830),(1204,14631485530),(1205,1508768004556062768),(1207,2535581007247017824929279593553934),(1209,15436562490),(1210,16107880560),(1211,123707272953910),(1212,712768),(1213,10551947470165694996494),(1214,1884224),(1215,86441775180659589822799886),(1217,127558852329543),(1218,1491031),(1219,1753270),(1221,11142315338119512449038),(1222,123155906691105),(1223,127558852591791),(1225,1013406134097330321),(1226,927828394321231905),(1227,282280554095039643588122443794),(1228,968374535870169230),(1229,1094498968695120022),(1230,11806479192865622130736),(1231,1135040711928258738),(1232,8634058129426230091926),(1233,14508844018487257410519054),(1234,10551974489564368805902),(1235,8634058125577939419334),(1236,309504657079788838461712367642),(1237,14362476560),(1238,14508844000472858901004302),(1239,8523422700980246069390),(1240,1044962122311065775),(1242,19647258394216945615552526),(1243,106692315775975039995224123),(1244,1139513522008596634),(1245,1013428124329910414),(1246,127008761258150),(1247,138552827887740),(1248,3514721),(1249,2892097),(1250,1445708812874547232),(1252,19647258394225192422604814),(1253,29319698112943135964528654),(1254,24181431311148993462222862),(1255,126458467917914),(1256,12215107614),(1257,29319845682366284873023505),(1258,117659825176744),(1259,8670987648019868377263),(1261,3383643),(1263,13893165238),(1264,3416379),(1265,2580767),(1266,8855364983771751915550),(1267,1040449725382910154),(1268,990912328437964954),(1269,1026944424327389391),(1270,1026938926232314009),(1271,16913186940),(1272,13825917006),(1273,96768164479022),(1274,1040432131183337622),(1275,1139536064883155144),(1276,14362574876),(1277,14315123807345938333762),(1278,1135006073687965820),(1279,14362820666),(1280,14362591262),(1281,123709622239385),(1282,16309330098),(1284,8670811988390934077609),(1286,1982528),(1287,1491008),(1289,15033876576),(1290,16242098240),(1291,1094504467595583658),(1293,3383631),(1295,3416411),(1298,24181431293125797785845777),(1299,1085494517078286505),(1300,1876182),(1301,1044962120432017583),(1302,1040432130981970062),(1303,1134992872366907451),(1305,8634085111984552419361),(1306,19647110820264355939139598),(1307,16309330130),(1308,15436333086),(1309,8486340030308973068315),(1310,3481969),(1311,34155733468823776722681870),(1312,127008761258167),(1313,1135030266030686301),(1314,127007553347726),(1315,118211460325521),(1317,19647110820272602746191886),(1318,34156139369243293977493518),(1319,8634058125027915120782),(1320,1053962173465280654),(1321,34156139382775536758947882),(1322,716158662750707862),(1323,968361341596418201),(1324,1053962723422486682),(1325,37783211921949166198521888),(1326,4612172457219889520669),(1327,65289669010057027776749704),(1328,102816753819802),(1330,32342381650910976496230442),(1331,247607957051759260403119570954),(1332,264949393987766175309473579026),(1334,11142315338119445266446),(1335,19647258394225192691040270),(1336,114363102060686),(1337,819754099772031030),(1338,131951059410991),(1339,19647258389718843613388814),(1340,10551893420373096783894),(1341,19647258443765338347929626),(1342,837765196256469035),(1344,990912328639144095),(1345,1085492868750647503),(1346,113810192195734),(1347,127007485984943),(1349,1058466322848465038),(1350,927784408285929501),(1353,3481963),(1354,32644945066126123295170586),(1355,842268248410013742),(1356,96218677321870),(1357,2398346971400487747601),(1358,3416427),(1359,1058448728514674833),(1360,14020088508102268911676),(1361,73450656270314461604733078),(1362,1013428127551529110),(1363,1094495120404332698),(1364,13577366650333239574576),(1365,1040449725315760270),(1366,76171292834334579537576138),(1367,702630265642000443),(1368,968389380955103382),(1369,14430126247),(1370,8412710711340798935190),(1371,8412710711340798976150),(1372,87420771614784),(1373,1026944424662982860),(1374,118211594543254),(1375,100615380688935),(1377,12416557208),(1378,12987052816778589241376),(1379,1026944424931451080),(1380,71635164107590728847581198),(1381,1094477526070509718),(1382,1094477526070542490),(1384,1094495120471548054),(1386,1094498968963555482),(1387,1058466322915647686),(1388,118211594494102),(1389,113811198918822),(1390,120410617782426),(1393,264946977058585753522872246294),(1394,309504657042854804172140847118),(1395,1292566082363932698),(1396,11806479192865420607517),(1398,13356005721448725102666),(1399,1292586425275514912),(1400,29319698112917294823981070),(1401,123617277192009961460531234),(1402,10551803340134145040406),(1403,936845490254913676),(1404,1040449725517127830),(1405,104576695564622343550132250),(1408,29319845736440270149648410),(1409,1040428282691272873),(1410,1139539913509396685),(1411,788217356233130129),(1412,1099011914909311159),(1413,11812593834),(1416,29319698112943136233275424),(1417,1013428126947156118),(1418,29319698112917294823981078),(1419,1026938926433222798),(1420,1288108110657085466),(1422,1085494518957400233),(1423,12987052816778052313120),(1426,13355924648406880313355),(1427,12282306713),(1428,6789122479188201341073),(1431,4612122915974116999197),(1432,14497276114),(1434,96718677547955175890878481),(1435,29319845686869884500394006),(1436,1414228699687387195),(1438,13356171447),(1439,111225344855148633803726895),(1442,1135040711928479954),(1443,76171292811814382176207058),(1444,824256049930616982),(1445,27808651491859996669722653),(1446,1058460275534569670),(1447,7600878300365559554063),(1451,14020088512500382269497),(1452,127008761307319),(1453,36574175444396339576037408),(1454,94904624852840169098043423),(1455,123155906789409),(1456,8966176091094701007063),(1458,67707778953249512037597367),(1459,118208238706833),(1461,29319845686895725909377038),(1464,8966158070098450620623),(1466,8707921672962785788108),(1467,10551893412126692425745),(1468,1040450275608510671),(1469,1288112508703596570),(1471,1085481323207401670),(1473,104576695564619044209549341),(1474,86441406191725022686732313),(1475,70730683825120790760251596),(1476,37783101309053012942479389),(1477,127558852665527),(1478,118761685827751),(1479,1094477526137757862),(1482,15436529779),(1484,133055538471123),(1486,309519165923762277076787503121),(1487,19647258430245742634549270),(1489,8265082710607321956496),(1490,15237573604870793191453),(1491,16241590296),(1492,1878069771875745852),(1494,120960976511003),(1497,544757697290793403921059741836),(1498,118211594076303),(1499,1876083),(1500,1026942225773822109),(1502,29319845722916825407553565),(1505,492732477980334266989899538464),(1506,120407261962397),(1508,972895731106177177),(1511,8929264587446643253417),(1512,2744641),(1513,127008090284191),(1514,127008022716505),(1515,106393995490210758756270112),(1516,11806353092076122865689),(1517,118761685827743),(1518,118761684885575),(1521,1085492866602901649),(1522,1085494518957662409),(1523,34156139261164601313984526),(1524,37782916796570231252451357),(1525,1089973376687325334),(1527,8412701705241055789210),(1528,1094493471136981142),(1529,824258249557745814),(1531,127008761372855),(1534,127008090284182),(1535,1135011021960085660),(1536,1089998115900416159),(1537,1441253589946597408),(1538,15369650290),(1539,127008090284215),(1540,936836693155217457),(1541,11806479192865622130720),(1542,11806479192865622065184),(1544,1558361475654434842),(1545,8966176069101918019757),(1546,109411734719749163661615131),(1548,10551785325185745502233),(1549,118211594469399),(1551,71032804604059206840533146),(1552,1094478076094898330),(1553,53199119357155448965939336),(1554,133603213639863),(1555,1044962122311327951),(1556,1058466323519676623),(1557,1058470170803519662),(1558,8412701696994047139994),(1559,1288112508703596558),(1562,123616834470152191827386402),(1563,1288114707726852110),(1564,282280554205729115229634494482),(1565,23878683284360327426474001),(1567,1026942225639629000),(1568,927820692370874383),(1569,1094498968359354550),(1570,1982678),(1571,1094498968963571890),(1572,8966135553749580988598),(1573,1040432681274695830),(1574,133606435217622),(1576,11806208973588706598929),(1577,118211795869846),(1578,67707557569739948162424879),(1579,9298140877039728304144),(1580,32644945066125572801159182),(1581,1040450824424702118),(1582,1040455773166624934),(1584,125908511481958),(1585,8412692696942356586638),(1586,1630414672719790122),(1587,128107534688406),(1589,15503999119),(1591,9298140884736309698590),(1592,101167352037535),(1593,127007553347743),(1595,927828394320977935),(1596,126457663111246),(1597,126458871070816),(1598,13577312602188029493265),(1599,10671562897),(1600,1058469622188712090),(1601,15436791990),(1603,1914091971288039472),(1604,12987070831177165439005),(1605,1085496717980573866),(1607,138553901629564),(1608,12322934001327489499150),(1609,927828388952268815),(1612,1008926173902356513),(1613,96218006151321),(1614,810742502202261534),(1617,98967590600768),(1619,96768768655519),(1620,1085463729074913439),(1622,1040445325658235025),(1623,1094503917571063974),(1624,1094503917638443174),(1625,102816753819818),(1626,8375664084311025746090),(1627,118209782366383),(1628,121510666354899),(1629,837765749569536142),(1630,1139539913509134509),(1631,792357796324418850233786949664),(1633,1013397337601654926),(1634,981868288160776281),(1635,833266548525547670),(1638,279803768724178326555694850080),(1639,12322906976431257542670),(1640,118209245339802),(1641,14430126223),(1642,12986944725439192760337),(1643,1139513522210095274),(1645,127008761053359),(1646,1026944424327389329),(1647,1085496717980590253),(1648,1008923428546789520),(1649,12987016787981905813536),(1650,1053944579802652841),(1651,8892141388778314014750),(1653,12765628834750780792858),(1654,990912328639144093),(1655,131957033476264),(1656,131957033476281),(1657,13355929156955920621615),(1659,1094503917571219657),(1660,1094503917570736158),(1661,132501755133982),(1664,123155503587415),(1665,1089973376687399062),(1666,5829855740962542395422),(1667,123159664853081),(1668,68917073739274662092333259),(1669,1058472916629209118),(1670,129203220455454),(1671,128104850071694),(1672,1751956333764345895),(1673,8855364996965891448886),(1674,129758144315435),(1675,14631223386),(1676,12987016787981637378080),(1678,16912924796),(1679,9298086833846011830353),(1681,119860794867915),(1682,13356005721448725102634),(1683,702614872478982169),(1684,1080990919329906854),(1686,8707921672960638042284),(1688,127007553347729),(1689,98967590600824),(1690,12765628834200420999194),(1691,13355924648408021327914),(1692,968375087236792473),(1693,9298253512116429856951),(1694,76171292807286590339997865),(1695,8412728729038313152669),(1696,124806650757288),(1697,8412557571359201657000),(1699,990912328102273181),(1701,123314123386407213708361757),(1702,1094478076094898346),(1703,127558852731046),(1704,1053969871388991654),(1705,12349530255),(1707,7932924197298468274200),(1708,1135040711928275127),(1709,1040432681274720431),(1710,69823878640316744065187990),(1711,118209849516198),(1712,1040418382992457758),(1715,981870484633411611),(1716,86446239585456102966550542),(1717,8265123242997524987979),(1720,963853886832238615),(1721,8633913996085943459883),(1722,711654509138894875),(1723,827014676003959742973000204302),(1724,1008893188151312417),(1725,225322920576877649162462814222),(1727,8966144560948835467414),(1728,1094502817254269082),(1729,12322780866295170981919),(1730,1139544311555645621),(1731,11806425149670160719904),(1732,122408351372412926619615298),(1733,11806208974138932191257),(1734,23878056036510077672480790),(1735,2398328957001978265617),(1736,1080965627274182828),(1738,1099011913835569335),(1741,94907429095759373452927002),(1742,12322861933837510909966),(1743,968374535937319057),(1744,12215091228),(1745,1585388571379499040),(1746,86441553675605619815735313),(1747,100616052662426),(1748,70730683775565250262589585),(1749,309517351944682983435171766286),(1750,11806461196059701379097),(1751,133051376934940),(1752,1135036313881764015),(1753,8043708243427744768027),(1754,9664618512),(1756,29319808824921777947009053),(1760,123315045737123898500644930),(1761,76472675437228434505547921),(1763,20771215915288153484462613428554760226),(1764,8707655931444491026493),(1765,6863008500583537827867),(1767,55617266144289887205113992),(1768,264946673867810079443064709137),(1769,63171945428472179177283610),(1770,37782510941182860168790047),(1771,1053944579064004651),(1775,16242032718),(1776,14462634693044667080722),(1777,37783396411922195417628704),(1778,166029410197518),(1780,1094504467595583563),(1782,720663361889706129),(1785,65289853400915678606860424),(1787,539769061058762446553242501160),(1788,5111711970866114490478215791067284),(1790,981870487184056384),(1791,14362288192),(1792,1753152),(1794,1026919682966642856),(1795,32342344752912628957028366),(1796,1053944575439527979),(1797,8855491099955487432747),(1798,16913318012),(1799,7600896314764337471503),(1800,12483739706),(1802,711652310518341665),(1803,16107618416),(1804,126456052252696),(1805,83568722436119),(1809,837753100084912186),(1810,106393072869272050417238048),(1811,1134990677303369817),(1812,1134992876058189917),(1815,264946977058585738679398121486),(1816,1094477526070509711),(1817,8523418197380820164758),(1818,9298140900131283918875),(1819,37783101309046414865981457),(1820,1008925627301560472),(1822,9298212957725321977899),(1823,1094495670428688586),(1824,16107069552),(1825,1040450275608486038),(1826,5801308950768048777592174132060182),(1827,911220587444230069240163860512),(1828,69823878775441777262977166),(1830,8043618171433854951451),(1831,279805884750195533073965260814),(1836,968375087236645023),(1837,127005942538399),(1838,15436824666),(1840,927820696128970767),(1841,15436218384),(1842,126454307168284),(1844,10551803339584254976022),(1845,8486484144393913065499),(1846,8855477611151603654824),(1847,138553901154425),(1848,11585118260681968443421),(1849,118207567044691),(1851,279806791223248854756226211866),(1852,279806791223248854758038175773),(1853,981871590654828571),(1855,91277847339953085911261201),(1856,2170470394864720200476963125854239),(1860,100949475383920686996774982),(1862,8670987648569691291822),(1863,945838393240854617),(1864,106389641527147222668673053),(1867,1139531116342124698),(1868,1035914782559707169),(1870,104580717454789893650120730),(1872,777497073694638756173210673178),(1873,37783396411922745173434400),(1874,37783396411922195417620512),(1875,91277847339953085911261215),(1876,11584848044703789326362),(1879,8892357580805170086086),(1880,1134992874514653248),(1883,61355900246275644908060686),(1884,11585361481450796834863),(1887,1089990971021189270),(1888,330794342172799683370721218246018749218966),(1889,41874454781691947221414047594290995232),(1890,8302012232500166361208),(1892,70730683838633239379574991),(1896,120409073909919),(1897,702645114417717281),(1899,8966171583096624423118),(1901,96720780868629031452672029),(1904,601708682971479263127449272524),(1906,13356005721448724906026),(1908,8634058125027982229646),(1911,1040432130646196270),(1913,118208171532352),(1914,264946674421302480245042307086),(1916,1876023),(1917,15704965226),(1921,126458468417626),(1922,37782879758955350617096239),(1926,1008919575892967457),(1927,29319845682389375690997777),(1933,309517351981630540618521722909),(1935,24181431311148993462222865),(1937,132503030833198),(1939,309517351501898090115840081937),(1945,264943047090355745753244368913),(1947,118208238706830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1408783250c61 0x2a2c2c2856f1a9a 0x13a41ee8103051e 0x2f405b800d07b6) (w 0xdce32782830026 0x32cc6a083b10c61 0xb340db8c250ade 0x190c69d44778506)) (q (w 0xa3c2ae84770b9e 0x3c0e184e907ba 0x30941418373059a 0x70c08143738c9e) (w 0x141c1ab8c4d051e 0xa0c1ed84e907ba 0xdcc3168d3b0c9e 0x3c7184103984a))) (q (q (w 0xa3c08187f0851f 0x1e5c500410380d6 0x350448c43738186 0xa0c566821d0cc2) (w 0xb3461082a503ae 0x2af223bc283058e 0xb12253c0bd0842 0x14a4110456f8cf2)) (q (w 0x109c71985168443 0x54c3b04585988e 0x54e06087a50f8e 0x165643481631191) (w 0x322a321c4891d89 0x9c4016466183fa 0x11660c48458805b 0x27b225ec4bd1e35)))) (q (q (q (w 0x62c01f46798692 0x1ad609b8e44807f 0xe2a0b0c16113a5 0x64c344438b829e) (w 0x3260c280c88d13 0x2be239ec3eb1c9d 0xd3433c47979d82 0x1cf6024873c8cf3)) (q (w 0xa1a3cbc3650f2d 0x3ec0ca42878712 0x954494813a832b 0x41c52a4389808a) (w 0xc8c18f8d408f57 0x77c0308386863f 0xc8e1b4898f150e 0x1bd21c3c24d0b85))) (q (q (w 0xdac47345c3884e 0x1cfc52346f597a6 0xd947248b8c8fe3 0x1eba45bcc5d18d6) (w 0x1c1424f48c581e2 0x235e2f787de8e0b 0x2fa246cc0490ee1 0x11e458848e58af6)) (q (w 0x23ee05d8bf091e7 0x216c42a8dfd0899 0x3a6445f444d90b2 0xc3c2c1897e9213) (w 0x246625b8d1c8b07 0x2142098cdf90261 0x1f8447888bb1d02 0xb844274921912a))))) (q (q (q (q (w 0x17d43bf49298f02 0x220c07d883c927b 0x3ec69a49418f96 0x35a4726813a92b7) (w 0x25c60ea8b4892db 0x1e324c0c3950429 0x192c433498985c2 0x205c3348b3e8c97)) (q (w 0x4ec1cb80668cd3 0xeb21cbc673009e 0xeb60f48cb7059e 0xe4c3818315072d) (w 0x211471184b709c2 0x210441e87e71076 0x1f4451f87da872f 0x76c5c749918f96))) (q (q (w 0x22520d9c1b31412 0xce450749b3896e 0x1e0a4e3c7031272 0xc6442849d3890a) (w 0x220a4ecca2f0f46 0x9ac42f49b39366 0x6f4669824890bf 0x174413f863110be)) (q (w 0x18ac2e3862f146e 0x277612a87688b8f 0x27b60c280390265 0x15da503c17b0b39) (w 0x162110c5710442 0x5ac3b54a0984ae 0x40608087af10b6 0x5ae43183e710a9)))) (q (q (q (w 0x3702505c9d91071 0x284627e850107c6 0x12c430f85790b75 0x187e2138d810956) (w 0x64cb80010d11 0x1a263bd82e10fbd 0xb3c1638d390176 0x286605d8d56932f)) (q (w 0x34da108c3750421 0x202c199437583d2 0x1d443a68939147a 0x26340f88a768667) (w 0x18402a80590eb2 0x142a3a6c7c70082 0x123c5518aa50836 0x3040b8877b1432))) (q (q (w 0x9543a68a6f029e 0x15402c875903e2 0x3063ea804100c2 0x3023a6ccf91471) (w 0x40c3e387c513b2 0x1d344e887d90796 0x2b1c02b841b09b6 0x20445bc40c18faa)) (q (w 0x2aac1ed83fb121a 0x1f663ea8a3906ca 0x12341ac8345134d 0x1d34060834907f6) (w 0x3b8451c40c18fb2 0x2b1c26684cb091a 0x28043ea80c100ae 0x1ec40aa885c8183)))))) (q (q (q (q (q (w 0xa9c06f43458faa 0x35d43d142a781ca 0x1ec426d40ef81de 0x3bc420435989c6) (w 0x2a343d440ef9ace 0x138e0f8888c89b7 0x1d364338d8b0f31 0x1d723d1c15f1091)) (q (w 0x1da23d4c81d02be 0x20923d8c85902be 0x2c7448847d59b96 0x78c2a047d9930e) (w 0x16a20dcc1b9171e 0xfac1c246458c8a 0x8a410f8d4c870b 0x13fc10884fc843f))) (q (q (w 0x1ac437b8337066a 0xc34335891d0cc6 0x202e31688c68453 0x1dd2408caa700ad) (w 0x1dd2424c8c702ee 0x31aa50cc7bb02f6 0xac16680190b96 0x1624213811318e2)) (q (w 0x301c05e81c306d6 0x2876317898c8057 0x275413f80b713e9 0x31146548ca704d6) (w 0x28864888987037e 0x261c48881c30599 0x28be05b89869447 0x1c84518c2cf1cb5)))) (q (q (q (w 0x27fc48889f902ce 0x30c2f9898710ce 0x26ac12a819a946f 0x28dc72d8a07059e) (w 0xac431588fd061e 0x219c43e85bd0a5a 0x23bc02c89110ff2 0x1a8c3588c45130e)) (q (w 0x28bc511827705ee 0x17cc5108dd701d2 0x220251bc9ff0186 0x1a84542896319d6) (w 0x1eac317817912d2 0x3b0a51fc62b01d2 0x219c3178c7f0202 0x18ac51b8799147e))) (q (q (w 0x9dc17b86a90dde 0x23bc6eb8a2f1446 0x30c2f989ff01d2 0x3c3a511ca2100b2) (w 0x1a840a781791c52 0x330c315814b1356 0xda4175888118fe 0x31ac166854304fe)) (q (w 0x396c1c880b70386 0x288c28a87d91856 0x31144888a2100b2 0x28864c380c30be6) (w 0x288472d87311a51 0xb2a510c911130e 0x261a398cd290e62 0x244462285150c2a))))) (q (q (q (q (w 0x360c35282f69447 0x322c1c8805903d2 0x9dc0d6822119be 0xd4c21284430ba6) (w 0x44c51187d90992 0x27fc4408a211402 0x150c1aa864f06d2 0x261c28a81c3137a)) (q (w 0x3a45148c451222 0x108c24584688443 0xd7c67b84e485ef 0xb5c5ec44438a2a) (w 0x1eba16bc79910ce 0x3841a9416782ce 0x16f422540e19852 0x13962f788668897))) (q (q (w 0x174e05d84771419 0x3c0088caf12f9 0x1f662138cd28d4b 0x15c62b88ac90aed) (w 0x218c3b8815f0fb5 0x1dc63d487c28aef 0x1ea63968cf706a5 0x10545d183bf0951)) (q (w 0x215a20ac37d084e 0x219c50785f3094e 0x129e42a885d1506 0xf5621983d51295) (w 0x215c2d9820112f9 0x2cc3f9494b92f2 0x1ee46ff80930916 0x37fa3f9c14f16be)))) (q (q (q (w 0x1fcc028814b0172 0x219c317885d0822 0x15044be47f3829e 0x2ac0a5800f0022) (w 0x1d844c681730f06 0x216c2d9814f0fe6 0xac50641738c5e 0x17cc42b897d141e)) (q (w 0x37fa015c867020a 0x286c1e8835517b6 0x251c24285010dee 0xac0a481790f06) (w 0xf7c42a8c4119c2 0xae02c886710b6 0x25e442b80b918a5 0x217401581499506))) (q (q (w 0xae0b9894b0c5e 0x8647878de910c1 0x283420a8859096e 0x33842f9885712fa) (w 0x18bc42d85af10aa 0x5cc315886910ce 0x8664a580590ec2 0x20e442c81c710c1)) (q (w 0x283403584a707aa 0x25f450785f10bea 0x16443385b30b5e 0x8641e581731296) (w 0x1d844a58059008a 0x1f1c42e814880d7 0x3fc430414980d6 0x1054219841910b2))))))) (q (q (q (q (q (q (w 0x3bcc4be8a0d1026 0x37fc42a885b07be 0x21546208f0f0722 0x1f1c0158eb10292) (w 0x216c2d7876100d6 0x16431588670c5e 0x2182015c1731296 0x1cb423788591786)) (q (w 0x23ec21185c308e2 0x3bcc4be8a0f141a 0x1ae42a88671bfe 0x1e0c48e84850d99) (w 0x204c04c80b514f2 0x219c5078a0d0846 0x1ac3e38c931bfe 0xac202841110aa))) (q (q (w 0x219c4a5805902e6 0xf7c42e862f10b6 0x1ae15581328057 0x19a0a4c0fb0941) (w 0x31120b9c255008a 0x1f3a10cc3cb0206 0x78c6a142ab8f62 0xf5629382cb059a)) (q (w 0x10563cc815b0fbd 0x2f45fe87971d7d 0xb3c35d44a78386 0x302c48f892c8b5f) (w 0x1ec60068a708d9b 0xce419a824d1b91 0x23ee05e8b168fe7 0x18a24a3c2e51b9d)))) (q (q (q (w 0x8b61948135045a 0x2af22c8c2570b21 0x17bc3b2494b817a 0xd4c17b801d11ae) (w 0x2d40a9840f0812 0x10261a2815116be 0x1d94207c5ef0039 0x1d944a780568ecb)) (q (w 0x10242858345158e 0x2d7c0a78151091e 0xd141c18096868b 0x123c28584690882) (w 0x53c20480b51626 0x1621a2c15116be 0x95c1234383837a 0x2d46254247849a))) (q (q (w 0x9242da853c8883 0x36823b2c1c118d6 0xdac4fc49bd8386 0x1eec73289bd0a86) (w 0x31ac0e08592937b 0x1cc60e187308b27 0x78e29e81e31a51 0x7961c681e50ab5)) (q (w 0x2f42c481c30f81 0x1eec2f889f90f66 0x2c021c6cda1137a 0xe346d747b39486) (w 0xbf4125438d8f76 0x1740de814d059a 0x246c4e18d1885fb 0x2141458a668f83))))) (q (q (q (q (w 0x18cc3948834937b 0x207c3f28829061e 0x30c4d7890e8e53 0x1ac4394c729014a) (w 0x10402386a31042 0x7d44de8ae505e6 0x1f944158829061e 0x96c12f8099103e)) (q (w 0x104021872884b7 0x1ac45bb813b1042 0xbd435486a30c8e 0x264415830f04b6) (w 0x9ec2fc80a88087 0x18dc16e869b0ca6 0x21414589bd0c7a 0x7d40f786a305e6))) (q (q (w 0x10c19b833b0d62 0x207c3f28829061e 0x261458b80c28087 0x4ec41080411056) (w 0x264358891d16ee 0x7d4021833483eb 0x16f407a4043861e 0x704669824481eb)) (q (w 0x15842508825084e 0x261c48786090c36 0x7413d808d106a 0x97c31d869901ea) (w 0x7a40f7828b049a 0xbd41798c0d066a 0x278450f87490d62 0x10c09c866b123a)))) (q (q (q (w 0xe2402c88290fca 0x13ac09c4043861e 0x10e18780430dfe 0x7448780b90b85) (w 0xac430080c30bf6 0x7be24b8bd2811b 0x17ec00e851518d5 0x7ba0fac2b1121e)) (q (w 0x444221817d02f2 0x108c05c814b029a 0x14540fa808d1886 0x30c2fd801d121e) (w 0x30a0f7c2b10c02 0x1eca122c6010172 0x11bc3158a130832 0xdac37a84710a12))) (q (q (w 0x53c074810517a6 0x7bc122814b029a 0x1804061851503ea 0x345c48785fb003a) (w 0x284a0f7c2b1011a 0x36842848d1d1912 0x53c15881050c56 0x5e424b41f588e2)) (q (w 0x1bdc0fa811102fa 0x106421184a113b6 0xdac37a846f17ca 0x7430080c317a6) (w 0x23468b890f0bf6 0xb5a12dc0e90562 0x1dd40bf8867061a 0x24e437b84ff07d2)))))) (q (q (q (q (q (w 0x12e431a86f113b6 0x7bc4778395029e 0xac40468d170bea 0x53412d814a84bf) (w 0x30c4d78893072a 0x23bc46e890f0c02 0x23468b85f503de 0x180406180b90562)) (q (w 0x180479b80c284b7 0x79c4818e2489d7 0x1eec0bc817b10ce 0x17d4158889304be) (w 0xbbc16b425f829e 0x276c3a9849f0ad2 0x13fc38186f71272 0xf6c057839107be))) (q (q (w 0x97c1b289af1556 0x7bc4778d1711ba 0x53c68e825b0a1a 0x243c315896309d6) (w 0x23415886010186 0x2e44d7425f8bea 0x30c48788dd05af 0xbbe2fa82b10c02)) (q (w 0x2f4c4ed86f703e9 0x9140a680e919d6 0x97c42782ef1126 0x23bc0468d1712c6) (w 0x243c31585f503de 0x13ac15886010186 0x3472096c2b1025a 0x1dd45ce81f58c5a)))) (q (q (q (w 0x60c43381e71b42 0x180406189bb02fa 0x23bc158808d1a2e 0x17d409688f503de) (w 0x1d4c1ba8246848b 0x224c49586f7138e 0x79c2fa886711ea 0x30c25c82d70562)) (q (w 0x345c46e890f0c02 0x14340f788ef011a 0x284c0a7812d04b6 0x96e15885f5048a) (w 0xfcc13189c717ad 0x30c0f3825b1432 0x4b447a890f0c02 0xac41228a13029e))) (q (q (w 0x39da12dc5f510ce 0x5346d0889301d2 0x30c0578179135e 0x345c46e890f0c02) (w 0x23d40f788ef011a 0x284c0a785f5025a 0x3cdc12d82b1048a 0x3a42096c6010186)) (q (w 0x7a44048da102de 0x2a7437b8d3710ce 0xe5464886d51436 0x23bc0468d171126) (w 0x4b402085f503de 0x17c158862d1426 0x17453e416f825a 0x324436a8a9d1a6e))))) (q (q (q (q (w 0x1043168a1302de 0x4b402f8893072a 0x345c2fa81ef11de 0x27320b7c2b1011a) (w 0xfac12c8be70abe 0x84c028877500b2 0xe54020816f0a1a 0x243c096805f1126)) (q (w 0x7bc47786010186 0xac40468d170bea 0x5bc3158e1682df 0x258c49d416f8562) (w 0x18bc4338a1302ee 0x14420c84710eea 0x224c1ca8cd317a6 0x1804061812d00be))) (q (q (w 0x345c2fa81ef11de 0xac4487816f011a 0x916028812c82ef 0xfac5f38263141d) (w 0x23d42bd82450eea 0xe540b78d1d02ee 0x4b4020805f1126 0x23468b81ef11de)) (q (w 0x23615885f50fbe 0x1472096c21300b1 0x2b742558abb0962 0x3a407d89c11a2e) (w 0x30c60680430d72 0x17d446e82b10c02 0x34720b7c15f08e2 0x219c0b781ef8c56)))) (q (q (q (w 0x1f7c158826d0eea 0x5be12681770bea 0x3474122cf05141d 0x23bc12682b10c56) (w 0x17ec00e851500b2 0x10c0f7425b8bea 0x109c0af8d1701f6 0x9b40b7877510ce)) (q (w 0xac430080c304b6 0x145447781770fbe 0x5be2fa85fb003a 0x2b74255835f09a5) (w 0x1eec68b842711fe 0x10c07480ed01f6 0x9b43ba886702be 0x5dc3ef86010186))) (q (q (w 0x7428a88ef11ba 0x34740b785f50bf6 0x162021c2b10c56 0x18ac68e8043048a) (w 0x74158851511de 0x10e12685f50bf6 0x5be0f485b11bad 0x34740b782b3141d)) (q (w 0x17d417682b10c56 0x5be02c8043049a 0x309c62e85b71289 0xc3c68e41ef86ca) (w 0x224c5bb862b0dfe 0x57c68b80fb03de 0x1dd469988670546 0x5bc136826b04ce)))))))) (q (q (q (q (q (q (q (w 0xac430080c30086 0x17d43ef85fb003a 0xc3c37f404382ee 0xaec15b89a882df) (w 0x219c187816f125a 0x17d43ef8d1701f6 0x7be1588d1d02ee 0x17d4122c62f0c95)) (q (w 0x96c31581ee84b7 0x18040618c4902ee 0xbb42fd801d0562 0x3b5c317849684b7) (w 0x284c6bc8b1484bf 0x1ec431783df080a 0xe0404c80b304be 0x2acc2a0846f08e2))) (q (q (w 0x12ac074836b0d86 0xac430080c3084e 0x7428a85f50fbe 0x192c0f7425f8bf6) (w 0x96c12f862f0c56 0x30fa0f7c1770bea 0xf5c4a78ec919ee 0x2dc212dc05706ca)) (q (w 0x15c12d8a83121a 0x174459c861e84b7 0x1be42eb86490e92 0xc3c27e87fd0e06) (w 0x18ac4338a131a3a 0x12c402184710c5e 0x23740f7825b084e 0xac430080c30bea)))) (q (q (q (w 0x55a021c5fb003a 0x284c43380ed0452 0xd7c5dc8ac71b42 0x10c56888ff0132) (w 0x21f446d81770fbe 0x7bc12d84b10ff2 0x180406185f511ba 0x10e2fd801d0562)) (q (w 0x2646d080ed166d 0x103455b8bb91426 0x1f7c02183df06fa 0x96c21384b102ee) (w 0x30c2fa88dd03de 0x17ec00e82b10c02 0x243c2fa8177048a 0x27449640438562))) (q (q (w 0x5de0bd8b6682af 0x203a0f7c29d1c09 0x25c40f7424580ba 0x126a0f7c6f3059a) (w 0x8f40f7425f8dde 0x8f63698c7c83df 0x2602159c3251a99 0x224c20c88b902be)) (q (w 0x1f643ef8775109e 0x14c147806119a6 0x23e4433804100ba 0x2b2c40742b791de) (w 0x16f415b81bd017a 0xaee1978088856f 0x2daa073c12b01cd 0x12bc25583910962))))) (q (q (q (q (w 0x1bdc6d184a885af 0x4ec3a2891d0722 0x259a16bc2d701d2 0x1882177c013001a) (w 0xaea197ce7113c6 0xa744fa42bb85aa 0xdd61ad8b7e85ab 0x7560ef81d50a81)) (q (w 0x25721ebc3f51699 0x12340848ced1902 0x127e1118cb4881b 0x12be3e383451149) (w 0x99c6ad8cb31945 0x90c42e827d0f9a 0x127c17f44d3837e 0x127e0df82431ab6))) (q (q (w 0x15041e7854512d5 0xe443b0801107d6 0x76c6a186e504ca 0x9344b3804110ba) (w 0x6fc56d88550486 0x15bc0ff84d310c6 0xaf44fa44d3837e 0x285215ec1ff09a6)) (q (w 0x27d400a8cb7195e 0x89c50b44d3837e 0x336c0ef8e051946 0x2174658851504fe) (w 0x11aa113c4d3037e 0x2faa235c53519e2 0x89c15e81bf017a 0x89e3ff8227142a)))) (q (q (q (w 0x1ffa11ec23d07e1 0x171c6ff42bd80c2 0xa7442f8cdb0b96 0x283442e800d13ea) (w 0x217a269c8670ffe 0x13ae6ad86cb04fe 0x28343ff885d09a6 0x172c2358e0089a7)) (q (w 0x336c00889f51456 0x11ae50687ff01ae 0x333c42c88ff1c01 0x8f439183551436) (w 0xfac2a28cf118fa 0x216a28ec76110c6 0x219c30584ef0c5a 0x1bdc3918aa910d2))) (q (q (w 0xd5411e83f11436 0x2184126851d1456 0x283402e87c7044e 0x134c43183eb0ffe) (w 0x11ac3b082bd10aa 0x28aa113cd5309a6 0x9d40ef81db167a 0x89c1248a2d0436)) (q (w 0x37fa11ec7ff037e 0x328c13f8867196e 0x92410d823d04d6 0x1ffc0df8227145a) (w 0x11c42a4227941a 0x2ec51587c706ca 0x104124897103be 0x9fc65b423d837e)))))) (q (q (q (q (q (w 0x86c700823d1946 0x89c0208a2d0492 0x28343ff81bf0ec2 0x9fc05e89f48437) (w 0x9941348ca3141a 0x219c6ff821b0ffe 0x86e3ff821b0a92 0x215a101c2310405)) (q (w 0x89e43385f3017a 0x24c211ec0f10f49 0x1e3c55d839f13ce 0x1e62132c7870f32) (w 0x17bc3cc42699262 0x1d5450e8dd084eb 0x1fc425380590ef6 0x1e0c3c0847d18e6))) (q (q (w 0x1e1c3c9878f0206 0x9d400e893d0f16 0x2aec13489e7073a 0x1e3c3c389eb0f32) (w 0x1e1c4f582650912 0x2d1a132c4890f1e 0x185c5d3880308be 0x9a4244848d0f1e)) (q (w 0x18b43cd42698c5e 0x2d5c322426984d2 0x15ec1f582630666 0x24e4198861084eb) (w 0x182430d87510666 0x1adc3028c86857b 0xccc4ce83318c36 0x17d43bf82bd1812)))) (q (q (q (w 0x1e0418787930af6 0x9d43aa8039073f 0x1e041878a5d0ef2 0x1e4c1ca857b0f32) (w 0x74045877e84eb 0x9d43cc85ef0bea 0x141c132878f1576 0x18bc3ca87830a12)) (q (w 0x9d6134862d0f36 0x103667684270819 0x2a54235c80f00b1 0x2fbc0748ab30fb2) (w 0x1e3c71f84270722 0xc3c20787810f26 0x2aec246840d0f02 0x1e0c28187990f1e))) (q (q (w 0x1e6c31787950af6 0x1e2c13487930c5a 0x36541cf440d84ea 0x17d42eb87550efe) (w 0x1c8c3a383850c36 0x2d1428685630ea6 0x38fc2138391077a 0xe3418c85ef003a)) (q (w 0x15ec13a878b081a 0x14243c1879b0f2a 0x18b4283862f0a06 0x1e64244878f1576) (w 0x24c413282690f26 0x9dc6ad42658f32 0x1e44603877e84d3 0x9943cc85f10bea))))) (q (q (q (q (w 0x9d6177805884cb 0xcc21cfc42b1661 0xd42198c3370666 0x72199c0470aae) (w 0x18043c4440d995e 0x12cc25a89fa881f 0x1dfc5b3840e894f 0x1e3470a814f0b3a)) (q (w 0x311c00e440f8fd6 0x13be3d486c289a7 0x7228ec40f0f05 0x11c41045358b02) (w 0x11c44945578eba 0x35ac78f455f8eea 0x1dac46188851202 0x158602c88a31182))) (q (q (w 0x2842b1c09d04c9 0x15c1c08ac68adf 0x158e2b18d708b03 0x237403088fb121d) (w 0x219a2d8c64d1222 0x13b44884415882a 0x1aea276c90f0bee 0x2c4c47a88a302be)) (q (w 0x2b0c13e87750a8a 0x15043ef82cf196a 0x2f46a98cb700a6 0x31140088c6b00ba) (w 0x86c121824d051e 0x8c446e8a2d037e 0x253213ec5b109da 0x92c2da81df19de)))) (q (q (q (w 0x261c58581c10402 0x7fc0efc4ed04fa 0x17dc11f8cda84fb 0x8fe13e851b03be) (w 0x16de62285b18fb2 0x16dc2e1c28f1309 0x385a2d8c5b1114e 0x36741f58a130c5e)) (q (w 0x34dc38c86d9199e 0xa3c45382130a1a 0x8fc0f485c309da 0x22e41ca804103be) (w 0x224c13e88ef0b62 0x77c029877483bf 0x102428541df80c2 0x28044e880c1091e))) (q (q (w 0x5541c640c1829e 0x8fe5af81510182 0x8fc1b98345141d 0x3065af81510182) (w 0x89611282231765 0x8fe3ac815b0ea9 0x8fc0b8815f0ef5 0xd1601a88ee847f)) (q (w 0xdce07d830f05e5 0x1702204c30f05e9 0x236444744ed861e 0x16de50b801c8b63) (w 0x722e1cd050fbd 0x9fc00e4427884e 0xa06140801c84ff 0x722e3c5cf0039))))))) (q (q (q (q (q (q (w 0x145400e45cf8ba2 0x17462de85ea8a2b 0x7228dc5bd0a35 0x171400e45cb8b96) (w 0x10ae2de842a8b8b 0x72211c4230039 0x16f42164425884a 0x17262e4801c885b)) (q (w 0x72141c2830039 0x2a9c00e45eb9336 0x14662de85188c0b 0x7230fcad50039) (w 0x2b2c00e4635968a 0x191e5a3801c8c8b 0x722cbc5970039 0x10cc00e464d8e86))) (q (q (w 0x194e47f801c8867 0x7234cc5bd1801 0x200c00e46d3984a 0x1126224801c8de7) (w 0x7237ac72d0039 0xa8c00e46f99892 0x1bfe2de8bea8547 0x72394caad0039)) (q (w 0x34ec00e472d933e 0x1b0e361801c8e87 0x72356c6ad0039 0x353400e47559612) (w 0x1dee5c7801c8ef3 0x723c0cd3d0039 0x304c00e45e78bce 0x1e26568801c8f0f)))) (q (q (q (w 0x723c7cd810039 0x35fc00e437d86fa 0x1e4e6c2801c8f23 0x721c0c3810039) (w 0x161c00e47b3900a 0x17de2de85f68b0f 0x723e6c5bd1bbd 0x16f475f47eb96c2)) (q (w 0x1e5e3cb801c8fff 0x72143c5bd050d 0x16f45e748039ab2 0x15e02b801c900b) (w 0x72045c08b0039 0x38fc00e48099dae 0xf161e2801c90bb 0x721d8c3b10039))) (q (q (w 0x2b3400e48a59dc2 0x2366610801c914f 0x72081c1030039 0x11dc00e48199032) (w 0x23e62de8b9888ef 0x722c2c5850039 0x281400e428f851e 0x193e327801c91f7)) (q (w 0x720dcc1b90039 0x87c00e48119022 0x6ce0d9801c843f 0x722c1c5830039) (w 0xacc00e425b84b6 0x110e221801c8567 0x723d4c7a90039 0xadc00e46a58d4a))))) (q (q (q (q (w 0x23fe2de8d02856f 0x7217bc2f70039 0x1f6400e443d887a 0x13ae275801c8fb3) (w 0x721cfc5bd073d 0x160400e44ef89de 0x76060801c8b03 0x171a060c0b905f9)) (q (w 0x3a722dec31f0c4a 0x23400d49018832 0x304495c1371207 0x24c62138a588183) (w 0x218442a84bd0f49 0x24f620c895a897b 0x16a24aec5ef1171 0x5d4207437786ee))) (q (q (w 0x16a61f38b10881f 0x2bba4b5c3491c71 0x104a23ccb8508f2 0xd4c36184890c56) (w 0xdf642e837d076e 0x20b20a2c0ab0289 0x199c40e44138be2 0x17b24cdc01b1303)) (q (w 0x5563d0881d02aa 0x39e24980e70a15 0x26020a2c1451301 0x26060a780dd0156) (w 0x39c4c081210289 0x53c41580730072 0x141c6f940e782aa 0x39c4cd814599ba)))) (q (q (q (w 0x39e0aa814f1056 0x280c3334981801a 0x1444c080e5103a 0x3642073c14f01ce) (w 0x14403880730822 0x20744938667160e 0x123c24589330072 0x33c0aa814f1056)) (q (w 0x37b2067c98701ce 0x53c05580df0242 0x142a090c155019e 0x24c095898199ba) (w 0x37c05989869337 0x53c41581551336 0x33c40e81210cce 0x76c00680708243))) (q (q (w 0x249c09a82a514e6 0x249e0aa814f09ba 0x249c055c0ab0ccd 0x32e07380cb0242) (w 0x340398cdd0155 0x53c415881d0196 0x52c33340ab8242 0x484415807319ba)) (q (w 0x53c05580df0126 0x1ea065c155019e 0x199c66e82e903b6 0x39c41580cb00a2) (w 0x37c04982a70242 0x554067814f0156 0xba2055c01f103a 0x124c28540cb854a)))))) (q (q (q (q (q (w 0xa420d803900de 0x2ac00d87708053 0x2ae13b85ce80df 0x1dfc40e815b0bd9) (w 0x79c388406f80de 0x79c60540cf903a 0x27aa073c06f103a 0x486233894f0846)) (q (w 0x36a0aac0491de9 0xfac1318d7717a2 0x1bc41588310de6 0x3d402b42e99042) (w 0x286c1994467930e 0x27a44124333923a 0x15a249c0e901f6 0x277c0904667899e))) (q (q (w 0x3d44158a03130e 0x39242498b188e23 0x4842818abb0912 0x243c4c389df123a) (w 0x20ac38880e70d62 0x3d400d87c300de 0x124e31688371036 0x1c9413d819d03ed)) (q (w 0x1a8c3a9837305ea 0x2a405f80e70d62 0x1a2c34d86550a22 0x1f9431e80030e16) (w 0x3ec40e830f103e 0x280c17b89808007 0x2614001809b0efe 0x20c42f88467130e)))) (q (q (q (w 0x13404c81890c5e 0x205c4bd892d0aae 0x1f0c037882b0932 0x20d440d80f50036) (w 0x2aea001c4931042 0x62423785070ee6 0x1d7404c80410d86 0x3a45bb81390276)) (q (w 0x20ac06184270956 0x133c00d87c300de 0xc412898501ea 0x91a001c4931042) (w 0xaec0a281e900da 0x20c4131825d0eba 0x199c247862f0a16 0xb7c0c389850186))) (q (q (w 0x302c60680e7059e 0x19ac48e89e10d62 0x20ac414881d0006 0x124c41a80f500de) (w 0x119a001c9771036 0x284105406d899e 0x33b41c88427079e 0xd54174409b9a8e)) (q (w 0x20b41f8848d104a 0x151c50d83330136 0x1c5c35d86b10cce 0x3d403781e701b6) (w 0x207413188350006 0x6c3e180470796 0x26e317883107d6 0x20b421986c31a45))))) (q (q (q (q (w 0x2aa42a38579105e 0x142c39186dd070a 0x1f0c037848f0666 0x18b441b80f50036) (w 0x20741318065106a 0x18bc41883eb0796 0x1b44c3809b030e 0x14546d840658796)) (q (w 0x2084317832280db 0x2bb4417409b80ca 0x279c5a6850d0722 0x4842838abb11ce) (w 0x5cc38d898713be 0x17c4416809b0ff6 0x1f9441480651042 0x1f0c037882b103e))) (q (q (w 0x20c440e88370036 0x3d4316862f106a 0x261c2018a4680cb 0x18ec6888a4a8137) (w 0x94c18a83170c1a 0x19c39783310b4e 0x1bc12b8829103e 0xdac37940a98fca)) (q (w 0x20ac2bd882f0886 0x26c5a740db9062 0x207400d87c30152 0x1943ae88351062) (w 0x20dc416898701b6 0x26e07a862f0c5a 0x92c2a281e914a5 0x7041b5898f049a)))) (q (q (q (w 0x20c4109850d0a92 0x261c06d80650eba 0x18bc036882f106e 0x14c07a80030c5a) (w 0x1943ae809b0ff6 0xe41a85f1105a 0x219a032c0431c21 0xd64314406d9092)) (q (w 0x2a611e88588137 0x22e206dc8c51155 0x192a073c7bb01e2 0xdc03d41218be6) (w 0xdfc62d414584de 0x59e0ba8166830f 0x14740b38d2710b5 0x174c085844a82cf))) (q (q (w 0x34007864510f6 0x67609b808c82eb 0x104a0bac175103a 0x243a0fbc82b114a) (w 0x13540fb820b8f52 0x7de41a882b09a2 0x20c43ae8be300e9 0x1d641583e707d2)) (q (w 0x109c11ec62d0c69 0x14fc48742478892 0x112424b838104a7 0x2cc0098653048e) (w 0x18d2137c42708de 0x2dea15dc64d084e 0x13543818ab50ce6 0x91c41382bb09fa))))))))) (q (q (q (q (q (q (q (q (w 0x42c3e186c308e2 0x20ac37c842700de 0x5412942bb8962 0x20ac3c8878f1566) (w 0x3a415d4253884e 0x1d4588425384a6 0xd4c4108827077a 0x11c4224824712be)) (q (w 0x1b0c1b083670016 0x9bc1c883550fb2 0x1bc151825310ba 0x13d424b40759056) (w 0x1bc76d881c848f 0x4e448e86b112ee 0x2cc123882700de 0x145c1b5846f0132))) (q (q (w 0x1d41a4834f0742 0x1b0c25580e910ba 0x2a043e18ced0f42 0xffc5224247884e) (w 0x12ac0748515074e 0x18ac644883684a7 0x1b3c48e88310dee 0xbbc41087fb14f2)) (q (w 0x26412985170746 0x1f6442e807500de 0x1f0c67687a108e2 0x2aec41384271502) (w 0x9be361882b048e 0x259c3fd8b4f0e95 0x2af41aa8821074e 0x1f0c123826f08de)))) (q (q (q (w 0x21741c8806f1502 0x2acc3ec84ab01d2 0xdac4874247884e 0x243a137c42708de) (w 0x5455982a3881a 0x94a15dc42704de 0x209c15d851712d6 0x2e43e187410006)) (q (w 0x91c13780990166 0x1bc3ec86c308e2 0x2aa123c42700ea 0xc4c3fe82f30bae) (w 0x2ae41b806f1036 0x155c3fd8a9f0a2d 0xd540698b4f06d6 0x306c3e1882100de))) (q (q (w 0x42c3e18ab3166e 0x1e8440880e90156 0x109c5dc89f7187e 0x19241f384b100ea) (w 0x20344138d190e06 0x11c4410882b048e 0x2acc6a840ab80de 0x1d408a84f303ee)) (q (w 0xd241c0880d088e 0x20ac21382470156 0x2bb4105882e81a7 0x42441b86050722) (w 0x143406987a109b2 0x346437b875300ea 0x11c4410880d104e 0x20ac123834900de))))) (q (q (q (q (w 0x145441740d38156 0x143441b8aed121e 0x39a42f641159062 0x1d408a84d90f42) (w 0x1bdc3a987030ce6 0x208440688271a32 0x12443bf806f08e2 0x2ac1a48ab50132)) (q (w 0x206c4158427048e 0x1f0a03ac83101a6 0x20440748b370172 0x2ad404c80750722) (w 0x20c41f380ab0692 0x209c258842700de 0x20844158247101a 0x4f401780ce80eb))) (q (q (w 0x24cc04c877f0272 0x20a425283b90f22 0x19cc49c881f0fca 0x209c27e87030cba) (w 0x11c4037882b101a 0x6c3e182470962 0x2d3c0b687fa805f 0x4ec3ec8ab30eba)) (q (w 0xbc40880e902c2 0x208403a801b0f86 0x13f43818673084e 0x1bc415880d104e) (w 0xbe12384b108e2 0x20ac48687d90e75 0xbe361802f048e 0x312a03ac0e915e1)))) (q (q (q (w 0x258c46340ab9806 0x34e1ca88b8819f 0x4564ec8aaf10d1 0x14942958bb70ea9) (w 0xc3404d88e083ef 0x14ac1a68307061e 0xaf40cd409b8a52 0x237446885ef0af6)) (q (w 0x1643168d2d13fa 0x149c292852d1362 0xac443987ef0a52 0x69465188470136) (w 0x23540fb81a90356 0x1c7c7368a090c5e 0x328c292862f11aa 0x26e0d481ab034a))) (q (q (w 0x26c105cef91055 0x91e2478bc88137 0x14945db87550415 0x17c446e42538a56) (w 0xe5412f86a884df 0x22bc44482f1096e 0x1ab463082770832 0x17bc4ea88fb180a)) (q (w 0x16469688d103e2 0x26c45e85290a56 0x328c1298847061e 0x6ac0d481a513fa) (w 0x97e292826f11ba 0xa160d5828511f5 0x97c4d880431055 0x149c292826f119a)))))) (q (q (q (q (q (w 0x10e3158253108e 0x1ab44448e89115d 0x1a544ea86d9184e 0x14ec0d78355046a) (w 0x149c29585250a7a 0x694651809b117a 0x10c46a81a90356 0x34b446881f10e3e)) (q (w 0x16442385290a4a 0x26c438f40438352 0x149c29282850086 0x26e05e88fe8087) (w 0x10a0d2c0bd0ffd 0x10e10581f7176e 0x1f7a0d4c0e914f5 0x11841ab41ab96b6))) (q (q (w 0xd4a105c91103ef 0x13a428d86bf084a 0x342a18a8b0f62 0x103477442538086) (w 0x94c214842d069e 0x4c0fb820b001a 0x82e75089fe83ef 0x282a0fbc01503ed)) (q (w 0x7dc6414115822a 0x94e00a801304a6 0xf741d4840d1905 0x7dc00680150026) (w 0x94c214834f085a 0x97e497886684a7 0x94c23280130545 0xb4c51a426f83ee)))) (q (q (q (w 0x1ddc434804504aa 0x3d2022c79b106e 0x2e52137c26f03ee 0x146c0fb801318ba) (w 0x7de129826f084e 0x7dc232800d14a1 0x6a0fbc25304de 0x1b8c22e42538c02)) (q (w 0x20d2137c3550a02 0x94c061428596b6 0x118c245896084a7 0x10ac02b42a38086) (w 0xd4a15dc34f09ae 0x10c49942bd8086 0xbbe02189f685d3 0x244a178c04313d5))) (q (q (w 0x10c55d43138086 0xd3602189608667 0x6b21a9c0430c8d 0x10c48641ad8086) (w 0xdfe0218bb886b3 0x2c5a1c0c0430de5 0x10c4d743a98086 0xef60218c628773)) (q (w 0x2a0a1eec04319b9 0x10c6a143ff8086 0x10960218d5c8827 0x3922215c0430f21) (w 0x10c3f5442d8086 0x118e0218c2c88bb 0x307a232c0431d5d 0x10c684448d8086))))) (q (q (q (q (w 0xf1602183c48927 0x2b1a252c0431149 0x10c69f44d18086 0x106e021841a89ab) (w 0x1b12208c0430821 0x10c01f44d78086 0x13a60218e04807f 0x1fc2279c0430e7d)) (q (w 0x10c45b45038086 0x1476021885e8a0f 0x1ea212dc04304b5 0x10c0f745258086) (w 0x38602180e083df 0x13ba293c0430b01 0x10c27544ef8086 0xdf6021837c89d7))) (q (q (w 0x2032014c0430051 0x2bcc19a40438086 0x14ae2f7887c8a53 0x390a29dc5f510f9) (w 0x29120fbcb7903ee 0x14f60308a870b72 0x5261a0833f0291 0x13be28a84c909dd)) (q (w 0x3f61a0833f01f9 0xeea0ddc1bb0819 0x1124283454383d2 0x1622224c51503ee) (w 0x14ec40f8507884e 0x155e1868a7a8a93 0x160643685f310f9 0x17c443a45498a92)))) (q (q (q (w 0x15242dcc87d0b4f 0x174e37b84fc8a93 0x21c22ebc5f310d9 0x9ac12445ed8c5e) (w 0x14ec603881e84d7 0x17b2302c87d0bae 0x70c206460d896e 0x207c37a83530e02)) (q (w 0x181630285490a76 0xd0c19f860d0e55 0x1524437887f0682 0x7a41a1c60510ee) (w 0x191e65a87428c1b 0x1ac44ed80fd0bd9 0x99c323883b133a 0x13ac12182cf049a))) (q (q (w 0x14ec40f8853037e 0x3f643f854910de 0x20ec2f9808b10d9 0x3f4400834303e2) (w 0x14ec40f887d0c1a 0x16e4315860510ee 0xf9c20788f281fb 0x214c19f833d10e2)) (q (w 0x99e3c280fd10f2 0x175c29d80bd103d 0x70c322434390fa 0x14ec40f83430baf) (w 0x21d21a1c87d0b4e 0x17c405a848f1c86 0x58c0ad88710f0a 0x214c1a0833f042a))))))) (q (q (q (q (q (q (w 0x1524437853b103e 0x160443583431076 0x17c3e445a790fa 0x169e43580410b4e) (w 0x21d42f6c0bd0771 0x160443e85a70be2 0x169e29d881f10d6 0x28b443f81e90811)) (q (w 0x192407d88530c5a 0x21e448388710de2 0x1b5c6c1880101fa 0x152443781490dda) (w 0xcf42d383431076 0x16e429d881f067e 0x98c49c8c508813 0x12843d387630de2))) (q (q (w 0x52c074817d0306 0xd0419f80bb1332 0x20ec07e887910a6 0x207c2a4886f0686) (w 0x16e620487c90a76 0x99c0bc80ad0285 0x3a43d3899910da 0x1b5450f84a10cee)) (q (w 0xcfc19e8871120e 0x21bc1a1883b0682 0x3f443c85a70a92 0x14ec40f84090f92) (w 0x50c2dc85808287 0x3a40be8da68287 0xd0425080f10f4e 0x1b5450f81490f92)))) (q (q (q (w 0x169c0a1804107a6 0x1524437833f067a 0x14ec40f83431076 0x21b4298826682f3) (w 0x1f24074853b103e 0x128407887a70292 0xd0c41d81790682 0x1b5450f854910de)) (q (w 0x169c0a1804107a6 0x21f2133c33f067a 0x1e1420785a9090a 0x5e4438826714ae) (w 0x3a407887c90f4e 0x1b5450f84a10292 0x169c0a1804107a6 0x3f443c83431076))) (q (q (w 0xcfc19e854910de 0x301a07ec8530682 0x14ac07e414388e2 0x526186868c81fb) (w 0x19cc19c83870279 0x12241a641799272 0xd4a133c36503ee 0xe045c6834b0852)) (q (w 0x103428a862f11ce 0x5c694433d8c5a 0xcfe28a85a10342 0xcf41dd85b70c5e) (w 0xd4a1a0c62d0a2a 0xd0e316833d0e02 0xd0c1a7836916e9 0x1ca219ec33d0a2a))))) (q (q (q (q (w 0x15b4316834f0c5e 0xcf61a18341067a 0x3e602680f90275 0x9aa1a0c0fd0c45) (w 0x53c09141b5836a 0x5ac73c8705095e 0x18b4431885b0972 0x2a43d283950c56)) (q (w 0x7c425e88690932 0x17cc06183cb0aba 0x9ca054ca0f10ce 0x243a091caf70446) (w 0xa3c03d877d0a82 0x112c00780050022 0x68419581dd0212 0xe411881230346))) (q (q (w 0x48e317862d0312 0x48c5d985e115ed 0xd3c11881890c5e 0x2f448841238072) (w 0x6dc28a86450347 0x77636981ad0e86 0x89c5008a9b1355 0x1914038808b0132)) (q (w 0x76c0f080590a2e 0x7743238743036e 0xc8414786d3035a 0xc1c08e8125063a) (w 0x1c608287790566 0x26449c88330155 0x2bc458a87030082 0x6fc118821b1a32)))) (q (q (q (w 0xe8415e40ab87ce 0x70c0c3842108c6 0x142a08ecc070b12 0x1440a6412587ba) (w 0x7860ad886883bb 0x11bc74783550b51 0x9ae0f28018844f 0x291a159c05f0751)) (q (w 0x5ec6cf432b880a 0xd0e573813882f7 0x1e0c3b081590f8d 0x7843f04159847e) (w 0x345c48c893a83c3 0x52c4c6423f9426 0xe4411f814f09f2 0xcf41c0858d0866))) (q (q (w 0x106421383810c56 0x103423781c30012 0x31ac22184710a4a 0x8fe28a8bfd06d6) (w 0xdac47385cb08dd 0x1b6c22a434d97fa 0x6b42098cd686a7 0xeee63387e2870f)) (q (w 0x8fc009836b0819 0xf4e5278aaa8027 0x162204c08b1c2d 0x734044440f93ea) (w 0x24e43248337066a 0x25240b484fc8113 0x12dc4e28c0a82d3 0x230c44881688867)))))) (q (q (q (q (q (w 0x110e2f382ea82d3 0x1da22ac48f08d1 0x100c01f80790052 0xfe31688f68053) (w 0x375203bc38900b1 0x3f4534407982c6 0x128607e863c88c7 0x113a257c0fd0c7d)) (q (w 0x3f41a3444f81fa 0x12f607e86c6868f 0x1b22295c0fd13f5 0x3f4319453b81fa) (w 0x15b607e86368a93 0x50214cc0fd0531 0x3f40cd414181fa 0x160607e8d888337))) (q (q (w 0x37020ccc0fd0331 0x3f415c458d81fa 0x3ce07e80f28573 0x352a1d7c0fd075d) (w 0x3f403345a181fa 0x11fe07e847e80cf 0x11d22d3c0fd0cf5 0x3f4108447581fa)) (q (w 0x16e607e8a108423 0x5ca114c0fd0451 0x3f46e3417381fa 0x3f607e84a68bcf) (w 0x13f2038c071114d 0x196437b80c5022e 0x85c60c866d123a 0x45e0b182d3013a)))) (q (q (q (w 0x3ba10bc4091215 0xac403240ef826e 0xbf605b82fc80cb 0x892204c1370add) (w 0x57423c41a7834e 0x11e60e186fe844b 0x26ac4ff80ed0711 0x1c1a253c9f91402)) (q (w 0x17ec03740af815e 0x12ae21384aa8adf 0x1dda27cc01f09f1 0x81c0af841b024a) (w 0x7843cd848f10d2 0xd3c1a487e1029e 0xaf22cac7e10b2a 0x37a2fdc09306c2))) (q (q (w 0x232458985fb0016 0x53c434820702c6 0x7843cd82e90fc2 0x1841d441e18b2a) (w 0x145c2e58588840f 0x16541098e0c8b2b 0x3832109cd1d196e 0x852109c2130026)) (q (w 0x14bc2d545fb8832 0x2f44f742a18542 0x23f42f888eb0bae 0x7341048c388a5f) (w 0x175e029816c8413 0x1b942ad83490749 0x1504317897107aa 0x7fc14782430a32))))) (q (q (q (q (w 0x3400881bd13ae 0x11e419e43a580c2 0x341d288fe87ab 0x564589891088f3) (w 0x1424098838c8a33 0x15c1978423012a 0x84c2378b1308da 0x146448889731472)) (q (w 0xb34316827704fe 0xe9408983d508f2 0x340088041037a 0x4c6030805d00a6) (w 0x1f6413bc40d1221 0x1bfc0988011037a 0x9f2006c00d037a 0x36006828f0bde))) (q (q (w 0x92416581db0359 0xb2c0de8cbb198e 0x360de800d12ce 0x9dc00680bd0e0d) (w 0x6f400680bd002a 0x5605e83a8801b 0x2362098c3991649 0x3a43cf83070bde)) (q (w 0x247435c813917b2 0x12640ae86570cb6 0x85c4ba427790c6 0x12643ed879f0bde) (w 0x12d425988d284fb 0xce427e820f039e 0x247414b86b10dee 0x2c5409c8b9f06f2)))) (q (q (q (w 0x9dc06380c504fa 0x218c24287db02ba 0xdc1948134818f 0x73e0be814a82bb) (w 0x3860fb896b01c1 0x3464148837b0065 0x1ac437b83370672 0x9de16a8c4a841f)) (q (w 0x2bcc0cf808f1369 0x1d2448e86b1052a 0x1692047c13d0cd6 0x1c0a13ec24d0a9e) (w 0x3ec41c429782e6 0x15b46f042d590b2 0xa9a07cc0f9125a 0x192a197c0b3003e))) (q (q (w 0xa742e743798bde 0xc8c02c429d8552 0xe66132878c8647 0x2ca21d2c5ef109d) (w 0x111423443a98166 0xbbc3a04097812e 0xbbe213865306be 0xa8e1dc82a303ed)) (q (w 0x9624880b30049 0x8b21afc2e90f11 0x8b606a81ad0b92 0xb2a1eac08d00dd) (w 0x2c9c4a382cd045a 0x140a7808d00de 0x25ca116c101001e 0x3fc3b444459136)))))))) (q (q (q (q (q (q (w 0x111412a876b18ae 0x322c1ef802b1466 0xc1c111821d0b76 0x166463581350ab2) (w 0x6b42e580d50076 0x2c9c4a382cd0596 0x3c0028041029e 0x334c20c81010626)) (q (w 0x4458986310896 0x65c225822d07aa 0x3c3408082bb0f56 0x2c4c5ed831319a6) (w 0x2e409b814701d2 0x1440a78c9b00b2 0x11ba015c05f0022 0x1daa01dc46d11f2))) (q (q (w 0xac0a5405198ae 0x1a62015c14f0172 0x53c01d856f1da2 0x5d207fc36b0172) (w 0x52c0a381050716 0x5d601580b9029e 0x216443083eb1de9 0x2ae441c876110c6)) (q (w 0x1dda0cbca750082 0x1dbc44d862d061e 0x29d40cb81710ebe 0x174132862f00b2) (w 0x2d9c0a583270082 0x5d401580b9029e 0x109c11f80e900bb 0x3fc05c836b08de)))) (q (q (q (w 0x3fe05c814f028e 0x5943d241758bee 0x2d9a0b2ced30ec2 0x5c47314197829e) (w 0x51c074805d0d4a 0x5d413280ff0296 0xac0cb83270172 0x145c31a405d829e)) (q (w 0x1e24213845d0912 0x65c193862d00ba 0x2e401580ff02ea 0x564091846a8057) (w 0x1b0c247833308ba 0x33b42558ab30fb2 0x176213802b003a 0x1ee44c684f905d1))) (q (q (w 0xac0a7885d00ba 0x1ee202ec7d90d86 0x17426a837f0922 0x176015801d0d86) (w 0x1ee45af867906fd 0x2cc58940b98056 0x133c268815106c2 0x19c205cc02b0172)) (q (w 0x178402c80950246 0x18bc039807b00a6 0x56419980390912 0x2e4285848f02a2) (w 0x116207fc02b029e 0x15ba035c03900d6 0x1ac08480070dfe 0x2457b81a7035a))))) (q (q (q (q (w 0x56401c80ff0042 0x123c244833302a2 0x174015814f0a16 0xde402e40b98172) (w 0x6b202ec02b0172 0x1ec09981db0446 0x6b41b08a5e8173 0xde01c8037057a)) (q (w 0x17a207fc94d00e5 0x19e420d4175829e 0x53c0ba898d0a16 0x8c07f41758056) (w 0x1ee40ac850b0836 0x3fe015814f02ea 0xe3c4a7839f0a4d 0x137420d83610046))) (q (q (w 0x53c3dc81590a16 0x92011c05d0056 0x96285841b0256 0x39406f8093006d) (w 0x944c6801f065e 0x53c07f80230166 0x7c04b40238056 0x8c0a881530166)) (q (w 0x4d2011c02b029e 0x2444a383a90196 0x2cc0a28271035a 0xe40a7801f00f6) (w 0x123c4c68b5f05d2 0x2422012c02b0046 0x2e46a940378be2 0x1ec2f0828f0226)))) (q (q (q (w 0xe40a7807300a6 0x1ba05cc98d16be 0x9405c80cb8bea 0x174669844b0576) (w 0x7c03980550c96 0x2d7c1748039029e 0xac011848f131a 0x25604a8458804b)) (q (w 0x14c02c85e10246 0x1354244807300f6 0xccc31781590072 0x5440a787b90046) (w 0xf22039c02b004a 0x44c4b383ab0b36 0x69c13981ad00d6 0x84004800515ee))) (q (q (w 0xe43178a4700e6 0x18b4244833309aa 0x943dc815102b2 0xac0a7805d0046) (w 0x564589898c800b 0x26003800b0056 0x1ee41ee848908d9 0x2c0038009003e)) (q (w 0x17da003c0050056 0x2f407a400997fa 0x122459884230012 0x14015815907ba) (w 0x92c0ed84e88013 0x34544b2400b8492 0x107436d86970aea 0x1644828c7707a2)))))) (q (q (q (q (q (w 0x17dc36182ab0016 0x5c15e83b70782 0x19e44a681e106aa 0x3941ef862d1626) (w 0x2ff41788995054e 0x37c04983dd0aee 0x1c0a7848f0166 0xac004862f000a)) (q (w 0x24059848f012e 0x225a004c007029e 0x243dc80b317fa 0x3d41be40178056) (w 0xc940d6811305ce 0x5740978135054a 0xd645af814f01aa 0x18c417483c309e6))) (q (q (w 0x144c6848b0822 0x2401587b9002e 0x1ee459380ca8043 0x18c419481ad0c96) (w 0x374048898d0822 0x8e3dc8b5f029e 0x17442e288e7006d 0x37404880230c52)) (q (w 0x1c0a7845f0042 0x192c1ac80b316be 0x104431882e90782 0x5c002898d0916) (w 0x16004802b0f72 0x14237836b112d 0xac00487b90166 0x11b41de846e800b)))) (q (q (q (w 0x2610c847c800f 0x46a00bc1cd0da1 0x7e402c40219baa 0x9618583368047) (w 0x114c13e843b0979 0x10e419c80c509fa 0xae35886570dee 0x16e201bc59300b1)) (q (w 0x1ac437b84390c82 0x26d448e824f04a2 0xc3c04f804f170a 0x1ce67282ea80bb) (w 0xaf2010c1370041 0x250c455407b887e 0x24e4028e6c8123 0x213c45c8db90f75))) (q (q (w 0x25e06185f30d42 0xd4a04fc00b1895 0x11c48e86730dee 0x272a05cc3e906a2) (w 0xfa4062c45708b6 0x35612780888197 0x205c04c812700b1 0xc3425c822904be)) (q (w 0x22e4463884f0f76 0x139407a88db0ff2 0x3bc09b8b5f0bde 0x6fc13b809e81bb) (w 0x49c02082c0813f 0x2e7c04c823f013e 0x3bc10d84eb059e 0xe4c41a40df8462))))) (q (q (q (w 0x37c5098a0f106e 0x2d7c04b8a43022a 0xf2c3158065026e 0x12e411440df81ba) (w 0x65446787b51182 0x278407782c1089a 0x1a4c6f2866b153a 0x4dc5af896d0cde)) (q (w 0x39602c852d0026 0x131425e827d066d 0xc340a482cf0516 0xd741148b1f0982) (w 0x216445c88250f5a 0x39445688ab1082 0x1a4c35886f71bca 0x19ac337891d13c2))) (w 0x37c02c804f12da 0x2d7c1e5809700ca 0x37606e80ef026e 0x37e020816d0abd))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,123707273224246),(2,1761313),(3,968387732626915470),(4,1053959974441902255),(5,833264898855452814),(6,129207717257391),(9,129208120172658),(10,118211393020046),(11,1360118426701742121),(13,12215115830),(14,86871888511009),(16,4612122917624860639263),(17,102815948431406),(18,11806208973588706730016),(19,65288746528717261354746001),(20,68009715026031669142495374),(21,169498570616144880998185893711505257876743658754208082965815304214),(22,8892371075658583056529),(23,986406528108871734),(25,297137347494716231541116469282),(26,309519165923712737481087778833),(27,131956899332142),(29,981902929555538035),(31,131956495843440),(33,1013431426891849943),(34,5111617876239015191376102059925526),(40,9298167939322576871440),(43,995415378846400626),(44,1425454),(46,11419096710951787217666372131024796263469493248025),(50,16174759991),(51,8782530966035846037480816169443342),(52,411078048925822023393198867443441444667426),(53,557139516162480238034152538257),(54,123154966970401),(55,12214255649),(56,842273747042017394),(57,8633913997743667667096),(58,46849454574777929994330126),(59,52590671500199523250290705),(60,37782510941182860571664415),(61,119311173255368),(63,1072111387911702669827462397966),(68,71946777714161043026866710741162213408),(69,1040449723973427314),(70,450590),(71,4561052310175672571901300630257953891300851726),(72,8265123232001669980187),(73,72544072590555586944688243),(74,557137098310836503526706970769),(75,67707889642707956455964703),(77,968376186748395635),(79,1040432130981806222),(80,963870386419859479),(84,47152054978073312753049647),(85,38385170492560083569136931201177870362),(87,87421443301491),(92,29319661214925547777474577),(96,118210050777247),(97,1753174),(98,29319661219454985995214862),(99,39880551945730570995532875262385659926),(100,4462667441652123926058495919726737),(101,29319661214925547240562702),(102,63774416067403188022100000),(103,1135030266030391389),(104,1044962120432017454),(105,981850696645730379),(106,589388003034407264476092094394349966934048),(107,11812593815),(109,8265123215508995792923),(110,596756922666759269341914062879),(111,72845381478560978419572751),(112,71032915307048245311168664),(113,8265118744352747225239),(115,981870488727281691),(117,1013412731167154326),(119,981886983817388059),(121,1751932692922097691),(122,1491059),(124,389298149470488493894053819065873750753298),(126,14315123814493904920648),(128,123155772473377),(129,102816619053134),(139,240186966387719739778397323289),(141,5829734127279257632800),(142,71032915284528046003167386),(143,3752698912905893307607043270770714),(144,123155906224161),(146,8302025743848803926161),(147,4685689757393953241241532473016346),(148,10588940040805330313248),(150,127008761372718),(152,13355924648407215857675),(159,279798327561762288056119066655),(160,1842004685469507611),(161,127008022913113),(162,72845455256526777952116872),(170,264946674421302480245042307089),(171,86441553675610017862246425),(176,3579082724898160984081),(178,702645114417455129),(179,123155772538913),(180,871582331471207838678326116464),(181,1080977166776803392),(182,1085463728604979342),(183,86745039536134485736423450),(185,1072086299564918101250582765585),(187,118208171581585),(188,1072108970650359255324858507286),(189,968374535870193809),(195,127008157278374),(198,8892371077308252373008),(199,11806479192865420779552),(204,36573953939340721308172335),(205,155186539809358292502740654338078587346978),(206,1302583),(207,14905419600110310195234),(209,15436538007),(210,981902930159788147),(212,46848273857044879218393120),(213,391223208147612954149433638942),(214,12081004712),(216,1324114369164148775),(217,8670811988390866919538),(218,1085494515534733454),(220,8523287577596651708530),(221,1058472919314014322),(226,29319845682389374684241934),(227,2170470394863982308192167309598734),(231,1013397337870090382),(232,38884462527692584542482336373040078880),(233,1414190210337841178),(234,127006882013353),(236,1080990919330291919),(238,87421510402193),(239,102816082419832),(241,1080990919330046118),(242,16108036233),(243,12215058489),(247,6752305564330484818070),(250,15100985468),(251,127008090284239),(253,534855082268526168386226962446),(256,127558852731055),(257,128654404575279),(259,118211392954518),(260,282280554205729115229970063378),(261,777497074727710497187314499610),(263,4594116865210905763658227894359473756846702624),(264,3166841946426044148029137236295895989476368410),(265,1135025315342418034),(266,27506087995559712257204238),(267,1080982120619196528),(268,117661637238967),(269,127005874454574),(271,842273747243212914),(272,15772336283),(274,29319661219454987001913369),(275,4361238044940791857438637930659872),(276,47688082829932397421023843468236267546),(279,8892389092256384262289),(281,1059696320886729280101571313679),(282,11142342363015744405542),(286,1017937225072656498),(287,1058472920454709362),(288,833262149740863630),(290,1053944579131490463),(291,1013428127752511641),(297,14362787999),(301,8892371096552592826482),(303,86446239720618523519361046),(306,123709487775768),(307,1040455223410811022),(308,1040432681274695731),(309,8855486602956554551438),(311,492729455333725819393146093590),(314,129205166858286),(315,1040432131384664214),(317,11289920813158069854226),(319,100617462112370),(320,102816485367922),(321,102816619585650),(322,450644330033311207345061486624),(323,594281647309348227890413748339),(326,1040432131049119801),(327,102816619290738),(329,11806479223652350337056),(330,114859759342597481028821024),(331,874015893279257257266722889745),(332,63140865398124028221031242144504447048),(333,128150416794022560659816468),(334,115461137539186),(335,34458075608697675058839570),(336,34155954793723862473629710),(337,1040449725315358862),(343,117269494144196338226946082),(345,118211392823446),(347,8634044601033013788786),(348,14351814606019314769930),(350,14228750536),(351,102266997989527),(356,309519165923766794971609792538),(362,981886977643372571),(363,542281209391555010140188172302),(369,36269877760486248263516184),(372,119311441690777),(375,5132021624218681048662632882733170),(376,123709286916303),(379,968391028141899890),(382,102816619552927),(392,1040449725517127703),(393,118211191816345),(397,34155991687204313848209440),(399,1139535512979595432),(401,131956899176494),(403,123155504037921),(405,132505581248657),(408,309521583996838996413585424416),(409,123709622509772),(413,37781330205425513064038426),(414,1058472921126355058),(415,623994324093823700157685358706),(416,15089589791725851959306),(417,18136064199188913963876374),(418,4746393368536256137195623459061777),(419,1805998431794724936),(422,8855477605104021061746),(424,10551893412126692392977),(425,1069686582993754852333218693134),(427,118761685901495),(431,8080642290365123182706),(433,277331515939561726010775109666),(438,8523382168583667310797),(441,94905288935630121780789279),(442,1085494517682487497),(443,61146921975065661993044060364001869858),(447,121510733349021),(448,8855495628300033245298),(449,12282290222),(450,13577312604387052888081),(451,9334894775044209459368),(452,19647258389713345988214801),(454,1277980),(457,37783396411922745173442592),(459,2431061650217814913501919617662676736611188767),(460,118207701319704),(461,15052948530999511834634),(466,12483190842),(467,8634067138824709456076),(470,35726755085635240835725042118759505951),(471,37480722275694266527842348),(472,9335110950026084720754),(473,896306371543924372040243961903),(476,1040449725315334286),(477,1040449724912812182),(482,6936818041063652671602),(483,8855419053355559501905),(486,12322906976431257542726),(489,70730683825120790693068942),(491,1058469621383405766),(498,12322785372643577421855),(504,12322933991431280402446),(511,132505379938511),(515,1589849285690908694),(516,8301854571868054609943),(517,72845344589573134576918664),(518,1058472919313989746),(519,1040432131183132718),(520,132505379938449),(521,842273747646120104),(522,86871620124705),(523,72543814295617704243101838),(527,12470512451469814947858),(529,118211795902578),(530,8523238036351483216022),(531,120410953375858),(533,986406526230118514),(534,8523373161384681005198),(535,1085468127255675049),(537,309514329630138468605683499040),(539,8634058098081557733406),(542,8338910223695779127410),(544,8523364137141049614489),(545,76472896852210410891444338),(548,1058472920455176306),(551,307039356319764441765379637276),(553,12986944727088460570656),(554,1013428127752462486),(558,1058469622188793970),(561,32342455257719094366240786),(562,1085484072322023622),(563,121510666289334),(570,15052993577442018517068),(571,842273745968218226),(573,1085496717511073962),(574,1053956124741918895),(575,15052993577442018426905),(577,309512515282083774287235506190),(582,8670956116774760267930),(585,8302021240799134081227),(586,34155069282441135797829663),(591,69823841746828046554751146),(592,222653386473482),(593,121510397894811),(594,69823546729544850863652978),(595,4340896216634397539669908526587936),(597,990912328974418034),(599,224852409729034),(606,1824012830304206920),(612,1085496717980950733),(617,1017933926738837618),(619,8080516178031825715357),(621,927827290380279867),(623,117658348314654),(624,12987070831177367224352),(625,8634004010904221769771),(626,942144),(627,37782879903088132489469969),(629,8892371076209278574706),(630,2535585955985303166299219354181646),(631,8892389116448727556210),(632,132506654728337),(637,127008090284185),(641,118211728760977),(642,19647110820264355939172366),(643,1040451924875731058),(647,127008761307311),(648,194621209362531),(649,14508844018487257410486286),(650,129208120270962),(651,15705358563),(653,15705333875),(654,132503232192687),(658,1058472920589369458),(660,8296297847301297351307029624668192),(661,1747451636638908488),(663,1135009922716500082),(664,824246153520562329),(666,1032479775902164654429017956383),(667,129207314809039),(669,1837523629186318408),(670,132506654990511),(673,129207784546347),(676,213857293451274),(677,19647073926784454924361742),(679,122105197422654854925770786),(680,128657223237738),(682,23878683261842879380979743),(683,19647221500734295821754394),(685,131957033337000),(687,927820696128839695),(688,4868357728522676066388554661232682),(689,1013393482733314071),(690,1022604971449958754996294475818),(696,581900130225930512271197724686),(697,132506654990481),(699,1080950781652107297),(703,13577312602188029632529),(704,14942425704640249831496),(705,309519467786282299260091490318),(706,70730241089731879131857010),(707,1032495794575179479632694444058),(708,127008023134391),(709,1139543212648317098),(710,15053106169082507141192),(711,15033327712),(712,279805884528870633537433624608),(714,8634098661821265633394),(715,1139534964968824946),(718,100616052662417),(719,1080994218401956011),(720,15052993577442286829597),(723,297135835857889432578000748568),(724,34155733468823776722993184),(727,55916988589755603762937888),(728,8855364976076176875535),(731,1062978720179241074),(732,1010265462141132823407404638240),(734,9334903784442890092658),(735,1080990919330029743),(736,2535585955985303143781221217329166),(737,711652310518538270),(739,134155586650226),(741,124808731189362),(742,113811735838895),(743,134154512908402),(745,1855536378965327904),(746,15975173134797290864663),(747,132502896558225),(748,1080990916444282979),(751,309514329630138465305336471574),(753,13724918087124272185396),(754,102816485294234),(755,2535548817784198423395765091368994),(757,1017931727581134962),(758,1040449725315604622),(763,1884275),(765,63774194625391914270318606),(769,15053083658781287170102),(776,96722588789153246367678496),(777,1020099166546597742856454406176),(778,131956899332279),(783,1017933926604423282),(784,10551803340134145040398),(787,1013428125940572305),(794,1135031365140103282),(796,128658095661223),(797,14315123789751604543522),(800,15089887040847405711394),(801,1013429227600052344),(802,842273746773524594),(804,3547451),(805,123155906494497),(807,109413957820530),(808,1860004240370647054),(809,986407080079966322),(815,15771877406),(816,1085496717980688557),(817,3416349),(818,3514653),(820,18777536180887004683810397234389057567),(825,3547423),(826,70729023469513926505709720),(827,12765583798204147130397),(830,14757935753601934344246),(831,15101247612),(832,3186983),(833,10671480878),(834,43221496380180544797007894),(835,3350823),(836,711652308370792478),(839,34154552733070276633559054),(841,3481903),(843,3547439),(844,1040433780786192499),(846,36272091640008665855344691),(847,14905509706191610757174),(848,15034138720),(849,3383611),(853,240188176272882659873069162527),(855,3579064710499651502097),(858,708167596529302768272017711126),(861,34155991687204313848217632),(862,3187043),(864,309514329630133965006056054801),(865,120411020517490),(869,1040432681274704047),(870,309512515282083774287235506198),(873,102816686727282),(875,3481935),(879,972895730301067417),(883,3318105),(884,118209782366254),(885,710632896440371636154793197594),(887,3514715),(892,8338914727845095194738),(893,8855473062466563088465),(895,837770147146154099),(899,1753203),(900,100617260548239),(902,12987034802380415344672),(903,309517350985362228406894411790),(905,2974017),(906,2973999),(910,747804643539490373091471999016),(912,11806208973589243494429),(914,109412398870107956041179215),(915,29319845736439718850330655),(918,1135031363327901810),(920,1080990919330029718),(921,112736502093620529255030818),(922,1035913680564756539),(923,1053945129088696474),(924,34156139261156903793066016),(926,4169432591649756012561),(929,9298176929482153582706),(930,24181431311140196295327758),(932,3416445),(934,11806600820292197998623),(935,8855270421928506237040),(937,3383659),(941,824246703410585742),(946,132506655146159),(956,846779546565165170),(957,842274297670320242),(958,131957033476273),(960,76170960554222431746990194),(963,8670816494190054449266),(964,986407080079573106),(967,1049459124130234482),(969,1139534963089514610),(971,4868350298766709493825410859974770),(975,8855419042361449373723),(977,34155069282443883503108113),(984,13960339607),(985,9335110974215340597362),(988,123155906756641),(990,1008892086827352125),(992,279803768576604373966018437152),(998,13825368142),(1002,8043618185727237677083),(1004,120410952818802),(1006,1012669107979486760398422941730),(1017,792352958149339777467081490464),(1019,871566008315838952282819870752),(1022,37783211944482009621430304),(1025,1135031363462160498),(1027,8375664079363223412878),(1028,8634067138824910782578),(1029,16979525728),(1031,1053944579131490446),(1033,532377691032703401500782886926),(1034,127007485706321),(1035,86441553765684210439553055),(1036,1032495794575179479080858001434),(1041,842273747780182166),(1049,747675611052908593),(1055,8265105217604838694970),(1070,990912328974811250),(1074,1753209),(1088,14362984526),(1093,15436726350),(1100,11142306355109513519118),(1101,32340979549718945017839630),(1102,309514329630174494103362068497),(1103,93469629595694),(1104,23879015370789649801011222),(1105,1080987069696835665),(1107,842273747041992818),(1108,11142189240628413808657),(1131,10604142622),(1132,846779546565034098),(1137,128658296979562),(1138,309519165923789306921090285597),(1139,1080990919330308294),(1152,104580717454792650750689306),(1153,12215115806),(1155,12322934001327489499206),(1157,16108011632),(1159,1884342),(1160,1884374),(1162,8855148803293056737310),(1163,1058448728716075162),(1165,11806425149669892284448),(1166,3383583),(1167,2629919),(1168,343043510197258061073494111451476130127904),(1169,3383599),(1170,9298212975316300472413),(1172,837753097937174585),(1173,1491103),(1174,10551947470165694996502),(1176,8634062633025789968498),(1178,15436873824),(1179,1058459725644046478),(1180,3547457),(1182,104579868404599722252656671),(1183,126458870571104),(1184,8043708259925788049435),(1186,114363102445735),(1187,55315034689386229911437448),(1189,118211594543287),(1190,14497276047),(1192,15436791929),(1193,1059731987518848873676346228762),(1194,8486484160887862321179),(1195,15704342615),(1196,19647258394225192691089440),(1197,104576031409769848825667615),(1198,14630674522),(1202,15705358442),(1203,1058448728514674830),(1204,14631485530),(1205,123159866613912),(1207,2535581007247017824929279593553934),(1209,15436562490),(1210,16107880560),(1212,712768),(1213,10551947470165694996494),(1214,1884224),(1215,86441775180659589822799886),(1217,127558852329543),(1218,1491031),(1219,1753270),(1220,8264825958692135903289),(1221,11142315338119512449038),(1223,127558852591791),(1224,4868332964279510029748641118535694),(1225,1013406134097330321),(1227,7932924208287813410846),(1228,968374535870169230),(1232,8634058129426230091926),(1233,14508844018487257410519054),(1234,10551974489564368805902),(1235,8634058125577939419334),(1237,14362476560),(1238,14508844000472858901004302),(1241,9298140911124588765262),(1242,19647258394216945615552526),(1243,106692315775975039995224123),(1244,1139513522008596634),(1247,138552827887740),(1248,3514721),(1251,1589870727778402336),(1252,19647258394225192422604814),(1255,126458467917914),(1256,12215107614),(1257,684613670324084800),(1258,117659825176744),(1261,3383643),(1262,8043428983966091583535),(1263,13893165238),(1264,3416379),(1265,2580767),(1266,8855364983771751915550),(1267,1040449725382910154),(1270,66498484090637877469454481),(1271,16913186940),(1272,13825917006),(1273,96768164479022),(1274,1040432131183337622),(1276,14362574876),(1279,14362820666),(1280,14362591262),(1281,123709622239385),(1283,100615985537169),(1287,1491008),(1289,15033876576),(1292,725166959234351120),(1293,3383631),(1295,3416411),(1298,24181431293125797785845777),(1299,1085494517078286505),(1304,127005875232825),(1306,19647110820264355939139598),(1308,15436333086),(1309,8486340030308973068315),(1310,3481969),(1312,127008761258167),(1313,1135030266030686301),(1314,127007553347726),(1318,34156139369243293977493518),(1321,34156139382775536758947882),(1325,37783211921949166198521888),(1328,102816753819802),(1330,32342381650910976496230442),(1334,11142315338119445266446),(1335,19647258394225192691040270),(1338,131951059410991),(1340,10551893420373096783894),(1341,19647258443765338347929626),(1342,837765196256469035),(1353,3481963),(1354,32644945066126123295170586),(1355,842268248410013742),(1356,96218677321870),(1358,3416427),(1360,14020088508102268911676),(1364,13577366650333239574576),(1368,968389380955103382),(1369,14430126247),(1375,100615380688935),(1377,12416557208),(1378,12987052816778589241376),(1387,1058466322915647686),(1388,118211594494102),(1389,113811198918822),(1393,264946977058585753522872246294),(1396,11806479192865420607517),(1398,13356005721448725102666),(1400,29319698112917294823981070),(1402,10551803340134145040406),(1404,1040449725517127830),(1405,104576695564622343550132250),(1409,1040428282691272873),(1410,1139539913509396685),(1413,11812593834),(1417,1013428126947156118),(1418,29319698112917294823981078),(1422,1085494518957400233),(1423,12987052816778052313120),(1427,12282306713),(1431,4612122915974116999197),(1432,14497276114),(1434,96718677547955175890878481),(1435,29319845686869884500394006),(1439,111225344855148633803726895),(1445,27808651491859996669722653),(1447,7600878300365559554063),(1452,127008761307319),(1453,36574175444396339576037408),(1454,94904624852840169098043423),(1458,67707778953249512037597367),(1473,104576695564619044209549341),(1475,70730683825120790760251596),(1476,37783101309053012942479389),(1477,127558852665527),(1478,118761685827751),(1487,19647258430245742634549270),(1490,15237573604870793191453),(1492,1878069771875745852),(1494,120960976511003),(1498,118211594076303),(1502,29319845722916825407553565),(1506,120407261962397),(1513,127008090284191),(1514,127008022716505),(1518,118761684885575),(1529,824258249557745814),(1531,127008761372855),(1535,1135011021960085660),(1539,127008090284215),(1541,11806479192865622130720),(1542,11806479192865622065184),(1544,1558361475654434842),(1546,109411734719749163661615131),(1553,53199119357155448965939336),(1557,1058470170803519662),(1559,1288112508703596558),(1562,123616834470152191827386402),(1563,1288114707726852110),(1565,23878683284360327426474001),(1568,927820692370874383),(1573,1040432681274695830),(1576,11806208973588706598929),(1578,67707557569739948162424879),(1579,9298140877039728304144),(1580,32644945066125572801159182),(1582,1040455773166624934),(1586,1630414672719790122),(1591,9298140884736309698590),(1593,127007553347743),(1596,126457663111246),(1597,126458871070816),(1598,13577312602188029493265),(1599,10671562897),(1600,1058469622188712090),(1601,15436791990),(1604,12987070831177165439005),(1607,138553901629564),(1608,12322934001327489499150),(1612,1008926173902356513),(1614,810742502202261534),(1622,1040445325658235025),(1625,102816753819818),(1627,118209782366383),(1628,121510666354899),(1630,1139539913509134509),(1631,792357796324418850233786949664),(1634,981868288160776281),(1638,279803768724178326555694850080),(1639,12322906976431257542670),(1640,118209245339802),(1641,14430126223),(1642,12986944725439192760337),(1649,12987016787981905813536),(1650,1053944579802652841),(1651,8892141388778314014750),(1655,131957033476264),(1656,131957033476281),(1657,13355929156955920621615),(1661,132501755133982),(1664,123155503587415),(1667,123159664853081),(1669,1058472916629209118),(1670,129203220455454),(1671,128104850071694),(1673,8855364996965891448886),(1675,14631223386),(1676,12987016787981637378080),(1678,16912924796),(1679,9298086833846011830353),(1682,13356005721448725102634),(1684,1080990919329906854),(1686,8707921672960638042284),(1688,127007553347729),(1689,98967590600824),(1691,13355924648408021327914),(1692,968375087236792473),(1696,124806650757288),(1703,127558852731046),(1705,12349530255),(1711,118209849516198),(1712,1040418382992457758),(1721,8633913996085943459883),(1725,225322920576877649162462814222),(1729,12322780866295170981919),(1731,11806425149670160719904),(1734,23878056036510077672480790),(1735,2398328957001978265617),(1741,94907429095759373452927002),(1744,12215091228),(1746,86441553675605619815735313),(1748,70730683775565250262589585),(1749,309517351944682983435171766286),(1750,11806461196059701379097),(1753,8043708243427744768027),(1754,9664618512),(1761,76472675437228434505547921),(1769,63171945428472179177283610),(1771,1053944579064004651),(1777,37783396411922195417628704),(1778,166029410197518),(1787,539769061058762446553242501160),(1791,14362288192),(1792,1753152),(1795,32342344752912628957028366),(1796,1053944575439527979),(1797,8855491099955487432747),(1799,7600896314764337471503),(1800,12483739706),(1803,16107618416),(1804,126456052252696),(1805,83568722436119),(1811,1134990677303369817),(1812,1134992876058189917),(1815,264946977058585738679398121486),(1818,9298140900131283918875),(1819,37783101309046414865981457),(1822,9298212957725321977899),(1824,16107069552),(1827,911220587444230069240163860512),(1836,968375087236645023),(1838,15436824666),(1840,927820696128970767),(1841,15436218384),(1845,8486484144393913065499),(1847,138553901154425),(1849,118207567044691),(1853,981871590654828571),(1855,91277847339953085911261201),(1856,2170470394864720200476963125854239),(1862,8670987648569691291822),(1867,1139531116342124698),(1873,37783396411922745173434400),(1874,37783396411922195417620512),(1875,91277847339953085911261215),(1876,11584848044703789326362),(1883,61355900246275644908060686),(1884,11585361481450796834863),(1897,702645114417717281),(1906,13356005721448724906026),(1911,1040432130646196270),(1914,264946674421302480245042307086),(1917,15704965226),(1921,126458468417626),(1927,29319845682389375690997777),(1937,132503030833198),(1939,309517351501898090115840081937),(1945,264943047090355745753244368913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39631584ed11f9 0x3fe1e581bf01be 0x3fc02c804f01c9 0x22e4463864b109e) (w 0x4dc2f784e501ea 0x8fc15f872c81cb 0x139c0c640ff8a2a 0x27fc27580ff1096)) (q (w 0x24407d87d51c6a 0x1040b6411380ca 0x584425875f1c5e 0x6fc27584b701fe) (w 0x210c4ff8e1110a2 0x48e28a8764822b 0x34741878de31425 0x38ba095ca0f106a))) (q (q (w 0xf2c47780cf01be 0xb3c241821281bf 0x1dbc0288ae2825f 0x11c04f816d0132) (w 0x17cc061812f0082 0x86c275812301be 0x44c08a812b037e 0x19407282310c56)) (q (w 0x1d7c4f682e8808f 0x212c1ca84e703f6 0x15c18380b5047e 0x27fc25b8393072e) (w 0x3ec3ea8e35109e 0xf2c074809105aa 0x2d41cb4051809e 0x27fc7088851047e)))) (q (q (q (w 0x2464218839109e 0x37e433858311f9 0x389c3cd82e10055 0x1bdc58f858311be) (w 0x21a424284e08057 0x26405a802b0f06 0x17cc061823f01fe 0xe62015c6f701be)) (q (w 0x8fc24180b505c2 0x216c35088c71192 0xf2c048812b0056 0x2bec425402b809e) (w 0x249475140919086 0x3a04460886111de 0x379401589210122 0x19bc48e8a1f0d26))) (q (q (w 0x18ac028813b0cd6 0x1940238059009e 0x3741e5852d026e 0x484061402b81ca) (w 0x4dc0158047800a 0xbcc0428b9e8057 0x144409881410a92 0x2c7c295858d0d7a)) (q (w 0x1ae435187531382 0xb3c45983350d62 0x1fb429684eb0246 0x210418788b9115a) (w 0x14645d84c3097e 0x1e2c48e86b11b59 0x24604c80b50d6a 0x1ac435180f305e9))))) (q (q (q (q (w 0x2c7c2958df70526 0x94412780890e06 0x8fc45981f114de 0x14402c804f0122) (w 0xc3c1c984bf0986 0x19468b862b1176 0x22b43f683cb12d2 0x326442c88b91082)) (q (w 0x4dc072802b1156 0x14605e81268057 0x49a048c0050e0d 0x19d427540dd8132) (w 0x18bc01540e5837e 0xdcc16782688057 0x24b433589e10d9a 0x37607d830f01ba))) (q (q (w 0x264053823f0185 0x3fe01587cc81e7 0x8ca089cc5d0e0d 0x1642e084e11382) (w 0x3ec06e830f08e2 0x231c42788fd03ee 0x4562f7870709ca 0x3d4317862b01fe)) (q (w 0xba404e879881ff 0x48623888c7162a 0x4ae44a89b30725 0x224c095862f1109) (w 0x20f442a8895061e 0x2d62097c62b0056 0x18bc42141318a2a 0x1d7c0b9870309c2)))) (q (q (q (w 0x11c423e80590656 0x20e43f3884503ee 0x18ac097813110a2 0x2d9209ac9ff01fe) (w 0xd3c1c880410bf6 0x2e1c4f383db0692 0x31540e8414986ca 0x108c57c8099162a)) (q (w 0x5241ef840507fe 0x7dc23880fb026e 0x1d8444e885a82a3 0x5240a8840510d2) (w 0x11c423e80590c5e 0x18ac097813103ee 0x1a820a8c13501fe 0x25e44f780790c5e))) (q (q (w 0x18ac09a81510186 0xd9403083da80f3 0x2c5436688c880c3 0x108c0f38af90132) (w 0xf7c1fb83ff05d2 0x3ec0fb847100c2 0x3fc7088a0f0c5e 0x18603c812f0c56)) (q (w 0x1860308079130d 0x10410a841919a5 0xd944f383db0722 0x1b342ef885a826b) (w 0x79c57c8099008a 0xfdc1ff82e90846 0x16409a83df080a 0x3fc708862f03ee)))))) (q (q (q (q (q (w 0x1e4030812f0c56 0x11f2022c079130e 0x186441895d0262 0x104537832b13b9) (w 0x1da203cc05907b6 0xf7c2028501052e 0x18bc23888ab00f2 0x22b43f681f706ca)) (q (w 0x7c44b4805910b2 0x4c4459806100b2 0x18ac45d830f12ba 0x2164420802b1106) (w 0xae0228d17008a 0x18bc022c0050d41 0x30c4bc802b02c6 0x27a015c02b000a))) (q (q (w 0x2f437f4061817a 0x83a03cc707037e 0x1a4c2d58237041a 0xf9c12b8669147a) (w 0x3904337891d0ff2 0x16402788170bde 0x163c3e6852d00f2 0x3742f788fc81ff)) (q (w 0xe9407f895c825f 0xca07fc0f50056 0xc2451e857f06e2 0x1e8c33785050616) (w 0x25ec13183eb144a 0x1fe407d855f0eea 0x205c48f86108067 0x4bc47e8059061e)))) (q (q (q (w 0x1f342f788f50c5a 0x3d407f802b074a 0x10457840ff92ba 0x1dd420b83f3025f) (w 0x1820a8c471118e 0x12cc1d7406180b6 0x1c0c39784fd06ee 0x95c578806707de)) (q (w 0x54c184861082a7 0x141448e81eb0d62 0x17b4020897b1af6 0x544030805904ae) (w 0x11c428d86170aba 0xd940ec80fb022a 0x1fe445c88c703ee 0x17bc3838e4111b6))) (q (q (w 0xe9407f802b0a5a 0x190c1eb851a80c3 0x1c1c0fb836503b2 0xac03081158bde) (w 0x1e52030c0f501fe 0x18207fc577195a 0x10415140618122 0xa8c238812e82a7)) (q (w 0x184272412f83ee 0x312c13b807280c3 0x8fc4768e8100b2 0x1e5417080c70132) (w 0x2134030852d026e 0x25d470b88c3116a 0x1ce01588f50bea 0x312c4fa859503c5))))) (q (q (q (q (w 0x56602c81bf018f 0x8fc476815d9d02 0x25d42fa8073016a 0x2134447852d1c2e) (w 0x18401588f5116a 0x16406e803e80e7 0x14b470b85f51d02 0x1cc19e88ed11ea)) (q (w 0xac447884d116a 0x5e4381407380c2 0x5b649487f702c3 0x78c2e58395044d) (w 0x8fc62589f51096 0x5b20bac1bf109e 0x6fc0ba8099016a 0x27fc1f38b5b00b2))) (q (q (w 0x5b641e884f1086 0x5d61f3820f0b55 0x5d461a84750c05 0x1ac4308830b0612) (w 0x19bc48e84b5147a 0x14b44968b37162a 0x6361f380fb0562 0x1d1402c8041013d)) (q (w 0xac429683951d02 0x27c02c419581f6 0x314020804f032f 0x654477823f0186) (w 0x231c1f3818d0132 0x31646d87f91126 0x17cc06181431a31 0x636496891d0dee)))) (q (q (q (w 0x23044ad84190b11 0xe620cac5bf0a2a 0x2304170823f016a 0x65402c8e811236) (w 0x247450f86b1031a 0xac4296892d0cd6 0x5b406285f30186 0xf9c5ad8158831b)) (q (w 0x5662f980c3047e 0x8fc0ac815d1181 0xac4296818d0132 0x5b406285f30186) (w 0x2f42ca89f482b3 0x12f20aec5bf0a2a 0xb7c27e819f0966 0x246c1f683ef0c1e))) (q (q (w 0xc240ae805916b6 0x1ac437b86110616 0x1a6a0aec7e9110e 0x664042827b0942) (w 0x16412b804b16ba 0x26411f888d013e 0x1a8c4bd892d0082 0x1fa4442815d123a)) (q (w 0x3142f980c302b2 0xf32062c2b102da 0x4c477895b17ba 0x19bc2388a1f0dae) (w 0x284c4968b150cd6 0x56670880fb130e 0x1bdc1e6836f1a31 0x256c37689db0dae))))))) (q (q (q (q (q (q (w 0x12bc07e86e1083e 0x1d14259804d0572 0x28c47783950d56 0x1fe441a815901e6) (w 0x284c1f3898511b6 0x13670880fb13e2 0x184c5cf87dd0a75 0x12cc25a860f0902)) (q (w 0x24b459b8b15123a 0x21c14f40a381f6 0x1bdc4ad8d19163e 0x21e335891d143e) (w 0x241c18486d70535 0xd54042807d186a 0x11b435d80f90a76 0x181c30784850902))) (q (q (w 0x2642fa84710c16 0x1aac25a84b30146 0x24f4237407d87ce 0x16a437b835513b6) (w 0x12d4043807d1a32 0x8fc41783950d56 0x20a43f280a30132 0x38441f3804d0bea)) (q (w 0x284c4f88987130a 0x14542df404d818a 0xb840b08d1880fb 0x21e45c878b198a) (w 0x6fc04380b5018d 0x172c409408780fa 0x312c4fa804103c6 0x6fc0438099013e)))) (q (q (q (w 0x345c1e38b5b00b2 0x220c45c88ab12d2 0x1f402c404d809a 0x184015804c810f) (w 0x1ac04a404d80e6 0x142c24784890666 0x1ae07480ef0312 0x19ac54e85d915d9)) (q (w 0xfac3af806b0272 0xcf4425839507be 0x24a204ac62d10a2 0x20ca051c2cf0882) (w 0x1cbc1e78aa90082 0x25405181790db6 0x1cc0df862d10a2 0x212c1ca80570056))) (q (q (w 0x256030804d067a 0xd5449480b51625 0x383c12b88a1146a 0x1cc09b809500b2) (w 0x13419e884b072a 0x1154175409580c2 0x27d40f18ce50b96 0x28e0df8c4b04ee)) (q (w 0x1d7c237806b1821 0x360c1ef83eb06aa 0x19c36d86f1079e 0x28c02c8e0f04ae) (w 0x15c1ca80950132 0x21143f389ff1096 0xcf40158073026e 0x27ba035c061009a))))) (q (q (q (q (w 0x13406e862d0426 0x38f204ac06b00c2 0x13c6068d7b0c5a 0x1ac404a805904ae) (w 0x13419e8073123a 0x27a04ac06b00c2 0x24b402c80410132 0x1ac04a881712f6)) (q (w 0xc3c316889480d7 0x3160518058812b 0x24b417a809903e2 0x1844358891d0d46) (w 0x2504440888d012a 0xac09b806b107a 0x184026833d00e6 0xcf405e80a280d7))) (q (q (w 0xc3c31688ba812b 0x95c02781f114de 0x22cc4b4809500b2 0x1cc03588831082) (w 0x184026833d0056 0x20d40b781f480d7 0x62c17b8124812b 0x24b43cc80991406)) (q (w 0x20d4019809502ae 0xce07d898713e2 0x1e843168b89106d 0xe5401985f50006) (w 0x345c4f884671c22 0x13419e806b1df6 0xce030852d00e6 0x2c540208099000d)))) (q (q (q (w 0x52402c83df038e 0x239c28a88ed08fa 0x230c0fb836508e2 0x14b4426879f12ea) (w 0x1543af40078562 0x2d6c1ef83f307b6 0x239c28a847d00b2 0x210c4ff81f706ca)) (q (w 0x15e42db404d909e 0xc24034837703d2 0x1ac4308891b0616 0x19bc48e8a3d0d26) (w 0x1ae12b82b10a5a 0x1ecc6e1802713a9 0x386c47e84b1030a 0x88429280210e4e))) (q (q (w 0x8fc49b80c3012e 0x369404c80410eea 0x164035825f12fe 0x236c3fc88c700fa) (w 0x1840198007009a 0x30a010c1370056 0x145401085f303b2 0x8601980610056)) (q (w 0x375c12b80691235 0xc2c184847d00b2 0x247434986b10c22 0x236c158852d0cde) (w 0x15342c840278ff2 0xc2407e863b07de 0x12c53d85490616 0x115c39380a504ae)))))) (q (q (q (q (q (w 0x27c06180591bae 0x25fc04c80410772 0x1fe4463802704be 0x1c02680fb11b6) (w 0x4dc01580610066 0x1041e940278042 0xf7c5ad88c1038e 0xd9423e814900b2)) (q (w 0x8401385f30186 0xac2968007009a 0x1e01982b100c2 0x11f402081c700b1) (w 0x21344ba88ed04ce 0x8619e82b10a5a 0x28d40d780990f2d 0x164494868f04ae))) (q (q (w 0x99c23e848f0082 0x9e19e89ff03ee 0x12e187862d11f9 0x10404c809f1bad) (w 0x25ec496804d85ea 0x1844358891d0d46 0x1412035c0fb0096 0x164132825705c2)) (q (w 0x99c23e848f0082 0x1ac2f980c303ee 0xcf4010802701f6 0xcc030802b000e) (w 0xf6c02a8768800f 0x1645ad83df07e6 0x279c38d8c648043 0x122402082f100ce)))) (q (q (q (w 0x7c401088ab04ce 0x22cc23e805904ae 0xd94473850d0a2a 0x22e445a896903ee) (w 0x1c3f688ad1082 0x1e01980610056 0x2bc2010c05b07a5 0x17d4020875d07e6)) (q (w 0x277c70b8151082e 0x20d2013ca1308e2 0xf7c1fc8b5b0242 0x9c0108059026a) (w 0x7dc4ef8e171426 0x8668b80fb130e 0x1040f3848303e9 0x145401082671406))) (q (q (w 0x38444ef81f711ce 0x1840158d17130e 0x274a003c0070066 0x8fc42d8d19016a) (w 0x2474061833d0dee 0x3a0440b85f310c2 0x216429682b10436 0x18442a8a0f1072)) (q (w 0xac003886310ce 0xf6c6e9885a8043 0x71c02082670772 0x764238851510c2) (w 0xac429681f706ca 0x216403088650436 0x1c433883905aa 0x1c50780210056))))) (q (q (q (q (w 0x1c00289fe800f 0x1419e86a08043 0x186a019c163004f 0x1d1c1b9895b0d3a) (w 0x1c643a986490dde 0x16fc28687250e36 0xb2454a84bb00b2 0xe5447e830f0af6)) (q (w 0x1a844ba88ef0c5a 0x1406188810be6 0x16e07d82b102c6 0x16a035c1bf101d) (w 0x18401580210066 0x95c7534021800e 0x844b4403380b2 0x261a010c007000a))) (q (q (w 0x844c3405b800a 0x9a010c007000a 0x9e003816300c2 0x1c022c1630089) (w 0x27bc12b870e80e7 0x3ec316804100b2 0x105447780291b52 0x17cc4d589ff12d2)) (q (w 0x57c00280c3029e 0x7403980ff004e 0x1c010815b00c2 0x144c381370056) (w 0x140618979000e 0x14403b4007800e 0x1aba010c0ed061a 0x301c08e847101d2)))) (q (q (q (w 0x213c46380210f76 0x17bc38387cd1b6a 0x9e0df86fe8043 0x23f2010c021000d) (w 0x18ac3658243075a 0x13fa014c26d037e 0x16e2015c3e10986 0xb64320805188fe)) (q (w 0x4743dd40618056 0x17bc38380e901da 0x1de03082e280e7 0xbcc128824f04f2) (w 0x23f41878c0d1816 0x278435886f70c56 0x1cc09d866b123a 0x1fe446d87cd0562))) (q (q (w 0x17bc383802900b2 0x231c0148059009e 0x17bc38387cd109e 0xcd2010c021000e) (w 0x26d4358824d051a 0x23f41a8830f123a 0xa644987750abe 0x5d2010c02101e9)) (q (w 0x1e402c40738e46 0x3a409d804f00f3 0x1cc48e8707023a 0x14b4185830d0f76) (w 0x74a04bc8f50ff2 0xed41d7844f01da 0x338c68c837b086a 0x1a8c51e89c10b56)))))))) (q (q (q (q (q (q (q (w 0x1ce435886b70d72 0x157424c80970c22 0x23d41f388db0c2e 0x25c12b8078812f) (w 0x8400385ef11ea 0x1e63e680f5074a 0x163c03c80210c61 0x6c4018823a8043)) (q (w 0xe4436d8c908063 0x1e612b857100ce 0x132430f8a410579 0x13bc11080978a2a) (w 0x261c0108007013f 0x28e010800709de 0x1fe447a83e700f1 0x129203cc04f11b6))) (q (q (w 0x2c1429288650b2e 0x1e431880070a2a 0x8428a807d00b2 0x9403940798146) (w 0x1be44c340258d62 0x1454003807900e7 0x262451a40798042 0x1a8411f8099016a)) (q (w 0x1f402c804f04ae 0x28c50988c3118e 0x16203cc02100f2 0x4c44040a38246) (w 0x1d2010c02100f2 0x1244246804107be 0xd942f689e708e2 0x1c1c1d180e103ee)))) (q (q (q (w 0x17bc0108007118e 0x143c746407581ea 0x1c01080750a2a 0x380203ac4e50043) (w 0x8603a80210026 0x12341ef80e9025d 0x7dc1b289e70922 0x190c60340758746)) (q (w 0x13c32840798742 0x49c30880590d62 0x23f40748461061e 0x10c31684ad0952) (w 0x1e431788f5180e 0x1c0108893109e 0x1e607a87070bde 0x34b2052c62f0041))) (q (q (w 0x1034694833f0342 0x145461583a10386 0x29403ec62d00fa 0x1e4052c0070042) (w 0x1c03c851500e6 0x100408a838080e7 0x1cc29b83fb06d2 0x1394010c0070042)) (q (w 0x860108a0f014a 0x2440104045808a 0x18bc03e805a80e7 0x1cc0038021008a) (w 0x219c0028864808b 0x1c1a010c021008a 0x116010851b17ee 0x13457a407381ea))))) (q (q (q (q (w 0x1ac448e86a30c42 0x213c076830d0c22 0x944918236809b 0x23d46eb804f04ae) (w 0x1fe4449884f118e 0x26457a407980b2 0x3b426381270452 0x146c5ac40a5861e)) (q (w 0x3760ec8706818f 0x3be17483df06d9 0x1dd42af83e905ad 0x1c341a340f39126) (w 0x19f434f85810c3a 0x93c04487030ea2 0xb5c53783e307c2 0x13c402c8dd7009e))) (q (q (w 0x18ac47e830f01e6 0x236c29680c3084e 0x224c15888c7109e 0x18844f1820a81e7) (w 0x3e642780ed061a 0x1dd42af80cb0051 0xa6449884f09e2 0x202415e80390791)) (q (w 0xe442dd855306fe 0x33cc2b483df0af2 0x224381871b06a6 0x26ac3dd824d049e) (w 0x13c61d80f914de 0xc3c01480591bae 0x213c46d862b11fa 0x224c15888ef118e)))) (q (q (q (w 0x192c28680f308a2 0x1c0108073026e 0x11d425e808e8197 0x23e22b847309ee) (w 0xa244ea801f0289 0x16e43cc8641030a 0xf7c1f1808f00ba 0x22438183530056)) (q (w 0x29bc3dd824f04a2 0x30ec02789ab01f2 0xa418780591bae 0x1fe446d862b11fa) (w 0x114444982b1109e 0x1cc07980cb163a 0x231c09b864b000e 0x14c03540298042))) (q (q (w 0x115c05c89ab00a7 0xe4460a405d8186 0x24e43a984ad0c22 0x2ac38186f701d2) (w 0x1434283805d1a32 0x1eec31885bf09b2 0xa447a8079009a 0x1cc003852d1126)) (q (w 0x231c42781370c96 0x2be2014c02111de 0x319202ec427017a 0x1a9c20283d91526) (w 0x3e410584a70082 0x4dc3dd80ed061a 0x375c02c88ef109e 0x1fe446d87bb014a)))))) (q (q (q (q (q (w 0x1c54536406b909e 0xf6c0d785690082 0xdd41fe85410722 0x26aa03cc35b0aa6) (w 0x15943588b350ae6 0xc3c035807906fe 0x23bc427862b11fa 0x1646eb850d00ba)) (q (w 0x1ae010800708fa 0x3dc0a0839b0ad1 0x19e03389a30e36 0xf7c0588d070b21) (w 0x15141b48a450032 0x15f403340199716 0x79400c8041149a 0x95c31c8b8b0a8a))) (q (q (w 0x23d423e80591bae 0x1745ac850d00d6 0x1c24c80290796 0x192c3fc88db00e6) (w 0x23bc463884f026e 0x19441a40198042 0x175438140298032 0xbbc2388d19162a)) (q (w 0x3b418688e51a3a 0x20d442781370f76 0x11ba032c98707ce 0xd241b58b3101c6) (w 0x19e2138809074e 0x136467189b711f9 0x261c03280670962 0x224c47788c7109e)))) (q (q (q (w 0x1cc003802911ea 0x6401081370c96 0x2c5407787988053 0x7dc23880ed022e) (w 0x1c0c49c874c80cb 0x12c41bf84fd0922 0xc44032406788e2 0x19641a8987084e)) (q (w 0x3a458a87d91029 0x2640fb84711d2e 0x4e2035c42715f2 0x19c25580e902de) (w 0x26403588fd061e 0x261c0fb842715f2 0xa403287bb106a 0x192c42788c70032))) (q (q (w 0x660038073026e 0xa60398507000d 0x2192032c4f100b1 0x19e00c80298052) (w 0xba035c50710c9 0x19c03cc9870bea 0x6600c800700e6 0x19e0c882350fe9)) (q (w 0x1ec2044c02f130d 0x11c40748b1507be 0x219a052c09903ee 0x6450780190052) (w 0x95c0258a6e8033 0x24c02c8dd7009e 0x1f34427862f11ea 0x8400c851b0bde))))) (q (q (q (q (w 0x18bc00c402989ca 0x24e31680188097 0x132c26680430949 0x26ac02980328087) (w 0x1adc4918a3d070a 0x23bc308857b0d62 0x25d44f785f3061e 0x141c061888113fe)) (q (w 0xa4010804b0126 0x1ac4334033800e 0xa600380290066 0x2eb444d40338122) (w 0x164027825718b2 0x23bc18780530af6 0x22044ff89751356 0x57c26785f313de))) (q (q (w 0x18b431780050186 0x640148033003a 0x25e40108137000e 0xa601480050186) (w 0x17cc4ba804d13f1 0x6401084cf0186 0x1c022802900ba 0x246eb40338096)) (q (w 0x184428686b10aca 0x25d44778b59061e 0x30c2f989ef13fe 0x114025803300ba) (w 0x24c00380210052 0xa402e80c312f2 0x34c2004c007008a 0x38040af89ab0806)))) (q (q (q (w 0xa4022805d0012 0x1e22004c019000e 0x4e404c85631406 0x10c25580e9012a) (w 0x261c7088079005e 0x1c03980090032 0x2172003c009141e 0x660fb80430926)) (q (w 0x1e004805b000d 0x52004c4b91695 0x26c02c402180aa 0xce00385f68053) (w 0x3972021c00712e5 0x1c021804581f6 0x136425589108097 0x3b407488fd0f76))) (q (q (w 0x23ac74b8a3a809b 0x3a44a885f1084e 0x4dc0258043009a 0x10aa025c033000e) (w 0x11c4578404d817a 0x2a029c041129a 0x6f465b82cb04fe 0x13c150406b817a)) (q (w 0x1ce44988f504ae 0x1cc049c06b00b1 0x23d447483e700a6 0x25640580739126) (w 0xd9c47a850302a1 0x13d44a583570846 0x244431580951016 0xcc00388fd121e))))))) (q (q (q (q (q (q (w 0x18b445f40958096 0xf9c029806a8137 0x26a029c62d117e 0x17c412b8e4707ce) (w 0x14c02c406b9216 0x242c445806b00a7 0x247451e86b10be2 0x13c029406b8cde)) (q (w 0x4ec2f8890b1116 0x254315800700d6 0x1c48880330096 0x1bea025c007121e) (w 0x81c02c8b5b0042 0x17c44858951017a 0x2fca010c5f10136 0x1c010405384fe))) (q (q (w 0x243c02580950c56 0x1c04a8e6f000e 0x12e03988c68043 0x2172035c47d00b1) (w 0x11bc1bf83551d6e 0x13405e810d15b2 0x24a039c427026e 0x37c0208095809e)) (q (w 0x22e430b862f118e 0x97413080008137 0xdcc6068d870516 0x19ac48e89e10d62) (w 0xc3c366892d0686 0x3402c400181f6 0x26437588170157 0x26c47a804b0002)))) (q (q (q (w 0x236c2ae80070562 0x22e407d8021061e 0x12e01983cb109e 0x19ac29a862f118d) (w 0x82204dc30f125a 0xbd46058c0d010a 0x24744f086b106e6 0x21607d830f0cd6)) (q (w 0x21409d80410029 0x3ec46d809b002b 0x26e158884f1172 0x23d4000c0150001) (w 0x157402588930136 0x243c15888db0066 0x8442788b901f6 0x560038911000e))) (q (q (w 0x12e1878de3127d 0x26e4b9862f139e 0x13c48581290275 0x16400686308173) (w 0x25cc187809b0172 0x8400a89550c2e 0x232c000400d800e 0x157448585f11116)) (q (w 0x25cc04d89cf0562 0x840038955001a 0x1c4878033002a 0x362e680588003) (w 0x600380011221 0x242c40b832b1125 0xe2412b80850eea 0x29f402c833b0686))))) (q (q (q (q (w 0xac446d88b9056e 0x19aa00ac965061e 0x1b3449686091752 0x24f431a4085861e) (w 0x2644a985eb0dde 0x18bc485857b010a 0x17c4458830f0c2e 0xcc412b806a810b)) (q (w 0x222c317890b0af6 0x17c4458804b010a 0xc3c28b8965002a 0x840038043008a) (w 0x1c48880330002 0x132000c007121e 0x148430d401581d2 0x5448840218a46))) (q (q (w 0x560008033000e 0x252c445809500e5 0x5448884270fb2 0x243c0008033000e) (w 0x39cc2704001800e 0x247450f86f7093a 0x25f200ac4b70cd6 0x2442000c0070002)) (q (w 0x60008005000e 0x353a003c0051221 0x146c5fb40338386 0x11604784fc8087) (w 0x111c27e84070859 0x11c405284ab0962 0x109c57c809903ee 0x6bc2a289828097)))) (q (q (q (w 0x13611c8c7d07e2 0x2172039c47b06bd 0x2161b6839d077e 0x1cf412c80491131) (w 0x2560ff8058811f 0x16204dc1c100b1 0x90c02c40a5931e 0x32e0df80588173)) (q (w 0x162031c06300b1 0x289c02c40df9532 0x3b6403805881c7 0x162077cb0300b1) (w 0x259c02c40f39616 0x3e6120805881ef 0x16207dcce500b1 0x343c02c40d781ae))) (q (q (w 0x3fe4c9805881fb 0x162086c5bf00b1 0x10bc02c411795b6 0x48e1e280588243) (w 0x162092c2310e6d 0x245c02c41278402 0x4be28e80588253 0x16209ac1b300b1)) (q (w 0x91402c413983de 0x51617e80588283 0x1620a4c76500b1 0x8c42b0415199a2) (w 0x56624f805882af 0x1620adc1df00b1 0x30402c415d89d6 0x57e29e80588183)))))) (q (q (q (q (q (w 0x1620b0c1b500b1 0x175c02c400b8016 0x396072805882c7 0x30a013c02700b1) (w 0x1df44f94059800a 0x2f4c04d8683024e 0x21343e0883c82db 0x5d60eb81ac82df)) (q (w 0x39fa033c19300cd 0x4046417984b2 0x62e0008a38811b 0xe0c0068139022d) (w 0x62c00d800d816e 0x432f4117811a 0x3d405b81968273 0x18e08b813900c6))) (q (q (w 0x52a0c6c08d0035 0x1f0a0c9c683016e 0x6c0cac08d0002 0x146c0894199811a) (w 0x45c0cc80cb00c6 0x1ac0068d0a80c7 0x45c0cc80630002 0x7745038110801b)) (q (w 0xacc4884063816e 0x1ae487818b016e 0x2d6c1ef8d311229 0x1ec43cb41138fb6) (w 0x1f4419983f5128a 0x28041b281f70226 0x44e3e187df0bde 0x18ac3f08c6f1d45)))) (q (q (q (w 0x1f0c2f78a0100ba 0x1f143e381130fbe 0x234006800100d6 0x1ac006811319f6) (w 0x3600087c7011a 0x3402ec0051401 0x11244c3400d8002 0x1aa089c06b01ea)) (q (w 0x1a6403541178262 0x44e0898117001a 0x31ca08bc18d0019 0x9aa098cb8b0b66) (w 0x18e45c5836900be 0x44c08b8b59016e 0x1c0a02fc06b001a 0x4c402f40d581aa))) (q (q (w 0x36006806b022e 0x137a02fc29909f9 0xa60ca80010052 0x6aa035c0010f8d) (w 0x1f6c3e887cb07ce 0xf9c0d580288227 0x43e587db0fa2 0x28e2014c00d00d6)) (q (w 0x1f7c2f980c30286 0x28f44198e4680d7 0x1c0c37e80411272 0x10dc0358d191322) (w 0x28e41c187c70a0e 0xf9c3ef85f30186 0x6543e587db0fa2 0x400681390052))))) (q (q (q (q (w 0x408987c68053 0x6c014c00d0052 0xa434c806b811a 0x138c41e41138bee) (w 0x136c53d4117801a 0x3441e8db3022e 0x24e34180928263 0x2b0c175820501f1)) (q (w 0x4e6065814081f3 0xa4089809300d5 0x65634181968283 0xa20a0c1411221) (w 0x50403580870272 0x2dc0ca406b8226 0xb3c3e0888a8273 0x109c3c48ab108e2))) (q (q (w 0x5ec08841418176 0xa840208e611332 0x222c1f38b5b11d2 0x243c4be82570282) (w 0x3403580290226 0x141c42c41419222 0x5e43b08a070152 0x2f5468c87030d2e)) (q (w 0x207405d823f10c2 0x34046883910aa 0x65e689828482f3 0x10aa0cfc00d011a) (w 0x5ec09884db0352 0x224c08b8b5b1146 0x8fc12b800d107a 0x1ac0bc819f0176)))) (q (q (q (w 0x45e0a081130052 0x8d400b81cb0635 0x9434389230e3a 0x213c3fc86031c12) (w 0x8fc08b83e716b6 0x5e412b819f0176 0x1ac0898029011a 0x5e22881410a5a)) (q (w 0x281c53a8c411de9 0x5c70040a98152 0x21540548838822f 0x2a6046881d001a) (w 0x5e6035819f022d 0x1d7a0cfc00d1101 0x104024814b02fe 0x24a4562870300fe))) (q (q (w 0x34427883f02de 0xf9c01482570186 0x5c08b8179033e 0x3a4754416f80d6) (w 0x1040a5814d1432 0x248c351898b1152 0x1fe470488ef004a 0x1cc2012c2570be6)) (q (w 0x44c0b780250a2a 0x67c01480c30a5a 0x50400b811702f2 0x16dc4ab402580d6) (w 0x15e403481e903e2 0x19c59f82910616 0x24e434b8a3d1b0e 0x24a438186fd0a3e))))))))) (q (q (q (q (q (q (q (q (w 0x34043e08d190b22 0x67c1f38025015a 0x44c014808d02f2 0x5c06181410a5a) (w 0x5e035811704ae 0x20c4089809312e9 0x96014808d002e 0x242a033c0bb0329)) (q (w 0x16c477a4069802e 0x1edc0bd88a314ea 0x23b470583950012 0x2ec283823f116a) (w 0x2134431808d1062 0x1a44ba800d111e 0x9401480170226 0x155a00bc9350013))) (q (q (w 0x55c0bd87af01b6 0x141c11f88c103e2 0x1a8446182570176 0x210c42d801700d6) (w 0x44c004808d104e 0xeca004c00d0052 0x5e12b8c0d0e26 0x6bc3518eb90589)) (q (w 0x66c4ac86b1059e 0x960f882571b0e 0x2ed422e829d01f1 0x109c05d82471562) (w 0x24488808d005e 0x64a014c18b0bee 0x4440a8406982fa 0x24487891100d2)))) (q (q (q (w 0x1672014c0290316 0x145c11e406b8306 0x2ec3c4845d0912 0x5f45e240db884e) (w 0x8dc2a1896481f3 0x253449183331316 0xb3c2e583390d62 0x39640208709176a)) (q (w 0x25cc004817d039e 0x243c2fb89110176 0xa448582570316 0x23c3ba411192fa) (w 0x2afc4e4408f8be2 0x1db4735804905e6 0x1ac449186a3011e 0x189c08887351b0e))) (q (q (w 0x25cc05d80db04ae 0x2444445897d1216 0xa400680090bee 0x3fa014c90f0316) (w 0xcf2047c009016e 0x1f6014800900fa 0x12403f86db079d 0x3441e875f07d6)) (q (w 0x2f406240db84ae 0x28043e185ef1a1a 0x4004808d0fbe 0x5b438340c58052) (w 0xd1207fc0c50052 0x26ac4f785f307d6 0x2ec061888113fe 0x3fc043862d032a))))) (q (q (q (q (w 0x340c6821b011e 0x21e06280290012 0x21c418806712e9 0x19e014808d018a) (w 0x1f3c00b862d0fc1 0x1f2c2f785071ac2 0x1f0c3ed87c50f8e 0x3404687df1402)) (q (w 0x19c00080290012 0x35cc0788a7a802f 0xbc009830d104a 0x3d44c382570f42) (w 0x23440e881b0006 0xcf40548860810f 0x30c1f5850710b2 0x219c03585f30ec2))) (q (q (w 0x21c006885509ca 0x240148067002e 0x36d4730804c811f 0x248c50d8a3d00d6) (w 0x23f460686b10d6e 0x343e68257010e 0x13631685ef109e 0x212c1ca862701b5)) (q (w 0x141c05d8841067a 0x21c006883d13fe 0x13403e80868153 0xa40338017011e) (w 0x1ac043407d8012 0x240148067002e 0x1a8c0d78d9a80d7 0x3c402486b11392)))) (q (q (q (w 0x1dbc459830d18a2 0x6444ac40c58f6a 0x960f88257004a 0x1d5c3d683eb02a9) (w 0x4c40628025061a 0x14fa012c257011a 0x162467882cd0b96 0x39644a68011001e)) (q (w 0x2ec012817d039e 0xa429680090a0e 0x23bc01a867e804b 0x22044d585f307d6) (w 0x1f403580250186 0x21c047804d0152 0x19c0148009001a 0xc3c01f4025802e))) (q (q (w 0x29d42d88e0b14de 0x25d42838627067a 0x20c4431884d1c82 0x2340338017004a) (w 0x260148009001a 0x1d844308e3710d1 0x5e006883910aa 0x96000805d0011)) (q (w 0x22014c0070011 0x53c2ce40358122 0x234004806f004a 0x1362f9806c807f) (w 0x19e01f800900b2 0x1a476980ad0329 0x25bc47740698436 0x26ac44089ff13de)))))) (q (q (q (q (q (w 0x44206862d0be6 0x1d6c02086990386 0x3402c8005029e 0xa4033806914ea) (w 0x24046806f004a 0x3e419e406b807e 0x1b4316801680db 0x5e004878302ca)) (q (w 0x17cc4d581710f31 0x1a40358035002e 0x94014803f00ce 0x240378059000a) (w 0x240028975011a 0x4418988648013 0x339c64e840b1846 0xb4058801f128e))) (q (q (w 0x1f0c3ef80090316 0x1ea00bc001011a 0x16240e1896b030e 0x2804317801f980e) (w 0x1f0c00480170316 0x280200bc001011a 0x6140c4818b003e 0x404687c3002e)) (q (w 0x342c2ca812c802f 0x1f0c05a840f004e 0x43ef8865011a 0x18ac3f0401f8316) (w 0x1f1c3e28c0b004b 0x170c66a40278012 0x1ae44e0802999f6 0x2400f8689004e)))) (q (q (q (w 0x1d6400687cb0f8e 0x92013c001002e 0x35840f88c3b061e 0x1f143ef80090bde) (w 0x9c00687cb0316 0x400b87590f8e 0x960328008802f 0x2401280290eb1)) (q (w 0x27040c5800d0f96 0x7c34487210d72 0x5c3ce87c50f8e 0x10ac73d401f8002) (w 0x19042d0402581d2 0xcd430782db09fa 0x9444e086b1163e 0x29ec35486a3049e))) (q (q (w 0x18bc3e8802505ea 0x28046b080b503e2 0x1f0c3ef80090bde 0x1f2c3e987bf011a) (w 0x1f1c3ce830d001a 0x39ea012c0010f8a 0x35840f882f50a0e 0x1ac42f78a010d46)) (q (w 0x62c01286890e42 0x5c3ce830d003e 0x1f1404687c30fbe 0x402e80010f8e) (w 0x5e01580508003 0x200fc62b0011 0x962fb80f50d32 0x9e000814f1789))))) (q (q (q (q (w 0xa60a7859d064d 0x244401ac0bb0855 0x4012890f020e 0x2acc074811e807f) (w 0x2ec21380351562 0x25f44b989110e6a 0x44878025007e 0xfe0318000806b)) (q (w 0x14600080250125 0x17c44758ea51161 0x23f436088b880bb 0x222c00f805d0eea) (w 0x5dc4b9897d001a 0x401a891100a2 0xf8c14f4063921e 0x114c27f84e10102))) (q (q (w 0x1bbc4e081190cee 0x22e407389530cca 0x17446d88fd0f76 0x18c39a801f1486) (w 0x25cc48880bb126a 0x3401a888b12fa 0x18bc000890f004a 0x9540aa401f8012)) (q (w 0x17609c8000806b 0xfa4068841904dd 0x1dd404c85b5053a 0x65407280fb05d6) (w 0x940ae80650146 0x18e0008009003e 0x1dd461d80971c11 0x14c46838063140e)))) (q (q (q (w 0x3444086a1020e 0x30c2f98867061e 0x18ac28389ef13fe 0x664004801f004a) (w 0x3545de40638002 0x26ac63f8d071912 0x38a404f8e091876 0xc3c031805d13f2)) (q (w 0x27fc2f988db10ce 0x30c350888113de 0x18ac006808d0a0e 0x664004801f004a) (w 0xfa4219405d8002 0x27bc4b489ff1356 0x86c16786a11102 0x18ac006815d00a2))) (q (q (w 0xfc004801f004a 0x2182028c19900ba 0x30c1ca80bb047e 0x31042f984b7038a) (w 0x216c42c88690ec2 0x18ac006885510ce 0x4004801f004a 0x1440cc805d007e)) (q (w 0x19605d823e80c7 0x26ac35086c113fd 0x3444089ef12d2 0x2254187812a80cf) (w 0x1a6006883d1126 0x1d7c1ca84b71e1d 0x1ae420884b10a2 0x23c43bb8d1f0069))))))) (q (q (q (q (q (q (w 0x3ccc62b40359176 0x1b043ba406d924a 0xc3c03683931172 0x34034806b006a) (w 0x1dac79388c0806b 0xd442188851192 0x144031806700ca 0x94315800d007e)) (q (w 0x40cc8009003e 0x36004862f00ba 0x31fc0b3401f804e 0x34000801f0202) (w 0x132000c0090c5e 0x1bc0008059007e 0x24317800d011a 0x18c2004c2ed0003))) (q (q (w 0x1de409a82830b7a 0x404a890f0bee 0x7e1408000801b 0x2012c31d0001) (w 0x254000402783fa 0xfe0848000806b 0x2026c10b0001 0xbfc0004051820a)) (q (w 0x18e181800080bb 0x2033c3010001 0xa0c0004069860a 0x8e011800080d7) (w 0x2036c2f90001 0xbec000406f8642 0x1f6322800080f7 0x2040c6d30001)))) (q (q (q (w 0x3dc000408781da 0x23e54b8000811b 0x2049ca610001 0x1d0c00040959966) (w 0x27e2098000812f 0x2051c7790001 0x1e0400040a98ef6 0x3462128000818b)) (q (w 0x206ac7870001 0x8bc00040db8f26 0x39e401800081cb 0x2045c08b0001) (w 0x49400040ed8246 0x3de453800081e3 0x207cc1290001 0x236400040fb89ae))) (q (q (w 0x26004811a81ff 0x2080c1030001 0x32f40004103863e 0x41e23b8000820b) (w 0x2084c6610001 0xa3c000410b9046 0x44e32780008223 0x208bc1b90001)) (q (w 0x5140004119843e 0x47e21e80008237 0x2091c2190001 0x564000412584ea) (w 0x4ae2f280008253 0x2096c15b0001 0x30400041318762 0x3ae07580008183))))) (q (q (q (q (w 0x2038c0710001 0x14bc0004135870e 0x50610b80008273 0x6b2000c9b90001) (w 0x23f2047c08f01be 0x244206fc8ef1dca 0x145c2fb806b09a6 0x162a006c00d121e)) (q (w 0xe0c16141458206 0x5141968095024a 0x3cc791809f00ba 0x17601a812101f6) (w 0x145c2fb862b01cd 0x36006890f00ba 0x37c44980d311dd 0x3dc038810e80bb))) (q (q (w 0x3401a85f7012b 0x1ba408f40d3921e 0x34c28b85f700d6 0x2442006c90f001a) (w 0x6b2006c00d0182 0x23a037c02500de 0x2e0c410408f8256 0xc41787a1106e)) (q (w 0xfc00e40d3904a 0x243c055800c81bf 0x36316800c8157 0x243c00685f701cd) (w 0x4b2006c0ab0a2e 0xc8c00640ab8bde 0x345c25c8a6481f7 0x284c77d89f11262)))) (q (q (q (w 0x171c20c850d130e 0x4312838d0b9e 0x3d403380f90c62 0x1cca000c1e901f6) (w 0xb4425d85e30ff2 0x84550861b0bea 0x1d1c19a833701a6 0x1c643a989390dde)) (q (w 0x345c1ca85670e36 0x3bec4f889310af6 0x261c5078e171a3a 0x3e44e880010c5a) (w 0x3ec07a8067060e 0x6034805b03d2 0xd341b581d501ad 0x1b407a80ed130e))) (q (q (w 0x2e2010c001001a 0x18c11180698136 0x75205cc00d0042 0x6b404780ef0022) (w 0x3d4000801f0172 0x32000c021001a 0x38a00fc00102be 0x261a010c1610022)) (q (w 0x3d401a801f1262 0xf41e482bc811f 0x58c2a985ad0b66 0x173c211809b024e) (w 0x8c0068025055a 0x9401081ac804b 0x8c000800d00ae 0xd41d580f500ce)))))) (q (q (q (q (q (w 0x7e00f808f130e 0x34036802101d9 0x7e00080f5003e 0x7c095812f00d1) (w 0x3ea000c00d0002 0x33ba00fc00d02be 0x1b0c3ec812701fa 0x8607a800d130e)) (q (w 0x1c8c02088330b55 0x34dc1ca87530e8a 0x3bec4f88d1707ce 0x15144e88a0f1426) (w 0x26c01b81270a1a 0x40f480e90282 0x34316801f006a 0x7e4c3802101ea))) (q (q (w 0x93409d8041010d 0x15ec38d8a530ce6 0x274468e8efb1a4a 0xdc093850d0a8a) (w 0x3a40a0803503d2 0x7c07a800d0002 0x16d4043401f930e 0x261c0a487d9024e)) (q (w 0x8600680f5003e 0x345c50980150275 0x35c02089d11a3a 0x52409385b5010e) (w 0x18ac317800101d2 0x6010800d003e 0x261a00ac4b70ba5 0x292000c05b0002)))) (q (q (q (w 0x25344c3401f8b6a 0x227c00885410efa 0x34000809b01e6 0x227c008801e8043) (w 0x84006809b01e6 0x2ac04640018002 0x4065810d0a36 0x4440054021801a)) (q (w 0x9606580a90126 0xe3418c8b9f1401 0x18a401f80df0272 0xd241a5859f0852) (w 0xa74154855b0946 0x44c00581170a82 0x94074807b0222 0x4a404c82cf0dd2))) (q (q (w 0x1454035807d0152 0x32c10d810d0042 0x1c1a005c00d0002 0x146c58e809f0dd2) (w 0x400580350046 0x2ac7774021801a 0x8600680010042 0x1f4089801f01ad)) (q (w 0x4065800b0042 0x3041294001801a 0x6000811b0002 0x382005c4630475) (w 0xa1c019400d80ea 0x3d40e180bd180e 0x1fa00fc5f70e0e 0x14a2010c673185e))))) (q (q (q (q (w 0x5c127825100c2 0x9635886f70047 0xd040d881f30475 0x6c400540338d0e) (w 0x2e12882af0d02 0x24e400582d9031d 0x94401980170e06 0x247409d8a790106)) (q (w 0x94491804f004a 0x5e1f185a68017 0xabc25086810061 0xc66f282510a9e) (w 0x1eec14a82e315d1 0x42c69980e51c52 0x36d43cc802d016a 0x93c12a8251004a))) (q (q (w 0x1fe427287070562 0x18ac2f788fd11b6 0x2474358866b0e92 0xc5c0e48076805b) (w 0xce419b82390522 0x1a4c35886f7005a 0x1394158866f123a 0x17bc47e88db0ff2)) (q (w 0x20c018402d8c56 0x38a408e80ce8063 0x14e40844033918e 0xb3c23680d10596) (w 0xc543fe8a5b08e2 0x176c24340358bba 0x13f41b183e30c32 0x2704012802b09fe)))) (q (q (q (w 0x1a4434a89230e92 0x9442a780310dce 0x50c27e4031849e 0xd401880210e06) (w 0x4ec04c80e90066 0xac42ae802d14f2 0x4027852d0b46 0x1fe427287070bf2)) (q (w 0x17bc47e88c711b6 0x11c400a40218c56 0xe546c181fb1436 0x840214015809e) (w 0x18bc07a801f0e0e 0x235c2fb87cd003e 0x231c00681a4803f 0x7c2f781150e0e))) (q (q (w 0x146c06e400d81ea 0x362fb801f001a 0x231c45c84e111f9 0x6942d98ad68043) (w 0x31c1b48b8b0246 0x17dc00f800d01ea 0xea006c09111ae 0x2dc02685f706d6)) (q (w 0xb607a801f8e0e 0x25ac15e83bb0bed 0x334c4a6842101b2 0x26640a38d53001e) (w 0x1c1c07a800d0176 0x4401d87068063 0x3401880b7029a 0x80c031403181ea)))))))) (q (q (q (q (q (w 0x3400f80308067 0x3204199401f81ea 0x53400f894d0076 0x5340088707001a) (w 0x4600680f5016e 0x18b45618bff0065 0x3c0758d5f059a 0x4438380b7029a)) (q (w 0x7c006800101ea 0x6040578146801f 0xb400f800d001e 0x4c487400d801a) (w 0x1852007c987001a 0x46006862b0a2a 0x4e3e885c30f81 0x14140f480e901ed))) (q (q (w 0x404009804f027e 0x7e0008257001a 0x7c016c2cf0101 0x1ee44be890b001a) (w 0x2640748106803f 0x4040008a790276 0x404000804f001a 0x18b400f4031801a)) (q (w 0x7e007862b0022 0x21543c1816b0449 0x8c41b403390b6 0x8e41488270efe) (w 0x31ec70c88cb0049 0x379401185ff191e 0x247434986b10dee 0x13c51a8a790cde)))) (q (q (q (w 0xc57487a08047 0x2e943584035906e 0x145407340378f42 0x3c4be803b801a) (w 0x34040403d803e 0x6bc0d1807c8083 0xc1c05181e90476 0x1ac402082cf066a)) (q (w 0xc4337891d0d26 0x40068101009e 0xec51c40438076 0x1ee401e804300af) (w 0x2442021c01f001e 0x104167891b0282 0x4018891d0d62 0xec01e8057001a))) (q (q (w 0x3c021862f003e 0x7c007803b000e 0x11c43298858800f 0xf942808ccf06aa) (w 0x284a00fc00d0002 0x5040008495032e 0x261c31589f1001a 0x269201eca0f0f72)) (q (w 0x1e643fc8025123a 0x13c2fa855511b6 0x12144e384e08087 0xbc41a800b104a) (w 0x10c3f288290efe 0x79c5098efb1a3a 0x27c42968001001a 0xf450787b9000e))))) (q (q (q (w 0xb740f680608087 0x247451a85130dee 0x1dfc413813d0016 0x1f944148b4f1042) (w 0x2844df85510c02 0x14b401e80430186 0x283c3dc8001000e 0xb4c04e80228017)) (q (w 0x14cc0128d8c8047 0x9653c88a1123a 0xd5423880cd08dd 0x9404c801503f6) (w 0x20b478184b7072a 0x8c3f28829005e 0x238c6478c7b1c32 0x31e40068001009e))) (q (q (w 0x283c3dc8007007a 0x27440058c830016 0x50200ac62d0017 0x3400084950c5e) (w 0x20946d587a08047 0x20bc41b802f0006 0x34000804f0046 0x1c00a8a0f13e2)) (w 0x274402d89870016 0x17 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,123707273224246),(2,1761313),(3,15771877528),(4,711637466708893728),(5,113261912768664),(6,115),(7,1925302),(8,139103993389239),(9,37221588879062948417271626608440246302),(11,19940448417921372654668027041166229528),(12,8523409192380924551282),(13,12215115830),(14,86871888511009),(15,479173072254488390067044354262291882172430),(16,106394770294026688340361248),(19,15772000427),(20,1008906932516487201),(21,12987070831176561827872),(22,12281856057),(24,157242443956255),(25,594278926303624104530109915167),(26,792357795771133621612812091424),(27,794812517101953753096770732063),(29,138554237575351),(31,14698127515),(32,1507511),(34,2157847266779427635053957648475205918920811515869479034894),(35,15033679905),(37,571994494771501847447356047391),(38,14698143899),(40,10671595675),(41,824258247879999602),(44,704545),(45,1490977),(46,896344759403309165137561002026),(47,4237620726065064683823065261805323755931107360),(50,8671010164367194054770),(53,12282388594),(55,12684951709),(56,100616723734642),(57,596758131408097923638817374322),(60,120408738046066),(62,100616455241842),(64,12349530226),(66,8523382168583600185458),(68,120408737988662),(69,127008022913138),(74,981885335490510962),(75,1135031363327942770),(84,101167352037490),(97,1753174),(98,9298212956629770772594),(100,4462667441652123926058495919726737),(102,63774416067403188022100000),(106,1058449278807416946),(109,139103388999794),(115,138553633202290),(117,123705729720470),(120,128654807089199),(127,103366375194738),(128,12281856078),(129,139103456174248),(130,139103993348269),(131,100615649935474),(136,12282093682),(137,13356163186),(140,100616924930162),(143,1017933376915955826),(152,1139539910623338610),(154,1139511322582794408),(156,138550747037810),(160,131955824672880),(169,1040449725315358735),(180,871582331471207838678326116464),(181,1080977166776803392),(185,1072086299564918101250582765585),(186,101716906573991),(206,1302583),(214,12081004712),(221,1058472919314014322),(243,12215058489),(251,127008090284239),(253,534855082268526168386226962446),(264,3166841946426044148029137236295895989476368410),(282,11142342363015744405542),(301,8892371096552592826482),(307,1040455223410811022),(334,115461137539186),(337,1040449725315358862),(363,542281209391555010140188172302),(372,119311441690777),(379,968391028141899890),(425,1069686582993754852333218693134),(454,1277980),(457,37783396411922745173442592),(516,8301854571868054609943),(520,132505379938449),(522,86871620124705),(529,118211795902578),(531,120410953375858),(533,986406526230118514),(545,76472896852210410891444338),(548,1058472920455176306),(562,1085484072322023622),(586,34155069282441135797829663),(597,990912328974418034),(624,12987070831177367224352),(627,37782879903088132489469969),(637,127008090284185),(650,129208120270962),(651,15705358563),(677,19647073926784454924361742),(682,23878683261842879380979743),(706,70730241089731879131857010),(707,1032495794575179479632694444058),(727,55916988589755603762937888),(755,2535548817784198423395765091368994),(787,1013428125940572305),(796,128658095661223),(817,3416349),(825,3547423),(834,43221496380180544797007894),(839,34154552733070276633559054),(841,3481903),(848,15034138720),(875,3481935),(879,972895730301067417),(900,100617260548239),(906,2973999),(918,1135031363327901810),(932,3416445),(935,8855270421928506237040),(941,824246703410585742),(967,1049459124130234482),(988,123155906756641),(990,1008892086827352125),(992,279803768576604373966018437152),(1004,120410952818802),(1017,792352958149339777467081490464),(1036,1032495794575179479080858001434),(1152,104580717454792650750689306),(1153,12215115806),(1159,1884342),(1160,1884374),(1165,11806425149669892284448),(1166,3383583),(1169,3383599),(1173,1491103),(1204,14631485530),(1205,123159866613912),(1210,16107880560),(1214,1884224),(1219,1753270),(1227,7932924208287813410846),(1232,8634058129426230091926),(1235,8634058125577939419334),(1237,14362476560),(1238,14508844000472858901004302),(1248,3514721),(1256,12215107614),(1266,8855364983771751915550),(1272,13825917006),(1280,14362591262),(1283,100615985537169),(1287,1491008),(1289,15033876576),(1295,3416411),(1304,127005875232825),(1306,19647110820264355939139598),(1308,15436333086),(1313,1135030266030686301),(1338,131951059410991),(1340,10551893420373096783894),(1396,11806479192865420607517),(1404,1040449725517127830),(1427,12282306713),(1431,4612122915974116999197),(1447,7600878300365559554063),(1453,36574175444396339576037408),(1475,70730683825120790760251596),(1478,118761685827751),(1563,1288114707726852110),(1565,23878683284360327426474001),(1601,15436791990),(1604,12987070831177165439005),(1628,121510666354899),(1631,792357796324418850233786949664),(1638,279803768724178326555694850080),(1649,12987016787981905813536),(1667,123159664853081),(1673,8855364996965891448886),(1675,14631223386),(1678,16912924796),(1692,968375087236792473),(1696,124806650757288),(1735,2398328957001978265617),(1744,12215091228),(1778,166029410197518),(1791,14362288192),(1792,1753152),(1795,32342344752912628957028366),(1803,16107618416),(1812,1134992876058189917),(1815,264946977058585738679398121486),(1841,15436218384),(1917,15704965226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x13c00f862b02d5 0x1b5c00681010002 0xc448e86f70cde 0x215c3158032802b) (w 0x442d8861002a 0x7e3dc800b000e 0x8e416781af0151 0x3400082571236)) (q (w 0x3431581408047 0x943158974804b 0x1ac400f8023004b 0x13c337891d0d26) (w 0x2c08080010062 0x1f6a00fc7b9001a 0x44cb80130c56 0x34005810100d6))) (q (q (w 0x280400f87c70f72 0x340454013803e 0x145c3968040803f 0x1ac003801f803e) (w 0xbe005800d0026 0xe344b4803f01e1 0x341c3508c8909c2 0xc448e86f7005e)) (q (w 0x1ee40358001000e 0x3400580130272 0x4e0458a38800f 0x2c0038a01001a) (w 0x34045897c800f 0x1ac4011402f8016 0x13c337891d0d26 0x3408080010062)))) (q (q (q (w 0x50401780130047 0x2c00680050c5e 0xbe7008013800e 0xce011862f12e9) (w 0xcc02c85f30829 0xbc0058013000e 0x41a003c0131402 0x2e006804d016e)) (q (w 0x283c003806512f9 0x4e4338dff001a 0x6dc31c84430e59 0x1ac05d807d058e) (w 0x1c43380131bfe 0x1a009c00d141e 0x6e003801b033a 0xbe00d800b000d))) (q (q (w 0x4d449181e90469 0x246c0d781b70d62 0x2ec4cb814100fa 0x4c403581370002) (w 0x32e43144033801a 0x40c154829d0ad6 0xb1c0db82eb026a 0xcc08f80b700fa)) (q (w 0x1ac00980070262 0xce017800d0036 0xb1c31c81d70885 0x1ac00380bb00fa) (w 0x1a8201ec00d0036 0xb468389750f82 0x4c0008033007a 0xce006801b0202))))) (q (q (q (q (w 0x1ebc45587bd1031 0x290c3598ccd007b 0x3a402882cf0672 0x50408382c704ae) (w 0x40403580010176 0xf2021c00d0272 0x1ae44e0816919c6 0xb3c5218cbf0d66)) (q (w 0x41c16380e900a2 0x4e4080806b0002 0xbc0198043001a 0x2dc00380130036) (w 0x1c014801b000e 0x161c45540338036 0xc6423886b3165e 0x290c1c68b8d15d2))) (q (q (w 0x41c07480510226 0x4dc05d899700fa 0x2c006813900d6 0x1cb201ec03b1222) (w 0x2ec03e82c70c72 0x1a82021c00d00d6 0x4e41c68a31165e 0x10c006811f0a2e)) (q (w 0xc1c61d89aa809b 0x1c450380ff03d2 0xbc683804d00a2 0x4c003803d0086) (w 0xcc31580010202 0x1c014800d0036 0xbe31680298036 0xb3c34780491cc5)))) (q (q (q (w 0x1f41638627035e 0x1ac00080bb0282 0x1d9a019c00d0202 0x8e4024876d0bfa) (w 0x60c3588a751246 0x6bc167814b197e 0x1f407582c70e12 0x1ac01d8033016e)) (q (w 0xce00680010202 0x47c05b863900f9 0xbc01980430016 0x6c0098007001a) (w 0x18bc014400b8052 0x2dc088814a8027 0x4c005814f001a 0x243a003c0070036))) (q (q (w 0x341e581010892 0xda40dd400b800e 0x145406d8105035a 0x2c6414013801a) (w 0x4c00683cb0202 0x404507400b800e 0x1f641ed40138796 0x270428083df134e)) (q (w 0x4c48d8a130d72 0xd94000814112d6 0x4040f381f708e2 0x6e00680070796) (w 0x404487800b0c5a 0x18ac00680070796 0x1c1e58101130e 0x18b43dc400b801a)))))) (q (q (q (q (q (w 0x4c003400b8016 0x12c4634013801a 0x4044c380790032 0x99a00cc00d0796) (w 0x50400d82570d0a 0x404224801303ce 0x1c000800d0796 0x2e1c317896a8037)) (q (w 0x17d43ba8029880a 0xa43ae402f83ee 0x79c6c7801b005e 0x7dc00084490026) (w 0x341e58101130e 0xda00dc0070032 0x125c20480350006 0x2be44d084190846))) (q (q (w 0x6468b801b0132 0x261c68e844903ee 0xf2c08081e70016 0x2744003800d0026) (w 0x3400383cb0202 0x1c1e58101121e 0xf2c080805b001a 0x240a001c00d000e)) (q (w 0x3400383cb0202 0x1d72001c003026e 0xb940d6400782e6 0x18c40988081164e) (w 0x2442005c003001a 0xb946a0802700e6 0x2040588b2701ce 0x3c005862b0076)))) (q (q (q (w 0x28d2005c003001a 0x25f2009c9ad056a 0x1d3c04040198046 0x20200dc003001a) (w 0x279412b85470b5e 0x1f1c3e887d70fbe 0x4c4008801b0032 0x3400781010796)) (q (w 0x252008c6310002 0xb9404b8d41004e 0x2c001804105ce 0x3c008800d0c56) (w 0x1fcc4be400b8c5a 0x46401380d50456 0xb9c17280971a82 0x24743588041059e))) (q (q (w 0xec00680030062 0x3c005803b1472 0xa007c05b0017 0x14c0ba40118162) (w 0x9c008807d058e 0xc006806b00e2 0x34005801d001e 0x29c21580c28017)) (q (w 0x152c009400f8132 0x125412b89f102a6 0xc50789871c2e 0x15415140118002) (w 0x1d744c380138006 0x20c45ad8d1307e6 0x4440e8827106a 0x6631580118002))))) (q (q (q (q (w 0x17a007cc37001d 0x12ac2dd84b10af2 0x1bdc33587490f1e 0x844574401b923a) (w 0x368471483191912 0x1bdc00d80e9007e 0x19ac48e86630d62 0x1e43fc88db1a3a)) (q (w 0x29e200dc3df049a 0xf841f1801b001e 0x27c42aa804f05ae 0x640008a0f1426) (w 0x3e00684270022 0x3c0fb808505d1 0x2244c38003001a 0x10c400b400f801a))) (q (q (w 0x126c1e780210056 0x247450f86d70dee 0x236c25b866b0cde 0x104406482e8802f) (w 0x29e404c82f703f6 0x1eec3ba80e9002e 0x381c2738e2f049a 0x40278555072a)) (q (w 0x114400180bf001a 0x2be200bc4b70bea 0x11940598391019a 0x7dc1b284710916) (w 0x347425b801713e2 0x283c5098efb1a2e 0x44006800304b6 0x261c0058019001e)))) (q (q (q (w 0xe417484fa802f 0x1d7407481850266 0x2d3c41084e71c5e 0x6e25b80030002) (w 0x138400980070e05 0x96c00d81f708e2 0x209441487e5001a 0xc643d089870002)) (q (w 0x209425b8393060e 0x209c4178835106e 0x640078017103a 0x2744487800b0022) (w 0x17cc00a8856800f 0xf2c42d886710c2 0x92007c00d0202 0x2c003800f0046))) (q (q (w 0x2d42c2807c801f 0x46006806b0006 0xcd412885e70089 0x236c1f1802d0672) (w 0x380406185f306a6 0x19cc00886a10056 0x379448e86f70d62 0x13c018866f0d26)) (q (w 0x4e000800d0202 0x7a004c0090185 0x25a200ac00d00d6 0x4e400980150012) (w 0x34003800b001e 0x28e40458a008013 0x1e00680070012 0xc00682e70189))))))) (q (q (q (w 0x1e02380068013 0x261c001848f09f5 0x25d2007c90f000e 0x4e0078e010046) (w 0x11a401180e91201 0x2d40088141020e 0x19ac50f8013091e 0x2c00380030062)) (q (w 0x3400781010796 0xfc03780fe8023 0x17438a82368027 0x38044ba85f304ae) (w 0x1c400481e90026 0x1402c801d0c5a 0x1c1e5862f0022 0x404000804f0016))) (q (q (w 0x25a000c00d001e 0x18b436f807d0a72 0xc24780b51a72 0x3c500800d00d6) (w 0x451c8001000e 0x2442002c92b0003 0x70c3ad80d90dbe 0x1f416381110226)) (w 0x4002806b015a 0x3001a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h67 h69 h96 h97 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4020,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1070 u69 69) u81 81),Z2045,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u1 Z415 1),Z4103,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1268,Z2240,Z3498⟩,⟨Z639,(R (R Z1496 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3763⟩,⟨Z810,(R u98 Z1828 98),Z2767,Z3924⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4038,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u82 Z1109 82),Z2091,(R u128 Z3214 128)⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,(R u82 Z1322 82),(R (R Z2302 u47 47) u61 61),Z3582⟩,⟨Z702,Z1534,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R u82 Z906 82),Z1886,Z2805,Z3944⟩⟩,⟨⟨⟨Z300,Z4055,Z300,Z300⟩,(R Z1176 u95 95),(R u98 Z2148 98),Z3328⟩,⟨⟨Z568,Z4136,Z568,Z568⟩,Z1381,Z2342,Z3633⟩,⟨Z752,(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R u67 Z962 67),(R u98 Z1943 98),Z2922,Z3963⟩⟩,⟨⟨⟨(R u67 Z345 67),(R Z4074 u96 96),(R u67 Z345 67),(R u67 Z345 67)⟩,Z1200,Z2200,Z3451⟩,⟨⟨Z614,Z4152,Z614,Z614⟩,Z1413,Z2370,Z3706⟩,⟨Z786,(R u67 Z1781 67),Z2710,(R Z3903 u96 96)⟩,⟨(R u82 Z1010 82),Z2013,Z2978,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4025,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u18 Z1077 18),Z2052,(R u59 Z3075 59)⟩,⟨⟨(R u1 Z423 1),Z4107,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,Z2250,Z3521⟩,⟨Z654,Z1501,(R u128 Z2480 128),Z3769⟩,⟨Z818,(R u98 Z1839 98),Z2779,Z3929⟩⟩,⟨⟨⟨Z185,Z4042,Z185,Z185⟩,(R u82 Z1119 82),(R (R Z2112 u73 73) u97 97),(R Z3228 u125 125)⟩,⟨⟨(R Z536 u3 3),Z4123,(R Z536 u3 3),(R Z536 u3 3)⟩,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨Z713,Z1546,(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨(R u82 Z912 82),(R (R Z1903 u69 69) u97 97),(R (R Z2883 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨Z310,Z4059,Z310,Z310⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3339⟩,⟨⟨Z591,Z4140,Z591,Z591⟩,(R Z1391 u123 123),Z2354,Z3641⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1735 98),Z2664,Z3874⟩,⟨(R u18 Z972 18),Z1955,Z2948,Z3967⟩⟩,⟨⟨⟨Z378,(R Z4078 u96 96),Z378,Z378⟩,Z1214,(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨⟨Z618,(R Z4156 u124 124),Z618,Z618⟩,(R (R Z1442 u96 96) u124 124),Z2376,Z3733⟩,⟨Z790,(R u67 Z1791 67),(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨Z1023,Z2020,Z3001,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4029,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u18 Z1088 18),Z2056,Z3085⟩,⟨⟨Z497,Z4111,Z497,Z497⟩,(R u18 Z1299 18),Z2258,Z3538⟩,⟨(R (R Z669 u69 69) u73 73),Z1507,Z2512,Z3800⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z2787,Z3934⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4046,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1129,(R u34 Z2119 34),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩,⟨⟨(R u67 Z546 67),Z4127,(R u67 Z546 67),(R u67 Z546 67)⟩,Z1341,Z2329,Z3614⟩,⟨Z720,Z1623,(R u59 Z2603 59),Z3848⟩,⟨(R Z941 u3 3),(R u34 Z1917 34),(R u128 Z2900 128),Z3954⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4064,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1187,Z2170,Z3412⟩,⟨⟨Z604,Z4144,Z604,Z604⟩,Z1395,Z2361,Z3670⟩,⟨Z778,(R u98 Z1740 98),Z2671,Z3879⟩,⟨(R u18 Z984 18),(R (R Z1983 u47 47) u55 55),(R (R Z2961 u123 123) u125 125),Z3972⟩⟩,⟨⟨⟨Z400,Z4085,Z400,Z400⟩,Z1227,Z2223,Z3465⟩,⟨⟨Z628,Z4161,Z628,Z628⟩,(R (R Z1469 u31 31) u61 61),Z2380,Z3741⟩,⟨Z794,(R u34 Z1802 34),(R (R Z2747 u119 119) u125 125),Z3914⟩,⟨Z1038,Z2029,(R u63 (R u59 Z3023 59) 63),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4033,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u18 Z1095 18),Z2064,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z512,Z4115,Z512,Z512⟩,(R u18 Z1306 18),Z2276,Z3553⟩,⟨Z694,Z1516,(R (R Z2538 u81 81) u97 97),Z3808⟩,⟨(R u18 Z887 18),Z1868,Z2795,(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z288,(R Z4050 u96 96),Z288,Z288⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2132 34),Z3321⟩,⟨⟨(R u67 Z556 67),(R Z4131 u124 124),(R u67 Z556 67),(R u67 Z556 67)⟩,(R u59 Z1356 59),Z2333,Z3618⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2636,Z3856⟩,⟨Z952,(R u98 Z1936 98),(R u128 Z2905 128),Z3958⟩⟩,⟨⟨⟨Z335,(R Z4069 u96 96),Z335,Z335⟩,Z1192,(R u59 Z2186 59),Z3434⟩,⟨⟨Z610,Z4148,Z610,Z610⟩,Z1406,Z2365,Z3686⟩,⟨Z782,Z1777,(R Z2697 u124 124),Z3897⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),Z2966,Z3976⟩⟩,⟨⟨⟨Z404,Z4095,Z404,Z404⟩,Z1242,Z2230,Z3491⟩,⟨⟨Z633,(R Z4165 u124 124),Z633,Z633⟩,Z1478,Z2448,Z3759⟩,⟨Z804,(R u34 Z1812 34),Z2753,Z3918⟩,⟨Z1051,Z2041,(R u63 (R u59 Z3030 59) 63),(R Z4013 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4022,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R (R Z1072 u69 69) u81 81),Z2046,(R u59 Z3042 59)⟩,⟨⟨(R u1 Z417 1),Z4104,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,Z2241,Z3500⟩,⟨Z643,(R (R Z1497 u95 95) u125 125),(R u128 Z2473 128),Z3764⟩,⟨Z812,(R u98 Z1829 98),Z2768,(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4039,(R u67 Z174 67),(R u67 Z174 67)⟩,(R u82 Z1113 82),Z2093,(R u128 Z3215 128)⟩,⟨⟨Z524,Z4120,Z524,Z524⟩,(R u82 Z1323 82),Z2309,Z3589⟩,⟨Z704,Z1535,(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨(R u82 Z907 82),Z1892,Z2859,Z3945⟩⟩,⟨⟨⟨Z302,Z4056,Z302,Z302⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3333⟩,⟨⟨Z587,Z4137,Z587,Z587⟩,(R Z1388 u95 95),Z2343,Z3635⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R u67 Z963 67),(R u98 Z1944 98),(R u59 Z2927 59),Z3964⟩⟩,⟨⟨⟨Z346,(R Z4075 u96 96),Z346,Z346⟩,Z1202,Z2205,Z3452⟩,⟨⟨Z615,Z4153,Z615,Z615⟩,Z1418,Z2371,Z3716⟩,⟨Z787,(R u67 Z1782 67),(R (R Z2721 u55 55) u61 61),Z3904⟩,⟨(R u82 Z1011 82),Z2016,Z2989,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4026,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u18 Z1081 18),Z2053,(R u59 Z3079 59)⟩,⟨⟨(R u1 Z424 1),Z4108,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1290 18),Z2253,Z3524⟩,⟨Z660,Z1502,(R Z2483 u111 111),Z3773⟩,⟨Z821,(R u98 Z1840 98),Z2781,Z3930⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4043,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1120 82),(R (R Z2115 u73 73) u97 97),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u67 Z543 67),Z4124,(R u67 Z543 67),(R u67 Z543 67)⟩,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3596⟩,⟨Z715,(R Z1548 u96 96),(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R u82 Z914 82),(R (R Z1904 u69 69) u97 97),(R (R Z2884 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨Z314,Z4060,Z314,Z314⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3341⟩,⟨⟨Z594,Z4141,Z594,Z594⟩,(R (R Z1392 u95 95) u123 123),Z2356,Z3642⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1736 98),Z2665,Z3875⟩,⟨(R u18 Z974 18),Z1958,Z2958,Z3969⟩⟩,⟨⟨⟨Z379,Z4079,Z379,Z379⟩,Z1215,(R Z2220 u123 123),Z3462⟩,⟨⟨Z620,Z4157,Z620,Z620⟩,(R (R Z1446 u96 96) u124 124),Z2377,Z3735⟩,⟨Z791,(R u67 Z1792 67),Z2733,Z3909⟩,⟨Z1025,Z2021,(R Z3015 u124 124),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4030,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u18 Z1089 18),Z2058,Z3091⟩,⟨⟨Z498,(R Z4112 u124 124),Z498,Z498⟩,(R u18 Z1302 18),Z2262,Z3540⟩,⟨(R (R Z670 u69 69) u73 73),Z1510,Z2513,Z3801⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,Z2788,Z3935⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4047,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1132,(R u34 Z2125 34),Z3317⟩,⟨⟨(R u67 Z547 67),Z4128,(R u67 Z547 67),(R u67 Z547 67)⟩,(R u59 Z1345 59),Z2330,Z3615⟩,⟨Z721,(R (R Z1628 u31 31) u64 64),(R u59 Z2614 59),Z3849⟩,⟨Z948,(R u34 Z1918 34),(R u128 Z2902 128),Z3955⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z4065 u96 96),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1189,(R u59 Z2173 59),Z3424⟩,⟨⟨Z606,Z4145,Z606,Z606⟩,Z1400,Z2362,Z3680⟩,⟨Z779,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679,Z3881⟩,⟨(R u18 Z985 18),(R (R Z1984 u47 47) u55 55),(R Z2962 u123 123),Z3973⟩⟩,⟨⟨⟨Z401,Z4088,Z401,Z401⟩,(R Z1230 u96 96),Z2224,Z3467⟩,⟨⟨Z630,Z4162,Z630,Z630⟩,(R (R Z1470 u31 31) u61 61),Z2381,Z3745⟩,⟨Z795,(R u34 Z1803 34),(R (R Z2748 u119 119) u125 125),Z3915⟩,⟨Z1039,Z2031,(R u63 (R u59 Z3024 59) 63),Z4007⟩⟩⟩,⟨⟨⟨⟨Z159,Z4034,Z159,Z159⟩,(R u82 Z1103 82),Z2065,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z513,Z4116,Z513,Z513⟩,Z1311,(R (R Z2297 u47 47) u61 61),Z3560⟩,⟨Z695,Z1525,(R (R Z2539 u81 81) u97 97),Z3809⟩,⟨(R u18 Z891 18),Z1874,Z2800,Z3939⟩⟩,⟨⟨⟨Z293,Z4051,Z293,Z293⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2135 34),Z3323⟩,⟨⟨Z557,Z4132,Z557,Z557⟩,(R u59 Z1357 59),Z2335,Z3619⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1632 u64 64),(R (R Z2641 u119 119) u123 123),Z3857⟩,⟨(R u67 Z953 67),(R u98 Z1937 98),(R Z2908 u119 119),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z336,(R Z4070 u96 96),Z336,Z336⟩,Z1196,(R u59 Z2190 59),Z3437⟩,⟨⟨Z611,(R Z4149 u124 124),Z611,Z611⟩,Z1407,Z2367,Z3688⟩,⟨Z783,Z1778,(R Z2699 u124 124),Z3900⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),Z2971,Z3977⟩⟩,⟨⟨⟨Z405,Z4097,Z405,Z405⟩,Z1259,Z2233,Z3493⟩,⟨⟨Z634,Z4166,Z634,Z634⟩,Z1481,(R (R Z2456 u47 47) u64 64),Z3760⟩,⟨Z805,(R u34 Z1813 34),Z2755,Z3919⟩,⟨Z1053,Z2042,(R u63 (R u59 Z3031 59) 63),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4023,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R (R Z1074 u69 69) u81 81),Z2047,(R u59 Z3073 59)⟩,⟨⟨(R u1 Z420 1),Z4105,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1282 u73 73) u81 81),Z2242,Z3505⟩,⟨Z647,(R (R Z1499 u95 95) u125 125),(R u128 Z2477 128),Z3765⟩,⟨Z814,(R u98 Z1836 98),Z2776,Z3926⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4040,(R u67 Z176 67),(R u67 Z176 67)⟩,(R u82 Z1114 82),Z2096,(R u128 Z3216 128)⟩,⟨⟨Z525,Z4121,Z525,Z525⟩,(R u82 Z1325 82),Z2311,Z3591⟩,⟨Z705,Z1536,(R u98 (R u82 Z2577 82) 98),Z3827⟩,⟨(R u82 Z909 82),(R (R Z1900 u69 69) u97 97),(R (R Z2880 u55 55) u64 64),(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z308,Z4057,Z308,Z308⟩,(R Z1178 u119 119),(R u98 Z2152 98),Z3335⟩,⟨⟨Z588,Z4138,Z588,Z588⟩,(R (R Z1389 u95 95) u123 123),Z2344,Z3637⟩,⟨(R Z772 u111 111),(R u34 Z1720 34),Z2647,Z3868⟩,⟨Z970,(R u98 Z1948 98),Z2946,Z3965⟩⟩,⟨⟨⟨Z353,(R Z4076 u96 96),Z353,Z353⟩,Z1211,Z2211,Z3456⟩,⟨⟨Z616,Z4154,Z616,Z616⟩,Z1423,Z2374,Z3726⟩,⟨Z788,Z1789,(R (R Z2722 u55 55) u61 61),Z3906⟩,⟨(R u82 Z1012 82),Z2017,Z2997,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4027,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u18 Z1083 18),Z2054,(R u59 Z3080 59)⟩,⟨⟨(R u1 Z426 1),Z4109,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1293 18),Z2254,Z3525⟩,⟨(R (R Z665 u69 69) u73 73),Z1503,Z2488,Z3774⟩,⟨(R Z828 u96 96),(R u98 Z1841 98),Z2782,Z3931⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4044,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1121 82),(R (R Z2116 u73 73) u97 97),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z544,Z4125,Z544,Z544⟩,(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3602⟩,⟨Z718,(R Z1552 u96 96),Z2594,Z3831⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1910 34),(R u128 Z2896 128),Z3951⟩⟩,⟨⟨⟨Z315,Z4061,Z315,Z315⟩,Z1182,(R u98 Z2161 98),Z3351⟩,⟨⟨Z598,Z4142,Z598,Z598⟩,(R (R Z1393 u95 95) u123 123),Z2357,Z3644⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1737 98),Z2666,Z3877⟩,⟨(R u18 Z981 18),(R (R Z1979 u47 47) u55 55),(R (R Z2959 u123 123) u125 125),Z3970⟩⟩,⟨⟨⟨Z386,Z4081,Z386,Z386⟩,Z1218,(R (R Z2221 u111 111) u123 123),Z3463⟩,⟨⟨Z621,Z4158,Z621,Z621⟩,Z1447,Z2378,Z3738⟩,⟨Z792,Z1799,Z2736,Z3912⟩,⟨Z1027,Z2025,(R Z3017 u124 124),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4031,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u18 Z1093 18),Z2059,(R Z3097 u64 64)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4113,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u18 Z1303 18),Z2267,Z3542⟩,⟨Z671,Z1513,Z2525,Z3803⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z2789,Z3936⟩⟩,⟨⟨⟨Z261,(R Z4048 u124 124),Z261,Z261⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3318⟩,⟨⟨Z548,Z4129,Z548,Z548⟩,(R u59 Z1350 59),Z2331,Z3616⟩,⟨Z723,(R (R Z1629 u31 31) u64 64),Z2623,Z3854⟩,⟨Z950,(R u34 Z1922 34),(R u128 Z2903 128),Z3956⟩⟩,⟨⟨⟨(R u67 Z333 67),(R Z4067 u96 96),(R u67 Z333 67),(R u67 Z333 67)⟩,Z1190,(R u59 Z2178 59),Z3427⟩,⟨⟨Z607,Z4146,Z607,Z607⟩,Z1401,Z2363,Z3682⟩,⟨Z780,Z1746,Z2680,Z3895⟩,⟨(R u82 Z997 82),Z1985,(R (R Z2964 u123 123) u125 125),Z3974⟩⟩,⟨⟨⟨Z402,Z4091,Z402,Z402⟩,(R Z1234 u96 96),Z2228,Z3488⟩,⟨⟨Z631,(R Z4163 u124 124),Z631,Z631⟩,(R (R Z1471 u31 31) u61 61),Z2435,Z3756⟩,⟨Z796,(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),(R Z3916 u124 124)⟩,⟨Z1043,Z2039,(R u63 (R u59 Z3025 59) 63),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z4035 u96 96),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u82 Z1107 82),Z2077,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z518,Z4117,Z518,Z518⟩,(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3561⟩,⟨Z700,Z1532,(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨(R u18 Z894 18),Z1880,Z2801,Z3940⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4053,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1156,(R u34 Z2137 34),Z3325⟩,⟨⟨(R u67 Z558 67),Z4134,(R u67 Z558 67),(R u67 Z558 67)⟩,(R u59 Z1361 59),Z2339,Z3620⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨(R u67 Z960 67),(R u98 Z1938 98),Z2912,Z3960⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z4072 u96 96),(R u67 Z343 67),(R u67 Z343 67)⟩,Z1197,(R Z2192 u47 47),Z3439⟩,⟨⟨Z612,(R Z4150 u124 124),Z612,Z612⟩,Z1411,Z2368,Z3697⟩,⟨Z784,(R u67 Z1779 67),Z2700,Z3901⟩,⟨(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),Z2972,Z3978⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z4099 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1262,Z2235,Z3495⟩,⟨⟨Z637,(R Z4167 u124 124),Z637,Z637⟩,Z1490,(R (R Z2458 u47 47) u64 64),Z3761⟩,⟨Z807,(R u98 Z1826 98),Z2756,Z3922⟩,⟨Z1058,Z2043,(R u63 (R u59 Z3035 59) 63),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4024,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1076,Z2051,(R u59 Z3074 59)⟩,⟨⟨(R u1 Z421 1),Z4106,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1286 u73 73) u81 81),Z2247,Z3506⟩,⟨Z648,Z1500,(R u128 Z2478 128),Z3767⟩,⟨Z816,(R u98 Z1837 98),Z2778,Z3928⟩⟩,⟨⟨⟨Z184,Z4041,Z184,Z184⟩,(R u82 Z1115 82),Z2102,(R u128 Z3217 128)⟩,⟨⟨Z531,(R Z4122 u124 124),Z531,Z531⟩,(R u82 Z1328 82),Z2320,Z3594⟩,⟨Z706,Z1545,(R u98 (R u82 Z2583 82) 98),Z3828⟩,⟨(R u82 Z910 82),(R (R Z1901 u69 69) u97 97),(R (R Z2881 u55 55) u64 64),Z3947⟩⟩,⟨⟨⟨Z309,Z4058,Z309,Z309⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3337⟩,⟨⟨Z590,(R Z4139 u124 124),Z590,Z590⟩,(R (R Z1390 u95 95) u123 123),Z2345,Z3639⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2652,Z3873⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),Z2947,(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z377,(R (R Z4077 u96 96) u124 124),Z377,Z377⟩,Z1212,(R (R Z2217 u111 111) u123 123),Z3458⟩,⟨⟨Z617,Z4155,Z617,Z617⟩,Z1428,Z2375,Z3730⟩,⟨Z789,(R u67 Z1790 67),(R (R Z2724 u55 55) u61 61),Z3907⟩,⟨Z1021,Z2019,Z2998,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4028,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u18 Z1087 18),Z2055,(R u59 Z3081 59)⟩,⟨⟨(R Z484 u2 2),Z4110,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1297 18),Z2256,Z3536⟩,⟨(R (R Z666 u69 69) u73 73),Z1504,Z2511,Z3799⟩,⟨(R Z829 u96 96),Z1850,Z2783,Z3933⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4045,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1126,Z2117,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z545,Z4126,Z545,Z545⟩,Z1337,(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨Z719,Z1617,(R u59 Z2602 59),Z3832⟩,⟨Z917,(R u34 Z1916 34),(R u128 Z2899 128),Z3952⟩⟩,⟨⟨⟨Z320,(R Z4063 u124 124),Z320,Z320⟩,Z1184,Z2166,Z3399⟩,⟨⟨Z601,Z4143,Z601,Z601⟩,Z1394,Z2359,Z3651⟩,⟨Z777,(R u98 Z1739 98),Z2670,Z3878⟩,⟨(R u18 Z982 18),(R (R Z1982 u47 47) u55 55),(R (R Z2960 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨Z392,Z4083,Z392,Z392⟩,Z1224,(R (R Z2222 u111 111) u123 123),Z3464⟩,⟨⟨Z622,(R Z4160 u124 124),Z622,Z622⟩,Z1455,Z2379,Z3739⟩,⟨Z793,(R u34 Z1801 34),Z2745,Z3913⟩,⟨Z1032,Z2028,(R u63 (R u59 Z3019 59) 63),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z4032 u124 124),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u18 Z1094 18),Z2063,Z3177⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4114,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u18 Z1305 18),(R Z2275 u124 124),Z3543⟩,⟨Z690,Z1515,(R (R Z2537 u81 81) u97 97),Z3806⟩,⟨(R u18 (R u1 Z840 1) 18),Z1867,Z2793,Z3937⟩⟩,⟨⟨⟨Z287,Z4049,Z287,Z287⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2131 34),Z3319⟩,⟨⟨(R u67 Z555 67),Z4130,(R u67 Z555 67),(R u67 Z555 67)⟩,(R u59 Z1351 59),Z2332,Z3617⟩,⟨Z724,(R (R Z1630 u31 31) u64 64),Z2630,Z3855⟩,⟨(R u67 Z951 67),(R u98 Z1932 98),Z2904,Z3957⟩⟩,⟨⟨⟨Z334,(R Z4068 u96 96),Z334,Z334⟩,Z1191,(R u59 Z2180 59),Z3432⟩,⟨⟨Z609,Z4147,Z609,Z609⟩,Z1404,Z2364,Z3684⟩,⟨Z781,(R Z1770 u3 3),Z2683,Z3896⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z2965,Z3975⟩⟩,⟨⟨⟨Z403,Z4093,Z403,Z403⟩,Z1235,Z2229,Z3489⟩,⟨⟨Z632,Z4164,Z632,Z632⟩,(R (R Z1473 u31 31) u61 61),Z2446,Z3758⟩,⟨Z797,(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z3917⟩,⟨Z1046,Z2040,(R u63 (R u59 Z3029 59) 63),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4036,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u82 Z1108 82),Z2088,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3568⟩,⟨Z701,Z1533,(R u34 (R u18 Z2557 18) 34),Z3816⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,Z2802,Z3943⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4054,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1158,(R u98 Z2145 98),Z3327⟩,⟨⟨Z565,Z4135,Z565,Z565⟩,Z1370,Z2341,Z3632⟩,⟨Z751,(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3860⟩,⟨Z961,(R u98 Z1942 98),(R u59 Z2914 59),Z3961⟩⟩,⟨⟨⟨(R u67 Z344 67),(R Z4073 u96 96),(R u67 Z344 67),(R u67 Z344 67)⟩,Z1199,Z2198,Z3445⟩,⟨⟨Z613,Z4151,Z613,Z613⟩,Z1412,Z2369,Z3703⟩,⟨Z785,Z1780,Z2707,Z3902⟩,⟨(R u82 Z1009 82),Z2011,Z2977,(R Z3979 u124 124)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4101,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1265,Z2236,Z3496⟩,⟨Z638,(R (R Z1495 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3762⟩,⟨Z808,(R u98 Z1827 98),Z2762,Z3923⟩,⟨Z1064,Z2044,(R u63 (R u59 Z3036 59) 63),(R Z4019 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
