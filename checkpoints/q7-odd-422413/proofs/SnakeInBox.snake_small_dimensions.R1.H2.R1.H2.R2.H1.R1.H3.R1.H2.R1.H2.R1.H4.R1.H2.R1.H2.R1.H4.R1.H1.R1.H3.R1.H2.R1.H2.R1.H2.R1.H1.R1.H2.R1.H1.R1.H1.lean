import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2400953 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119860592590926) (lf 155655) (lf 155655)) (lf 97318524510375) (lf 66526426865689) (lf 1139548160517701820)) (node (lf 7674638247921714299016) (lf 12013854871) (lf 15101321431) (lf 3457325)) (node (lf 33537050976269) (lf 35738222010417) (lf 131957033582760) (lf 3514795)) (node (lf 56628003282983) (lf 53331750412361) (lf 1085498367650955440) (lf 85772107743256))) (node (node (node (lf 2885787659) (lf 128657491050586) (lf 2885787659) (lf 2885787659)) (lf 62126769446959) (lf 50033349713947) (lf 8658034753)) (node (lf 46731190542357) (lf 16711622837) (lf 12987084341976450662480) (lf 3506491)) (node (lf 10551960965571011592206) (lf 178126521466952) (lf 137454927306922) (lf 3309933)) (node (lf 11879653543) (lf 132506252353681) (lf 139104933028021) (lf 113260167282716))) (node (node (node (lf 25839664226311) (lf 136355548954736) (lf 25839664226311) (lf 25839664226311)) (lf 106114751766673) (lf 51133398294557) (lf 3547567)) (node (lf 48929945346069) (lf 1414163271698956314) (lf 23757373539) (lf 3293511)) (node (lf 88521357631641) (lf 58829979623499) (lf 131957302050988) (lf 3375481)) (node (lf 7181000715) (lf 7852499029) (lf 113643749955258445950943320) (lf 126454441230366))) (node (node (lf 113261375783055) (lf 7852236853) (lf 138553499295962) (lf 3522845)) (node (lf 50029859676187) (lf 68723839311925) (lf 15571148966) (lf 3359063)) (node (lf 106113677861009) (lf 44535523139655) (lf 13577380161132188991568) (lf 3539327)) (node (lf 12684992683) (lf 122610110881943) (lf 2056427) (lf 123158187999296)))) (node (node (node (node (lf 4764852231) (lf 131955220676686) (lf 4764852231) (lf 4764852231)) (lf 1071953480082866342) (lf 66526426767385) (lf 974943)) (node (lf 1543675923) (lf 11946737814) (lf 14967070927) (lf 3506479)) (node (lf 10478164998020038606860) (lf 1441222253865271344) (lf 59930565173291) (lf 3342691)) (node (lf 11745435815) (lf 62127843434513) (lf 16779215026) (lf 113259898847256))) (node (node (node (lf 2885902347) (lf 126458870415456) (lf 2885902347) (lf 2885902347)) (lf 62126769446953) (lf 12765570287405265141786) (lf 3162371)) (node (lf 12080873621) (lf 12416524441) (lf 123710025212065) (lf 3408193)) (node (lf 10551960965571011592206) (lf 47834057990151) (lf 62129722712109) (lf 3408241)) (node (lf 12416589993) (lf 50033618231379) (lf 7986798679) (lf 126454307012636))) (node (node (lf 43433863553039) (lf 132504104607913) (lf 53332555767837) (lf 3178765)) (node (lf 10330573028832560988168) (lf 172626681348122) (lf 57731273482279) (lf 3293515)) (node (lf 88521357598865) (lf 58829979607051) (lf 16175194343) (lf 3219847)) (node (lf 15704899755) (lf 65426915254355) (lf 113643749955257345633878072) (lf 138549069316126))) (node (node (lf 44531361898509) (lf 12148170901) (lf 1826911) (lf 3473695)) (node (lf 50029859659795) (lf 139101174472885) (lf 66528037642343) (lf 3391835)) (node (lf 8264866511433774596240) (lf 12322848423588720590862) (lf 13577380161131920359472) (lf 95667175669776)) (node (lf 11879686285) (lf 122060287959190) (lf 68727329235005) (lf 136352327729216)))) (node (node (node (node (lf 13745036271623) (lf 123159664394326) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 136904298930329) (lf 1958111)) (node (lf 3422740499) (lf 66524279119897) (lf 14966972575) (lf 3162419)) (node (lf 121508719730837) (lf 106115288670369) (lf 1630362445917470762) (lf 3342697)) (node (lf 126455515512999) (lf 62128917192777) (lf 2007157) (lf 126454038577176))) (node (node (node (lf 24740957921293) (lf 138553498501216) (lf 24740957921293) (lf 24740957921293)) (lf 97318524526737) (lf 1126021967399051418) (lf 3260675)) (node (lf 47830836387863) (lf 136902151184565) (lf 123709890961617) (lf 3522881)) (node (lf 122606352326799) (lf 5436416071) (lf 13429734148749316948012) (lf 3506545)) (node (lf 15637881001) (lf 1522266157712302098) (lf 66528440393817) (lf 138548935098396))) (node (node (lf 43432789794823) (lf 1466419) (lf 68725718491165) (lf 3490065)) (node (lf 119307817394325) (lf 4362575901) (lf 56631493189671) (lf 3457359)) (node (lf 123705863954577) (lf 6241755211) (lf 16040943823) (lf 3506557)) (node (lf 7315234859) (lf 65426915254295) (lf 136905574121688) (lf 123156980039726))) (node (node (lf 10035389090457605750796) (lf 16443187381) (lf 6510338079) (lf 3195173)) (node (lf 6107127827) (lf 139100905971869) (lf 66528037642313) (lf 3244381)) (node (lf 434217) (lf 122059751022734) (lf 132507191877809) (lf 117657408552976)) (node (lf 15906218125) (lf 48934106603545) (lf 14020102025498287898684) (lf 1785946)))) (node (node (node (node (lf 10201727113) (lf 136353804124246) (lf 10201727113) (lf 10201727113)) (lf 35737416622121) (lf 136354476007576) (lf 8658067553)) (node (lf 5570453523) (lf 66524279021593) (lf 106390194929471084095537232) (lf 3326265)) (node (lf 8117414155484147122316) (lf 106115489988768) (lf 137454927315179) (lf 3539307)) (node (lf 7046766631) (lf 101553901350691461164236816) (lf 1675407238955171892) (lf 138548666662936))) (node (node (node (lf 11543904397) (lf 138553901154406) (lf 11543904397) (lf 11543904397)) (lf 132503030849705) (lf 53332555817045) (lf 3416479)) (node (lf 14429659287) (lf 136902151184537) (lf 1013431976714764448) (lf 3260741)) (node (lf 999887088878043286) (lf 7047159881) (lf 132507057873069) (lf 3162487)) (node (lf 3154485291) (lf 5704933397) (lf 66528440164409) (lf 113260301500446))) (node (node (lf 113811198713999) (lf 4094074931) (lf 139103322218715) (lf 3424537)) (node (lf 7969822190145161576584) (lf 4094009373) (lf 13208400238713586106406) (lf 3162451)) (node (lf 123705863938201) (lf 7315628109) (lf 16040714415) (lf 3408255)) (node (lf 7315365933) (lf 103367511432038939215151174) (lf 136904768684216) (lf 1572928))) (node (node (lf 114909770817679) (lf 9002857885867424759956) (lf 6376054863) (lf 3162407)) (node (lf 14631010459) (lf 1135012671898681500) (lf 132506789404841) (lf 3408225)) (node (lf 1482921) (lf 130856783569038) (lf 132506789224625) (lf 128652524994576)) (node (lf 1360113478899417126) (lf 48934106505241) (lf 139104664395965) (lf 1966192))))) (node (node (node (node (node (lf 141838208024582) (lf 123159127523406) (lf 141838208024582) (lf 141838208024582)) (lf 97318524477583) (lf 66526963769417) (lf 1139544861982818492)) (node (lf 7674638256168252850316) (lf 12349489318) (lf 15101321423) (lf 3359023)) (node (lf 10478020865789331144716) (lf 11806492703664571351088) (lf 136355080093864) (lf 3539297)) (node (lf 56628003266567) (lf 44535523123217) (lf 1085497268139327664) (lf 86871619387416))) (node (node (node (lf 1812062219) (lf 131956025983066) (lf 1812062219) (lf 1812062219)) (lf 62125695688721) (lf 12765570287955625001034) (lf 8657969249)) (node (lf 10182981059645284720658) (lf 12953526441) (lf 12987084341976316444752) (lf 3522875)) (node (lf 1288081172555055126) (lf 47834058006599) (lf 1941613) (lf 3342701)) (node (lf 12416524455) (lf 123159329751184) (lf 138555110105268) (lf 117658213859356))) (node (node (node (lf 43431850270727) (lf 138554572243056) (lf 43431850270727) (lf 43431850270727)) (lf 132504104607917) (lf 51133398229021) (lf 3383707)) (node (lf 48932092846089) (lf 172627352502314) (lf 23757406307) (lf 3342663)) (node (lf 88521357631633) (lf 58829979639883) (lf 138554371817644) (lf 3424633)) (node (lf 129204361732267) (lf 7852433429) (lf 113643749955258445950943288) (lf 128653464518686))) (node (node (lf 113261375897743) (lf 7852171285) (lf 123160135155868) (lf 3359007)) (node (lf 50029725442067) (lf 68723839311917) (lf 130857454854310) (lf 3424599)) (node (lf 123705863905425) (lf 44535523106831) (lf 13577380161132188991536) (lf 83572547584016)) (node (lf 11611234445) (lf 14899937495) (lf 2056411) (lf 126456722931776)))) (node (node (node (node (lf 2617434119) (lf 136353267253326) (lf 2617434119) (lf 2617434119)) (lf 1071953480082866318) (lf 136904298930391) (lf 210015311806558)) (node (lf 3422724115) (lf 1515577) (lf 14967070879) (lf 3522863)) (node (lf 103914654638235) (lf 106115557171377) (lf 59930564976683) (lf 3424615)) (node (lf 127005338443943) (lf 62128917192781) (lf 16779215026) (lf 117657945423896))) (node (node (node (lf 5033385995) (lf 128657893703776) (lf 5033385995) (lf 5033385995)) (lf 62126769446929) (lf 138003542139035) (lf 3187075)) (node (lf 1237015) (lf 16711622825) (lf 123710025179345) (lf 3440961)) (node (lf 88521357615255) (lf 56630151012359) (lf 68726792478765) (lf 3441009)) (node (lf 11879653513) (lf 47834460741651) (lf 1684412239321022550) (lf 128653330300956))) (node (node (lf 25840603750411) (lf 132503030800529) (lf 68725987057741) (lf 3244301)) (node (lf 88520954929301) (lf 1548349) (lf 65427989127239) (lf 3342667)) (node (lf 106113677910169) (lf 12175256455500821782538) (lf 16175194319) (lf 3375485)) (node (lf 1417261) (lf 48934106587159) (lf 136905641238745) (lf 105564793733166))) (node (node (lf 44533509398543) (lf 16443154611) (lf 6510338139) (lf 3490079)) (node (lf 2080595979) (lf 106115557073053) (lf 62129454243881) (lf 3473755)) (node (lf 8265006124671624773776) (lf 12322848423038629232654) (lf 132507192107185) (lf 105562780467216)) (node (lf 15906250925) (lf 14899929238) (lf 14020102025498824900700) (lf 138551351017536)))) (node (node (node (node (lf 22541666230281) (lf 126458199326806) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622125) (lf 136354476007638) (lf 16779165918)) (node (lf 5570224147) (lf 35737953443865) (lf 8265145767599913156766) (lf 3277107)) (node (lf 8117288054694580748428) (lf 869298094524989600) (lf 1630362445917274154) (lf 3359083)) (node (lf 1384489) (lf 53331750363153) (lf 68727597867093) (lf 128653061865496))) (node (node (node (lf 9887797121270329483274) (lf 128658296356966) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030849709) (lf 137453719216282) (lf 3293443)) (node (lf 47830836371475) (lf 136901614280857) (lf 123709890961569) (lf 3547567)) (node (lf 87421577519247) (lf 7047028807) (lf 13429788191944845393964) (lf 3539313)) (node (lf 15637749897) (lf 5973385299) (lf 66528440393785) (lf 95668115193886))) (node (node (lf 43433863667727) (lf 168228769128466) (lf 105181121531399715726983244) (lf 3522833)) (node (lf 6789122479188201341064) (lf 8389140541) (lf 65427854647335) (lf 3490127)) (node (lf 123708011454623) (lf 6241787981) (lf 16040943791) (lf 3539325)) (node (lf 4094042157) (lf 65426781003847) (lf 136905574121656) (lf 131953073193006))) (node (node (lf 10035389090457605750792) (lf 12685058197) (lf 6376087639) (lf 3227941)) (node (lf 6107127819) (lf 139100905906333) (lf 66528037642281) (lf 3293533)) (node (lf 434221) (lf 130855844044942) (lf 132507057856721) (lf 119856431841296)) (node (lf 1433647) (lf 53332287348809) (lf 139105067245757) (lf 1835104)))) (node (node (node (node (lf 11275468937) (lf 138552827412566) (lf 11275468937) (lf 11275468937)) (lf 26941189333009) (lf 1794139) (lf 8658067521)) (node (lf 1220629) (lf 11511308765289616048152) (lf 12986944728738600517712) (lf 3359035)) (node (lf 8117414157133615890572) (lf 106115221553312) (lf 1126030764565946538) (lf 3178861)) (node (lf 3825606697) (lf 132506252353743) (lf 16980582645) (lf 86871887822876))) (node (node (node (lf 11544002701) (lf 131957099724906) (lf 11544002701) (lf 11544002701)) (lf 106114751783057) (lf 53332555817037) (lf 3449251)) (node (lf 14429708439) (lf 136901614182553) (lf 1013431976714698912) (lf 3293509)) (node (lf 999887088878043278) (lf 5973286921) (lf 139104127639725) (lf 3252619)) (node (lf 3154468875) (lf 6241853525) (lf 66528306077753) (lf 117658348077086))) (node (node (lf 113811198828687) (lf 7852171315) (lf 123709890977949) (lf 3375389)) (node (lf 7969822190145161560200) (lf 8389107757) (lf 131407277777063) (lf 3277139)) (node (lf 106113677893777) (lf 6241755149) (lf 8855513644349823500462) (lf 3441023)) (node (lf 7315234829) (lf 103367511432038939215151126) (lf 2072827) (lf 113262583201856))) (node (node (lf 114910844690577) (lf 12416606375) (lf 6376054815) (lf 3211559)) (node (lf 14631026843) (lf 1135012671898615964) (lf 136904835915945) (lf 3440993)) (node (lf 1482925) (lf 1712209) (lf 1085498367919587536) (lf 131951059927056)) (node (lf 1360113478899417102) (lf 66526426882073) (lf 1139548161054703836) (lf 2031736))))) (node (node (node (node (node (lf 1543626759) (lf 126457662455886) (lf 1543626759) (lf 1543626759)) (lf 131403519221927) (lf 53332287234073) (lf 1056887)) (node (lf 7674638256168252850312) (lf 12349489302) (lf 15101321375) (lf 3408175)) (node (lf 10478164980977407000588) (lf 1441222253865304120) (lf 136355549880488) (lf 3162467)) (node (lf 1324083581899038726) (lf 62128917192783) (lf 16846332083) (lf 105563317338136))) (node (node (node (lf 2885804043) (lf 136354072559706) (lf 2885804043) (lf 2885804043)) (lf 62126769446957) (lf 12765570287955625000986) (lf 8657969217)) (node (lf 99516339658901) (lf 12953526425) (lf 123710025212121) (lf 3350935)) (node (lf 1288081172555055118) (lf 56630687899719) (lf 68727060930667) (lf 3285391)) (node (lf 11342766217) (lf 131955422773392) (lf 8121147495) (lf 119857237147676))) (node (node (node (lf 25840603766799) (lf 138555109113976) (lf 25840603766799) (lf 25840603766799)) (lf 132503030833297) (lf 68725718605853) (lf 3391755)) (node (lf 10330573011789929414664) (lf 172627352502298) (lf 1892455) (lf 3162443)) (node (lf 106113677910173) (lf 50033081278475) (lf 138554573168812) (lf 3449251)) (node (lf 11678351531) (lf 1761367) (lf 113643749955258445950812216) (lf 131951999451166))) (node (node (lf 1187857) (lf 12416622771) (lf 138553297944732) (lf 3408159)) (node (lf 6107144219) (lf 68723839311901) (lf 15973802150) (lf 3490135)) (node (lf 123708011454617) (lf 12322848423588720623686) (lf 13577312604388730732592) (lf 85771570872336)) (node (lf 15906218155) (lf 122060287959190) (lf 16846250203) (lf 128655746220096)))) (node (node (node (node (lf 4764917767) (lf 138552290541646) (lf 4764917767) (lf 4764917767)) (lf 1071953480082833550) (lf 123709622509721) (lf 2056431)) (node (lf 5570207763) (lf 35737953542169) (lf 14967038159) (lf 3244337)) (node (lf 103914386186389) (lf 106115557171361) (lf 58830516477995) (lf 3457383)) (node (lf 15503532199) (lf 53331750395921) (lf 1999026) (lf 119856968712216))) (node (node (node (lf 80396297311661228071944203) (lf 131956428636256) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 91880723694654925561987088) (lf 137453853442267) (lf 3195139)) (node (lf 17044108140563) (lf 16711622809) (lf 123710025179297) (lf 3473729)) (node (lf 88521357582479) (lf 12027736546106405347334) (lf 68727060930637) (lf 3457393)) (node (lf 15637815465) (lf 50033618214931) (lf 2039929) (lf 131951865233436))) (node (node (lf 43432789794827) (lf 132504104607889) (lf 53332555702301) (lf 3293453)) (node (lf 88520954929289) (lf 4362575925) (lf 65427989127207) (lf 3359055)) (node (lf 123705863954585) (lf 12175328519691929477130) (lf 16175194287) (lf 3391869)) (node (lf 3288703019) (lf 65426915254343) (lf 136905641238713) (lf 1425454))) (node (node (lf 44531361882121) (lf 12685090997) (lf 6510338135) (lf 3522847)) (node (lf 50029859659787) (lf 139101174472877) (lf 66527500755017) (lf 3490139)) (node (lf 8265006124671624741008) (lf 122609573945487) (lf 132507192074449) (lf 1179664)) (node (lf 12684992653) (lf 1777753) (lf 14020102025498824900668) (lf 1687630)))) (node (node (node (node (lf 40133852274697) (lf 128657222615126) (lf 40133852274697) (lf 40133852274697)) (lf 26941189365777) (lf 123159866687640) (lf 8658067577)) (node (lf 3422773267) (lf 66524816023593) (lf 1843297) (lf 3309875)) (node (lf 8117414157133615939732) (lf 106115490054320) (lf 1630361895557480490) (lf 3391851)) (node (lf 3288670247) (lf 62127843385361) (lf 68727597867061) (lf 131951596797976))) (node (node (node (lf 9887797121271134789642) (lf 131956831289446) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 106114751783081) (lf 137453853434010) (lf 3326211)) (node (lf 47830836371463) (lf 106115288604825) (lf 123709622460577) (lf 3178821)) (node (lf 122606218043535) (lf 5973352521) (lf 13429788193594314162220) (lf 3309941)) (node (lf 8560118009301034123400) (lf 6241820755) (lf 66528440295513) (lf 105563719991326))) (node (node (lf 96217938927759) (lf 1482931) (lf 105181121517887267174711324) (lf 3227925)) (node (lf 7969714099905612644488) (lf 4094074909) (lf 13208400238713586335814) (lf 3539279)) (node (lf 88521223381137) (lf 7315529805) (lf 16040911055) (lf 3359103)) (node (lf 7315267629) (lf 65426781003799) (lf 136905573990584) (lf 136351119769646))) (node (node (lf 97316511015049) (lf 16443220149) (lf 6376087631) (lf 3309861)) (node (lf 120407194837147) (lf 864795044384964764) (lf 13282196222757367775272) (lf 3318163)) (node (lf 160532187676712) (lf 1071978771065200782) (lf 132507057856689) (lf 123154966773776)) (node (lf 26941189349391) (lf 66526963769431) (lf 139104664527069) (lf 1884262)))) (node (node (node (node (lf 11275534473) (lf 123159932829786) (lf 11275534473) (lf 11275534473)) (lf 62125695688745) (lf 51133398278171) (lf 8658034801)) (node (lf 15944596496403) (lf 12953526453) (lf 12987084341976450695256) (lf 3391803)) (node (lf 1302559) (lf 630857) (lf 130857723322538) (lf 3244397)) (node (lf 3825541129) (lf 123709085573265) (lf 16712114357) (lf 105563585773596))) (node (node (node (lf 1171471) (lf 136355146301546) (lf 1171471) (lf 1171471)) (lf 132504104607919) (lf 68725987057755) (lf 3482023)) (node (lf 117658348617879) (lf 9150449853405299277976) (lf 1013431976446263456) (lf 3342661)) (node (lf 999887088878010510) (lf 50033081294923) (lf 139104396091565) (lf 3277175)) (node (lf 7181033515) (lf 7852466261) (lf 66528305946681) (lf 119857371365406))) (node (node (lf 95668115996815) (lf 4094107701) (lf 139103053766813) (lf 3391773)) (node (lf 1269787) (lf 8389107741) (lf 15973810407) (lf 3293523)) (node (lf 123705863938193) (lf 7315496973) (lf 1974385) (lf 3473791)) (node (lf 90673421238059478307651596) (lf 103367511432038939215052822) (lf 16980599019) (lf 117660629778496))) (node (node (lf 6493974569610265067656) (lf 12416606359) (lf 6375989279) (lf 3309863)) (node (lf 1286173) (lf 1135011022027194524) (lf 136905372803241) (lf 3473761)) (node (lf 12081004712) (lf 53331750412365) (lf 1085498367919587504) (lf 136349106503696)) (node (lf 1360113478899384334) (lf 66526963769429) (lf 1139548161054703804) (lf 2064508))))) (node (node (node (node (node (lf 2617368583) (lf 128656685744206) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 66526963769369) (lf 1056863)) (node (lf 7674638256168252833928) (lf 12349390998) (lf 14967070935) (lf 3457327)) (node (lf 10478164998020038606868) (lf 1441222253865304112) (lf 1925227) (lf 3309923)) (node (lf 1324114368224616454) (lf 53331750412305) (lf 2048244) (lf 1245208))) (node (node (node (lf 5033287691) (lf 138553095848026) (lf 5033287691) (lf 5033287691)) (lf 62125695672337) (lf 12765570287955624935450) (lf 8657838145)) (node (lf 12080840853) (lf 16711688377) (lf 123710025212113) (lf 3375425)) (node (lf 1288081172555022350) (lf 56630687948871) (lf 62129722712141) (lf 3375473)) (node (lf 15637749927) (lf 131956429430928) (lf 8121147479) (lf 123155772080156))) (node (node (lf 43432789811215) (lf 106114751733905) (lf 68725987057749) (lf 3457291)) (node (lf 10330573028832560988180) (lf 172627352436762) (lf 57731273482311) (lf 3244363)) (node (lf 123705863954589) (lf 58829174300683) (lf 16175194347) (lf 3187075)) (node (lf 15704883371) (lf 48934106587207) (lf 113643749955258445145505848) (lf 136350046027806))) (node (node (lf 26939175854093) (lf 12685058227) (lf 138553499295900) (lf 3440927)) (node (lf 2080595987) (lf 106115557138589) (lf 1908841) (lf 3359067)) (node (lf 123708011454609) (lf 12322848423588720623630) (lf 13577380161132188794928) (lf 86871082516496)) (node (lf 12685025453) (lf 14497276054) (lf 2072701) (lf 131954281152576)))) (node (node (node (node (lf 4765048839) (lf 119861129461846) (lf 4765048839) (lf 4765048839)) (lf 1071952929991475342) (lf 136903762043033) (lf 2056415)) (node (lf 1812127763) (lf 66524816023605) (lf 14967038111) (lf 3309873)) (node (lf 121508719763613) (lf 106115557105825) (lf 1630362445917470794) (lf 3178857)) (node (lf 15503581351) (lf 62127843418129) (lf 2048178) (lf 123155503644696))) (node (node (node (lf 15944059559947) (lf 136354475212896) (lf 15944059559947) (lf 15944059559947)) (lf 106114751783085) (lf 122060556427418) (lf 3227907)) (node (lf 17044108140551) (lf 106115288703129) (lf 123710025113761) (lf 3506497)) (node (lf 122606352326807) (lf 12027736550504451858438) (lf 68727060930605) (lf 3482023)) (node (lf 12416524425) (lf 1522263958689046546) (lf 66528440393833) (lf 136349911810076))) (node (node (lf 25840603750407) (lf 8855234388183685070992) (lf 68725987057693) (lf 3457297)) (node (lf 119307817394327) (lf 4362575917) (lf 57731273252903) (lf 3440975)) (node (lf 106113677910161) (lf 5436448843) (lf 16040943847) (lf 3416479)) (node (lf 4094009387) (lf 48934106488855) (lf 136905641107641) (lf 117659421818926))) (node (node (lf 10035389073414974177288) (lf 12416622741) (lf 6510338127) (lf 3178789)) (node (lf 6107160603) (lf 139101174472861) (lf 66527500754985) (lf 3539291)) (node (lf 368681) (lf 130856783577295) (lf 132507192074417) (lf 113259361976336)) (node (lf 15906349229) (lf 53332287348821) (lf 14020102025498824769596) (lf 1753174)))) (node (node (node (node (lf 92919001391241) (lf 131955757547606) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688749) (lf 136354006220952) (lf 8658067569)) (node (lf 5570256915) (lf 66524816023577) (lf 53332555800657) (lf 3326259)) (node (lf 8117414157133615939724) (lf 106115490054304) (lf 131407546245291) (lf 3457387)) (node (lf 3825541159) (lf 62128917192721) (lf 1675405039931916340) (lf 136349643374616))) (node (node (node (lf 95118293082253) (lf 136354877866086) (lf 95118293082253) (lf 95118293082253)) (lf 97318524493969) (lf 1810525) (lf 3350935)) (node (lf 10671562903) (lf 136902151184553) (lf 1013431976714764496) (lf 3227973)) (node (lf 720663361889681550) (lf 7047094345) (lf 139104396091627) (lf 3342709)) (node (lf 1400875) (lf 7852433491) (lf 66528440295481) (lf 1294366))) (node (node (lf 113810124972175) (lf 3825639475) (lf 105181121531399715324264476) (lf 3375385)) (node (lf 7969822186296669536392) (lf 8389107765) (lf 13208400238713586335782) (lf 3244369)) (node (lf 106113677893785) (lf 5436448781) (lf 16040911023) (lf 3383707)) (node (lf 4094009357) (lf 65426780905495) (lf 1121530463204868280) (lf 138550143057966))) (node (node (lf 97317584773263) (lf 16443154581) (lf 6376087583) (lf 3326245)) (node (lf 10604478619) (lf 1135012671898681516) (lf 136905372803303) (lf 3375457)) (node (lf 1417385) (lf 1071978771065200782) (lf 132507057660081) (lf 126453501706256)) (node (lf 25841409253391) (lf 53332287348761) (lf 139104664527037) (lf 1917034)))) (node (node (node (node (lf 1006739467) (lf 126458467762266) (lf 1006739467) (lf 1006739467)) (lf 35737416622097) (lf 51133398212635) (lf 8658034785)) (node (lf 29139004497941) (lf 12416622745) (lf 12987084341976450695248) (lf 3473723)) (node (lf 17044242358287) (lf 696397) (lf 1126030764565946538) (lf 3260781)) (node (lf 7046897705) (lf 132505178595473) (lf 16980549813) (lf 1277980))) (node (node (node (lf 43431850270731) (lf 138554169589866) (lf 43431850270731) (lf 43431850270731)) (lf 132503030849681) (lf 53332555816989) (lf 3514795)) (node (lf 1253401) (lf 4093992987) (lf 1013430876934635680) (lf 3162439)) (node (lf 999886538786652302) (lf 58829174317131) (lf 1135039063399415980) (lf 3309943)) (node (lf 58827026554891) (lf 5973385237) (lf 66527500640313) (lf 123155906297886))) (node (node (lf 113260302041231) (lf 7852204085) (lf 139103322218653) (lf 3490077)) (node (lf 2080612379) (lf 35738221977629) (lf 130857454854310) (lf 3342675)) (node (lf 123708011454621) (lf 1695823) (lf 62129722499121) (lf 3506559)) (node (lf 11879686315) (lf 103367511432038389123694614) (lf 16980599003) (lf 119859653066816))) (node (node (lf 7674566190327676371080) (lf 12416508055) (lf 15101321435) (lf 3326247)) (node (lf 33537051025421) (lf 1581121) (lf 136355549880550) (lf 3490145)) (node (lf 1368103) (lf 44535523155985) (lf 1085498367919390896) (lf 138548129792016)) (node (lf 1360112928808026126) (lf 53332287332377) (lf 1139548161054572732) (lf 117661569302606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x211e3ba82230fa1 0x1f2e111822b0f95 0x1f2c3b482210ed5 0xe1423783648ed3) (w 0x212602281fa8f97 0x1a9c331c7570cc5 0x20a4274882e9097 0x213e2038790909b)) (q (w 0x1e52428c7570d4d 0x214e420882d080e 0x1ac242ac0ef0245 0x213c41446b18c82) (w 0x18fc357484f906e 0x1d0a42bc66b0612 0x216e35588598e8a 0x21763a187450e55))) (q (q (w 0x1bea42fc7570d05 0x12843a1c7430e8a 0x1282431c5c510c3 0x16942e0486588e2) (w 0x198c37b486789d2 0x182a435c12710d3 0x1bda436c6430eaa 0x1d5c3aa486f8eae)) (q (w 0x21ce30586f710e3 0x1d5c34d48758942 0x1dda43cc6f710ef 0x1d9a43dc835072e) (w 0x1c3243ec7c5072e 0x21c43a0470d8c7a 0x1a0a43fc60b10e3 0xa2c142468390a2)))) (q (q (q (w 0x220e0d385049103 0x1d54442c7570e4d 0x19b6320866c910f 0x14cc339873b0e39) (w 0x194638086509113 0xc22445c85f0e4d 0x10fc3d6488d8442 0x1d7c305488f9046)) (q (w 0x224e335863f1123 0x2256343872f0cd1 0x128244bc0ab0509 0x169c4094899872e) (w 0x16a440c489b8b4a 0x49244ec89b106e 0x63441a489f81de 0x228e0de81fa9143))) (q (q (w 0x16fc2b448a58f66 0x1bdc39383090942 0x1d1c34845bf8d4e 0x1a460ba82530cde) (w 0x168a453c0bb027d 0xb5c2f6427184e2 0x158a16bc6150b2a 0x158a454c21d09e6)) (q (w 0x149427485c710ba 0x49242ec5a50c2a 0x7942fe48ab912a 0x21dc35348ad83c2) (w 0x12140a9813c915f 0x55c0ac87e09163 0x22d629b857a9167 0x1956325873b0ca9))))) (q (q (q (q (w 0xc84378873b0d6d 0x22e620785d8916f 0x146245dc59b0b15 0x212c09348bd8a6e) (w 0x1d3c37c48bf860e 0x2dc09c48c18e9a 0x231638086fe9187 0x232624f88c78d5e)) (q (w 0x1d74368c72f0da1 0xc6a465c60b06d2 0x1c0436948cd8492 0x127a467c6890da7) (w 0x1d3c35448d190d2 0x1d5c37348d38e9a 0x1a8246ac6f70dcf 0x1d3c34e48d78c7e))) (q (q (w 0x1bb246dc66511b3 0x1b9c3a548d791ae 0x237e464830691bb 0xc6c470c1e705f9) (w 0x18dc35e48e3862e 0x239e33b832111cb 0xc623adc75b0c15 0x23a6176860103d6)) (q (w 0x1a1a475c18f0411 0x23b60fe86878c7a 0x23be3f9846d0fdd 0x1fba478c85f0e95) (w 0x94416248f388f2 0x1b8e3a286e291eb 0x23e61ee88f78cce 0x2112370c7570dc1)))) (q (q (q (w 0x1cca47dc81b0b4e 0x34a47ec5690c82 0x1a2a47fc2a5016e 0x8bc18c49018c82) (w 0x1bda482c2ed1207 0x1d3c3a649078dc2 0x242e31f866a9213 0x243640885a7105d)) (q (w 0x243e31f86ff093d 0x1f5c488c22f02f9 0x245602d820a9227 0x19ac0fe863f0d11) (w 0x244c11a87d68c7f 0x245e35a83209227 0x1f1a48cc2ed0631 0x19da48dc7bb0b4e))) (q (q (w 0x175231bc1750c6e 0x8d448846778b36 0x247642f86f69223 0x231c183491f83fa) (w 0x248e11e83149243 0x128a444c88902e9 0x15a43ca49259182 0x24a62ef8612924f)) (q (w 0x127a495c4830c25 0x1d5c366492d88da 0xda4498c6f7125f 0x24d63a786e89267) (w 0x210a49bc6150f91 0x136249cc83909ee 0x1b44334493b8e16 0x24ea49fc369127b)))))) (q (q (q (q (q (w 0x13dc409463b8c76 0x1854417493b902e 0x187c3e349418c32 0x188c41749438f7e) (w 0x187c3f449458c3a 0x188441749478fc2 0x24624a3c9470c4e 0x1f4448cc17d1222)) (q (w 0x6b40be47d19062 0x79c2ea85d904ea 0x252e12183189293 0x10444a4494d85da) (w 0xa940b283170636 0x9cc08880a89293 0x253e49f81268223 0x244410282670505))) (q (q (w 0x254e47c812692a3 0x4e4139810d0151 0xc5c24280b711fe 0x1fba086c2a502ca) (w 0x83a47fc7b708f6 0xb443d84955831e 0x21443aa495785a6 0x1ea2428c60b060e)) (q (w 0x13a426c495985a2 0x215e42b812692b7 0x2072134c2690151 0x20da4aec7a701c2) (w 0x49a4afc8290c3e 0x15f24b0c1fd112a 0x8d410649638a06 0x37c3d449658312)))) (q (q (q (w 0x1c043af49678f82 0x224c093466b8cd6 0x20b430f88408ebf 0x18f43964945928a) (w 0x20c4222881c92d3 0x7bc28f496b8f4e 0x1c4a4b7c1e112db 0x6f416347138eae)) (q (w 0x87c184475785ba 0x25ce0a0813892e3 0xbf24bac8d30609 0x1d042e3497784da) (w 0x25ee353830492f3 0xc144bec8af0589 0x26063a3862892ff 0x260e0ba80030cde))) (q (q (w 0xc1a4c2c1bd03fd 0xb4c4c3c1fb0d06 0x18a40014989843e 0x242439446298c56) (w 0x1ca62c885ec8c57 0x1a124c5c1df038d 0xb1a4c6c69d0e9e 0xbf418a48af915e)) (q (w 0x5e44c8c249131f 0x6f43ea499382ee 0x190632086a28fab 0x146a351c8770e95) (w 0x15fa4cac1b70a46 0x221436649978746 0x1cb431e86ac8d9b 0x164416585fe8e5b))))) (q (q (q (q (w 0x266629b85fa910b 0x266e21b85910bfd 0x82a4cec72f0e2d 0x144a4cfc1e103ce) (w 0x1d3c38a49a1837a 0x268e15183148e2b 0xb1a4d2c5770a81 0x269e31c82cb0d3a)) (q (w 0xb0a4d4c5230c01 0x222c0fd49ab8c82 0x1b663a386d89117 0x16442e249ad8d6a) (w 0x1b163a386c4935f 0x26c6190834b0d6a 0x1f324d9c39b096d 0x139c2e349b580b6))) (q (q (w 0x87c3bd49b78b02 0x7cc11087d38fa6 0x1f4e3b487d29373 0xa124ddc5250be1) (w 0x178c21a49bd84a2 0x27062928566937f 0xb22385c7450e15 0x15541b749c3931a)) (q (w 0x271e16e879c938b 0x12ea4e4c1e705e9 0x94414449cb828e 0xaf60bb82bc939b) (w 0x158c0fc84c90a21 0x18f439386850e2e 0x1a7434f86430c72 0xb7429282c70d36)))) (q (q (q (w 0x171231cc1bd0c0e 0x6b42ec463d87f6 0x1a6e4ce85128c87 0x18e234ec4c90ac5) (w 0x4cc21a46398446 0x1c5e1b783710c1a 0x1f3431cc6390fed 0x15542ac85510fea)) (q (w 0x11643cf83790ffa 0x10b406e80f50266 0x1fe41ce876d086a 0x4ce23487170736) (w 0x88c0de888b0acd 0x1fdc01e89b50a4a 0x177c2f283790ffa 0x1db43fc81330c1a))) (q (q (w 0x1c5c1bd839d0736 0x1fe2099c60708d2 0x152c2a887f50c72 0x23c42f846398aaa) (w 0x181c0de852503f6 0x14840f285448e2f 0x1c5c3fb88f18a32 0xdbc1cd87f90446)) (q (w 0x11643fe82dd0c72 0x18e6234842d086e 0x88c34f868703f5 0xb740de87f9058e) (w 0xdbc3fe87f70736 0x18e430685df0bca 0x3d43e6876d0f3e 0xf402d805701ba))))))) (q (q (q (q (q (q (w 0x11a409988b10272 0x15c1b8463982a6 0x16c1bc4717873a 0xe6c1b749cf8ab2) (w 0x2ec1f549d18a96 0x1a2a4eac46913a7 0x27543f7468b91fa 0x1fba47ec7f108e6)) (q (w 0x6424ebc7f108e6 0x276614482850346 0x276e18d826d0631 0xc8400189810d69) (w 0x27400a80110d6b 0x4606380c90142 0x26062fc82750b45 0x1fb24eec40b07c5))) (q (q (w 0x64414148f391e6 0x27860bc829d13bf 0xc5a473c8e702e9 0x10b24f1c31b03ce) (w 0x275447949e588b2 0x18e647e863913ab 0x279e40780e50f45 0x1272099c13311f9)) (q (w 0x1c0439849219242 0x25f64be83068e63 0x146a4f4c3f70939 0x21a424e49eb8a9e) (w 0x48a4f7c12313db 0x19924f8c47b0162 0x236c09249f38e9e 0x182c43885c493eb)))) (q (q (q (w 0x27de439849c90e3 0x182c21189350eb1 0x4c14c80c88847 0x32646d82c68027) (w 0xf924fcc0df13e2 0xb9418249fb8816 0x9242be49fd8c36 0x274624189d093ff)) (q (w 0x1844500c4f70b01 0x18141e8849c9407 0x281e0ab8316940b 0x2154374c9f30dd1) (w 0x1ad24f9c0ef084e 0x109a504c3ad0752 0x150a505c34301c2 0x28362c0857b03d6))) (q (q (w 0x494507c8690941 0x284e02383871423 0x171a50ac0df0245 0x2186274840710c2) (w 0x27c405883f711f1 0x17ee2ed85fa942f 0xfaa50cc01d010d 0x235424e4a1b891a)) (q (w 0x49250fc425143b 0x4f2335c60b0cd6 0x1cc437f4a218292 0x1cc607a813a8dff) (w 0x288e250893106c9 0x28961ed88f7024d 0x1582513ca0f0245 0x10fc4fb4a29870a))))) (q (q (q (q (w 0x23e647c81229457 0x1272516c3810941 0x91c18d4a2f880e 0x28ce0d081909463) (w 0x28d638384c309a9 0x182a51bc2ef062d 0x113c4fb4a398eb2 0x28f621e89f69477)) (q (w 0x182c3a6874f0eb1 0x1af4190474d8bd6 0x1d661778a068d7b 0x17c251fc74b0bd9) (w 0xdec24f48d391a6 0x1d5443784989483 0x1b9638086e48eab 0xb24437c6410ec1))) (q (q (w 0x21a40914a438c16 0x291e0b0831a948b 0xc6a524c2dd0589 0x59418b41b18362) (w 0x293643481249497 0x182a527c3850acd 0x6a41434887910e 0x294e151828294a3)) (q (w 0x13ec52ac18d09bd 0x167412a858894af 0x1ade35b832094b3 0x220e26e888309c9) (w 0x17ea2e8c4f70ba1 0x6dc28f4a5b8b36 0x297e07782c894bb 0x1402530c2ad050d)))) (q (q (q (w 0x16442f74a63834e 0x299e077842694cb 0x241e1ee89070931 0xf8c1f580b90831) (w 0x1aee35d83208833 0x161c2c7826b0b45 0xc84472867e94d3 0x1d563aa860a8cff)) (q (w 0x1bb2472c9ad0641 0x21bc30546ed8e02 0xe9e02b83a690df 0xd92437c86f0589) (w 0xc9c3e549ad864e 0x29b60f081c494d7 0x17ba4d9c4831365 0x13dc2bd4a6f8d46))) (q (q (w 0x29ce2a7851894e3 0x49253ac0470249 0x175249fc047127e 0x121c4df4a77854e) (w 0x271624689c494f3 0x273a3e9c2ff0fa5 0x17844f549cf8922 0x219e30e886693d7)) (q (w 0x2152432c62710c9 0x120c38b485588ee 0x226631188988e2f 0x2812454c61d1151) (w 0x11c444f4a0588da 0x2486313892094f7 0x284a511c46f1445 0x11ac51e4a1388fa)))))) (q (q (q (q (q (w 0x285e2388a1694fb 0x289a483c46d120d 0x11ac50f4a2788e2 0x24fe23e893e943f) (w 0x16fa430c61f10c1 0x18cc00145bf8c42 0x18d631a80028c67 0xa316c62d0005)) (q (w 0x18c4001462f8c5e 0x18c6323802c8007 0x5d2016c6450059 0x19c40ba46458cde) (w 0x19be33981748c8f 0x7720bac67502e9 0x1ae419041dd8d02 0x19c639e85aa8643))) (q (q (w 0x16aa339c73f0b55 0x1d8430545ab8e72 0x182e3ae860a8ceb 0xb232ec74f0cb9) (w 0x1d1432c402d8e9e 0x193e397864e8cb3 0x772318c72f0c61 0x1c0432f41dd8e5e)) (q (w 0x194e35986528cbf 0x1c12330c6b30cc1 0x1d1c35f46818e8e 0x19e63a386788d67) (w 0x18b22d5c7470b55 0x1d24323462d8e92 0x18be39d862e8c8f 0x1ada337c73b0cdd)))) (q (q (q (w 0x1c9438f46b78e76 0xe39280028d73 0x1932190c7250641 0x1bd4360464d8dea) (w 0x1b0637a86c88d7f 0x1bca364c6f50db9 0x1bd431946dd8dea 0x1aee37a86ba8c67)) (q (w 0x1a6234bc6a50d2d 0x1a9431a46998d4a 0x1a9618589508c6b 0x29f2379c47713e5) (w 0x169443046f58c32 0x1c161a189ac8e03 0x17b238fc0e51491 0xb4418247258d46))) (q (q (w 0x13b427788e68e5f 0x1ce643686a689df 0x159a39dc8870acd 0xbf418b473d8e5a) (w 0x1d1649e81248e7f 0x1524309474786d6 0x2d405986348e93 0xb8c31b474f824e)) (q (w 0x17c446e842685c7 0x1d7616e844501ca 0x239a3b0c2eb0631 0x1114505486189e2) (w 0x234e469830692a3 0xc1a4d6c5a30b15 0x18ac2f6473d8e7a 0xc2442d85c68c57))))) (q (q (q (q (w 0x27ce31a86de90b7 0x138a524c2510b15 0xa543484a7d82fe 0xe243a2836694ff) (w 0x3844f84745808e 0x2a0e27b8a0c9503 0x234a440c2511101 0x15ec2c085230422)) (q (w 0x149439d457b89ee 0x2a160d082828e77 0x48a543c0dd0861 0xc62544c8911216) (w 0xcac1b44a8b8596 0x1ac4182432b8086 0x2a3e3a585ee951b 0x109239cc7390609))) (q (q (w 0x2c45444a918dd2 0x2a5629185189527 0x225a54bc0ab07d1 0x2c45124a9984a2) (w 0x1aec3904a2587f6 0xf41bb4a9b8a62 0x2a7e2a88378953b 0x14be297852d11cd)) (q (w 0xc6c550c2110ad1 0x93a551c28b0b76 0x2a9618d831703ce 0x1c9c3a08aa30b8d) (w 0x232a551c7410b82 0x221c2b048cb864e 0x2aa62928560954f 0x1092555c5390af9)))) (q (q (q (w 0x1802556c0e1088a 0xa945034aaf84ea 0x2ace47283ae9563 0xcba211c3430845) (w 0xe143aa4ab58012 0x1c8e31b87228eab 0x13cc2b4819b0b85 0x1c7638e8530956f)) (q (w 0xd9255cc24d0631 0x137255ac367156a 0x17845344abb8a9e 0xf74002836a957b) (w 0x97c2cc4abf8652 0xfa22ccc5c10b8e 0x167c2c44ac18172 0x2b160c682869587))) (q (q (w 0x2b1e1a9835106c9 0xd9401380050c69 0xa540ba4ac986d2 0xf7404983b09597) (w 0x2b2436f4acd87b2 0xf641ee80930762 0x2b464728acc959f 0x2b4e35b86f108a9)) (q (w 0xda41b280270699 0x22d62a388b495ab 0x1272388c6370e21 0x127256bc5ef1182) (w 0x35a56cc305118e 0x16442c44adb84d2 0x2b7e168892095bb 0xc22570c8d10245)))))))) (q (q (q (q (q (q (q (w 0x37447a4ae38d4e 0x2b962f184310b16 0x17ba573c2d310a1 0x2c43af4ae98b7a) (w 0x2bb619383dc95d7 0x44618b811101b5 0xc12577c0a901b5 0xd9a442c871110a)) (q (w 0x139c55d4af1927a 0x2a440914af38ad2 0x2bd631b87369523 0xc6a57bc44f093d) (w 0x16442e94af9849a 0xc142f7828b15f7 0x1c0c37c86b11212 0x13dc2bd837b093e))) (q (q (w 0x2b5436289168af7 0x243e48788908d8b 0x17c256ac2a70629 0x113c16e849f1182) (w 0x2bf6126857e9183 0x2a0a57fc03d0275 0xfb42ea4a838a92 0xc144fb828b1603)) (q (w 0x2c162a786129607 0x2c1e22383ef0931 0xc6a584c5470c25 0x25bc3004b0b8572) (w 0xae42ec4b0d8a76 0x2c461698304961f 0x174a589c2d3060d 0x1b2a58ac5a10542)))) (q (q (q (w 0xa842ea46cb8c6a 0x14ec1798600962f 0xaac2ec4b198bba 0x248258ec4fb1637) (w 0xdec2c04b1f85a6 0x2c8e06e81369643 0x17ba58bc59d162d 0xb4c2bd497592ea)) (q (w 0x2aa61c28aa88af7 0xc7c1d586cb0699 0x2b3c1ec8027000a 0x24bc37087cb06d2) (w 0xe1424c89070dee 0x1b2e29e85fc804f 0x7123e5c1ad0a01 0x13dc0c8490783ca))) (q (q (w 0x14ec2fe4b2589fa 0x164414585d6964f 0x2ca637f85668baf 0xf6c1ec800d0659) (w 0x2cae0558126801b 0x18da3a1c7430939 0x1a42596c2250452 0x8442b14b2f84ae)) (q (w 0x2cc62e9831509ce 0xc5a599c15b062d 0x1cd42cb4b35854e 0x139c2714b378d76) (w 0x2bd657a85969673 0x17ac13083bd166d 0x6a42c042618be2 0x2cf60f783189677))))) (q (q (q (q (w 0x26ba59fc6bb0e69 0x1bfc25049af8516 0x12825a1c5611683 0xaec2ec4b4587ea) (w 0xa3c31b4b4789f6 0x226437f85689693 0x235c1634b4b872e 0x2d36058812691af)) (q (w 0x24fa5a7c2510505 0x167c2ff4b51864e 0x2d5632082c696a7 0x17625abc4f709b9) (w 0x7ac2fe4b59856e 0x2d76108831496b7 0x15445afc5e10c25 0xe5c594889896c3))) (q (q (w 0x2d8e2278ad69653 0x4f25b2c3e10179 0x9d42c44b67816e 0x17845824b6984ce) (w 0x16542c9852e96d7 0x6ac03a8aa496db 0x10925b7c0d9027a 0x12341f14b7181ca)) (q (w 0x17bc2c885d496e7 0x2c7e21e8b1e96eb 0x232621e88c91625 0x14ba5bbc2dd0be1) (w 0x27025bcc4f109e6 0x2543484b7b8e5a 0x101c14b8ad896fb 0x39c075863496ff)))) (q (q (q (w 0xa3c17083049703 0xc1412f85ee9707 0x8643224b8585c2 0x22bc5894b878426) (w 0x3b431948af85a6 0xd5429a40e981d2 0x2e2e21f8ade9713 0x2e36166828d0609)) (q (w 0x2e3e109821902e9 0x82a5c8c2950c6d 0x99c2ff4b938466 0x8344c5820e972b) (w 0x262e0e38208841f 0xd9a4a9c0b112a5 0x2cfc2cc49319262 0x2e5e1ce84ba967f))) (q (q (w 0x91c5ccc2b50635 0x2e7615783169737 0xc5a5cfc2410ec1 0x189c4484ba185ce) (w 0x884274885a9747 0x21c0d98a1890b7 0x2e9e0f58600974b 0x12725d4c14f0635)) (q (w 0x7b401c4bab8dee 0x7ea5d6c113022a 0x3943ab4baf8446 0x38423b81249763) (w 0x1d5c35189ba9767 0x5fc0fe46a385ba 0xe5c49289ba976b 0x2ede4808bb4924b)))))) (q (q (q (q (q (w 0x258a5dcc5230acd 0x7ea5ddc1770466 0x1a2c0fe4bbd9202 0x27040de888a8d17) (w 0x1edc23887f29117 0x2f061d18580977f 0x2f0e2c3826b0b1d 0x2c4a0e7c1cf1305)) (q (w 0xa1a5bdc22b16f6 0x7942be4bc5831e 0x208c1cf8772978f 0x20aa5e4c221043e) (w 0x2d844154bcb837a 0x2f3e1688306979b 0x14625e8c98d0585 0x23ba483c521120e))) (q (q (w 0x2ec4774bd387d6 0x11a45e948ef977e 0x176c30948ef91de 0x2f4e2ee8612977f) (w 0x2f560c181811305 0x128e4e086ff0945 0x1a8a5ebc4630bfd 0x18ac2b14bd9889e)) (q (w 0x17642ea84e70b22 0x2f6e48081f88c57 0x7e25eec55117a5 0x192c01946838d06) (w 0x151c4834bdf8c5e 0x2f8e16e87ac97c3 0x2c4a5f2cbd103fd 0xfec4334be7843e)))) (q (q (q (w 0x2fae0bf8b4e97d3 0x240432081f90586 0x2fbe2a5861297db 0x2fc6108817f03f1) (w 0x263e0bb81a1131d 0x2fce141819102f2 0x17b25fac51f1041 0xc44c14bf78a4a)) (q (w 0x2740834983805e 0x14c3b340e381c6 0x1143b74bf98092 0x15a25fdcbf90f72) (w 0xe145a14bfd8712 0x14c3af4b438c46 0xe1449884a097ff 0x37c3d04c018c46))) (q (q (w 0x37c3d64c038f72 0x113c24e4c058f8a 0x151c29c851a980f 0x302e30b85609813) (w 0x1f6a606c38506cd 0x15842b183850442 0x28a63118a28981f 0x19d231dc63b0d9d)) (q (w 0x304616986cf9356 0x824609c1e1038d 0x305e1388588982b 0x15f260cc54d0411) (w 0x1d0c2e24c1b8a86 0x6a40d182088e87 0x2eee2a68bba8347 0xe5c4044c1d8a7a))))) (q (q (q (q (w 0x10fc3d84c1f870e 0x53409e4c21887a 0x101c3c04c23890a 0x101c3c64c258f5e) (w 0x1c3426c4c27904a 0x30ae24789d29853 0x1302616c5370af9 0xd92384c6370e12)) (q (w 0x1543b64c2f8686 0x30ce1c384a09863 0x138a453c48f114d 0x113c4134c358a9e) (w 0x17f261bcc210f4a 0x19e43874c398b36 0xd1419e8a088e1f 0x25ae61b896a9877))) (q (q (w 0x1f0a61ec2b70635 0x15042fe4c3f8a4a 0x310e2d2886c9883 0x174a622c1c31811) (w 0x7ac1044c4794c6 0x127a624c61103ca 0x71c0d14c4b870a 0x13a42b141a382ee)) (q (w 0x2662627c221189b 0x15f24ccc537155e 0x140a557c4f70a92 0x31462bf85830a92) (w 0x109a629c3e1050d 0x13dc3e04c558686 0x315e3dd891b0b52 0x2a9a62cc1b711d5)))) (q (q (q (w 0x2c7a553c6170a4a 0x94a58fc49511de 0x19f434a818702e2 0xb1c00380950c66) (w 0x21dc0fc81fb0586 0x6f418186a710be 0x7ec01182c682e3 0x1a9c62dc85f10ee)) (q (w 0x5c60de830302e2 0x144262dc1bd18b5 0x10f43de4c5d837a 0x318627d84de98bf) (w 0xdd2631c5550c25 0x18441b9437580b2 0x152c2c0437186e2 0xbe40bd82fa86e7))) (q (q (w 0x20c430f884485f3 0x176c45d42fb9282 0x152c2aa85009177 0x31960c284d69283) (w 0xc6a633cc2b0fdd 0xfec3fd46a58d4a 0x7bc4b14c698f0e 0x31b615385d898d7)) (q (w 0x5f2637c4850f6d 0xfec3c74c7183ce 0xfdc4174c7387ea 0x1e2a63acc730f2e) (w 0xc6a63bc811080e 0x31ee11a8c798546 0x31f663a8c771031 0x1ffa63fc343107d))))))) (q (q (q (q (q (q (w 0x1fba640c78907ee 0x54c3db4c8387d6 0x321e2f18612990b 0x2f41434c898ab2) (w 0x20ac1fb87929917 0x8bc1768314991b 0x32461bd84b6991f 0x258a649c55317a5)) (q (w 0x7840f78209031e 0x274c63e4c9582ee 0x326605d83e8992f 0x2bda64dc3f50f75) (w 0x55c3b3879b072e 0xe408d4c9d82c2 0x7ec52e87c28073 0x1ece3d98bfb114a))) (q (q (w 0x29761cd83a117f5 0x327e0d681a70419 0x30e2650c4fd1835 0x176463e4c398bb6) (w 0x10c44b54ca387da 0x310c3a04431886e 0x26a42b34c4390ce 0x21b43aa8727086e)) (q (w 0x164413c49a9870a 0xb142f7809b04a2 0x197446c8909020e 0xe14508409b85ba) (w 0xb4446f4ca580a6 0x26960f589a491bf 0x23ba31cc63911dd 0x178453941338266)))) (q (q (q (w 0x329e24383e294e7 0x1fba538c54914e1 0x31cc63b4ca98176 0x31de2f1858e98e7) (w 0x299a589c61b1625 0x122c3984a6788ee 0x270630b89c08e63 0x26ea5e9c54717a5)) (q (w 0x151c61649bb8c2e 0x26662ee8998985b 0x1c12505c4751415 0x11dc556470588ea) (w 0x29d623e8a74955b 0x2c1a4a8c47512a1 0x11dc44f4b0788da 0x2c362ee8b0c913f))) (q (q (w 0x2e8a5c1c6151705 0x11bc5a14ba388e2 0x32ae30883ea9687 0x313a625c6231895) (w 0x189c1824c4f8c3a 0x2aa63118aa8995b 0x2dea351c6170d45 0x17844784b7b8c4a)) (q (w 0x2f663118bd891e3 0x310a650c1771941 0x11e455f4c438c3a 0x1d563118754957f) (w 0x2ada3a2c47d0e89 0x11ec5124ab78c3a 0x25d630d8974944b 0x2dfa464c46b1191))))) (q (q (q (q (w 0x188c5944b7f8c3e 0x2e1630d8b849653 0x303a5b1c61916c5 0x188c4924c0f8c46) (w 0x254e23d8952924b 0x1d3a251c6170945 0x188c64e447b88f6 0x2a8e30e8aa28e9f)) (q (w 0x26a2315c6170c55 0x178c5e149a988de 0x2c1e30c8b06993b 0x312a606c46f1819) (w 0x11ac5c54c4b88de 0x22be30d88ae9717 0x2f9a600c46f1801 0x153c4784be78c36))) (q (q (w 0x1d56237875491e3 0x2892211c4750845 0x18644604a258b4e 0x232631388c89183) (w 0x1f32657c54f1105 0x186c5734cb1847a 0x304630d8c1095cf 0x1d3a42dc62510b5)) (q (w 0x185c445474f8296 0x15ee313857a9117 0x21424d4c6231351 0x7942a04cb385a2) (w 0xe1c0248368996b 0x492236c46d064e 0x155c4aa4cb79216 0x304e609820692ab)))) (q (q (q (w 0x1f3265cc1ef02f9 0x231424e4cbb8a9a 0x262e0c4898a997b 0x32fe14e82e90629) (w 0x330e4c58cc182fa 0x331640683870efd 0x331e3b283870f41 0x332610481e5038d)) (q (w 0x5f2665c29d0629 0xd0c3ae4ccd853a 0x333e13382848ebb 0x1e8c40888c11035) (w 0x334e133858c99a3 0x20e266ac18f09c9 0x161a66bc80d064e 0x16442c64cd98b22))) (q (q (w 0x32562a68c9499b7 0x15340c7818912c5 0x334e13a8cd299bb 0x337e37c89091375) (w 0x311a670c18f188d 0xa042c74ce38b36 0x339e233842c99cb 0x137a674cce1050d)) (q (w 0x9c42c34ceb8a0a 0x1efc0b3876699db 0x33c61c2838919df 0x33ce41c84e91089) (w 0xb9c67ac2eb02f9 0x33e624287f299ef 0xe9420bc4170979 0x33f621f877299f7)))))) (q (q (q (q (q (w 0xc6a67fc48b190d 0x15545df4d0182a6 0x28de0a28a369a07 0x2e82388c71109e9) (w 0x9542c64d05828a 0x342612a82849a0f 0xc945044d0b825e 0x34362cd85d2864b)) (q (w 0x343e3ba83891005 0x3352688c2550505 0x5fc6884d138aae 0x345e2a2851a9a2b) (w 0x2ca268cc2a70ff5 0xd0c28a4d1b8a4a 0x347e2ed8ac29a3b 0x2bc2431c59110c5))) (q (q (w 0x5a2090c1210686 0x1052578c39f0736 0x9244d14d2187c2 0x348e05c82849347) (w 0x14ba692c4e917f9 0x11144124d27872a 0x8d418a4d298f5e 0x34b627485c29a57)) (q (w 0x260a697c5591255 0x424083809d013e 0x27e66f8c4a813b 0x153466fc23f0415) (w 0x34ce59686bc9a63 0x34d63de84450f35 0x150269bc3891381 0x155c6304d398a42)))) (q (q (q (w 0x104405e4d3b8312 0x154c2904d3d8816 0x146e0f5851a9a7f 0x1d3c3df4d419a2e) (w 0x350e11187668e9f 0xa0a6a2c5031835 0x6342724d47831e 0x352e56e85ee9a93)) (q (w 0x184a6a6c86d0e96 0xc9c5674d4f890e 0x35464368a8e959f 0x4426a9c48d0c25) (w 0x59418d84b90356 0x6ae0b2831a8223 0x2d5a495c5551255 0x152426e4d558c1a))) (q (q (w 0x49a6acc4f71aaf 0xfbc47343d787ae 0xd6c0eb819d0676 0xc1c1848865093e) (w 0x1a9c37b807100e6 0x189c33486630c9e 0xaa40c48286833b 0x22442658bfc83af)) (q (w 0x19a4485893f12d2 0x11c1c4889f01de 0x356e15389ac8677 0x3576243848d1001) (w 0x2c526afc2490629 0x24c424d45758aea 0x1fb41c380490686 0x12cc1b788ef0fe6))))) (q (q (q (q (w 0x1fdc3f8857907da 0x177c21b85d30baa 0x17f4301860f0bba 0x5f43e6876d0aea) (w 0x15d606f87a48937 0xc5a301c125113e 0x9346af89230936 0x126e2cd83150486)) (q (w 0x15bc2e985a102f9 0x357c18a82430936 0x15be2738afa8937 0xba4498c2ed02f9) (w 0x1eaa24dc49b162b 0xb140de8d5f81be 0x180c33288d90586 0x200c1a1881c9ac3))) (q (q (w 0x15d607785749ac7 0x126e24d84fd1a19 0x126a6b2c3430de5 0x10fc3f84d67854e) (w 0x21d26b4c79f0fe6 0x3bc3cd4d6b8c3e 0x225444f4d6d81ca 0x24740fd4d6f83f6)) (q (w 0x35c61748316923b 0x35ce0fd88cf06cd 0x6f43bc80450f85 0x35de0228d6e9aeb) (w 0xdca5edcbdb0ce9 0x121c1f54d79873e 0x312c029886a9af7 0x1d1e23e87469afb)))) (q (q (q (w 0xdaa6bfc6170c15 0x73a6c0c32700a6 0x960fe81f9004a 0x356a6c1c14f0631) (w 0x8841834d5b853a 0x13340cc84f49b0b 0x8040fc87cc89eb 0x361e0bf81b70422)) (q (w 0x2d626c4c2a70505 0x14c4b04d8b89f6 0x87c02288569b1b 0x165c34b873690af) (w 0x2c0234bc25b04a6 0x2c062f7849d0b22 0x20ca6c7c0df10dd 0xda41b383270686))) (q (q (w 0x26e43b487e69b23 0x26e62928c5c8ed3 0x337a6c9c23b0631 0x90418c4cdf80aa) (w 0x365e19383689b2b 0x2bf215ec17b0579 0x109a6ccc5470a6e 0x198c32b48d791ae)) (q (w 0x31260c78c488caf 0x366e0f881eb0105 0x4926cec17f19d5 0x36860778d9f808a) (w 0x170a6d1c1bd1aed 0x111c35d487f90fe 0x32b614b8cac9b4b 0x1cda170c2e105c5))))))))) (q (q (q (q (q (q (q (q (w 0x111c35e42e3965a 0xb8c2cb47378896 0x164452442e384be 0x29260db8d168b2f) (w 0x3692516c4031459 0x9540be4da58896 0x36a638384c09b4f 0x17026d5c5950e11)) (q (w 0x67c3884dad866e 0x7ec00381868e23 0xce42504daf83f2 0x158630483910ac2) (w 0x5f2304cda51b51 0xb345c84da99a92 0x884183888d059e 0x36c60db85209723))) (q (q (w 0x26c26d9c3fd0d75 0x10f42258447070a 0x23144dd89c10ac2 0x1ab4357890912d2) (w 0x158629283070d52 0x26c62b185bb0bd9 0x36d632286791b5d 0x27dc6d783c110cd)) (q (w 0x191448083fd0cf2 0x2e4416786750d7a 0xa541478307037a 0x2ac0914db7911a) (w 0x36ee02a813a9b73 0x127a288c99d0a21 0x113c3d14dbd887a 0x370602981249b7f)))) (q (q (q (w 0x21b43a58ae913ed 0x28b431b873715d3 0x21b437b8b83060a 0x21b4574897a9b87) (w 0x21b43538dc292f7 0x1d442dc8cbc95d3 0x2a6a3a8c5ef12ea 0x242446285ed145a)) (q (w 0x2b624bac6a90d5e 0x16ce3a885b30b62 0x174a3a8c0eb0c51 0x10442ea4ad989ee) (w 0x154c0c58c609b87 0x1c76337871c8317 0x35fa630c0df0f45 0x15fa288c5250a22))) (q (q (w 0x2d5433a4dc58742 0x1ce6238873896ab 0x243a6e3c22b17f9 0x37263d1844f070e) (w 0x372e2f8850b084d 0x352a6e6c3351565 0xabc5034d4b9212 0x236c0944dcf85ce)) (q (w 0x25a46bf4dd1858e 0x167415885d49ba7 0x185c1cb8dbc9bab 0xe5c227890e9b7b) (w 0x375e30b88ef1022 0x1ad26eccb810d79 0x2240028ddb866a 0x17bc1ab801f0786))))) (q (q (q (q (w 0x494091849d093e 0x23143a58109020e 0x1a8443b865f1216 0xb7406f844f058a) (w 0x2b826eec61908e2 0x186423880ef087a 0x99c132892288e3 0x21fe274887e84cb)) (q (w 0x34a570c38b1a65 0x34e13682730036 0x9ce53a86e91415 0x21c2699c43f16e1) (w 0x159a6efc8ef18fa 0x10fc46f4de1872e 0x176c2cd85fe91bf 0xabe1578a4a9bc7))) (q (q (w 0x2e62520ca410afd 0x18746964b998296 0x379e4498a749bcb 0x243a6f4c4fb1a19) (w 0x1ac45814deb887e 0x148c62e4b038cea 0x2e965d285829bdb 0xb126f7c5e10a41)) (q (w 0x2b742f64df181de 0x1d46073875095bb 0x17ba6f9c4030931 0x6f43674df5887a) (w 0x37de11189c08d9f 0x37e6027804b0c65 0x37ee29b85470afd 0x37f60a883a10975)))) (q (q (q (w 0x37425cbc167172d 0x1b3c40a4dff80a6 0x380e44a81fa9c03 0x235a702c43d1a95) (w 0x305c1424e078686 0x16ce2d9897a9c13 0x189c573821315d1 0x504461497b85a6)) (q (w 0x3bc47a8e049c17 0x383e1a18a669c1b 0x144a28dc1df0a35 0x6f42928c5b0ac2) (w 0x88418386a70e26 0x4922b0c62705a6 0x2ed414347138192 0x1a9c055885f18b7))) (q (q (w 0xb0a708c307117e 0x96c54d8e13837a 0xd541de8b3702e6 0x21dc48485f10bde) (w 0x2c7c35386a9066a 0xb4c31383071192 0x9544ef4173887a 0x92c122817c877b)) (q (w 0xb0c04a8b2e9537 0xdc0414b1f858e 0x2c8e01e8b22966f 0x217c43b81fd058a) (w 0x385e54c82c49c2b 0x1a9c331887710aa 0x306270cc0ef060e 0x9545614cdd99ba)))))) (q (q (q (q (q (w 0x386e0e38c189587 0x222270ec17f1991 0xc24626838b052a 0x1c9c2df82cf059a) (w 0x189c43688510d4e 0x38862c88c429c3f 0x243a3e5c7cb1a19 0x139c2ec4e23886e)) (q (w 0xd9a713c3ed1c4b 0x95468f4e298092 0x38ae1c285689a3f 0xa5429ac7230a69) (w 0x214418482cf059a 0x36da391c86d0d4e 0x1d042df838b0722 0x884313886d0d4e))) (q (q (w 0x3744e682c89b6f 0x7e401e817f026e 0x240432081bd1146 0x38967128568939b) (w 0x9b6133826d0505 0x227a716c22115cd 0x37e45c74e2f80a6 0x34c60db8d309c63)) (q (w 0xa1a4d0c3431341 0x49c0bf8e338156 0x242c71bc1ff1c6b 0x38e634f86a10d0e) (w 0xb1a71dc4cd03f9 0x38f60de88a3131a 0x3682069c17901a5 0x38fe30c843d13da)))) (q (q (q (w 0xd7401081db17bd 0xb1c2f880ad015e 0x19044848a150212 0x1c0c37c866d0cc2) (w 0x277a010c0df05ba 0x2f7e15384f7047a 0x1282720c04903f5 0x10f43f84e4390d6)) (q (w 0x391e1fa87fa9c8b 0x127c1fa83871015 0x183c5344e49893a 0x28b41c089329c97) (w 0x242458049338646 0x2c0633186f70cca 0x1145fd84890ee5 0x393e27e85809c9b))) (q (q (w 0x19d25d5c3ed1755 0xe4c39b4bbd977a 0x2912728c49d0942 0x291650f849d07aa) (w 0x29141e483d11521 0x24bc1eb8368948b 0xf5e38186f70cda 0x12841e883cd129d)) (q (w 0xe5c421494f87ae 0x394e02288be9523 0x312c1f689390bb1 0x1d2c5324e55893a) (w 0x1e92532c86d1606 0x3084227879b0916 0x7bc0f38aae9607 0x394e10f8e52955f))))) (q (q (q (q (w 0x392424e83f50ef9 0x1ebc6638b449caf 0x21146628b449cb3 0x2d1672b8e59089e) (w 0x307c3b783850ef5 0x396e0d38286983f 0x1d7c36983cf06d1 0x27ba72ec89110ea)) (q (w 0x122441249ef81c2 0x392624e8e4907ea 0x20b272fc0470ebd 0x11b440f4e618c2e) (w 0x10f41c388009cc7 0x3202732c49d0942 0x399e48789f7070e 0x207a734c4150ba9))) (q (q (w 0x3542735c82315b2 0x92c2c04d51887a 0x49a736c39f09fa 0x39c60588e6f80a6) (w 0x8dc739c1890419 0x624528820c9ceb 0x39e611088509cef 0x183c73dc59b0b0d)) (q (w 0x1bb41e584249cfb 0x221e44385689cff 0x3a063f986270fb1 0x23142e2899b0939) (w 0x1aae35586af10b2 0x3a0e42085371079 0x3a163bd85370ef1 0x5f2743c4890fe1)))) (q (q (q (w 0x163a744c2a9053e 0x39fc5444e8b8c1e 0x39fe52289f71122 0x27ba746c5f70b11) (w 0x10741ed49ef887e 0x3a3e4fb8a890dca 0xb7c5c74e919122 0x37e41458309060a)) (q (w 0x2ac0598bb3050a 0x224454486a71216 0x118c30042df90da 0x395c21f8e589d27) (w 0x21c44cd89f69caf 0x139c590499b8c1e 0x396630785869643 0x1282527c221149d))) (q (q (w 0x25a446285691c4e 0xe1418386ad0d5e 0x18445e04e278442 0x293c37f8c4a9783) (w 0x210c21e88228dff 0x1dfc21e87729d2b 0x317e62f87c89d2f 0x3a663d680e11045)) (q (w 0x16ca74dc6bb171d 0x112435e4e9d85ca 0x142c5fa444d889a 0x293c625841f0a46) (w 0x25a44628125181a 0x1abc0db8663125e 0xc1c4c386a70d5a 0x14c308860f0442))))))) (q (q (q (q (q (q (w 0x2fd621b849e883f 0x1c0c5dbcbb7050d 0x1e9474e88269d3f 0x39fe0778e7e9d3b) (w 0x2142750c0ef1511 0x237c4004ea3843e 0x113c5324ea58f42 0x3a9e4ab880d0f42)) (q (w 0x2eda754c4910f6d 0x2ede3af86750156 0xfb40678e9f10c9 0x20e455d883e9d3f) (w 0x3ab674b8e7e9d57 0x3abe08e80451c9a 0x3aaa756cead0ee5 0x6742d483971272))) (q (q (w 0x209c44f8da3176e 0x87c70882d3059a 0xab43e68eaf1d5a 0xb2c6f14eab8912) (w 0x166c56c4eb19c32 0x3ad62d487771d67 0x3aae3f78e7d1d55 0x2c0412888971429)) (q (w 0x1e944138ddd1d6f 0x3ae64b589571cfe 0x198c43b8e171429 0x37c16883070d4e) (w 0x3af6128886e9d77 0x39b440f89df0b52 0x8845e488231406 0x12243e686110422)))) (q (q (q (w 0x1e9416880df1d76 0x6f45214ebb8912 0x1eac3d482510b52 0x39b46fd8a0313be) (w 0x84411087ad073e 0x39fc21b843f1d62 0x55475c8ebb01de 0x1f3430884891d56)) (q (w 0x24e2736c2ad0fde 0x139c2d483d11696 0x6742ec81271cba 0x20343bf8cc51d3e) (w 0xab470882d3059a 0x49274fc11d17f6 0x112c05a83811bb2 0x1d7c72e890b088e))) (q (q (w 0x3aae169889114ca 0x16a43bb83a31405 0x87c3b7877f1d56 0x2fec74f82110fa6) (w 0x281450a4e9f823a 0x1e8433188c5089e 0x1a9c357880d1d4e 0x255c708830700a6)) (q (w 0x16a42bd8804940b 0x3a9c3d08809089e 0x1ec2753c611101a 0x242c09280df1d56) (w 0x2c040924eb19122 0x1eb44218c05089e 0x2c0472a4ebb823a 0x1fda72ac6630dee))))) (q (q (q (q (w 0x13dc75fc1bd1576 0x3afa760c7a9163e 0x113c16388391272 0xc1472a8ec101be) (w 0x199433188d90d4e 0x219249cc957055a 0x280c1bd83d787ae 0x494093896707a2)) (q (w 0x3ac42d48ebb1272 0x84c1088957023a 0x88475380530432 0x5f249cc2ad140a) (w 0x55449c43bd877a 0xf5a502c7cd1d3e 0x14c3f643d787a2 0x22ee12888ba9cab))) (q (q (w 0x30b274fceb312b1 0x39f45024ea7964a 0x2d2a502c7ef1cda 0x19dc68683ed09ce) (w 0x24b42f78cc49cdb 0x175448488c50b22 0xc1c1f686a90d5e 0x5044b589571242)) (q (w 0x24863db848b0926 0x15ec53285a90eed 0xb4c0a0848b12d6 0x1f4c10f877f0ece) (w 0x1f02490c6111242 0x29943e285a90af6 0x1ee43e4844f1c4e 0x5540a489570f36)))) (q (q (q (w 0x248615686111242 0x389c1688e6d0ec9 0x208c46f87ac925b 0x24b660f8ea5125a) (w 0x1a24369846d1d3d 0x1d943d0804903fa 0x3943d04a6585a2 0x3943b94e279002)) (q (w 0xb1471380490eca 0x1a9c42f887703fa 0x24b64968a65060e 0xb440728eb510dd) (w 0x1f4c10f87650ee6 0xa140bf8251125a 0x504245812f050e 0xab475489210f6e))) (q (q (w 0x24863e687ef140a 0x2484496c1490f6d 0xb12490c7f3140a 0x239a4c6c1fd131a) (w 0x25c424e82950872 0x1a9c37b8393071a 0xfd444f8663033a 0xb3c42288270efe)) (q (w 0x39421c6c2d3059a 0x1dcc4138b8107ea 0x231453d8125104a 0x2d435386af0cc6) (w 0x87c1c688bf060e 0x20921c6cead1d5e 0x55461b8e7f1d3a 0xfd45c54a05871a)))))) (q (q (q (q (q (w 0x21c41458bb694cb 0x10dc2ff85911d3b 0x169c30782cb13ee 0x169c428882507ea) (w 0x3a7e08e88251c9a 0x1146d083970339 0xa544734ea58efa 0xfd46b588710722)) (q (w 0x17fc2c88ea50b4e 0x183c16582cd059e 0x39fc21c843b086e 0x1df43318da09d4b) (w 0x214418385a70d4e 0x1df46d18e829d5b 0xa1c0bf80249d07 0x2ac05a80b31202))) (q (q (w 0x2a2433a828b052a 0x3a0c2d383f510e2 0x3a942ff86010b22 0x10dc75682cb059a) (w 0x183c74f80ef1cfe 0x2d541668b8e804b 0x242c53d81f51bf2 0x3bc54488910166)) (q (w 0x87c3be87730b4e 0xcc45664025804a 0x18d436f844d1d07 0x2d4059804b0dbf) (w 0x231450a812510ca 0x1a9c35786630dc2 0x37c56f83070892 0x1e942d383f505a2)))) (q (q (q (w 0x37e45654e9f904a 0xb3c53d83091597 0x2cc48586b1059a 0x2a24448867510a2) (w 0x10fc3d785a71d4b 0x3a7e74f80ef1cfe 0x14dc41081bd16a9 0x169c16880df0afe)) (q (w 0x20943d28bc91046 0x88410884890c22 0x3ab61808b549793 0x139c3a081bd0b8e) (w 0x37ec6bc886d0f56 0x1eb42d383f5073e 0x3bc73f843f0f5e 0x3a7c10882211792))) (q (q (w 0x1f34502802502aa 0x281624489210fde 0x2d5448581f5113d 0x3bc169889115ce) (w 0xb4475e82de9d5f 0x36843ba81550f4e 0x207407788911216 0x1f342448a05121a)) (q (w 0x394216fc9210fde 0x198c46281251702 0x394c35386af016a 0x3972502c2d317ce) (w 0xb4c40688fb198a 0xf44502877c9ca3 0x1ac433a85a711f6 0x2fec7288307117e))))) (q (q (q (q (w 0xf5c72e48bf823a 0x202c1c3819d024e 0x2e8a0cec2cd0efa 0xfd474e43d79216) (w 0x17fc2c8819d0b4e 0x4745fd860f0596 0x2c642d3883c833b 0xa7c0de817d10a2)) (q (w 0x67470889870552 0x4745fd88bf08ba 0x22fe180899a833b 0x1d445c34a058596) (w 0x2d4336828f024a 0x169c5ff86750e72 0x25ec3bf8a05170f 0x1df43b785a707ea))) (q (q (w 0x2fec0ce821f0432 0x47424987ef02d6 0x6763e6892105be 0xf5c09282bf1779) (w 0x1e842d3805307af 0x2b9a4bdc2d10f5e 0x2ef6405880d0b4e 0x37c3d785a710a1)) (q (w 0xc1c3538663024a 0x112405986de9ca3 0xfd456f8a1510ca 0x12c40587a10b4e) (w 0x2314728804f00a6 0x1a9c35786630dc2 0x266a36fc97b060e 0x1ebc2d3897b87ea)))) (q (q (q (w 0xb2c4ab82d10602 0x4945c38c0295bf 0x169c08e86750cda 0x20246fd88069ca3) (w 0x395472887fa9ca7 0x6740aa86df15be 0x106c49087ef0f9a 0x1fcc08e82df0926)) (q (w 0x2e2a16fcea9033b 0x1e84400876f043e 0xfd40a0848b0292 0x1eda36fc80b0f72) (w 0x29943b94adf8282 0x1eba532c77d0eca 0x21d246fc82511be 0xe1c46f85a707ea))) (q (q (w 0x2b7c0b5848b14ca 0x24840ce82df0dbe 0x32ca36fc7cd0fde 0x5540a4879b1236) (w 0x1b7e490819d0dbe 0x122c3b988731cad 0x1df43b385a70282 0x11345a4830491bf)) (q (w 0x21b44fb83810d4e 0x24b446f4a6590ea 0x1f3416f86df043e 0xb7e0ce89210fde) (w 0x1e9c3ba82d11d45 0x24343df81410292 0x1f34490819d05be 0xb7e31387f2833b)))))))) (q (q (q (q (q (q (q (w 0xa0c0678b250bb1 0x67236fc2ad050a 0x34ca0cec7d905be 0x2e41f342df87a6) (w 0xb4c20f48df881e 0x107e31388271046 0xa1a490c3fd15a5 0x25c4496c17f0516)) (q (w 0x198c34386a703fa 0x29ec10f89718cd2 0x12345fd8d5d0ede 0x219256fc627091e) (w 0x112c46289750b62 0x1abc0dc81bd088e 0x2f9c4c4855d0b66 0x209c20f82d315ce))) (q (q (w 0x107e1c3821f0c4e 0x127c432835b1241 0x1bdc1adc071145a 0x189c33486630c9e) (w 0x23141ad45b1870e 0xd6e1c386270ca2 0x1a2418382bf03f5 0x16c4092835b0d5e)) (q (w 0x189c412841f0bce 0x25c471742bf843e 0xafe313821f057e 0xd6e0fe892d0611) (w 0x189c30782d31c19 0x2684742441f91b2 0xd0c3bc45b18a46 0xdec1b38a731243)))) (q (q (q (w 0x107c3bf85b10afe 0xd6c10882210fa6 0x1a9c5d185a50eee 0x242c38a86870da2) (w 0x38bc33286690cc6 0x2b7c15f87730efa 0x184431388df0172 0x1f342468bfb090e)) (q (w 0x674247816b01fa 0x5fc05c8a6082d7 0x251c05c835a857f 0x1a1c35381fd057e) (w 0x38bc10f86690cc6 0x5ac401881d0eea 0x123424787cd17f6 0xb1a0b5c19d090e))) (q (q (w 0x1abc350830703ea 0x2241ab8dda857f 0x215424f849d077e 0x242c46281070212) (w 0xb4421f82bf0cbe 0x12c6ae8e270f42 0x121c246804f00a6 0xd5c6e640898c4e)) (q (w 0x127c24e83b30132 0x10fc6998109058a 0x357471387a105a2 0x189c243848d078a) (w 0x6ec1be8032857f 0x1134160849f0212 0x2e3c31b82510c9a 0x864145828f1a46))))) (q (q (q (q (w 0x37c18383050426 0x35743d28a2d05a2 0x236432e8627104a 0x198c37b86a70cca) (w 0xd5e24380890c06 0x24d446c865d057d 0x180c33186f70cca 0x36ca15fc4870112)) (q (w 0x28b4533849d067a 0x10ec21c86ba877f 0xc121dfca2d077e 0xefc5c7828f059a) (w 0x348a20fc6270f5e 0xc14162828b04a2 0xd6c20f82d1089b 0xd5c07782bf0172))) (q (q (w 0x1a1c35386f711be 0x19a433188d9126a 0x189c04486030cca 0x1940ce84870f9a) (w 0x2263f9816b02aa 0x198c34386a706b5 0x2243db416b8cd2 0x2263ec819d091e)) (q (w 0x38920cec6271c21 0x1ccc15fc3ed092e 0xd6e1228b3686af 0x282431a80b307b5) (w 0x16442e083370d7a 0x10dc21d84390bfe 0x27dc43a88590dc6 0x494076860f0eb6)))) (q (q (q (w 0x19d43af866d016a 0x676029819c883f 0x5f22d8c2e10e6d 0x119c219464d84d6) (w 0x1fc475787fc8cbf 0x150430047d38c4e 0x10f40778a44925b 0x189c3fe87f10fa6)) (q (w 0x1fb43f787cd0912 0x29417881148fa7 0x1f4e73e87d2814b 0xdec3fc82111405) (w 0x253c2b0819d0fea 0x1fdc75582d30b52 0x184430789070ffa 0xab43e680530c4e))) (q (q (w 0x25c60d28286833b 0x199446c88bb0591 0x10cc0de80dd024a 0x67422e89070fee) (w 0x1f4c1af80530926 0x1f3408e86110c1e 0x189c75c419d8fde 0x122431389388fa7)) (q (w 0x1f4e15687cd0fa6 0x1f4a45dc43f1cfd 0x6763f7819d1cfa 0xc223e9c29f1a11) (w 0x1aae313860f0d56 0x2094422843d1cfd 0x209c0778ea49273 0x25d62d3862715ce)))))) (q (q (q (q (q (w 0x5d436c8e831b49 0x111c14786e50c8a 0x16cc39c8ba310ea 0x169c313882705a6) (w 0x7d4756473987ea 0x1d042738a7b0b8e 0x2e8c4368d791216 0x1ce437a80ef1086)) (q (w 0x84411082130432 0x24e42d383f512ea 0xe362448627071a 0x1ce63138e8f1745) (w 0x324bac7d51079 0x2e4456986c3076a 0xd4c37286b10722 0x2e8c33a88751c3e))) (q (q (w 0xfd42d3862713ee 0x362d385e71b6e 0x1b1c0de834b0a25 0x2edc33788210096) (w 0x180414582950a6e 0xb3c16683090e46 0x1ac44ce83530596 0x182c43a8851086e)) (q (w 0x189c30789f70cea 0x3f400688230bce 0x1f34313835f1d3e 0x3624483f50b4e) (w 0xf045c786dd08a9 0xd4c2e085c704be 0x27dc43688750e82 0x208c07e8d7909ce)))) (q (q (q (w 0x3410882211792 0x189c24480250bce 0x361fa85a70f9a 0x5f400b81a10109) (w 0xa141438d9b04d6 0xb2c14585ff0c02 0x19d435888510612 0x28145aa40178c1e)) (q (w 0x29ec01e801703ea 0x10dc055890b06f6 0x39fc39c8ba310ea 0x169c1fa800d01de) (w 0x12241c680250ff6 0x1fbc31387cd0112 0x6e4161400d833a 0xa54142825102ea))) (q (q (w 0x5f200bc28b051e 0x2cc54440258a7a 0x13c6fc875103eb 0x19140ba8bb70c4e) (w 0xb34355828b052a 0x169c31382cb059e 0x169c5de885107ea 0xf5a1a5c7cd0c4e)) (q (w 0xd2c02988510c4e 0xd2e2d386270f9a 0x21c41be83c115a5 0xfd42d38e5d13ee) (w 0xb4416983011266 0xe36029841b0c4e 0xe340298627170d 0x124c3fd834b0fda))))) (q (q (q (q (w 0x4743f7819d001a 0x12343f6400d8f9a 0x189c21e85b2833b 0xe3624387f08697) (w 0xf9a1ebc2d10ec9 0x9546914455881e 0x237c3fd45b3853e 0xefc5c746ab801a)) (q (w 0x1bdc33289350c4e 0x38bc0b58e2f0cc6 0x189c166819d00a6 0x34355838d0172) (w 0x1a9c226416b8f9a 0x38bc332866311b2 0xe340b580ef033a 0x3600686270f9a))) (q (q (w 0x7d20b5c2a91589 0x3a60278df901d2 0x3aba0cecb790ad1 0x189473c41f58c36) (w 0x21bc54c8128871b 0xe621dfc8911216 0x7fa1ccc6b70dae 0x6f4367844d97d6)) (q (w 0xb0a355c6751202 0x18446a4444d889a 0x3600687f28d8f 0x1b5e24484910f79) (w 0x1b5c3dc848b1001 0x1c8e30884e48dbb 0x1ce6308860f0a41 0x37ca46fc46d106d)))) (q (q (q (w 0x123c3db49338702 0xacc2ce85d49313 0x24bc3708ace8567 0x16041bd890e9407) (w 0x281631382110c22 0x29166d283231599 0x2986313830115d1 0x2022567c03d03fd)) (q (w 0x1ea256fc8070a4a 0x343db4ae9864e 0x1f1c2d287c0966f 0x2de622e86009693) (w 0xf1e61783c70845 0x2e1e1f9838110e9 0x2e1c1f7837d1d35 0x189c16689f7121e))) (q (q (w 0x2e4616987fc9717 0xb0c0db87390fed 0x9443208b910d9e 0x2cdc05b82850cea) (w 0x2e8e3e68627055a 0x9440fe8b2310dd 0xa2c143828502fe 0x2dc5c88b238606)) (q (w 0x189c33a89010d62 0x10ec21c86bc977b 0x203431b8b8b170e 0x189c16682d3104e) (w 0x20325e4c2190426 0xd2e36e880b0696 0x5d450286d91489 0x16542c984e70c8a))))))) (q (q (q (q (q (q (w 0x29841fa88710b8e 0x224437288251046 0x1b66313886d0e82 0x164c24c837d11cd) (w 0x1fec1fa89330b2a 0x231436c843d1aa2 0x26da36cc6271122 0x189c4fb493386f6)) (q (w 0x5c5c386ba936f 0x281631386750c82 0x2f241a586d90ff9 0x2ef411082130432) (w 0x2e8c3db84910916 0x1fbc044800d0f9a 0x1b661fa89f68697 0x22a44304a458c4e))) (q (q (w 0x18042c885230b82 0x10dc21d84390bfe 0x1c9c1fa860f148a 0x2186313886d0e82) (w 0x1b8450183b507b1 0x13a401385690e4e 0x9e19383f5070a 0x388a370c1b70e71)) (q (w 0x14dc6fd860106f6 0xb344304a038c1e 0x1ac45914861859e 0x27da522c6751202) (w 0x14dc530c601086e 0x201c1fa88611012 0x189c30786dd1016 0x183c72389a890c3)))) (q (q (q (w 0x5fc3708bda9353 0x19d44e6883b050e 0x16445934b23816e 0xaa414f887102fa) (w 0x20ec1fa8b230516 0x19d44e6860f1082 0x1b643fd42a9816e 0x1fdc29b8601086e)) (q (w 0x291443089a90552 0x2dc248860f139a 0x36b2154c6270cea 0x17fc6b586bb0b22) (w 0x10ec21c8301002e 0xfd44db899b086e 0x190430786dd1016 0x189c43687410cea))) (q (q (w 0x218631388be802f 0x9442fe89af0509 0x183c4d086cf0a46 0x94437082c2917f) (w 0x19d432080b7050a 0x14ec53046e19d12 0x218445f883b0dc2 0x183c420882307ea)) (q (w 0x21b43a080b70916 0x884313860b133a 0x20944d0883c90c3 0x10dc300852312f6) (w 0x183c1808b8b1406 0x844313860b133a 0x10ec21c8a04917f 0x20841fa89b712f6))))) (q (q (q (q (w 0x25ee45f8627107a 0xa2409b817f159d 0x1b3c5aa825101ba 0x4de33a8901037a) (w 0x22fc09b88bd12f5 0x183c154801710c2 0x122c24886270c22 0xd2c59b8e7d016e)) (q (w 0x1fbc044800d0f9a 0x20fc21e8820802f 0xbdc0f681128553 0x22fe3138a6490c3) (w 0x25ee308860f0a31 0x26a631380b71489 0x1fe24d7c2cb0f9a 0x84409b87f71d4e))) (q (q (w 0xab405b82870442 0x1f341658627135e 0x26de29b897a935f 0xbcc3d64a038fee) (w 0x20ec37083f5117e 0x4dc50188411012 0x12441658627016e 0x1fbc10c82130442)) (q (w 0xd2c59b89af0f9a 0x26a209bc089002e 0x1b1c0be434b8596 0x2cdc09b834a8dc3) (w 0x262404487cd002e 0x3943d74017801a 0x169c73e87fa826f 0xab40c882868697)))) (q (q (q (w 0x18445ab86111942 0x1fe43078be1016e 0x1fbc1a582210422 0x169c3fd87cd002e) (w 0x343db80170fde 0x20e40b9881e8697 0x157424585a70b52 0x2a3a0b9c61116ae)) (q (w 0xb4c21e85911c2a 0x189c41c8c47103e 0x385245fc17f0916 0x1fb24d4c7271722) (w 0x139c4d487f91c56 0x9440b988bf09ba 0xab4143828502fe 0x189c3088e7d016e))) (q (q (w 0x1fea0b9c4910b52 0xd2c0b988bf8b4e 0x5c04487cd0fde 0x344c4800d0f6e) (w 0x5e0798632801b 0x362006c00d0fe5 0x3c400b408992e2 0x3c62ce85d2802f)) (q (w 0x16a41ed832507b9 0x1af4276859881e7 0x3a431a84390e6a 0x3cc05986f513ee) (w 0x1d041fa804f0096 0x16a43ad86e310da 0x3a421d89f681d3 0x297a074c3f50b52)))))) (q (q (q (q (q (w 0x343ec40f3837a 0x5ce21f8a0a801b 0x10a2192c1ef0af9 0x29ca1a4c0ed0692) (w 0x23742f5434b83ca 0x77e0ef817c89db 0x16663dc8d970f81 0x16640928e5d1805)) (q (w 0x55c0b08bfb183e 0x182c36886750cda 0x1ee41c387668e6b 0x25c6029880691bb) (w 0x35aa4d4c0df0249 0x1f1c24383871936 0x206a4d7c7bd0ece 0x20f2501c7711b92))) (q (q (w 0x281641f883b1ace 0x29161a180e10e89 0x1de252fc3f510e1 0x1dba530c7c31b42) (w 0x26a2532c7b91b42 0x201c3e187ab00a6 0x2a3e02986029353 0x20f2567c8010f7a)) (q (w 0x2c8e419883b1a5a 0x2eca59bc1bd1079 0x1dea5c5c43f11a2 0x90c0be4ba38ad2) (w 0x1eea5e4c249177b 0x19b449781250b32 0x1f125f5c7030dee 0x183c5b44c9b9a86)))) (q (q (q (w 0x1ebc5d8882496d3 0x1d5a659c83d108a 0x21143d787c701be 0x29f627b8a7c9a13) (w 0x350e31186191085 0x20ea6a4c8a3100d 0x138c4194d79837a 0x15a428584e7099e)) (q (w 0xd9c1b48d790ace 0x7f46a481fb02fe 0x182c39389010da2 0x142e308886d0cea) (w 0x1de43bf888b0ef5 0x366e44f87c89a93 0x2e726d6ca030ffd 0x1244454b9d85d2))) (q (q (w 0x36ce40187751a1e 0xc6c18b82491629 0x2dc1434db7854a 0xbb45ce817c9b93) (w 0x284a5cec2a5062e 0x20543d583f501be 0x201c41e87c30ef2 0x6f45e888a29b9b)) (q (w 0x2fec4a28dcd17a3 0x2e405b82511a1a 0x6b40d082870506 0x8446db8b9d1736) (w 0x1d6418b831b0596 0x121c4104b9d854a 0x187c1c38b8b1b9a 0x20f43e187790f56))))) (q (q (q (q (w 0x2b6c6914db7900e 0x3340da4adb8172 0x37360c6816b09f2 0x376e3e6889d0d55) (w 0x2e414381a71781 0x37c1c3893e9783 0x1ebc3be8819064e 0x187c4a1895f1016)) (q (w 0x359c6db8bc11bb6 0x1d640b0814b17f6 0xba40be8dcd0596 0x1f345ce831505da) (w 0x22924afc00d054a 0x1f343058bb70d0e 0x2b0e3078ac29783 0x90c1248df382fa))) (q (q (w 0x312a4afc00d12be 0x284c4b486f7057e 0x88c06f86690cc6 0x1eac4d48db70c46) (w 0x201c41d87c30ef2 0x338c1434a1397f6 0x5f433b80cf02d6 0x49c46d82c29c23)) (q (w 0xa0c05582511c2b 0x246c0be818d02d6 0x1f346ed81bd0d56 0xb2c509800d054a) (w 0x257c17682e91c22 0x2e740a5816117f6 0x3415287590f9a 0x1c0c0de89aa9c23)))) (q (q (q (w 0xfb456d49ab8942 0x9440be81a51356 0x384405c8d23050e 0x52c4af8a13183e) (w 0xa943ac8b9d02c2 0xba417682cb0f9a 0x1c4c3e241a5801a 0x6943118d79180a)) (q (w 0x52c4af8bfb0596 0xa943ac8b9d02c2 0x93a0d2c7cd001a 0x3102389c17902f6) (w 0x30e24d5c60f0b36 0x26ae4d58adb83d6 0x128406f83d10f45 0x242c4628125024e))) (q (q (w 0x2f0448d88a30d12 0x8443ac8a130f9a 0x307c0d283151356 0x5840a58bfb12be) (w 0x1f3400682a5173a 0x26ae5fa860087a3 0x93c34481eb118a 0xa1c0bf81a103fa)) (q (w 0x2fec30783d10172 0x5844af8c1f0296 0xc5410887cd173a 0xf4600682a5034a) (w 0x30143e288ab1145 0xc5410883d10c46 0x2fec4af8a13034a 0x1d645ce81610296)))))))))) (q (q (q (q (q (w 0x69600682a50f9a 0x2c021e8c16115f1 0x1eac4d48db7089e 0x315a4afcbfb107e) (w 0x6f436782c31c72 0x7bc4cb4a138f9a 0x3284133817d173b 0xc6c18a86110dbe)) (q (w 0x69400682a507a2 0x315e5b4817c97eb 0x284a6dbc60f1359 0x7bc2be8db704a2) (w 0x376c6e68c5702f6 0xbf2509c2cb0c22 0x284c6918267173a 0x18440d2895f17ea))) (q (q (w 0x2fec18a82cb02ae 0xa941e8831b0296 0xb0a509c7cd001a 0x6f406f825113ea) (w 0x28143d887c90dbe 0x284c30f861905f6 0x55c0a582cb17f6 0x6943e6831b062a)) (q (w 0x3415283d10aba 0x246c4d787b893eb 0x2fec56c89610836 0x2e405b89df0926) (w 0x9d4133817f0156 0x1f34187826d01a6 0x90c1e8817d0422 0x3415289f50492)))) (q (q (q (w 0x1eac16e895e935f 0x95436f495f907e 0xa144858b2a9427 0x246c45182550d12) (w 0x257c5e08a130b66 0x270a2d9c7cd17f6 0x6f445180df04a2 0x28143d887c90dbe)) (q (w 0x16cc30f861905f6 0x26bc18b814b17f6 0x90c124817d1b9e 0x15741e889f50422) (w 0x69400682a50f9a 0x2e6c6e7817c8b67 0x58418d831703ce 0x1f0a4d7c2a50dbf))) (q (q (w 0x27024e1c8071b1a 0x27d66018c05070a 0x14c3e44a139c7a 0x23641638c0313ea) (w 0x2fb40fc87330d0a 0x1c9c5094b2b837a 0x7f44b0885f0f92 0x2ac05b89c31656)) (q (w 0xbf4136817f199e 0xb2c0f38211135e 0x1f340b083170636 0x16cc0d2800d054a) (w 0x20544a7875e935f 0x1f124e1c8070f86 0x270a509c7c91116 0x2dc1288bfb17a2))))) (q (q (q (w 0xa1c14180ab0172 0x2a9416582110342 0x1f340ab8a070636 0x270e60f8d43054a) (w 0x2a94595c1a1050d 0xa940a580b70636 0x23640de844c973b 0x113633486870cca)) (q (w 0x2f925e0c0ab024e 0x9440bf8bd1837a 0x2f065e08285050e 0x284a5f2cbfb1936) (w 0x2fec60f8be51782 0x19a434388a29783 0x84450980ab024e 0x2fec5e082cb062a))) (q (q (w 0x270c5ce8d4312be 0x26bc60f800d054a 0x2f963e681a50b66 0x4944fa80ff0f61) (w 0x1944485872700e2 0x5fc0fe868910be 0x35245098be5050e 0x2f0416583150422)) (q (w 0x270c5ce8bfb12be 0x16cc6a189af183e 0x3415287cd034a 0x1ffc2278d7c81ff) (w 0x2e440b881b0f46 0x121c40f41a58156 0x2024111876e8b67 0xca3))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(6,8265145753303577206878),(8,5679292589441038684265956960772106),(9,84629271881429188815798289),(11,222657211752454),(16,7160007540521496982194983079714832),(18,1139543212782157992),(19,1427412408979954727861745754295985419078721584),(22,126033247002113479417102347),(28,66497856829283426775498896),(68,7969822195093433688214),(77,8458230325794783869926468705558554),(78,5760432126539666074735619711574022),(79,37783101309056312685486140),(82,76472675473257231524511897),(100,157783945461786),(105,6973684499365963677840),(113,85837127803408787347546131),(116,21270102359165663830893963223993933839),(120,136904768422069),(121,11585037213480861949983),(127,579423646459632081952052093022),(134,1013416029702004872),(136,68010268680575252851663001),(144,2170450587824128617940058913292302),(153,113810125021279),(155,1116978477548658715),(181,127004935659670),(184,316944992586160599706234126383),(185,104576031436796394391986205),(186,222104838832168),(197,1121525515335098537),(206,61147084264056981564232900480975929392),(209,1071985366591201449),(210,343044506874742180538753818352605949452319),(213,1013416031379914905),(216,1049444827861950624),(231,18438037404183536125165574),(235,96218610081942),(238,128452353101016640017219596),(239,98967926169768),(250,37783285717946954278101023),(263,1071985365920039054),(304,7707632599821051386424524930646088),(306,1085473625216540847),(308,12013764757),(310,12685058214),(312,138555110105273),(313,264946977058585738129508089873),(340,9298212975316300472413),(343,1013416031648391321),(345,136903694655641),(350,1116998273120706712),(351,7464543283898689413105390367481904),(363,1711436585998581813),(367,856690476307708424146385428509),(368,1842040971433844776),(369,36272091635505065020039217),(380,138551351550108),(381,138555109933185),(400,220457719136328),(402,8892402627795351896237),(405,100949106390483070995275783),(413,2596428234849600563040934032564241),(420,104576031423285595711201291),(421,129208119828651),(427,8762617498532396320238014449786928),(429,72845455256526777952116878),(440,13960339598),(441,1085495067505451184),(442,8781650092566125076625),(454,4353940559834756120623),(460,33853465102418673146593296),(467,8855446076609973706895),(478,1035929081043321000),(479,455600624437102582044324741134),(483,454638512247895626653490489576259240722511),(488,1085473625417654417),(491,702640711069573136),(523,74961702850856957110386840),(524,136354476048599),(527,23112481429298148585518076039380785701330452996110),(529,38689980141205272815878223),(536,76171551016686865574215773),(550,10589259819468617801742),(554,136903627317398),(566,100949106403997718168330257),(568,4612122917624390869014),(573,15090724729618677481482),(589,1139547611097211064),(593,309519165923789313520106602544),(630,12802616916633994494044),(631,36573880323514957748928556),(634,13282196230454150496295),(645,326709956686465045314610223356383863365646),(648,37783285803524145506140202),(653,1126030764498362541),(663,37783101318056363772248104),(666,37480832969660159670714408),(688,37783322697012292857897007),(695,136901546647657),(698,119857236664347),(701,5050916750347810714691142700204097),(715,16778174515),(716,6774894322303238501191729339940878),(725,1751966233731579990),(728,37782510950181813489213480),(729,1035950524270952538),(735,1020099166546597750554042572848),(744,1121530463808970968),(747,1121523865060548665),(765,139104597410012),(769,10552519480648845746190),(772,4612145440021715591240),(773,233105055989854),(788,213856219643910),(789,616559428347343398083389521968),(790,216055242899462),(791,218254266155014),(792,128451098641342737766514699),(793,222652312666118),(794,224851335921670),(795,224853617901608),(796,12953313375),(797,12359850011322946732070),(798,930969599633477189228986564633),(799,1292559484488826894),(800,3547451),(801,1121515066820534441),(802,213308745809960),(803,216057524879400),(806,134702188298408),(807,3481873),(808,8855364976073895190575),(809,3547409),(810,2269453),(811,2351385),(812,3449113),(814,3416349),(815,9298285036216457068698),(816,3547421),(817,3383583),(821,4722897959304802025486),(822,3547423),(823,218256548134952),(824,1801505829632655446),(825,1819520228142137430),(826,237503102500958),(827,139104932790456),(828,3186983),(831,162183602864200),(832,3187043),(833,1445681871819456550),(835,3481903),(837,316946806048744545341571121166),(840,234215221122891794),(843,540496282352246802),(844,3350841),(845,1914089222441615402),(846,911162558709718156508953706535),(849,37783101309053560886108186),(850,8818412965877446467744),(853,455600624437161147533124558862),(856,3547457),(857,3187015),(858,3099395317538511470598),(859,218258695880776),(860,3285357),(861,222656742391880),(862,224306009833544),(863,3318087),(864,3318091),(866,55497418992198156086805039802011418694),(867,15503974569),(868,3318099),(869,9335178535360469106861),(870,3023183),(871,38689980141206370246869039),(872,3481935),(873,3514703),(875,122609438769182),(876,38690090871212059954741335),(878,122601586933790),(879,869295893689606289),(880,127008559759532),(881,3449175),(882,3514711),(883,3383643),(884,2842911),(886,3514715),(889,414381198463459350),(890,563014831117656152),(895,316946806196395083316316348463),(896,299615645461932319830211756057),(898,100949254004974105169363023),(900,459421591307386920),(901,3449191),(902,3481959),(903,2957607),(904,36271648864101102483046444),(905,1080963428250927248),(906,3416427),(907,123708950962321),(910,33853944816841031007174696),(911,1414199008578387997),(913,15503974566),(914,11622025295916583190588),(916,14020628948305098670140),(918,3023169),(919,1441222253865271325),(920,986376289995956366),(922,21925089426086116028827335574068697368418256085039),(923,1837537373954220104),(924,15772410026),(925,316950433342860874519413391408),(926,38689795678261536532955184),(927,76169447907695388920119452),(929,2596448046424512636449282098659384),(930,4169319985712931749905),(931,2914918868503522131982),(932,137455128600798),(934,38690238445175095931158620),(935,58490575552181036640198996534233907230),(936,213857092198406),(938,4353940561485835731023),(939,11585118287070046167066),(940,1139516820946133145),(941,230906032734302),(942,316950432973898964300431220765),(943,4722897959304801992718),(944,869291496716894365),(948,8855301942176215605295),(985,50183428032612280043765248886275702814),(997,9335174029561080250545),(1000,554655474912231328254576558126),(1001,12147957910),(1002,1116988373153439787),(1059,8264925050529462878257),(1060,11142049619144025038865),(1061,2629919),(1062,9150621011627119288416),(1063,9150621011629736509529),(1064,4722897959307084005424),(1065,9150666047626010296409),(1066,157236269932566),(1067,316941062212147251161759662097),(1068,3449209),(1069,299617156988168737889093877807),(1070,309521583996834513706558095408),(1071,3383599),(1072,5111711971772919535653629929406612),(1073,4969507302119076223062225537597496),(1074,12986944725439260139551),(1075,13872496542763753201752),(1076,2892063),(1077,1589822347588845582),(1078,227057742037086),(1079,4722897959306748379162),(1080,38690090871222505315172408),(1081,194072393203806),(1082,4722897960958297833552),(1083,3383611),(1084,2892091),(1085,8855473062466563088465),(1086,8855148803293056737310),(1087,316949224417054773988259774520),(1088,10066796595),(1089,136355549921511),(1090,435603471565315064417894124929123397148728),(1091,38689980168233467851178032),(1092,37480722275684918531293224),(1093,37783101309046963883597838),(1094,11806492730053185962031),(1095,8855419025868775497821),(1096,235304079245406),(1097,157788509487198),(1098,2482463),(1099,12349489175),(1100,12987016787982040104977),(1101,126458199482487),(1102,136354878636151),(1103,157236269932558),(1104,1080956830509564006),(1105,1360145914559586318),(1106,91280319559469721832374286),(1107,118208171557006),(1108,13577348635934796931113),(1109,1364642366220353550),(1110,1139548161054187691),(1111,562985690770784282),(1112,1013416029701980302),(1113,725165861937872960),(1114,1139543212648366288),(1115,191870416814152),(1116,1121523864993988761),(1117,38689205319406831834226717),(1118,1139548160853393643),(1119,16643973207),(1120,4612172460519766753309),(1121,999887088878043289),(1122,3514721),(1123,2892097),(1124,4612122917624391147568),(1125,316948317169188647318095257614),(1126,1085473625417785504),(1127,2744623),(1128,10589007612394208985168),(1129,38690238400125902631960624),(1130,2892123),(1131,28413151371721600210911258),(1132,3416379),(1133,2580767),(1134,7600770206280807227422),(1135,6774938895396805753530597645869073),(1136,1135011022027235484),(1137,9298028309044847181980),(1138,186372858675272),(1139,3099395317540793450536),(1140,9335178522163108225184),(1141,1071983716719780010),(1142,1914056233065955342),(1143,1835103),(1144,138554573152487),(1145,14362984543),(1146,172635338539034),(1147,2810143),(1148,292182262275129497287248789526),(1149,1135043459901522039),(1150,14631034975),(1151,14362591327),(1152,3547439),(1153,869298093920985248),(1154,1139516820342284448),(1155,137454927306926),(1156,3416445),(1157,3514655),(1158,1117015867252465760),(1159,4722897960958297866320),(1160,106114953126063),(1161,9298028306845622304814),(1162,8781582520977380950175),(1163,213310893555784),(1164,9334921794992907550880),(1165,1117010365936230430),(1166,1589797059895312398),(1167,1589797059895279630),(1168,8633724794875492786192),(1169,1085473625686343855),(1170,309519165923789313520106438673),(1171,911196410071603476416218660888),(1172,139104194642139),(1173,137454457462991),(1174,76473782543654718270832812),(1175,3383631),(1176,1139516821281865896),(1177,62478604451918182237866640958055653432),(1178,3416411),(1179,1134993976173994014),(1180,5111781304270886571416504863744031),(1181,9187528005075795230806),(1182,2744607),(1183,2951834874649078087697),(1184,131407277580456),(1185,1117015863494451230),(1186,136355549806721),(1187,136354475802753),(1188,136904298733721),(1189,1085473625686253728),(1190,1139543209829310624),(1191,2596443088316683240168442386702350),(1192,104576695564619044209549341),(1193,35666558697440186103701518),(1194,127005338452110),(1195,138548934615101),(1196,1035913683047817277),(1197,108203325499062034197168166),(1198,8265123215508995563547),(1200,28411527860064937010446350),(1201,74962293218737005958398120),(1202,1071962825931694222),(1203,1035914786183626779),(1204,3481969),(1205,1135030266030686301),(1206,9224444022771391242410),(1207,1126030764498460845),(1208,8634004026296579121167),(1209,8191070527389791625366),(1210,1117021362126258219),(1211,1135011022362738844),(1212,124524082331790107717861432),(1213,15839617247),(1214,4722659249834128965658),(1215,4722659249834531635226),(1216,136355885326525),(1217,15717511525130361974661126),(1218,1360145914492403726),(1219,38688024574640084908064782),(1220,14967037982),(1221,8781704118167319969961),(1222,18135732184825431763140622),(1223,76169447907695388718850204),(1224,623994624701735413707848360092),(1225,9298244486775031799964),(1226,1126030764497805355),(1227,72846562344933164710232208),(1228,1139543212648267957),(1229,42041358809543723665261633940428095544),(1230,3481963),(1231,1071960626908471438),(1232,13355929156955451023407),(1233,132504104698025),(1234,130307833077937),(1235,229260858310682),(1236,708172432232455185927500447791),(1237,7140034653711837827512750937194576),(1238,1135044561695310002),(1240,63145794043468081231188187460934246448),(1241,1085491220020134095),(1242,113810124955694),(1243,139104396075231),(1244,13356005721448725102639),(1245,14020088508102268911676),(1246,12349259827),(1247,14899962010),(1248,13577366650333239574576),(1250,127008023118031),(1251,864776898751234109),(1252,864795044385005724),(1253,8302034753246813479069),(1254,130872123647542006523494447),(1255,13892968607),(1256,16175079631),(1257,14899929247),(1258,13825728607),(1259,14631485535),(1260,126455783997590),(1261,106115020226720),(1262,136904298971351),(1263,1035929081311772840),(1264,1035934029315457198),(1265,106115221528736),(1266,1139548159779520731),(1267,981902376980627483),(1268,106390194929471084095528985),(1269,129758144553130),(1270,10589007612394208985176),(1271,316941969976580766935741079574),(1272,1288077324264357913),(1273,186368428949510),(1275,4722897960958297866328),(1276,3210003707894929006617),(1277,1121520017173307542),(1278,1441220604597829661),(1279,8892402629997260972201),(1280,9187564047074940551344),(1281,41875022689160849763383380487720058959),(1282,8633945489401927565418),(1283,869298094524833945),(1284,27506272503542194532073478),(1285,104576031414278396255133725),(1286,9298244511517399384272),(1287,10589007612394208952400),(1288,316941969976567251738812432398),(1290,1288081172555079702),(1291,35666890738833512875638809),(1292,62870636630567371377090700),(1293,14430101654),(1294,12802616901239355179096),(1295,38689205310399632647012378),(1296,8191070525190499868814),(1297,38689205292379186219532358),(1298,4464503924087350042638),(1299,38689205292379182997913622),(1300,13577312604388730871887),(1301,38689980096170376053850141),(1302,106390195037559124554014793),(1303,106390195037559124554121241),(1304,869295894494970001),(1305,126455716888743),(1306,122114716181317359810437190),(1307,1139516820946149533),(1308,228707009478750),(1309,38690238445164649631121437),(1310,38690238445164649631146072),(1311,15200693646216236204092),(1312,7140004939524117465499070305648732),(1313,4722897959306077224986),(1314,34156102417216046910119953),(1315,869295894964674705),(1316,76171551088753261006913579),(1317,1013416031648415897),(1318,1589822347588878350),(1319,911162558709718153209076785199),(1320,97318121816214),(1321,106114818842790),(1322,130857454854313),(1323,136905171460265),(1324,16779255989),(1325,139104932954332),(1326,8892344068353730928655),(1327,316949224417054765191562715192),(1328,708172430461504676968004280367),(1329,131957033582759),(1330,708163967980767367966510137391),(1331,1558296054712582175),(1332,16913481976),(1333,100949475365906288218857546),(1334,12685000875),(1335,11622025295916583059516),(1336,1121528814205984976),(1337,15839617255),(1338,1288072926217846801),(1339,136905573990593),(1340,14698602650),(1341,1288082825849069582),(1342,1121528814340202535),(1343,36572404376805884261924882),(1344,10551947485558790660121),(1345,9298280541963685781712),(1346,101167016583337),(1347,1126021967399051291),(1348,4722897959304802025494),(1349,106114684551229),(1350,1950129011758170168),(1351,86446239585475347574284319),(1352,9298239945236414078993),(1353,38689980082655724854001689),(1354,137454927306861),(1355,122060287959063),(1356,12348448791),(1357,132503232192657),(1358,1071978771065200655),(1359,129207516127374),(1360,13577600845760602898512),(1361,8356830649921149799590268708257872),(1362,72542670448848202592682128),(1363,37783285803524145908793424),(1364,111225787599529900205940815),(1365,8892402629447505019053),(1366,12765709898993713274909),(1367,1121528813870096557),(1368,106115489833113),(1369,3173218328681575415826),(1370,6775131975356348764950071230414920),(1371,931042135182654066981213962281),(1372,1085473625686147217),(1373,15772483815),(1374,16913465579),(1375,846851936530965895563809734663),(1376,122060287959193),(1377,16980369589),(1378,127005942423702),(1379,12322848430735546228806),(1380,1012735900909727103666564030482),(1381,2454332511476070823318859647434767),(1382,6937420967582208273945560611455046),(1383,708167596529176727409996283951),(1384,56826890376898315927359414765154271302),(1385,37480131907821365445066780),(1386,136902151209136),(1387,316950433269001833483577524284),(1388,1121530463808970936),(1389,1139547607540310189),(1390,114857177037137737178513468),(1391,8855491110951476633678),(1392,279803768429039432424491483185),(1393,1855553419583356976),(1394,11585654278659233243196),(1395,563014830916116528),(1396,8486204883282321530908),(1397,38689980082655724853993486),(1398,846786653983331405525146001430),(1399,65288783471745004876275848),(1400,72845492303137862524829848),(1401,111229846414662417812946992),(1402,4427745545029673123880),(1403,106390195055573523063504925),(1404,1085473625417711761),(1405,136904768422005),(1406,8892402629995650359441),(1407,999887088878043151),(1408,5821668106002904162808858608894012),(1409,76170554586208780323364894),(1410,137454725947614),(1411,12987070831177098764368),(1412,137455128633566),(1413,1121502421899804825),(1414,1139541563380826285),(1415,1121523865061171353),(1416,1441222257891876920),(1417,175930249584688),(1418,139101174472872),(1419,16711876789),(1420,1139539913106366621),(1421,136904768684201),(1422,136904701575337),(1423,11584825525606275170344),(1424,1085498363892015185),(1425,62478746433754701144252858047463768120),(1426,1121528814004191399),(1427,9335178535360066453677),(1428,34156139337734042256015377),(1429,101166949408918),(1430,1842034374364004401),(1431,256733219259744274),(1432,7464543302034975121872213387386988),(1433,869298094524833937),(1434,136902151209120),(1435,1117021358501781547),(1436,130857387212905),(1437,8892402627796627038377),(1438,1067459226371465376),(1439,62476312257366017543010871929708576840),(1440,13614273640482575417424),(1441,4169450606599229603919),(1442,58491143595836943550005854831098183767),(1443,1121523315305160857),(1444,1117019162029252638),(1445,316946806048821131826755403793),(1446,10551960996357672738830),(1447,12349390899),(1448,31133049948876929690189841),(1449,1139548159443697845),(1450,4722897959306748313626),(1451,136905372844263),(1452,1121523865061171369),(1453,9335178535356912246957),(1454,106115490054193),(1455,15973834974),(1456,15772401871),(1457,37783211944483109133058077),(1458,1004422024519680151),(1459,999887088878035086),(1460,14966825141),(1461,15772475614),(1462,37783396502006285545832488),(1463,326707962702462331201356305528479584297110),(1464,12765570287955625000989),(1465,14497276111),(1466,940909693458982192140555878460),(1467,14020102025498287898653),(1468,9335178530960946200733),(1469,4612194984014522097681),(1470,234215221122891803),(1471,36573585135081779058147353),(1472,224852208476166),(1473,1441220608355999797),(1474,14020966716625669070901),(1475,38689980096170375785341001),(1476,13429788193594314203180),(1477,316941969976580762537694568462),(1478,1441222253865246745),(1479,1819489987075645487),(1480,16911966269),(1481,8892402596458196713614),(1482,9335178535359059763379),(1483,8302034753246746648721),(1484,869291496448450713),(1485,869287647553724561),(1486,8855306445776850460816),(1487,869289846577012881),(1488,869295895300276381),(1489,911196409776455571236865835024),(1490,596758433233548811791408177292),(1491,9335178522162772713645),(1492,869295894964723857),(1493,15201094468231064436828),(1494,8117288054694580748432),(1495,11142342353119804006414),(1496,11585118287072999104541),(1497,1288079523287638030),(1498,1360178899908419598),(1499,455600624437102575448328757262),(1500,13577871061738244931632),(1501,9150670557827942441133),(1502,1085473625149415592),(1503,16980492510),(1505,2048181),(1506,127005942472854),(1507,8892402627794479456427),(1508,132504104632497),(1509,1053965464549842987),(1510,1008928376214077536),(1511,1441222253865205789),(1512,3947873475242431397902),(1513,139104396075230),(1514,31131758528153741401669642),(1515,76473782561663619087958172),(1516,37783101309056309665177626),(1517,38689980082634285451132966),(1518,139103993315535),(1519,75264524651099022125572264),(1520,137455128633518),(1521,1080949680865411133),(1523,1441220604597755921),(1524,113643491678320666228744217),(1525,7160260107192243054141286023118862),(1526,15975709063152478314538),(1527,137455128527055),(1528,1360184405452513322),(1529,76170813007291439499296924),(1531,114852675792886373922201660),(1532,711647911263723535),(1533,927828394320977935),(1534,111225898279992691517685777),(1535,38689980082651327881273366),(1536,4169401058206027431950),(1537,927828395126538267),(1538,1080950782457413659),(1539,106390195055573523063570461),(1540,1126032413765771434),(1541,13577366650333306880080),(1542,12322934001327489499150),(1543,911186135677808726171221499951),(1544,4612217494864826613802),(1545,8633927503594411835534),(1546,8781704125314212683942),(1547,1135044561695350962),(1548,1085464278964977830),(1549,76171219038350535755694252),(1550,9335169526511208620205),(1551,1080977169931051089),(1552,1134992874514653275),(1553,1013397337601654926),(1554,9150287705671201398812),(1555,9150566928848098377817),(1556,15680263944590666022950),(1557,1761439),(1558,1139543212648366256),(1559,100949253964441708053258310),(1560,96217938911248),(1561,106390194929471083827027985),(1562,129208187412646),(1563,1135026963334570077),(1564,139104932954300),(1565,27506272503543844001349638),(1566,1121502421899878560),(1567,8633787863964255625246),(1568,76473782561672416254722220),(1569,4464634545523806421080),(1570,1126032413765787821),(1571,9187577558973266985127),(1572,1067480120246526125),(1573,1585329197751697487),(1574,111225898316026438285582384),(1575,111225640025577860217970735),(1576,9150670557826466054312),(1577,1004422028345147558),(1578,104576031423286146071388186),(1579,122608231481512),(1580,1071983716719779883),(1581,11142662165318599041038),(1582,1630362445917470767),(1583,9298140884736309698590),(1584,963856087935868955),(1585,137454457438415),(1586,7261830582517546880698289662263302),(1587,1302614),(1588,136349643120727),(1589,614091106047866508673444847784),(1590,136904768684225),(1591,15101321246),(1592,103915929870504),(1593,1008923974476701785),(1594,1117015863091470423),(1595,1794226),(1596,106114684625056),(1597,106114617516192),(1598,1117015867252736089),(1599,9298212923638247186507),(1600,7896134288640320413774),(1601,14899396694),(1602,123708011454494),(1603,15973728475),(1604,122060489220271),(1605,963871486468407448),(1606,8634085116382599127127),(1607,1139516820946280621),(1608,1013431976714764369),(1609,139103993315503),(1610,9150670531985795309741),(1611,9150593988932930830425),(1612,122060287959199),(1613,8855148803289835233310),(1614,1794229),(1615,1071984816164249742),(1616,76171514199768713148104873),(1617,8560298174177856389209),(1618,2596428233036211820108191321284634),(1619,14698610903),(1620,10671546454),(1621,16040779926),(1622,11806461196059701379097),(1623,136355549896935),(1624,132504104607790),(1625,777502516148493557004636192815),(1626,131957302050987),(1627,1932095919269036046),(1628,130304812941480),(1629,16175194158),(1630,15827882929327721644120),(1631,139101174407344),(1632,1139516820409385128),(1633,76473339794752808536105132),(1634,9298086833846011830353),(1635,7600761199081552486428),(1636,8781717660852106420390),(1637,106115490029744),(1638,106115288629416),(1640,623989487541639162252436881488),(1641,1548469),(1642,15973802159),(1643,9298194954321929101383),(1644,2048117),(1645,1458293),(1646,9150670557824318562474),(1647,8892402596457995296913),(1648,9187577558970179903655),(1649,9335174029561080250535),(1650,16778584215),(1651,9298285036216658911388),(1652,9187577558970179903638),(1653,9150666055327893749926),(1654,138555244347577),(1655,7121168378859754864656),(1656,58336611359628461123166238),(1657,9298276032309361516649),(1658,869298644012302493),(1659,106115557032093),(1660,14966579296),(1661,5030631860934739919246068710310032),(1662,8043428987816261165072),(1663,15973703839),(1664,1013416031379914911),(1665,139103724880079),(1666,869295895300268189),(1667,1999029),(1668,777502516148151249345679548463),(1669,1004403884121399455),(1670,139104932921528),(1671,8265069165717538734161),(1672,12349513894),(1673,1892527),(1674,12349513767),(1675,76171551088753261006913706),(1676,12953526392),(1677,309519165923789314619617968145),(1678,13355924648408021327914),(1679,2072757),(1680,1008928926641356951),(1681,118209849475225),(1682,911162559004888579685101207569),(1683,309519165997517736970058792977),(1684,9150566931049000927325),(1685,869298094524981417),(1686,930969599633477189230731780152),(1687,137454054662319),(1688,1085463727195668523),(1689,12765583799854018740253),(1690,8043492070648785379358),(1691,111225787599529898527817745),(1692,9224453031623134642346),(1693,136904701239465),(1694,1121520016837296279),(1695,137454725488810),(1696,76171551088753261006954666),(1697,138554572284001),(1698,5111781311226268831380319266767016),(1699,127005942497455),(1701,126039740868573057044414524),(1702,619023821564592486148398088252),(1703,137454927175895),(1704,316950433342874379820737454140),(1705,137454927143119),(1706,138005421367527),(1707,16175136999),(1708,16712081639),(1709,1135044558004363442),(1710,122609975640142),(1711,1053928081825456155),(1712,4746623636263194528103376615628814),(1713,8265123242997524987979),(1714,3948017612972643049494),(1715,139104932995265),(1716,123159933321309),(1717,4464643543926364110928),(1718,86871888322587),(1719,3357523620038594256910),(1720,1139516820946329760),(1721,232756908816962640674497576974),(1722,8633787874405186363407),(1723,3357523620038594256913),(1724,1080992560945946667),(1725,14698602646),(1726,279803768798023857341666156566),(1727,1909594969401598046),(1728,826975079550868842794516340767),(1729,869298093987979409),(1730,11806492730053185994799),(1731,166038135464103),(1732,136902151127206),(1733,1121523315305357481),(1734,28412671562706054902177814),(1735,38689980082640882722136093),(1736,6774904233074746505169469876854798),(1737,869298093920878737),(1738,869298093786661009),(1739,100949106390486919353589774),(1740,9335137998013805895825),(1741,10552672604137701728270),(1742,9150666055327893749799),(1743,10551960974367440191505),(1744,10551960998557769785361),(1745,3948013085731368198161),(1746,1824026575072108616),(1747,12013895848),(1748,130857387327660),(1749,37783396502000237560561704),(1750,41875022812958481059721109765209440342),(1751,91284746525813397331984424),(1752,137454927306795),(1753,4543769826040101452748108612370479),(1754,747746613255447441372409577512),(1755,1135043460505960626),(1756,1288112512864346138),(1757,8191142586633432547473),(1758,106390084321065885277839377),(1759,7895909093815544946774),(1760,10551960991960700018714),(1761,1121530462734844057),(1762,8892402629996791070865),(1763,111225898279992691517825041),(1764,101166211129497),(1765,517286689427102108695301729244003095109658),(1766,72846303856302561391026329),(1767,106115020071065),(1768,28411970559400859276591118),(1769,1661896989896220766),(1770,136903694753973),(1771,554661819743417251127250624529),(1772,3099395317539384025094),(1774,563003283090956317),(1775,5030592243526353851610422353756216),(1776,111225898279994891748900881),(1777,139104932823228),(1778,113643491687329515422146616),(1779,38689980082651326807490577),(1780,1139547610426048681),(1781,38689980096170376053784605),(1782,1630433364417462319),(1783,15973834922),(1784,1414180314800341023),(1785,139103187599528),(1786,114852675792886372848328764),(1787,111225787599529898594918417),(1788,1823983689688825871),(1789,1139543212648169648),(1790,8892344075504718176401),(1791,232756605884409861726693179414),(1792,4746613724281285104616490670637103),(1793,1292559484488859662),(1794,1032517557195350483308179578940),(1795,264947581558443103177402564634),(1796,1135044561695293590),(1797,999886538988011673),(1798,8458542306630004440999119343288351),(1799,12765628834750780792863),(1801,1414189110893363247),(1802,28411970595435703945052174),(1803,1414231442090835991),(1804,55615310478619115927240735),(1805,8892384582609577279654),(1806,8781717660852106420263),(1808,9039449593801912074328),(1811,981897978934050843),(1812,100948774286038799349047313),(1813,111225898279992692725899312),(1814,4612217505312133357615),(1815,1288079526509010975),(1816,19646963250823612227272719),(1817,12349390871),(1818,10552366324172963700750),(1819,747802228713297315356492423182),(1821,91278290178928634507943950),(1822,3947873474142919671822),(1823,309514329740868485287420092433),(1824,11142189231282564972561),(1825,316941969976567251738812399630),(1826,119855156830301),(1828,58491062404277950748631659557455323153),(1829,16913465567),(1830,67403444263210696227151887),(1831,9187564047073396785321),(1833,76472232863998246252265550),(1834,113252852031503),(1836,1999071),(1837,128105454051478),(1839,38689980082651326807457809),(1840,1080987064529297504),(1841,6774894325927765439244225722310673),(1842,7139947984606919054668846657634321),(1843,4340945732421547090714837151088657),(1844,9187577550176100221080),(1845,75264635264004517740200026),(1846,5132066179478747314351456536363025),(1847,10551960991960700018710),(1848,86441664482188444832096281),(1849,1071953480082858126),(1850,1071952929924194446),(1851,1071952929924235406),(1853,16980590841),(1854,16980582623),(1855,38689205319407381858934815),(1856,15033958529),(1857,56831352566433450180162032529039827017),(1859,14966972506),(1861,1826994),(1862,1139548160584556722),(1864,2596440612436604687426689681317910),(1865,76473782525634822068994204),(1866,9298239996914467348573),(1867,9298140877039728304144),(1868,8855419025868774957083),(1872,4722897959308828598294),(1876,14966972446),(1883,338951812293615706271752583803169904255005),(1886,6604510904017817665562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400953,get4 s2400953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69605c81a50f75 0x257e1658b5d1145 0x26be334844d0d0e 0x1efc4e1c0df14e9) (w 0x27d60ab814b0f4e 0x5f207fc0ff0fe5 0x159c41a4a138342 0x6dc28f8c350a46)) (q (w 0x24044b4846d03f6 0x224433a860b0da6 0x2d7602486110c1e 0x38325e0c3851715) (w 0x183c33a8a390c82 0x2fd61118bfc97cb 0x2b3c21f86030f35 0x333e448890f1216))) (q (q (w 0x2e6a6a4c8691689 0x113c6254b9b82c2 0x79c133817c9bb7 0xc6c18b82851c23) (w 0x387e152814b016e 0x1eda6a4cd49024d 0x183c5f04e2392c2 0x5f271cc0ff1c4b)) (q (w 0x169c4054e4785d2 0x113c5448b011ca3 0x20343d08c03142a 0x350c0d287b71b1a) (w 0x8443e6800d054a 0x22540944e578156 0x1e9c02980df03fa 0x2ac72b88030f7e)))) (q (q (q (w 0x9b4133817f050a 0xa94723817d1b9e 0x38e4165800d1c3e 0x22560f382110f9a) (w 0x388c53b8d491935 0xa1405580cf034a 0x9b413a826702fe 0x5845fd8157054a)) (q (w 0x6966a187cd1c3e 0x301411180df0ec9 0x388e4b7817c9a93 0x38e4308860f034a) (w 0xa9458a88950636 0x30d20d2c00d01fe 0x20a461ac4e702fe 0x1a1c2d4856903fa))) (q (q (w 0x185c3348bb712d2 0x20c44238d0f13ea 0x1efc41687751022 0x38e458a81a51006) (w 0x225418d816117f6 0x3407f8e1f054a 0x99c71141a58f9a 0x184430781a51a46)) (q (w 0x69600680ff054a 0x186424f871f198d 0x242c4628acf1b36 0x2fec342868911b2) (w 0x20346ee87a0912b 0x2fec44a81fc93eb 0x38e428d824e912b 0x69418b831502c2))))) (q (q (q (q (w 0xa9407f86110c1e 0x9245ce41a5801a 0x333a5cccb9b1732 0x2e763e087c70b4a) (w 0x333e3b28b8b0ee5 0x387e3d68b8b1045 0x7f4344890b0c05 0x333c70f82231c47)) (q (w 0x25145fd8c1f173a 0x20a4423833a973b 0x1efc4168775103a 0x30b44a28b9d1006) (w 0xc6c45c815705fa 0x5ac0bf81a1034e 0x3fc24980b9050e 0x2e6c0bb8179054a))) (q (q (w 0x343e681a51732 0x1f042d48b5c82d7 0x350c3dc87670f76 0x16a446548b9983e) (w 0x20c44148d0f0c2e 0x232e401882d1022 0x19a43438a4903f5 0x1b1c46588b9024e)) (q (w 0x6b40d082870156 0xbbc18d82110492 0xa94308860f02ae 0x121c5cd8bfb02ee) (w 0x19dc27f81b49173 0xa1c06780cd0d8e 0x7f44678598819b 0x13fe5fd8c9b0f76)))) (q (q (q (w 0x19a43438db103fd 0x18443078d49024a 0x292660f84ff17f6 0x300c6308d9712cd) (w 0x1a2448586d3024a 0x63427f8a4903fa 0x2fec60f80cd02fe 0x5e40bb82fd090e)) (q (w 0xc9c3638828819b 0x1e9c68780df127e 0x1efc41687751022 0xc6c4db80cd1006) (w 0xbf42438b9b054a 0x2e643e6816b1172 0x5e40bb800d01fe 0x9c3e340cd834a))) (q (q (w 0x1ee43e287bb0f82 0x11b441a4027913a 0x159c404877b102e 0x7ec0db851f0a46) (w 0x19a44b486870da2 0x183c60f8027024e 0x9e5fd85070c22 0x20a468780df16a1)) (q (w 0x20b43ba88110f4e 0x251401388030f7e 0x2ac3638d0d004f 0x9240d681a1050e) (w 0x22e417e80cd0422 0x3fc0b5841b090e 0x2e6c0bb8179054a 0x343e681a51732)))))) (q (q (q (q (q (w 0x2c3c20d8026819b 0x2e406786c70926 0x6b40d082870156 0x281c18a82110492) (w 0x3fc3e680cd062e 0x6945cc8b9b054a 0x29844104027801a 0xe5c0228b8a819b)) (q (w 0x1b5c21f879a81ff 0x246c3e386d90922 0xa943ac8d67091a 0x90c6f9416b8922) (w 0x341528b15062a 0x183c58a8e92834b 0x93c0f582a50eb2 0xc5c0b081a5062a))) (q (q (w 0xa940138489162a 0x188c07f41a5801a 0x1eec40788170ee2 0x1d9207fc7cf0f46) (w 0x39fc485843f1b42 0x37c1df44ff9122 0x5ac27f87a51c9a 0xb2c24884890eb2)) (q (w 0x123444e82a5062a 0x69c5a7416b9ace 0x20f446c8c2d058a 0x1146d0844d0cca) (w 0x1ebc412877d01c2 0xefa226c61f1286 0x1eec3b88c61008a 0xb2c44e844d02d6)))) (q (q (q (w 0x1f3418d83151b9a 0x122424682491ace 0xa943ac80270922 0x5ae00681a51736) (w 0x16a421f8de90f51 0x180a1dfc4ff1cfe 0x1f3e44c844d90d2 0xefc41187731c9a)) (q (w 0xa1a1dfc67707da 0x1d641df4869819e 0x1eba1dfcb9b054a 0x13fc73f85a7087e) (w 0x39341fa87ce89ff 0x13fc41188250ee6 0x3aa41df84910912 0xa943ac8b9b0912))) (q (q (w 0x5ac00681a50922 0x39f44a243bf804e 0x3fc3e6816b077e 0x12340d28b9b02d6) (w 0x1d6401384910912 0x3fe3f9800d054a 0x281a0b5cea9004d 0xefe6e781a599ea)) (q (w 0x381433247cf854a 0x377416e8da104a2 0x22e63d1881b0ee2 0x26de6ee82511d15) (w 0x38fa524c7650efe 0x29863d887af07ea 0xfd442282dd1c19 0x198c46c86f7093a))))) (q (q (q (q (w 0x1145308bb30cca 0x183c45c860f1492 0x39342268e489173 0x113645c880f0ee6) (w 0x22e66ee82dd1d6d 0x209a524c8430f5a 0x206a530c7a51172 0x298473f87a31172)) (q (w 0x1f3c4b5816b054a 0x122407f800d091a 0x169c5f248b9804e 0x20942d386d8961f) (w 0x26dc40d46d99cfe 0x25ac0b586d90f46 0x3fc006848d0f9e 0x5ae45c80270912))) (q (q (w 0x354236cc24102f9 0x1eec3e487c10b52 0x1f3e248848d0dae 0x1dfc3bb85a917c9) (w 0x20e446c8e0c9173 0x1d7c09385a90cca 0x22e630788b9008a 0x393440f85a90ebd)) (q (w 0x38fc3b848b99172 0x1f3c45c881b101e 0x174c1f6859114ae 0x1224246861118da) (w 0x2c3c3be47cf8922 0x23646f848b98efe 0x22e402281270cca 0x169c1fa8d6a9173)))) (q (q (q (w 0x208c4128773072e 0xe5c23848b99172 0x206c40788170ee2 0x9443e787b71172) (w 0x68414382830156 0xc6c1658249035a 0x12242468157140e 0x1f3e5cd8491054a)) (q (w 0x31b414380cf0e7d 0x5e415281ad0342 0xbf456a473f82ee 0x5dc0bc873f1173) (w 0x1f3c4b58ea9089a 0x1224246816b1736 0x9c24880ff001a 0x9e1218314801b))) (q (q (w 0x3fc00686190ff9 0x22c1dc8696801b 0x41c38f8aad0bde 0x197446c89351212) (w 0xb740228bb30cca 0x1f3400687f28117 0x3fe750878c801b 0x1e243c68e2f0f05)) (q (w 0x32344d0878c82d7 0x21d44ce83f71902 0x166c734444d8c16 0xfdc0588e908e7f) (w 0x26de153873e8f9f 0x123424a81f3001a 0x9041238ccc961f 0x5f25a8c319062e))))))) (q (q (q (q (q (q (w 0x17fc29e859f1346 0x226421b88170c02 0x227a5aec60f093a 0x2e6e3818b998cda) (w 0x2d763b8804516ba 0x2d425cec8bf0fdd 0x1f3c3f84b5182b6 0xbbc5a88b5c97cb)) (q (w 0x31f45ce8be5101e 0x2d7624a81f3001a 0x2d443b18045083d 0x169c3c68c7d05de) (w 0x7cc006878b0f2e 0x12245878b5d092a 0xe5c43a441f891a 0x107e20f87b6961f))) (q (q (w 0x2d4615384950e7d 0x2d7641289ef0f5d 0x169c3d189ef101d 0x2b1458a4be596ba) (w 0x2b141518b14958b 0x9046f94ac5913a 0xc5418b818d02d2 0x1e5a616c89d050e)) (q (w 0x36c62d38ccf8162 0xc7c1dc80330209 0xc32586db075e 0x2ecc022804b0c5e) (w 0x287c381866d0cc2 0x38421f81cb093a 0x203c0be80ad015e 0xa8c6d8878b0f46)))) (q (q (q (w 0x2ac5628c2d053a 0x345a88c7d17ca 0x2a2218fc49503e6 0x1f3c3d283b981be) (w 0x22ec3c640ff81fe 0x3fe07f80b10f02 0x3fc3d18a2b101d 0xc7c73e849518fa)) (q (w 0x34244848d083e 0xc7e3db849503e6 0xc5c18a824d02d1 0xc7e18f87d8883f) (w 0x18be2d387d513f1 0x283a325cc031511 0x192a45dce71070a 0x1aaa317c7a10c5e))) (q (q (w 0x1e5c3c485a700a6 0x300c2d38a888d57 0x283e05888bb1016 0xc9c45084e51069) (w 0x210460285a7142e 0x22863088a0f1012 0x14c1c280df1421 0x283e3c087950f12)) (q (w 0x7cc0068c7d1142 0x318465248a1892a 0x31f445087ff102e 0x228624a81f3001a) (w 0x39c2317c0b10c5d 0x1aac3178053135e 0x18be24a81f3001a 0x15fc355c5f71cb1))))) (q (q (q (q (w 0x3702508c2490c22 0x287e3ff8a1798c2 0x19b471289a90c5e 0x28441bd84a10e06) (w 0x7cc0068c7d1142 0x18be58a82cb092a 0x5a412082471be5 0x343178317062a)) (q (w 0x1282317c49503e6 0x2286029838517d6 0x333a317ce7d0c5d 0x14c45f875f1336) (w 0x12540f9800d0fda 0x7cc0068c7d0516 0xa9c1518b15092a 0x14f440b499b8c5e))) (q (q (w 0x128421b83850c02 0x49433186f7093a 0x1ffc0be805318c2 0xa8c63e8b151336) (w 0x183c317829d054e 0x18be24a81f3001a 0x266e3c484071015 0x198c37b8d690939)) (q (w 0x121c3f680530c06 0x36643b14a11892a 0x214c3fd84070f26 0x2e2c625837b070e) (w 0x1bdc613843f02e6 0x180c3328663126a 0x2844612899b00a6 0x121c24a81f3001a)))) (q (q (q (w 0x14c5e041738c5e 0x5f42d08bd69423 0xc540b48241048e 0xa9c243860f062e) (w 0xa1c0d38d0c96a3 0x2d4458a867707c2 0x343178173054e 0x5ce3db849503e6)) (q (w 0x1e5c40c88bb1081 0x1fe2317c49518fa 0x31f43f787871176 0x1fb424a81f3001a) (w 0x124c22e8601004a 0x96177860f092a 0x1fc25a8c15b1b29 0x1284381866d1c5e))) (q (q (w 0x1fb424387f9070a 0x90c4cb4025804a 0xbbc3088b510a7a 0x1254012817d132f) (w 0x309c717899a804b 0x1e1c20387fa9783 0xa9c151802517af 0x12540f9800d053a)) (q (w 0x38d40fe402582e6 0x26aa5f2c9010cda 0x265c4d5c1eb183e 0x30b6177860f092a) (w 0xe1c3be84070ec5 0x329624e849f1336 0x5f4652843716a5 0x34307824f1ace)))))) (q (q (q (q (q (w 0x1c0c616849503e6 0xbbc18a831702b6 0x18045dc8852999f 0x127c1f684370bb2) (w 0x9240d68c1f0942 0x2f943818733199e 0xc540ad821117f6 0x343078025062e)) (q (w 0x5cc177849503e6 0x9618f87d90f6e 0x142c2b48b391139 0x265c60f851b1af2) (w 0x1844307849516a2 0x5fc17786fd12d2 0x240410881fb03fa 0x218a0b9c17d0e06))) (q (q (w 0x1dc460f85fd0b4e 0x2d444cb81eb0efa 0x5f4177860f092a 0xa9c63e81730092) (w 0x51451b83190516 0x12540f9800d05de 0x21b20b9c491091e 0xc7e24787ef0b4e)) (q (w 0x1ebc40c82df1bd5 0xda4373848f063e 0xb7e0b986f7125e 0xbb4307853d1d25) (w 0x148c29d844c863f 0x169c2e285910bfa 0x183c16f880f104a 0x124424781f3001a)))) (q (q (q (w 0xa2c17686fb10b2 0xb7e24a848b054e 0x307a226c2411b05 0x122c24a82df063e) (w 0xbb422681730922 0x4bc1088c5a85bf 0xb7a285c317062a 0xbb428582a718fa)) (q (w 0x123c24a81f3001a 0x37aa16fc7031202 0xc7c3be8c1f0b4e 0x26dc3b98765092a) (w 0xb7c22680490ee2 0x340b9817d05da 0x123c245849503e6 0x30b418c41738922))) (q (q (w 0xbb42268491028a 0xc7c60f84a085bf 0x2b5218fc49518fa 0xc7c153849b1356) (w 0x183c176844d05be 0x5f4248848f0916 0x12540f9800d02e6 0x5ce56184910fda)) (q (w 0xc5c18a812f1655 0x398c3b942df8546 0x218e562886c863f 0x4da4cbc9e70589) (w 0x1bdc43682c50b4e 0x35aa09bc7030c82 0x265c09b88250b4e 0xc6c0d0828304a2))))) (q (q (q (q (w 0x122c60f8863025e 0xb7c16582a3146e 0x1904247849102e6 0x28c24d5c6f70e06) (w 0x4bc4314a31829e 0xb7c4d582490636 0x123c0b982a31462 0x169c73348638dee)) (q (w 0x1e84405876f087e 0x123c08e86dd0ffe 0x33f466349ab8922 0x218c65284a1070e) (w 0x28c451b848b1356 0x3424881730546 0x272431c49503e6 0x1dc4409843f0656))) (q (q (w 0x2763c587a313ce 0x20d43bb84e717e9 0x27443685a91a1a 0x24bc24a81f3001a) (w 0x27418f880e813b 0x1944736409d925e 0x25a404e876f1012 0x1c0c37b86fd0cc2)) (q (w 0x126c6f48c1f0942 0x28dc0c9848b10c6 0xa8c51882df0596 0x276247849102e6) (w 0x2741f6867718f9 0x3424781730546 0x113204ec49503e6 0x2743ec417385da)))) (q (q (q (w 0xd2c6f74025804a 0x19b471787b6813b 0x2d440be431f8e06 0x128424e83871d2e) (w 0x113618f834b8836 0x3aa424dcda10ee1 0x206a431ca65091a 0x127421e880d091a)) (q (w 0x2d4443186630dee 0xd2a226c44d02fa 0x169c49c434b90e6 0x3bc4f8878690e7) (w 0x124c75488731126 0x7cc006844d078a 0x2112226c41b092a 0x2f5a49cc799080e))) (q (q (w 0x7cc006844d054e 0x1136153829d092a 0x26ae24e831f0fd9 0x206c3d18da10041) (w 0x342468ea90f16 0x106c24a896b03e6 0x12744d587030cda 0x26ae20d849512d6)) (q (w 0x1d4c3368bc10f6d 0x309420d82dd0be2 0xdec57e8852946f 0x329424f8c4b0a46) (w 0x266c308831f146e 0x7cc0068c7d091a 0x7cc0068939092a 0x28de20d849512d6)))))))) (q (q (q (q (q (q (q (w 0xf142498e7f1d51 0x11344b58a371356 0x113615384950836 0xc7400a803500dd) (w 0xda43618649065e 0x2bc1c38b810c52 0x49c3b880e701d6 0x72c5a885a5024a)) (q (w 0x1e2c0be881900a6 0x343f884870f76 0x19b407e849503e6 0x1bdc49787030ca6) (w 0xd66ae87fe802b 0x121c0be8b510ee1 0x5443a406f8fe2 0xd403783870942))) (q (q (w 0x246c7388796802b 0x1f22037c3c50b4e 0x21b2075c7991ce2 0x1c0c33686f700de) (w 0xc760588bfe81fb 0x1edc3fd85a70f0e 0xa74153844d002a 0x1fb424a81f3001a)) (q (w 0x309a00ac44d1d0e 0x192624a8c7d090e 0x2b3c2438a170f75 0x36fc40d46c3806a) (w 0x285e24a896b090e 0x1b0c244848d101d 0x1274381866d0d87 0x300c4f84ac5942e)))) (q (q (q (w 0x2c450a4afd8f12 0x12243c687a51657 0x19b407e86dd15fa 0x343248ac50e06) (w 0x1e025c0c49503e6 0x3ac2278b031ce2 0x3ae24a81f3001a 0x23ec5dcc44f0f5d)) (q (w 0x3aa5e0c3c50b4e 0x113c40640eb9126 0x2f040758bd78f42 0x12744b5848901d7) (w 0x192400a8ac51702 0x12540f9800d089a 0x2f943db4015854e 0x19b4431870317f2))) (q (q (w 0x1234662444d8e06 0x128424e843d1036 0x27c43b14863889a 0x49a5e0c0ef1b42) (w 0x224c5e04bf9808a 0xf142498ea910e6 0x12540f9800d10c6 0x10f465248638836)) (q (w 0x31d449c848d089a 0x7cc006886318fa 0x2e643db444d892a 0x1eea431c70317f6) (w 0x2f043db449b8936 0x218c2468b998936 0x7cc00687030cda 0x10f46624863892a))))) (q (q (q (q (w 0x2f7a616c4a1093a 0x29dc63682430c9a 0x210c5f283568c9b 0x307c24f843d18be) (w 0x2fec61683ed0c9a 0x205a1abc41b0422 0x38fc6de83ed0c9a 0x316e3dd881b0ee2)) (q (w 0x90c667ca5902f9 0x10f474b88991086 0x1d8a67ec41b093a 0x19343ca87991b7a) (w 0x316c67e83ed07ee 0x11344318357091a 0x12540f9800d0c1e 0x121c3de43578422))) (q (q (w 0x1e22431cbe50f76 0x218c07e86dd169a 0x3f6381866d17f6 0x1e344078e4d1699) (w 0x316e244848d1d52 0x12540f9800d01fa 0x7f207ec7030cda 0x7ac2cc824f14fa)) (q (w 0x1d9c3d987b9070e 0x183c5fd886317ca 0x240410881f30c22 0x19b449780fd18b6) (w 0x7cc00687030dee 0x1dc207ec211092a 0xd41c38773090e 0x1d8c2d3831c94fb)))) (q (q (q (w 0x7cc00683870ff6 0x169c575431d892a 0x3418e880b0f12 0x56c53e849503e6) (w 0x192425088dd062e 0x2fec24a81f3001a 0x208a18ec31702b6 0xfb43268817090e)) (q (w 0x1ccc250849f057e 0x2fec108886314fa 0x167456c8776857f 0x218e1c386750b52) (w 0x1e240588d1512c1 0x307c121817d10c6 0x341088be50942 0x249a431c49503e6))) (q (q (w 0x328c32684e7183e 0x1ccc43183ed07ee 0x12540f9800d17ca 0x30ca431c3c50422) (w 0x1e0c3b387b907ee 0x2fec18e82bf10c6 0x3f424a81f3001a 0xc5418b815b06ae)) (q (w 0x167473542bf802a 0x19d443986750b52 0x208c336824302fa 0xfdc0588899024e) (w 0x1e343b9880f1c9a 0xafc244848d0dae 0x340ad835701fa 0xc5418b849503e6)))))) (q (q (q (q (q (w 0x113c3d640fd802a 0x2f5c45d82bf9086 0x312a18ec49d141e 0x1f243dc87c51606) (w 0xc741fb878686af 0xc7624a81f3001a 0x285c01a8c4b0ff1 0x203a18ec357063a)) (q (w 0x12343c6896b13d2 0x7cc006831d0912 0x14c57e431d892a 0x1f02431c66d17ca) (w 0x16a429189a914e6 0xe143aa85670946 0x1ee43e28b0307ee 0x3443187c90f06))) (q (q (w 0x19b4108849503e6 0x23764b58a6090c7 0x1b0c43184890dae 0x1bf45c0866d12d2) (w 0xc7624a831d0e06 0x203416e8b0110a9 0x30841ab8d8d0f42 0x39fc1fb878290c7)) (q (w 0x2ac1b88862924f 0x9ac141828502fe 0xfb451b8a7702fa 0x20321b8cc21093a) (w 0x19b471787a10042 0x5ac3db88638e06 0x1c0c336841b1842 0x318404d817c82d7)))) (q (q (q (w 0x308473f881b0f46 0x1be40b5848d0f6e 0x1dc03d831d06e2 0x107c0b480650482) (w 0xc5c18a821101fa 0x12540f9800d002a 0x31b42268648802b 0x12540f9800d07da)) (q (w 0x3a5c44c8e9480f7 0x128424e8c1f0912 0x1ecc2918b2881fb 0x2fec5f287670f8a) (w 0x2404308860f03e6 0xc7624680bc82d7 0x1ec07e870302d6 0x9240d081ad050e))) (q (q (w 0xa8c18a8211048e 0x12540f9800d002a 0x329421e8938802b 0x1e641fb881a80f7) (w 0xdc612687f882d7 0x30b220fcbb91089 0x2f4142407b80f6 0x27a60588bf88f67)) (q (w 0x283e4f880450ec5 0x367c3dd4a61824a 0x2c401a4a7d8ee2 0x49409180530f12) (w 0xa146908a76806b 0x1e525dcc26704ea 0x312a5f2c7811bb6 0x2f941fb8817142e))))) (q (q (q (q (w 0x3dc32f4c3382d6 0x237232fc4950c1e 0x197e32f88dd892a 0x1f241ab8b031481) (w 0x1e0232fc6110cbe 0xd457e8e7101be 0x1f144dd89a89483 0x16a43e08aaf13d6)) (q (w 0x1e0c58183f713ee 0x24243618a410f92 0x197c38186f90cda 0xb2c24a81f3001a) (w 0x7840f781e705d6 0x24431a465f802a 0x285435e804b009e 0x2c041ff889f1bba))) (q (q (w 0xe2c40687890f42 0x15fc1ab8a491896 0x127424f837b066a 0x12540f9800d0c22) (w 0x25bc4d443579842 0x19046b682c7037a 0x197c1ab87030cda 0x5f417581e703de)) (q (w 0x34308860f1772 0x54165849503e6 0x2b141e280bc86af 0x12540f9800d0c92) (w 0x308451b849c8cbf 0xc7c3dc465f8cbe 0x1c0c5c0866d10aa 0x99c14280ab0cbe)))) (q (q (q (w 0x127218fc01505ce 0x2e043248ac501d6 0x3ae24a81f3001a 0x28dc24983c51355) (w 0x5f417580eb0836 0x12541ab831f01d7 0x237436b431f802a 0x99c3d943578912)) (q (w 0x5424a81f3001a 0x41a32fc31f091a 0x1e8c63088550182 0x7cc00689270f16) (w 0xfdc3dd40c1892a 0x1d4c33080c10f06 0x29dc58085910bde 0x3424e83ed02d6))) (q (q (w 0x54165849503e6 0x1b0e578857e8183 0x1e2c40d80210f45 0x12540f9800d1cfe) (w 0x38c1db86968daf 0x1e6c2f78b710e3e 0x242436b87c90f06 0x1be433086410dce)) (q (w 0x19406087030dee 0x25ac1ab831b02d2 0x16b40be82eb03ce 0xb2c24a81f3001a) (w 0xc7c244848d002a 0x39fc4d540c18cbe 0x31f43f88cf712d6 0x123406083579d52))))))) (q (q (q (q (q (q (w 0x7cc006831f0912 0x3aa060c015092a 0x12341ab40eb892a 0x7cc00680eb0912) (w 0x30414e82a7092a 0x92472740c1802a 0x91c0ad8c3c81d7 0x3f41bd80ea863f)) (q (w 0x10ca075c6110942 0x43c3f883578c1e 0x2ac14381a1187a 0x3401a812701ba) (w 0x2fec151849503e6 0x1c0c33687b7063e 0x30418f801501d6 0x1dcc5fa8822806b))) (q (q (w 0xd5e4b483571002 0x1ef41fb84870f75 0xd5c33481270f06 0xa1c087810b0156) (w 0x6b40d384fd187a 0xd41f68c6d09ce 0xa8c24a81f3001a 0x30418f8bfb002a)) (q (w 0x174c1f08e5a806b 0x366a1abc2a314ee 0x1be433689091bea 0x88c19d43b78e06) (w 0x3a5c40688431072 0x307c24f843d18be 0xfb46c58c6d09fa 0xd5c2c883b7185a)))) (q (q (q (w 0x2fec01a841b0926 0x3041658495063e 0x42c2194035802a 0xa8c30782490636) (w 0x127421b80150182 0x7cc00680350c92 0x56c18d4357892a 0x3f2330c2470cbf)) (q (w 0x304151866106ae 0x7cc00680350c92 0x22744484357892a 0x49c0558287031a) (w 0xd5c38188c50cda 0xa8c3308bfb006a 0x35aa1abc4870182 0x1ee43e3891b070e))) (q (q (w 0x198424383570ece 0xd432480c10546 0xd5e24a81f3001a 0x207c093818d1c65) (w 0x35ac38185a50cda 0x209c3b983871cca 0xd5c40087bd104a 0x12540f9800d0c92)) (q (w 0xa8c3308bfb006a 0xcf438e43578182 0xe1c1b385950686 0x1d9c3dc87c70446) (w 0x10f42f881d5113e 0x19b449789091b36 0x1c0c37b86f9076e 0x2fec1ab844d00f6))))) (q (q (q (q (w 0x12540f9800d006a 0x198400a81930596 0x126a01ac0c10546 0x10f458041939782) (w 0x198c37b80eb02d6 0x7cc0068e871732 0x1d7a075c48d092a 0x1e3440780b110e6)) (q (w 0x12540f9800d1c9a 0x16042738b3e86af 0xdec1c988fb108a 0x10f421c843b1d2e) (w 0x1bdc24e80fd0942 0x844333866310b2 0x31f41ab844d0326 0x122424680eb1d52))) (q (q (w 0x343088661006a 0x54165849503e6 0x2eca01ac0c10546 0x3ae3d8880d00a6) (w 0x5dc0bc803505f9 0x214a00ac0150182 0x127424f899b070a 0x341467a4035892a)) (q (w 0x51415380c1862e 0x3060a280c08327 0xd2a1abc48b0fe1 0x20340be88fb05d6) (w 0x12540f9800d18fa 0x33dc5de83188697 0x54060829d028a 0x113615188cc876f)))) (q (q (q (w 0xede00a8145076e 0x20f224dce510ffd 0x19863be8841124a 0x1a5e42084a31079) (w 0x169c40b84a31029 0x8440f58a730d2e 0xbac5a88319183e 0x1bd421e889d02fa)) (q (w 0x12440a283570696 0x12540f9800d18fa 0x64c060829d091e 0x207a0c9c015076e) (w 0x20e21a5c80f0b52 0x37d41abc81b0b52 0x174c2c884e30696 0x128c363889c8947))) (q (q (w 0x3f443a86f91212 0x307c0d081ad1946 0xb7c518831b0596 0x5141db81930546) (w 0x12540f9800d0c22 0x54248848f0916 0x164456c834a81fb 0x209c16e85ef13ee)) (q (w 0x127437c89090f4a 0xa120c9c49512d6 0x4bc12183b79b4e 0xa9c18b8ad50947) (w 0x164420a8a768d2f 0x20fa36bc2cb0bde 0xb1c62a81b71bde 0x1b5c3d8880d01ca)))))) (q (q (q (q (q (w 0x24240c986970596 0x1bdc37c86410dce 0x34308849d0e06 0x25ac248848f03e6) (w 0x122c153849501fa 0xfdc3c84193802a 0x190443689970b52 0x1b5c12887530e96)) (q (w 0x13dc56a8bf30596 0xfb4651816b0c9a 0x123c0f9800d0326 0x122c24a80fd12d6) (w 0xc520c9c2a7002a 0x265a251c3170946 0x32cc43a82510b4e 0x258c4f5837b1b6e))) (q (q (w 0x79c0f781e118a2 0x128c1658b6905fa 0x127438186410c22 0x7cc006819318fa) (w 0x125407e896b091e 0x203a251c0150916 0x1e8a326c8250b4e 0x1c7c34bc7af0b4e)) (q (w 0x23ec70482510c9a 0x183c18c812f13ee 0x31f424e87030c82 0x3f44b581f3001a) (w 0x122c121848f092a 0x2ec440a46d7802a 0x23ec326871d8f46 0xdec65988750b4e)))) (q (q (q (w 0x7842bf896313d6 0x190430886d703de 0x5f4121849d0e06 0x3f44b584a3053a) (w 0x12540f9800d18fa 0x54245848f0326 0x200402487728327 0x20fc38f87aa8947)) (q (w 0x128c6a086d7837a 0x5fc6c3825103f2 0x53c1088287050a 0xc5c56a850b025e) (w 0x124424586110c1e 0x183c52c48cd854e 0x249e11181fc91bb 0x26ae41187730946))) (q (q (w 0x26ac4bd86d70585 0xa1c142817f04a2 0x7bc18d812f029e 0x122c46e817d03ce) (w 0x233416582a70922 0x127438189010c82 0x64c24a80fd12d6 0x2e8a36bc0150916)) (q (w 0x53c1088049183e 0xb2c18b8ad50a16 0x24044b489090bde 0x164438186fd0df2) (w 0x5ac53b84e71866 0x1b5c1f68ca31902 0x25ac24781f3001a 0x64c245849501fa))))) (q (q (q (q (w 0x1b5e15380150922 0xa143b282510e3d 0x142c097814f0092 0x4dc4cb450b862e) (w 0x163a09bc7030c82 0xb2c09b88cd84a2 0x1904480860f0a16 0x124424d88fb0e06)) (q (w 0x4de245848f0c9a 0x23ec65985a70e39 0x9ec675450b8c9a 0x4dc14e89ad0e3b) (w 0x184430789f7113a 0x1b5c01a848f18fa 0x124424580fd12d6 0x7cc0068193002a))) (q (q (w 0xbf416f4137892a 0x3f409b817902ee 0x169c4204015802a 0x237c40c40fd902e) (w 0x19946dc41378efa 0x26e06f809b050a 0x5601280150fb1 0x61a012c2551d15)) (q (w 0x27b442a4193832a 0x295c3f146d7887a 0x18442d385a90fd2 0x22743a4862e91bf) (w 0x39c43db462f8f8e 0x265e381866d0fda 0x26ae0ad82410625 0x2a224f6c555190d)))) (q (q (q (w 0x28de0588a31950e 0x2be2520ca9d0ebd 0x183451b4a4982b6 0x10b252bc0b11482) (w 0x27b43e04a738bc6 0x2a7621b8a72950f 0x12723b0c15b0ec1 0x26fa4cbca9d132e)) (q (w 0x1c0c33689f101ba 0x2a1a562ca9d093a 0x265c56289f70b52 0x22ec4064997953a) (w 0x321c2a485551086 0x203245dc5a91072 0x31b2543c0b117fe 0x39fc4114a9d882a))) (q (q (w 0x391473f87f0958b 0x2fc456a4b03932e 0xb1c12882cb0506 0x236434381bd01e6) (w 0x2dac33286690552 0x20e473f885501de 0x21cc1538b03104e 0x21ce05889970b52)) (q (w 0x391236bc6d71001 0x307c7214b03932e 0x88c68d4b5197f6 0xfdc2f3887296e3) (w 0x208a5c0c2ff002a 0x10f474b82a916e2 0xbbc5994b718bce 0x2e662ed8e7a9667))))))))) (q (q (q (q (q (q (q (q (w 0xbfc00a83f710e6 0x126c2ed862e9747 0x169c1e280bf1746 0xbfc00a83f710e6) (w 0x2efc4a08d0c8c5f 0xbfc00a82a71283 0x2e8c681889c9747 0xbfc00a88730c5e)) (q (w 0x3ca439c3f7078a 0x20fc332825111b2 0x6345b588550506 0x5445d8839104e) (w 0x16a405883f705fe 0x1cfc44e48bb8546 0x18bc5df85551747 0x2e0443982a31176))) (q (q (w 0x2fc17f8015092a 0x2ffc36b462f878a 0xbfc00a8997150e 0x21ce31780b107ee) (w 0x21ca325cbff0c95 0xf1405f84950e7e 0x2c0c4134873854e 0x265c45dc7cf13ee)) (q (w 0xfdc17f80151282 0x21ce43982a70c5e 0x25064fb8437146d 0xfdc4cb862f1175) (w 0x250245dc2ff002a 0xc9c4a9494187ee 0x176c3178940932f 0x28de45d82ff002a)))) (q (q (q (w 0x28dc543cbff1001 0x2c0e31787cf0162 0x9040f58b7902d1 0x2cfa5bcc317062a) (w 0xd4c42c8b818782 0x1d6c2748c430722 0x208c40f8d6b13ee 0x2fbc2aa8941104a)) (q (w 0x176c5df87cf1606 0xbfc00a88bb0bce 0x21ce439862f07ee 0x24b2581c5471179) (w 0xc54123816908ba 0x2a1a5dcc177062e 0x1dca543c7cf0162 0x21d41cb80ff1666))) (q (q (w 0x28dc543854b1046 0xbfc00a8bbf0f9e 0xa8c31783f7017e 0x1e8a07fc8bb10e6) (w 0x90c6ee831505d6 0x33b2317c17d1036 0x33dc18a47cf854e 0xe144458cd10422)) (q (w 0x205440b80530a4a 0x21ce24a881b0ffe 0x329c2e5828109c1 0x29a42f1858f0b0e) (w 0x321c2ad887307d6 0x178c17f801503e6 0x48c0298c029177 0x178c5344a37824e))))) (q (q (q (q (w 0x1f3e2f187ce950f 0x1fba5e0c38510e9 0x2eac6534bf181fe 0x37421b81230cc6) (w 0xfac0558a79085a 0x2fc417f80150bc6 0x2fc6111888a9757 0x5a25fac045072e)) (q (w 0xbf418b8315048e 0x2c225ffc17702f2 0x205440b8c218bc2 0x24d437b8c551896) (w 0x10f471786650cc6 0x203c40d87ff01de 0xa9c28085d2985b 0x19b442a8ace9867))) (q (q (w 0x56c4b5849d0e06 0x2ac63683ed16a2 0x5f44f183eb0a02 0x7cc15389df04aa) (w 0x545b58547092a 0x2eac6168a6905fe 0xbfc00a861301fe 0x1ff4010879e959f)) (q (w 0x5a41f6849d00ca 0xc5417583e312d6 0x1254667824313c6 0x1382010c2a7017e) (w 0xa042c383e30b96 0x842ad83eb0b1e 0x309c73240218c26 0x329403d8e97104e)))) (q (q (q (w 0x1bdc5178cb280f7 0x25ac332866311b2 0x366c413455b892a 0x2b3c0108a68945f) (w 0x3fc5d58c2d03e6 0x1ea010c2ff002a 0x1b5a03dcbfb10d6 0x5f236bc80d1336)) (q (w 0x33dc189486b85ce 0x56c36b8d8d0422 0xa0c055817f00f6 0xbac4d54acf850a) (w 0xf8c2e584dc9357 0x139262dc60d0b1a 0x316c1f58ca58502 0x2a3c36b4c5b8c1a))) (q (q (w 0xa1456780ab0ab6 0x156c0934a8f817e 0x1b5c6758a4900a6 0x2fc055828100f6) (w 0x90c19283149493 0x29241f54acf8c1a 0x2eac6168c5b151e 0x183417f801501fe)) (q (w 0x156a524c0210bc2 0x90402981270ec2 0x2fc03d86d702fa 0x3fc1f58c2c8ab7) (w 0x156c05582ff002a 0x1784524829d054e 0x1fc236bcbab0042 0x5a424e806510c6)))))) (q (q (q (q (q (w 0xc6c18a82eb12d6 0x29dc619824307da 0x277c12a858502fa 0x2fc24a81f3054e) (w 0x1d8636b80211756 0x156c431c0ab07d5 0x7cc4ef82550ab7 0x5407f8bab185a)) (q (w 0x1b5c01085e105fe 0x7cc4ec46d78ec2 0x1b5c14e855a9493 0x30b401085e10ec2) (w 0xbfc00a80ff1756 0x92427e81b48043 0x641f183ed16a2 0x54055858f0502))) (q (q (w 0x328200cc2a305fe 0xf8c1f68b510492 0x2ac00c860d0bc2 0x12545ff831f07d6) (w 0x6615182ff002a 0x6d6123865f17fd 0x640da886300f5 0x125461680210546)) (q (w 0x3fc05f82ff002a 0x101455940199756 0x109424e809907fe 0x236449a86f701e6) (w 0x11c43328663069e 0x3bc21e88550de6 0x3a5c5b88a908043 0x1de203dc4a1093a)))) (q (q (q (w 0x49c022877301e6 0x1ec381866d0c82 0x197e07788268ab7 0xc5a36bc39f1389) (w 0x169442046f390d6 0x1d86250889910f6 0x5f4435c15b173d 0x2a3e1f683e2938b)) (q (w 0x1fdc3fe80210fe1 0x2dc607787728043 0x2e7e0938123008a 0x2eac07f80ab0041) (w 0x6417f801516c2 0x3fc17f80151906 0x113c06f86a28033 0x2eae684883c8043))) (q (q (w 0x1d8443d85a50ef9 0x242c37b88910942 0x37743d747618cc6 0xe145eb4bff908a) (w 0x27d2616c49d0942 0x3002619c1fd00a6 0x2fd44204cd180a6 0x33de422877d107a)) (q (w 0x209267ec1bd107d 0xe147214d038dea 0x346e40b87ff00a6 0x9a6aecd670ff5) (w 0x35a60be802785da 0x347c6b4827d0b1d 0x16443654d838bb6 0x2c5444e817d1bbe))))) (q (q (q (q (w 0x35a414583eb1ace 0x176c24a8d831aba 0x545df8d1f0a92 0x37c1634d6985fe) (w 0x37fa6c1c9750f5e 0x20cc4028967037a 0x23646c1864b0b4a 0x7cc0558a370cca)) (q (w 0x366644e8e009b0f 0x94417f801507d6 0xbbc6c38d9b850a 0xa8c12483150596) (w 0x15245e98d671ad2 0xbfc00a8bbf0a96 0x361e6bb877c9ad3 0x35a24bcc86d12f1))) (q (q (w 0x35a600c80ff017e 0xe1440089ef0f41 0x10dc2168db7911e 0x198c37b849d0942) (w 0x2ac5a88b33146e 0xbfc00a85db18c6 0x2c545bc817c9b73 0xa1412a85db162b)) (q (w 0x33426dfc287031a 0x20543ff880f0686 0x36e46df83eb102e 0x176c6318b6b092a) (w 0x20026dcc2ff002a 0x48c0298dbf81de 0x176c2c74dc1824e 0x36e66dc8dcd84fa)))) (q (q (q (w 0x19f40ff819303f5 0xd1c38186331202 0x14c1c28cd10942 0x1ffc05680af037a) (w 0xfac40b8d1b102a 0x13145b58c631b72 0x176c6b480ff017e 0x2be00c82ff002a)) (q (w 0x36dc0c9c5db0859 0x1bdc24e84a1086e 0x2d445998a370cc6 0x334605582ff002a) (w 0x9445dc82cb1b31 0x176c58a858f0e7e 0xbb45bc473f9a3e 0x2ee44c0842c962b))) (q (q (w 0x161c2cd8b1502fa 0x31024c0cb610bb6 0x1d845cf4b5b96b6 0x1ea44f7881e8ec3) (w 0x310c2748b8093df 0x223c3a0838b0722 0x16944fb886d10ea 0x1d845998b5d13de)) (q (w 0x334468f89811732 0xbfc00a85e7092a 0x35a405f8dcd0156 0x31825bcc0af0032) (w 0x128418a8beb05de 0x5f402983850342 0x2c541f588170ffe 0x176c17f8015092a))))))) (q (q (q (q (q (q (w 0x2c561428255050e 0x1ffc40780ef1141 0xbb459348a1902e 0x209450887ae964f) (w 0x2282508c80b1082 0x3fc05f8b1507d6 0x6417f80151ad2 0x1cfa450cb79015e)) (q (w 0x2e8c521473f87d6 0x205440781bd01de 0x2d8439f83eb16c2 0x125414282511142) (w 0x546b480ff017e 0x2de4057801905fe 0x228627489788e7f 0x204c40b8819113a))) (q (q (w 0x1cfc14582a707d6 0x35a407f80af16f2 0x2ad2057c2ff002a 0x245c35f86d1067e) (w 0x49c2d586730cd2 0x14c1c28a970ebe 0x214c63e883d1336 0x13141f684951732)) (q (w 0x542ed8c6316d6 0x10141ff80bf05fe 0x2a8418a45ab880e 0xda433a82ef0996) (w 0x64c4b486d11422 0x49c21b86690cda 0x266c02983851afa 0x125433b8853106e)))) (q (q (q (w 0x2ac1f682ff002a 0x68418a46739a32 0xb2c39fc28313be 0x236407982c704a2) (w 0x309c07788550cca 0x19dc4ba883d1302 0x2ac1f6849503e6 0x19cc68c8b611a3e)) (q (w 0x31f2339c2ff002a 0xfb424a867707d6 0xa9c1f48c7c9303 0x19cc1f684951302) (w 0x5405784070b56 0x6407f80bf05fe 0x177458240199ad2 0x2fe65e86a0815f))) (q (q (w 0xe4462183c11bb1 0x13c5ae888f13de 0x1d84544875f1666 0x13e43a89f706a6) (w 0x182207fcc5b0e91 0x2a9c3aa851109e2 0x1c7460b43e9870a 0x92427c8c1a8a23)) (q (w 0x155444145ab82ee 0xe2c1c88b808c13 0x35ac4fb8c430e82 0x19ce27485a510da) (w 0x5f200cc0190f6d 0x16ac567871d8b3a 0x1d242a484f715b2 0x643c3475596d6))))) (q (q (q (q (w 0x26060228e3c8ec3 0x30143d6877b05ba 0x22624f7c8431076 0x1de406f8045149a) (w 0x843b24a4d8f56 0x2262550c5251652 0x1dfc0de8045123a 0x5844f78a4d1542)) (q (w 0x281c56a8b350422 0x2ad66e78cf4923b 0x2c1612a859d0b19 0x88c6a48bd90ec9) (w 0x88c71e4aa19542 0x1ec43bf80df008a 0x2c2c0b08aa19542 0x2ad458282fd03ce))) (q (q (w 0x247416587f90fee 0x543aa8b6b0ec2 0x13ec270475585fe 0x1d563aa8b15831a) (w 0x178c3b18e3f0f19 0x1e02594c749049a 0x2fd4010876302b6 0xc5c18a8b290f2a)) (q (w 0xb1a594cb6b0f26 0x10f4077849d10f2 0xe144a783e896bb 0x1e543c488bb00a6) (w 0x1e342f1874918c6 0x6f459482cb16ba 0x643cc87930f2e 0x545b58755098a)))) (q (q (q (w 0x5fc44a43e985fe 0x348c14382511436 0x19045cf850b0156 0x12744fb87030cda) (w 0x1d5424a85e312d6 0x281c17f801516d6 0xc54108831702c2 0x1c0c48088a2912b)) (q (w 0x27bc6168bfb149a 0x84444a874918c6 0x281c18b831502c2 0x225617f801516d6) (w 0x348c45dc2511c25 0x27dc38186410a16 0x125455a896b093a 0x22543fb82cb0eaa))) (q (q (w 0xbfc00a8b6b07d2 0x2ac1f5887296bb 0x21b451b8d090b4e 0x1c0c37b866d0c82) (w 0x318c3fc8ab5185a 0x1fdc5ae85e30e92 0x2dac3aa83e9112a 0x38521f4c2ff002a)) (q (w 0x2ca43b182cb008a 0x1e643c981b5037a 0xa1c0558b6b092a 0x6d60c6828304a2) (w 0x91c2ad89ed16a1 0xbf40ab831b0492 0x2ac12881b5112a 0x5dc0c682870506)))))) (q (q (q (q (q (w 0x2dac00c83e902f2 0x247a0dac2ff002a 0xfa602288990446 0x156e4218ddd0f59) (w 0x210441e80210f5d 0x6f46ce8bda8eab 0x1d2c1288adc90e7 0xc4a44ac86d0d9e)) (q (w 0x318453e491f85fa 0x29f66ee876493db 0x159a56ec2eb062d 0x13dc636419d833a) (w 0x19944d383149653 0x6f46d18da10422 0x13fc4124b5d81de 0x2d7440744ff87ea))) (q (q (w 0x2b0427f88150ee2 0x16ac3c383d1077e 0x152400c8c210bc6 0x2ca417f80150e92) (w 0x22a27fc1b507da 0x1df43d7882501be 0x9444fa408b908a 0x2d760228e3693eb)) (q (w 0x19945bcc8d90ead 0xbfc00a8b6a9703 0x36244a789f49747 0x136c5fd8c1f0c96) (w 0xbfc00a861318c6 0x20845fa877293eb 0x25ac73f8ac5104e 0x136c7194ac5892a)))) (q (q (q (w 0x2b142f18c8713ea 0x362c3c383bf18da 0x2e8c27f81b507da 0x27d617f80150032) (w 0x1dc4562cbf51035 0x13144fa893b102a 0x2e8c3c38ac118da 0x540da83ed0032)) (q (w 0x90417e493b85fe 0x24ec0b08b0b166a 0x362c3c383bf162e 0x24ee00c81b507da) (w 0x1e543c98bf50ec5 0x2b1440b49f58f32 0x2b04562c8150ee2 0xfb467b83f513ea))) (q (q (w 0x2ee6123817c93eb 0x206a3aac7551089 0x205440b87a30042 0x1b7c560875507ea) (w 0xbfc00a89f50ec2 0x13fc0da83ed0032 0x21d2010c93b1746 0xe5c1f48b4b099a)) (q (w 0x134c1b441b58446 0x2404497886d03fa 0x88c5fe87330e4e 0xfa45b0878887d3) (w 0x6d41f68c6d09ce 0x1146108795072e 0xbfc00a87630f22 0x2ac5a841b58032))))) (q (q (q (q (w 0xefc58581a1050e 0x352461944ff82ae 0xa1c092825102fe 0x2ac480866d050a) (w 0x13fc2508b510e06 0x2c2a27fcc1f17f6 0x1d560ab83bf035a 0xfb449dc50118d9)) (q (w 0x546108b6109fe 0x27d601081b505fe 0x22e60bb81ad1171 0x31b458b875513ea) (w 0x30845b084ff07da 0xbfc00a8021036a 0x13fe13389de836b 0x91c1208ab505fa))) (q (q (w 0x1e1c0b08b0b166a 0x8400c81f3036a 0xe5c1118568836b 0x2e41f5475589d2) (w 0x6d60da8abc93eb 0x221e2d284e9110d 0x5e40bb8247123d 0x20cc5fa8776923f)) (q (w 0x313255ac8351072 0x1dfc3bc877b0a4a 0x277c12a81a496a3 0x1b3c3bc41a583e6) (w 0x22444858bf91747 0x2e41288ac50b52 0x2ad414382830156 0xc6c16582490342)))) (q (q (q (w 0x6960d28157140e 0x20ca1dec1f30779 0x1b3c41e4a078d9e 0x8436f81a497b3) (w 0x1ea20d2c761036a 0x2b1236fc8391bba 0x321c6b0462f8c5e 0x11b40928c030a96)) (q (w 0x2b541658ba3008a 0x242c17f80150486 0x2fae2d488910da6 0x293448e82cb1541) (w 0x2fac2ad893b07da 0x540be89f50c5e 0x9543b081b505fe 0x7cc4ef82510dbe))) (q (q (w 0x366a317c021034a 0x152c3af8b450156 0x7bc5d18963008a 0x5f412183150596) (w 0x169443686f704aa 0x94436f862f17fe 0x6d40d281f313be 0x29f43bf491d8042)) (q (w 0x1c9c48e855b0eaa 0x18bc5ff85a510da 0x7cc4ef82510dbe 0x2d422adc021034a) (w 0x21b43af8727008a 0x2b1463685a917fe 0x2ac05c80cf04a2 0x68455a82870506)))))))) (q (q (q (q (q (w 0xc541088249035a 0x5e40bb82fd062e 0x1d8401081b50ab6 0x79c1de41b5834a) (w 0x247c0b083170636 0x840d281b502c2 0x2b02010c7b70ec2 0xa943c341a5881e)) (q (w 0x1e1a010c0190042 0x6401082ef1562 0x2a2454c8a428033 0x1a521dec1bd036b) (w 0x2c2a207c2531bf2 0x19dc3e58ce310d2 0x27d444e455b854a 0x545e980af0ab6))) (q (q (w 0x27d440c455b85fe 0x202c0298385129e 0x210417f801518c6 0x1df41088a468c5f) (w 0x1a1c4858b5d03f2 0x5fc164869f0d42 0x2e4691828704a2 0x156c4ba862f113a)) (q (w 0x1ebc06f85db03e6 0x156e1528d5d1732 0x2fec317c0df0cd5 0x359c1e8854b0f5e) (w 0x20641f68ca68d2b 0x1b4437b8d970942 0xe1409286690cc6 0x20dc4058a1100a6)))) (q (q (q (w 0x1b7e42080af17ba 0x37c36f89750369 0x156c34a8b990f5e 0x1d84152801903e6) (w 0x8417f8015177e 0x156e4fa889a836b 0x1e7a34acbbf0a92 0x2fec34a866b01be)) (q (w 0x640da83d10a96 0xa9417f8015177e 0x156a1e8c0210ec2 0x156e17f8015015e) (w 0x2364343895f058d 0x6f409286650cd2 0x126c40a8c6100a6 0x176c1528c6313ea))) (q (q (w 0x84452387768cd7 0x1a1c48581f916ba 0xb240bf869f0d42 0x348c0de828704a2) (w 0x226c4b388330172 0xa9400c855b0cd6 0x8417f80150ec2 0x6d42d385a50b5a)) (q (w 0x7fc08f8a428ab7 0x26a4128817f037a 0x242c4808285050e 0x192c44886750156) (w 0xa9400c80af18c6 0xbfc00a85db0ec2 0x642335c55b0042 0x21d418d8c1f048e))))) (q (q (q (w 0x287c0f983f50e6a 0x2244055890b050e 0x1d8415280190c96 0x19ac2ad83d1036a) (w 0xbfc00a802117ba 0x1d8417f801513ea 0x27dc21b8a308c97 0x13e1fa85ad009e)) (q (w 0x1a564b386731809 0xb2c5268161062d 0x290c1628d79037a 0x94433a86410d2a) (w 0xfd402780ab050a 0x1d8415280190bce 0x8417f80150bb6 0x19ac2ad83d1036a))) (w 0x218c96 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(6,1008928923755683934),(8,5679292589441038684265956960772106),(9,84629271881429188815798289),(10,8227824370959386148911),(11,222657211752454),(12,58336500674668666649559087),(16,477892612456834947679848357919),(18,1826997),(19,1139543209829400749),(22,126033247002113479417102347),(26,7140022271288023457899419850752092),(28,66497856829283426775498896),(55,5801383212662041510821562480713775),(61,479159448174906308112984784706924870041647),(68,7969822195093433688214),(69,41875712444595566159364651668507844639),(77,31240590312500691063807467228869419037),(78,130857656180909),(79,37783101309056312685486140),(82,76472675473257231524511897),(87,139103993389278),(95,11622025280521943875672),(96,869295894427852957),(100,157783945461786),(102,708172432675177037099459919919),(105,6973684499365963677840),(113,85837127803408787347546131),(116,21270102359165663830893963223993933839),(117,708177872398634426966338822175),(120,136904768422069),(121,11585037213480861949983),(126,1117024663345487984),(127,1121528813870366935),(134,1013416029702004872),(136,68010268680575252851663001),(144,2170450587824128617940058913292302),(153,113810125021279),(155,6774938895400273953103780678066223),(181,9298122867041077305433),(184,316944992586160599706234126383),(185,1139516820207952017),(186,222104838832168),(197,1121525515335098537),(201,139103120883931),(206,7464243684577268257338904820482096),(209,1071985366591201449),(210,136904097587353),(213,1013416031379914905),(216,1049444827861950624),(231,18438037404183536125165574),(235,96218610081942),(238,128452353101016640017219596),(239,98967926169768),(250,37783285717946954278101023),(263,1071985365920039054),(304,7707632599821051386424524930646088),(306,1085473625216540847),(308,12013764757),(310,12685058214),(312,138555110105273),(313,264946977058585738129508089873),(340,9298212975316300472413),(343,1013416031648391321),(345,136903694655641),(350,1116998273120706712),(351,9298239962829606887517),(363,1711436585998581813),(367,1004408832393552031),(368,1842040971433844776),(369,36272091635505065020039217),(380,138551351550108),(381,138555109933185),(398,1004416526961541271),(399,1121502421430018193),(400,220457719136328),(402,8892402627795351896237),(405,100949106390483070995275783),(413,2596428234849600563040934032564241),(420,104576031423285595711201291),(421,1035947775424913498),(427,1135033564296872055),(429,72845455256526777952116878),(440,106114751537264),(441,1085495067505451184),(442,8781650092566125076625),(454,4353940559834756120623),(460,33853465102418673146593296),(467,8855446076609973706895),(475,101166613856406),(476,4722897959304802050070),(478,455600624437161147532252012570),(479,869295894427836569),(483,454638512247895626653490489576259240722511),(491,702640711069573136),(500,21269940102366528084781210145596252174),(519,1918691093087393038351),(523,74961702850856957110386840),(524,136354476048599),(527,9298275991627162722397),(529,38689980141205272815878223),(536,76171551016686865574215773),(550,132504104542368),(554,136903627317398),(566,100949106403997718168330257),(568,4612122917624390869014),(573,15090724729618677481482),(589,1117010369157455950),(593,8043708236831480209423),(630,12802616916633994494044),(631,36573880323514957748928556),(634,13282196230454150496295),(639,8486353555403184652456),(645,6369300612288459219013867945254959),(648,623997346814223628200471634088),(653,1126030764498362541),(663,37783101318056363772248104),(666,37480832969660159670714408),(685,477892612456934028521387712543),(688,37783322697012292857897007),(695,136901546647657),(698,119857236664347),(701,5050916750347810714691142700204097),(715,16778174515),(716,6774894322303238501191729339940878),(725,76171219038350535688724649),(728,37782510950181813489213480),(729,1035950524270952538),(735,1020099166546597750554042572848),(744,1121530463808970968),(747,1121523865060548665),(765,139104597410012),(769,10552519480648845746190),(772,136355549864143),(773,233105055989854),(788,213856219643910),(789,616559428347343398083389521968),(790,216055242899462),(791,4722897959304802050062),(792,128451098641342737766514699),(793,222652312666118),(794,224851335921670),(795,224853617901608),(796,12953313375),(797,12359850011322946732070),(798,930969599633477189228986564633),(799,1292559484488826894),(800,3547451),(801,1121515066820534441),(802,213308745809960),(803,216057524879400),(804,9150589446846235230297),(805,581890154964672776437412257823),(806,1117012568717582426),(807,3481873),(808,8855364976073895190575),(809,3547409),(810,2269453),(811,2351385),(812,3449113),(814,3416349),(815,1135026961186545691),(816,41210936227036732788210365227239931964),(817,3383583),(822,3547423),(823,218256548134952),(824,1801505829632655446),(825,316950131222086433105555210328),(826,237503102500958),(827,139104932790456),(828,3186983),(831,162183602864200),(832,3187043),(833,1445681871819456550),(835,3481903),(837,316946806048744545341571121166),(840,234215221122891794),(843,1117010365802012700),(844,3350841),(845,1914089222441615402),(846,911162558709718156508953706535),(849,37783101309053560886108186),(850,8818412965877446467744),(853,139104127541437),(856,3547457),(857,3187015),(858,3099395317538511470598),(859,218258695880776),(860,3285357),(861,222656742391880),(862,224306009833544),(863,3318087),(864,3318091),(865,4888650045273013515213832312815768),(866,55497418992198156086805039802011418694),(867,15503974569),(868,3318099),(869,9335178535360469106861),(870,3023183),(871,38689980141206370246869039),(872,3481935),(873,3514703),(875,1085494518219399313),(876,869293696008650897),(878,122601586933790),(880,127008559759532),(881,3449175),(882,3514711),(883,3383643),(884,2842911),(886,3514715),(889,7121271969352598683805),(890,563014831117656152),(895,316946806196395083316316348463),(896,299615645461932319830211756057),(898,100949254004974105169363023),(900,459421591307386920),(901,3449191),(902,3481959),(903,2957607),(904,36271648864101102483046444),(905,1080963428250927248),(906,3416427),(907,123708950962321),(910,136905640738984),(911,1414199008578387997),(913,15503974566),(914,11622025295916583190588),(916,14020628948305098670140),(918,3023169),(919,1441222253865271325),(920,986376289995956366),(923,1837537373954220104),(924,15772410026),(925,316950433342860874519413391408),(926,38689795678261536532955184),(927,8486371572000918749358),(929,2596448046424512636449282098659384),(930,4169319985712931749905),(931,2914918868503522131982),(932,137455128600798),(934,38690238445175095931158620),(935,58490575552181036640198996534233907230),(936,213857092198406),(938,911162559004888579686309158929),(939,11585118287070046167066),(940,1139516820946133145),(941,230906032734302),(942,316950432973898964300431220765),(943,4722897959304801992718),(944,58336500652150668512706607),(948,8855301942176215605295),(985,963871487273713816),(997,9335174029561080250545),(999,138553163522233),(1000,554655474912231328254576558126),(1001,12147957910),(1002,1116988373153439787),(1059,8264925050529462878257),(1060,11142049619144025038865),(1061,2629919),(1062,9150621011627119288416),(1063,9150621011629736509529),(1064,4722897959307084005424),(1065,9150666047626010296409),(1066,157236269932566),(1067,316941062212147251161759662097),(1068,3449209),(1069,299617156988168737889093877807),(1070,309521583996834513706558095408),(1071,3383599),(1072,5111711971772919535653629929406612),(1073,14899929111),(1074,12986944725439260139551),(1075,13872496542763753201752),(1077,106114483200145),(1078,227057742037086),(1079,4722897959306748379162),(1080,38690090871222505315172408),(1081,337599989653229967978709453151452870869039),(1082,4722897960958297833552),(1083,3383611),(1084,2892091),(1085,8855473062466563088465),(1086,8855148803293056737310),(1087,316949224417054773988259774520),(1088,10066796595),(1089,136355549921511),(1090,435603471565315064417894124929123397148728),(1091,38690090848697360352673840),(1092,37480722275684918531293224),(1093,37783101309046963883597838),(1094,11806492730053185962031),(1095,8855419025868775497821),(1096,235304079245406),(1097,157788509487198),(1098,5070919351346260444343334097879087),(1099,12349489175),(1100,12987016787982040104977),(1101,126458199482487),(1102,136354878636151),(1103,157236269932558),(1104,316949224417041257691215495224),(1105,1360145914559586318),(1106,91280319559469721832374286),(1107,118208171557006),(1108,13577348635934796931113),(1109,1364642366220353550),(1110,1139548161054187691),(1111,562985690770784282),(1112,1013416029701980302),(1113,725165861937872960),(1114,1139543212648366288),(1115,191870416814152),(1116,76171514163715173493579932),(1117,1414228696466161711),(1118,1139548160853393643),(1119,16643973207),(1120,4612172460519766753309),(1121,999887088878043289),(1122,3514721),(1123,2892097),(1124,4612122917624391147568),(1125,41875550215049852210679299668727021582),(1126,2048051),(1127,2744623),(1128,10589007612394208985168),(1129,38690238400125902631960624),(1130,2892123),(1131,28413151371721600210911258),(1132,3416379),(1133,2580767),(1134,16711934133),(1135,8228112640919634370624),(1136,1135011022027235484),(1137,9298028309044847181980),(1138,186372858675272),(1139,3099395317540793450536),(1140,9335178522163108225184),(1141,1071983716719780010),(1142,1914056233065955342),(1143,1835103),(1144,138554573152487),(1145,14362984543),(1146,172635338539034),(1147,2810143),(1148,292182262275129497287248789526),(1149,1135043459901522039),(1150,14631034975),(1151,14362591327),(1152,3547439),(1153,869298093920985248),(1154,1139516820342284448),(1155,137454927306926),(1156,3416445),(1157,3514655),(1158,1117015867252465760),(1159,4722897960958297866320),(1160,106114953126063),(1161,9298028306845622304814),(1162,8781582520977380950175),(1163,213310893555784),(1164,9334921794992907550880),(1165,1117010365936230430),(1168,8633724794875492786192),(1169,1085473625686343855),(1170,309519165923789313520106438673),(1171,11142342353119535570958),(1172,139104194642139),(1173,137454457462991),(1174,76473782543654718270832812),(1175,3383631),(1176,1139516821281865896),(1177,62478604451918182237866640958055653432),(1178,3416411),(1179,1134993976173994014),(1180,9298275989428407902297),(1182,2744607),(1183,2951834874649078087697),(1184,41542878105467058886170817705147621401),(1185,1117015863494451230),(1186,136355549806721),(1187,136354475802753),(1188,136904298733721),(1189,1085473625686253728),(1190,1139543209829310624),(1192,104576695564619044209549341),(1193,35666558697440186103701518),(1194,127005338452110),(1195,138548934615101),(1196,1035913683047817277),(1197,108203325499062034197168166),(1198,8265123215508995563547),(1200,28411527860064937010446350),(1201,74962293218737005958398120),(1202,1071962825931694222),(1203,1035914786183626779),(1204,3481969),(1205,1135030266030686301),(1206,9224444022771391242410),(1207,1126030764498460845),(1208,8634004026296579121167),(1209,8191070527389791625366),(1210,1117021362126258219),(1211,1135011022362738844),(1212,38690090871215908245405752),(1213,15839617247),(1214,4722659249834128965658),(1215,4722659249834531635226),(1216,32340979500178798287208465),(1217,15717511525130361974661126),(1218,1360145914492403726),(1219,38688024574640084908064782),(1220,14967037982),(1221,8781704118167319969961),(1222,18135732184825431763140622),(1223,76169447907695388718850204),(1224,623994624701735413707848360092),(1225,9298244486775031799964),(1226,1126030764497805355),(1227,292184982358223635150694195214),(1228,1139543212648267957),(1229,9150512885652569923662),(1230,3481963),(1231,1071960626908471438),(1232,13355929156955451023407),(1233,132504104698025),(1234,130307833077937),(1235,229260858310682),(1237,869295894763380881),(1238,1135044561695310002),(1239,10589300394199615922190),(1240,63145794043468081231188187460934246448),(1241,1085491220020134095),(1242,113810124955694),(1243,9335174020763913560216),(1244,13356005721448725102639),(1245,14020088508102268911676),(1246,12349259827),(1247,14899962010),(1248,13577366650333239574576),(1249,1288072926217871377),(1250,869293695404581009),(1251,864776898751234109),(1252,864795044385005724),(1253,8302034753246813479069),(1254,130872123647542006523494447),(1255,13892968607),(1256,16175079631),(1257,14899929247),(1258,13825728607),(1259,14631485535),(1260,126455783997590),(1261,106115020226720),(1262,136904298971351),(1263,1035929081311772840),(1264,1035934029315457198),(1265,106115221528736),(1266,1139548159779520731),(1267,981902376980627483),(1268,86441664482170851572260881),(1269,129758144553130),(1270,5801299032739517791505449633570847),(1271,41875550224933423108837147163924750367),(1272,1288077324264357913),(1273,186368428949510),(1274,14899929241),(1275,4722897960958297866328),(1276,3210003707894929006617),(1277,1121520017173307542),(1278,1441220604597829661),(1279,8892402629997260972201),(1280,9187564047074940551344),(1281,41875022689160849763383380487720058959),(1282,8633945489401927565418),(1283,4746653338362542272818482508087343),(1284,27506272503542194532073478),(1285,104576031414278396255133725),(1286,9298244511517399384272),(1287,708147646965437005387473829903),(1289,98967926177959),(1290,1288081172555079702),(1291,9298163401634934923350),(1292,62870636630567371377090700),(1293,14430101654),(1294,12802616901239355179096),(1296,8191070525190499868814),(1297,38689205292379186219532358),(1298,4464503924087350042638),(1299,38689205292379182997913622),(1300,13577312604388730871887),(1301,38689980096170376053850141),(1302,106390195037559124554014793),(1303,10552672637125332533262),(1305,126455716888743),(1306,122114716181317359810437190),(1307,708163967980821411159085408278),(1308,228707009478750),(1309,38690238445164649631121437),(1310,38690238445164649631146072),(1311,15200693646216236204092),(1312,4827763193918320418274363654266902),(1313,4722897959306077224986),(1314,34156102417216046910119953),(1316,126455783800879),(1317,1013416031648415897),(1319,911162558709718153209076785199),(1320,97318121816214),(1321,106114818842790),(1322,130857454854313),(1323,302207300038040189564674110148742299770905),(1324,16779255989),(1325,139104932954332),(1326,8892344068353730928655),(1327,316949224417054765191562715192),(1328,708147646965468552576171761690),(1329,131957033582759),(1330,708163967980767367966510137391),(1331,1558296054712582175),(1332,16913481976),(1333,100949475365906288218857546),(1334,12685000875),(1335,11622025295916583059516),(1336,1121528814205984976),(1337,14899970267),(1338,1288072926217846801),(1339,136905573990593),(1340,14698602650),(1341,1288082825849069582),(1343,36572404376805884261924882),(1344,10551947485558790660121),(1345,9298280541963685781712),(1346,101167016583337),(1347,16913465563),(1348,4722897959304802025494),(1349,106114684551229),(1350,1950129011758170168),(1351,14899929177),(1352,9298239945236414078993),(1353,38689980082655724854001689),(1354,137454927306861),(1355,122060287959063),(1356,12348448791),(1357,132503232192657),(1358,9187523506980571848856),(1359,129207516127374),(1361,8356830649921149799590268708257872),(1362,72542670448848202592682128),(1363,37783285803524145908793424),(1364,111225787599529900205940815),(1365,8892402629447505019053),(1366,12765709898993713274909),(1367,1121528813870096557),(1368,106115489833113),(1369,3173218328681575415826),(1371,931042135182654066981213962281),(1372,1085473625686147217),(1373,15772483815),(1374,16913465579),(1375,846851936530965895563809734663),(1376,122060287959193),(1377,16980369589),(1379,12322848430735546228806),(1380,1012735900909727103666564030482),(1381,2454332511476070823318859647434767),(1382,6937420967582208273945560611455046),(1383,9261351020068693541037),(1384,56826890376898315927359414765154271302),(1385,37480131907821365445066780),(1386,136902151209136),(1387,316950433269001833483577524284),(1388,1121530463808970936),(1389,1139547607540310189),(1390,869295894763405469),(1391,8855491110951476633678),(1392,279803768429039432424491483185),(1393,1855553419583356976),(1394,11585654278659233243196),(1395,563014830916116528),(1396,8486204883282321530908),(1397,38689980082655724853993486),(1398,846786653983331405525146001430),(1399,65288783471745004876275848),(1400,72845492303137862524829848),(1401,111229846414662417812946992),(1402,4427745545029673123880),(1403,106390195055573523063504925),(1404,1085473625417711761),(1405,136904768422005),(1406,708163967980821443047607353375),(1407,999887088878043151),(1408,5821668106002904162808858608894012),(1409,139105000104171),(1410,2039989),(1411,12987070831177098764368),(1412,137455128633566),(1413,1121502421899804825),(1414,1139541563380826285),(1415,38689980168229619560546321),(1416,1441222257891876920),(1417,175930249584688),(1418,16711999657),(1419,16711876789),(1420,1139539913106366621),(1421,136904768684201),(1422,136904701575337),(1423,11584825525606275170344),(1424,1085498363892015185),(1425,62478746433754701144252858047463768120),(1426,1121528814004191399),(1427,9335178535360066494637),(1428,1121528813870317761),(1429,10551960996357672771609),(1430,1842034374364004401),(1431,256733219259744274),(1432,7464543302034975121872213387386988),(1433,1139516820946133137),(1434,136902151209120),(1435,1117021358501781547),(1436,130857387212905),(1437,8892402627796627038377),(1438,1067459226371465376),(1439,62476312257366017543010871929708576840),(1440,13614273640482575417424),(1441,4169450606599229603919),(1442,58491143595836943550005854831098183767),(1443,1121523315305160857),(1444,1117019162029252638),(1445,316946806048821131826755403793),(1446,10551960996357672738830),(1447,12349390899),(1448,61149599567608196705190767746540240912),(1449,1139548159443697845),(1450,4722897959306748313626),(1451,136905372844263),(1452,1121523865061171369),(1453,76473782561672416254722225),(1455,15973834974),(1456,15772401871),(1457,37783211944483109133058077),(1458,1004422024519680151),(1459,999887088878035086),(1460,14966825141),(1461,15772475614),(1462,37783396502006285545832488),(1463,326707962702462331201356305528479584297110),(1464,981863885684563984),(1465,14497276111),(1466,940909693458982192140555878460),(1467,14020102025498287898653),(1468,15385147566254213799962),(1469,4612194984014522097681),(1470,234215221122891803),(1471,36573585135081779058147353),(1472,10588994107089730379802),(1473,1441220608355999797),(1474,14020966716625669070901),(1475,38689980096170375785341001),(1476,13429788193594314203180),(1477,316941969976580762537694568462),(1478,1441222253865246745),(1479,1819489987075645487),(1480,16911966269),(1481,8892402596458196713614),(1482,9335178535359059763379),(1483,8302034753246746648721),(1484,2072825),(1485,194069909463054),(1486,16644751479),(1487,86446239531432149898223638),(1488,869295895300276381),(1489,4746440412675785151363710470971408),(1490,596758433233548811791408177292),(1491,9335178522162772713645),(1492,869295894964723857),(1493,777502516148493524019287359535),(1494,8117288054694580748432),(1495,11142342353119804006414),(1496,11585118287072999104541),(1497,1288079523287638030),(1498,1360178899908419598),(1499,455600624437102575448328757262),(1500,869293696008683665),(1501,9150670557827942441133),(1502,1085473625149415592),(1503,16980492510),(1504,38689980168229619560546383),(1505,2048181),(1506,127005942472854),(1507,8892402627794479456427),(1508,132504104632497),(1509,1053965464549842987),(1510,1008928376214077536),(1511,1441222253865205789),(1512,3947873475242431397902),(1513,139104396075230),(1514,31131758528153741401669642),(1515,9298086840441269624910),(1516,5030616976334053800829832095219759),(1517,38689980082634285451132966),(1518,139103993315535),(1519,75264524651099022125572264),(1520,137455128633518),(1521,1080949680865411133),(1522,871582328962153358146193186840),(1523,1441220604597755921),(1524,113643491678320666228744217),(1526,15975709063152478314538),(1527,137455128527055),(1528,37783101309046963816243214),(1529,76170813007291439499296924),(1531,114852675792886373922201660),(1533,927828394320977935),(1534,111225898279992691517685777),(1536,4169401058206027431950),(1537,927828395126538267),(1538,1080950782457413659),(1539,106390195055573523063570461),(1540,1126032413765771434),(1541,13577366650333306880080),(1542,12322934001327489499150),(1543,911186135677808726171221499951),(1544,4612217494864826613802),(1545,8633927503594411835534),(1546,8781704125314212683942),(1547,1135044561695350962),(1548,1085464278964977830),(1549,76171219038350535755694252),(1550,9335169526511208620205),(1551,1080977169931051089),(1552,16175161566),(1553,1013397337601654926),(1554,9150287705671201398812),(1556,15680263944590666022950),(1557,1761439),(1558,7140032164530623491715262709481560),(1559,100949253964441708053258310),(1560,96217938911248),(1562,129208119271463),(1563,1135026963334570077),(1564,139104932954300),(1565,27506272503543844001349638),(1566,1121502421899878560),(1567,8633787863964255625246),(1568,76473782561672416254722220),(1569,4464634545523806421080),(1570,1126032413765787821),(1571,9187577558973266985127),(1572,1067480120246526125),(1573,1585329197751697487),(1574,111225898316026438285582384),(1575,111225640025577860217970735),(1576,9150670557826466054312),(1577,1004422028345147558),(1578,104576031423286146071388186),(1579,122608231481512),(1580,1071983716719779883),(1581,1130540411171619031),(1582,1630362445917470767),(1583,9298140884736309698590),(1584,963856087935868955),(1585,137454457438415),(1586,7261830582517546880698289662263302),(1587,1302614),(1588,136349643120727),(1589,614091106047866508673444847784),(1590,136904768684225),(1591,15101321246),(1592,103915929870504),(1593,1008923974476701785),(1594,1117015863091470423),(1595,1794226),(1596,106114684625056),(1597,106114617516192),(1598,1117015867252736089),(1599,9298212923638247186507),(1600,7896134288640320413774),(1601,14899396694),(1602,123708011454494),(1603,15973728475),(1604,122060489220271),(1605,963871486468407448),(1606,8634085116382599127127),(1607,1139516820946280621),(1608,1013431976714764369),(1609,139103993315503),(1610,9150670531985795309741),(1611,9150593988932930830425),(1612,122060287959199),(1613,8855148803289835233310),(1614,1794229),(1615,1071984816164249742),(1616,76171514199768713148104873),(1617,8560298174177856389209),(1618,130857387319447),(1619,14698610903),(1620,10671546454),(1621,16040779926),(1622,11806461196059701379097),(1623,136355549896935),(1624,132504104607790),(1625,777502516148493557004636192815),(1626,131957302050987),(1627,1932095919269036046),(1628,130304812941480),(1629,16175194158),(1631,139101174407344),(1632,1139516820409385128),(1633,76473339794752808536105132),(1634,9298086833846011830353),(1635,7600761199081552486428),(1636,8781717660852106420390),(1637,106115490029744),(1638,106115288629416),(1639,137455664988328),(1641,1548469),(1642,15973802159),(1643,9298194954321929101383),(1644,2048117),(1645,1458293),(1646,9150670557824318562474),(1647,8892402596457995296913),(1648,9187577558970179903655),(1649,9335174029561080250535),(1650,16778584215),(1651,9298285036216658911388),(1652,9187577558970179903638),(1653,9150666055327893749926),(1654,138555244347577),(1655,7121168378859754864656),(1656,58336611359628461123166238),(1657,9298276032309361516649),(1660,14966579296),(1661,5030631860934739919246068710310032),(1662,1135035757279698987),(1663,15973703839),(1664,1013416031379914911),(1665,74961444159539078234906712),(1666,869295895300268189),(1667,1999029),(1669,1004403884121399455),(1670,139104932921528),(1671,8265069165717538734161),(1672,12349513894),(1673,1892527),(1674,12349513767),(1675,76171551088753261006913706),(1678,13355924648408021327914),(1679,2072757),(1680,1008928926641356951),(1681,118209849475225),(1682,911162559004888579685101207569),(1683,309519165997517736970058792977),(1684,9150566931049000927325),(1685,869298094524981417),(1686,930969599633477189230731780152),(1687,137454054662319),(1688,1085463727195668523),(1689,12765583799854018740253),(1690,8043492070648785379358),(1691,111225787599529898527817745),(1692,9224453031623134642346),(1693,136904701239465),(1694,1121520016837296279),(1695,137454725488810),(1696,76171551088753261006954666),(1697,138554572284001),(1698,5111781311226268831380319266767016),(1699,127005942497455),(1700,594258977182890006088891228187),(1701,126039740868573057044414524),(1702,619023821564592486148398088252),(1703,137454927175895),(1704,316950433342874379820737454140),(1705,137454927143119),(1706,138005421367527),(1707,16175136999),(1708,16712081639),(1709,1135044558004363442),(1711,1053928081825456155),(1712,4746623636263194528103376615628814),(1713,8265123242997524987979),(1714,3948017612972643049494),(1715,139104932995265),(1717,4464643543926364110928),(1718,86871888322587),(1719,3357523620038594256910),(1720,1139516820946329760),(1721,232756908816962640674497576974),(1722,8633787874405186363407),(1723,3357523620038594256913),(1724,1080992560945946667),(1725,14698602646),(1727,1909594969401598046),(1728,826975079550868842794516340767),(1729,777501306705894858246674939935),(1730,11806492730053185994799),(1731,614061785242683174648071667743),(1732,136902151127206),(1734,28412671562706054902177814),(1735,38689980082640882722136093),(1736,6774904233074746505169469876854798),(1737,869298093920878737),(1738,869298093786661009),(1739,100949106390486919353589774),(1743,10551960974367440191505),(1744,10551960998557769785361),(1745,3948013085731368198161),(1746,1824026575072108616),(1747,12013895848),(1748,130857387327660),(1749,37783396502000237560561704),(1750,41875022812958481059721109765209440342),(1751,91284746525813397331984424),(1752,9150269673130078494743),(1753,4543769826040101452748108612370479),(1754,747746613255447441372409577512),(1757,8191142586633432547473),(1758,106390084321065885277839377),(1759,981897973699174427),(1760,86446239810655326795194390),(1761,1121530462734844057),(1762,8892402629996791070865),(1763,111225898279992691517825041),(1764,101166211129497),(1765,517286689427102108695301729244003095109658),(1768,28411970559400859276591118),(1769,1661896989896220766),(1770,136903694753973),(1771,554661819743417251127250624529),(1774,563003283090956317),(1775,5030592243526353851610422353756216),(1776,111225898279994891748900881),(1777,139104932823228),(1778,113643491687329515422146616),(1779,38689980082651326807490577),(1780,1139547610426048681),(1781,38689980096170376053784605),(1782,1630433364417462319),(1783,15973834922),(1787,111225787599529898594918417),(1789,1139543212648169648),(1790,8892344075504718176401),(1791,232756605884409861726693179414),(1793,1292559484488859662),(1795,264947581558443103177402564634),(1797,999886538988011673),(1798,8458542306630004440999119343288351),(1799,12765628834750780792863),(1800,103915862761640),(1801,1414189110893363247),(1803,1414231442090835991),(1804,55615310478619115927240735),(1805,8892384582609577279654),(1806,8781717660852106420263),(1808,9039449593801912074328),(1809,539789008703594854874414833678),(1810,132506923557038),(1811,981897978934050843),(1812,100948774286038799349047313),(1813,111225898279992692725899312),(1814,4612217505312133357615),(1815,1288079526509010975),(1816,19646963250823612227272719),(1817,12349390871),(1821,91278290178928634507943950),(1822,3947873474142919671822),(1824,11142189231282564972561),(1829,16913465567),(1833,76472232863998246252265550),(1834,113252852031503),(1836,1999071),(1839,38689980082651326807457809),(1840,1080987064529297504),(1843,4340945732421547090714837151088657),(1844,9187577550176100221080),(1847,10551960991960700018710),(1848,86441664482188444832096281),(1849,1071953480082858126),(1850,1071952929924194446),(1851,1071952929924235406),(1853,16980590841),(1854,16980582623),(1855,38689205319407381858934815),(1856,15033958529),(1857,56831352566433450180162032529039827017),(1861,1826994),(1862,1139548160584556722),(1867,9298140877039728304144),(1868,8855419025868774957083),(1872,4722897959308828598294),(1876,14966972446),(1886,6604510904017817665562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8440a8c610779 0x156c3b082a50032 0x88c5a540198c96 0x1d844fa80188043) (w 0x1e9200cc2ff002a 0x284a027ca1510aa 0xc5c18d89e305d2 0x2ac4de82c8836b)) (q (w 0x180c02781bd023e 0x6600c87b6877b 0x1bdc61682bf13ed 0x14943a642bf90da) (w 0x156e60f887487a3 0x137e0c681ad09bd 0x21b437b8b451b59 0x19ae45581fa8c97))) (q (q (w 0x1a563be8de11081 0x6236fc2230cd5 0x30842a485ab0182 0x1052060c2ff002a) (w 0x2fa07fcb2901fe 0x12544b5850b18fa 0xede05d83b6817f 0x25ac63e80bf13ed)) (q (w 0x178c06080bf892a 0x6461089d30e92 0x125417f801501fe 0x1cd6124817c8183) (w 0x341418b831b05d6 0x16a440a4761828a 0x4ac21a48699066 0x24760248bd09157)))) (q (q (q (w 0x1ffa48fc777100a 0x247c2d48771123a 0x1ea41fb8b62923b 0x247e2d487911072) (w 0x1ffc4f381bd1c0d 0xd2c2c38591123e 0x5fc14388ab12d6 0x308424a8869123a)) (q (w 0xc6c0f98bf304a2 0x2fbc1218ad50596 0x1b4c2368bd69157 0x281c5d18dad1cce) (w 0x2fbc4e988ab1122 0x90c56a82cb04a2 0x1d845f9825502fa 0x7cc17f80151842))) (q (q (w 0x21a2236c0190182 0x19044e988ab9c26 0xdec487849f0e06 0x18342f1857f12d6) (w 0x2b5416581ef08da 0x94424a817d0486 0x30843b08bf304aa 0x3040f982ff002a)) (q (w 0x2274325446d8032 0x2b3c1db464b93a6 0x2fbc6438503017e 0x1d84236864b0a96) (w 0xbfc00a8c210182 0x5dc4c843b78032 0x2fcc12a83b708db 0x640f980c10ec2))))) (q (q (q (q (w 0x33142278cc68183 0x20521dbc9f710ea 0x1d864ba864b8b4e 0x29a448fc60d09bd) (w 0x2a9458a831b1277 0x640a281f30182 0x15a42b78b62929f 0x1de43d582dd0446)) (q (w 0x2fc22b7c83f1076 0x1d943d6895f8092 0x264660f844f17ae 0x6f45f689c117c5) (w 0x14ac10d86909353 0x17c412d80950ef6 0x17bc70982c71376 0x26a410883150596))) (q (q (w 0x190460f81bd1322 0x210c0248bae8a57 0x26463bf8cfd101a 0x25a4484856f0a56) (w 0x1c0c37e86f91202 0x205a4decc1f0942 0x15a44fac79507ee 0x17bc16583150422)) (q (w 0x1bf437c89691212 0xa1c0958431093e 0x5ac65184e709b6 0x6417f8015092a) (w 0xfb42ea83e30b22 0x184c6318c1f137a 0x2c54552894f16d6 0x7cc06082ff002a)))) (q (q (q (w 0x1de41cb856e8257 0xe5c3d644319076 0x26ec41144db8eca 0x136c2b7cbb105ba) (w 0x1d9411187ac937b 0x26f432089a90ade 0x964348456f8c82 0xb1c0fc85290332)) (q (w 0x159c2b483ad0592 0x34cc0728223072e 0x209c3d8881b1086 0x10c42b7877f19fa) (w 0x190437389691212 0x1bdc37e86f91202 0x12544b5807b0e06 0xdec1bb8c1e80f7))) (q (q (w 0x26f664688148863 0x1be44b489090ade 0x10c424f87030dfa 0x17542c28285025a) (w 0x25ac03d83ed02d6 0x4ac30685e318b6 0x6424a8b15154a 0x30417f801516d6)) (q (w 0x17ba03dc94f03e6 0x113c16e812b8b5e 0x1de43d5883d0042 0x1c0c1db852b1076) (w 0x1be448486fd12d2 0x24044c88c1f0942 0xede60f84a10e06 0x178c05f80bb1435)))))) (q (q (q (q (q (w 0x545b5801918c6 0x325c1db443185fe 0x6424a807b0862 0xbfc00a8b6b0182) (w 0x2ec54e407b929e 0x178453483b7850e 0xc6c0d684950342 0x30400c8145154a)) (q (w 0x35e45f6452b83e6 0x21b433a87270eaa 0x22745038ba317b2 0x94405d852b076e) (w 0x6b40d08a53050e 0xc6c55282cb0422 0x6424a8145062e 0xede0f980c100f6))) (q (q (w 0x14ae41a85a9102d 0x15be3d485a90f45 0xb141a580dd0869 0x178412882dd0e3e) (w 0xd5c2d7c7030c82 0x2fcc25082bf0ade 0x2d8460f807b03e6 0xedc06082ff002a)) (q (w 0x15bc2d78af68eab 0x1bdc1fb8be48b5f 0x16bc0b5886d1406 0x2fcc3aa816b1902) (w 0x2d844e980c1183e 0x5400c807b076e 0x1dc22d7c1f305fe 0x21a429585a9124a)))) (q (q (q (w 0x136c22782dd13ee 0x1494460475590f6 0x2496434852b0ade 0x2c3a3aac75510ea) (w 0x206c41c88430b52 0x21b23aac7550efe 0x1d4c3a586411156 0x125c26d82dd0bde)) (q (w 0x1e041fb87a2929f 0x253c492890f089e 0xfb40b585d50b22 0x263c0c849258eaa) (w 0x30449280bb050e 0xedc5f9825504a2 0x16bc00c807b03e6 0x125463e8754924b))) (q (q (w 0x27dc2d286608eab 0x21ec26d844f05ba 0x1eb411189a8929f 0x20ca4c7c7650f56) (w 0xb743308e130b4a 0x19044b4898f089e 0x128443a87030dfa 0x16945ed4661929e)) (q (w 0x211441c88430446 0xf924a7c77f19fa 0x253c33083e587da 0x1d5405d828702fe) (w 0x30417f8015124a 0x7cc1db8bf304a2 0x1ee2d7801900f6 0x863bf80211085))))) (q (q (q (q (w 0x30643a844f09b5 0x210441e89691bed 0x23ec2d386fd0efa 0x27da1dbc8750942) (w 0x33cc01040c18182 0x2a443bf40219086 0x2ee226dc0c110ea 0x53c4d5831b1a0a)) (q (w 0x19862f185888b5f 0xc6c1208cd305f9 0x1ec2d7814f062e 0x684585407b8032) (w 0x22400d43bf877e 0xefc470408981b2 0x2242098b351616 0xa14143825507d6))) (q (q (w 0x339a1dfc14b016e 0xefc2d780f90bc6 0x1ec0a580b70272 0x6417f8015092a) (w 0x178c51e87f080f7 0x9f46548c170b4e 0x1fc207cc7fd0ff6 0x320c07a85a70dea)) (q (w 0x1ff420380f90272 0xa9c15287870ff6 0xbfc00a814500f6 0x257c40a43bf8032) (w 0x126c1db8771102e 0x10c426d8c1f11f6 0xefc17f801516d6 0xa9c152849518fa)))) (q (q (q (w 0x31f407c43b780f6 0xa9c00c84950176 0x2fa07cc07b054a 0xa943a485e307d6) (w 0x3e403d83bf054e 0x104e17f80151842 0x101c227889d13ed 0x1fec3fe879f07d6)) (q (w 0xbfc00a84130f0e 0x1ec15283bf054e 0x2274060443181f2 0x125463e83b70042) (w 0x1ec15283bf054e 0xbfc00a843107d6 0x26843d0402181f2 0x20f207cc7a50f56))) (q (q (w 0xc9418c43b78b4a 0xa744e243258486 0x153c28843bf8546 0x7403e45118bc2) (w 0x16be13f8cea80fb 0x841df87cf017d 0xa9415184130a22 0x64615807b054e)) (q (w 0x1fec45087f88043 0x227421880bf8fea 0x12540108c2b18fa 0xa9c152828b0032) (w 0x24cc20f402180f6 0x21b44fb88750e82 0xefe175894a80f7 0x104e3be80491015))))))) (q (q (q (q (q (q (w 0xea00ec1b30039 0x120c3f6443183e2 0x1d560f885448a23 0x1eda006c4690019) (w 0x178c2c3405b80b6 0x1da60f9876891c3 0x37ba492c0b70f0d 0x153c04e49338a9e)) (q (w 0x252e2ee8b26813b 0x353a4a7c54d19bd 0x11e46cb495f8bc6 0x264623a8c2e931f) (w 0x371a4d4c4851bf9 0x120c5cb49ab8c4a 0x281e3088e769407 0x36021a4c4770691))) (q (q (w 0x169c31e4a1188f2 0x287e23e8d8c9427 0x2232088c2b50221 0x11bc516488d8c4a) (w 0x28b627e8bde88df 0x36f2518c61d1899 0x17745814a3d88d6 0x216e2d2885a948f)) (q (w 0x19da526c4791ce1 0xaac6f44a7d8556 0x2a766a48c9a9523 0x3542239c4731b21) (w 0x11ac5c54aa18c32 0x1b0e2a586c2956b 0x2c02562c47d1bcd 0x11e41e34af78c32)))) (q (q (q (w 0x67630a819c878f 0x11ba23cc5e10b0d 0x11d462a446f8c3e 0x2c9e23b8da09603) (w 0x1cea527c625149d 0x11ac550473b8c2e 0x1bfe31286fe88d7 0x2bda2bdc5490af5)) (q (w 0x11d419d4aa188d2 0x11d630c8e0c8677 0x1de209bc1371015 0x15a42b183970a4a) (w 0x2ca60f2817c95ef 0xfb463e80b716dd 0xe5c3b64b458636 0x1c4c6654b4b8ff2))) (q (q (w 0x176c4964b5d85d2 0x226441d4b6382ee 0x23345b7c6cf1746 0x1bdc21b8b630596) (w 0x22742ed886d13ee 0x53c24a814b18fa 0x1dc25b1c0190042 0x126c20980490b4e)) (q (w 0xc540d684e09717 0x2e5e325883c89c3 0x94427082cb1c26 0x1c0c320887509c3) (w 0x318c5298c1f0942 0x53c2ed8b63031a 0x31f401082ff002a 0x2d8e00c84950296))))) (q (q (q (q (w 0x5f41658ba70629 0x21b421b86f716de 0x22744ef825113ee 0x840a785db03e6) (w 0x125400c814b18fa 0x228c3b04b6f96c6 0xbb418a821103f6 0x21d40f98b8b02fa)) (q (w 0x307c25087031202 0x176c5b18b6f18c6 0x8417f8015029e 0x125400c814b18fa) (w 0x210411186948ec3 0x164429185c50efa 0x21644b485ff0c02 0x27dc3ad860b086e))) (q (q (w 0x1a5624a8c7d113a 0x2d8e3b885a70ef9 0x205c5b7c2231145 0x2dbc41e4ba3902a) (w 0x2d8c5d185a71082 0x240443a8ba39716 0x318c60f84a10e06 0xa2c1868695174f)) (q (w 0x540a785db0ec2 0x52c63e802105fe 0x2b4234ac4950032 0x1ddc3b78b87064e) (w 0x27dc43a83530ee2 0x160a3b0c8910dca 0x394c36782511d1a 0x15742ed82cb061e)))) (q (q (q (w 0x131c6f686008edf 0x1b6c566876f100e 0x201459f832109ce 0x1d841c383930ffe) (w 0x10dc21f8449026e 0x1d0436986e50e2a 0x27dc1bd8353198e 0x21d443688911472)) (q (w 0x2fbc44e85db0bce 0x53c0a285db0e92 0x31f401082ff002a 0x4de24a80190296) (w 0x7cc09b8b5d0d29 0x4de00c814f0042 0x2f4c1c9c89d0ab5 0x31f409b8b6b16c2))) (q (q (w 0x540a5814f092a 0x26dc00c802105fe 0x8400c84950296 0x22745a58874826f) (w 0x5401085db174e 0xa945a2444985fe 0x91c63c44c798fa 0x1dbe14e8d708d2b)) (q (w 0x4dc24a84c70891 0x7cc17f80150032 0x26de1c3876c8893 0x2534568c44d02f9) (w 0x4dc3b78449167f 0x1a540be44498042 0x642248b4582e6 0x112601081370ede)))))) (q (q (q (q (q (w 0x131c5b58b610725 0x8409b844917a6 0x125417f80150032 0x1dbc00c8b4503e6) (w 0x845cc8021026e 0x21bc07287aa8043 0x30ac01041378d9e 0x149441540218032)) (q (w 0x164c14c8d268727 0x171c2b185690b2a 0x178c40e44498b82 0xb742928bb1112a) (w 0x20aa263c6750c82 0x139c42684c71576 0x1d6c4b488590892 0x7cc41688471afe))) (q (q (w 0x53c3ba81450f4e 0x31d4486878f105e 0x54c41888110296 0x305c5f948958042) (w 0x94440e85e30e92 0xb745aa86cf01ca 0x2254610882b037a 0x5143d381f31062)) (q (w 0x22560108153121a 0x14a42fe82cb163d 0x28c44bc85910a46 0x20a44268c430302) (w 0x228c02488030aaa 0x19d439386870c82 0x6f45ed886d0c16 0x1b344c74abb905e)))) (q (q (q (w 0x2134366c0490ad2 0x2bc4018d0f1052 0x211c55d882b17ba 0x377a55dc77503e6) (w 0xa1c2c3828b0b22 0x7fc1ee817f0156 0x182c3ad86870dc6 0x20a40de8049064e)) (q (w 0x2fbc3a4882b1006 0x2efc55d882d17a6 0x243463a88950bb6 0x52c3ba882f1022) (w 0x22560108153029e 0x37c3c788b30f4d 0x27a43e24abb8162 0x2baa4f4c7950ef6))) (q (q (w 0x2bae3b28781008a 0x1e9a5a2cbfb12a5 0x56c3ba43b98772 0x2c43af83b9008a) (w 0x1efc48688110f1e 0x18ba1dcc021112a 0x22cc3ba87a7008a 0x24343df83b902c2)) (q (w 0xee644a802105fe 0x2d2e2f18bb10f79 0x2bac48580df14c1 0x59c0b287b71122) (w 0x2e9e44a83b902be 0x27b25d7c3fb0f31 0x1edc5d388911216 0xee40b3815f112a))))) (q (q (q (q (w 0x2ee61118d36974f 0x49c33288d91755 0x1145b585a71b62 0x205c5dc87fe97b3) (w 0x2dac40a87491256 0x2ee42f1850a9773 0x199433488d912d2 0x27b444e8b6b11f6)) (q (w 0x227448d8b6317b2 0x57c0b38165174e 0x310a1dcc8950772 0x37c5754bd999b2) (w 0x224448589ed14c2 0x1d7c55d812495d7 0x20a255dc8911216 0x27b25eec82b015e))) (q (q (w 0x126c344890b00de 0x176c3a4892b1746 0x2bc0af816702ca 0x2e9c44e890d1236) (w 0x1be01088950772 0x20b412880ff17e5 0xa9c0f984c70d9e 0x8441887a705ba)) (q (w 0x232c02488028773 0x1dd46108b6b16c2 0x5140a583b8898f 0x1efc0228aba8773) (w 0x1dd4263882b0772 0x84037881105fe 0x1e3c59587a68773 0x53c0b0815b0f7e)))) (q (q (q (w 0x2044448890b0772 0xee60378b990042 0x318c4dd85e312d5 0x211c5f68db30ea6) (w 0x1e9c07f82dd105a 0x6f40a2814f0296 0xa9c0f98b6b1056 0x211c70144c79062)) (q (w 0x3fc058882d024e 0x2dac41581bd0f1e 0x3fe3ba804503e6 0x1e9c06f8b810249) (w 0x1dd402280ff1166 0x20c45b5882b05fe 0x225616e89f881ff 0x5840ad878f0f4e))) (q (q (w 0x20c426387bf01fe 0x2e645b5882b037a 0x20441dc85a91052 0x324207fc06f0042) (w 0x11b44ef43b9886e 0x2fb452c82511936 0x6f45a582dd0586 0x19043e4879b0f86)) (q (w 0xa9c0f9867515d6 0x33c4368898e898f 0x1f043e287b91afe 0x2fec57587bb0f92) (w 0x57c2638c2116c2 0x3fc4a4815302ce 0x1d2464d44c780de 0x6f45a582dd17da)))))))) (q (q (q (q (q (q (q (w 0x19043e4879b0f86 0x131c5b5867515d6 0x54c0b3815f054e 0x2e6403780ff1292) (w 0xb7471e44c780de 0x22ce63080450446 0x37c4858b4d0f01 0x6f4451866b0d12)) (q (w 0x1d9444a87629197 0x22560de88cb008a 0x5fc46c88f51b11 0x28544b088f58cca) (w 0x2c406f82dd008a 0x22543c987ab0ef2 0x20fc02288ca912b 0x1de244ac8950efe))) (q (q (w 0x232e0de8d790446 0xb2c33288d9058e 0x2a7456a8a6115d7 0x205a44ac8950422) (w 0x1e8c3b888151166 0x384a44ac8951036 0x2ac093866511b2 0x2fec48e817f050e)) (q (w 0x2b5416581ef0d86 0x94412a817d0486 0xa9c0f9886913be 0x2b642c287b29167) (w 0x22544c988b30e92 0x23d450f4895854e 0xb7411180b114c2 0x1ddc3c88967100a)))) (q (q (q (w 0xfa2459c5a91072 0x19a41c486871c76 0x204c4f687ff0446 0x15bc5fd88b30ee2) (w 0x30845b58b610a56 0x59c0af87b7112a 0x3fc4a48153098e 0x338c64544c780de)) (q (w 0x22561538d671292 0xbb444a8b1502f9 0x166c5ae84b30bfe 0x131c6b385db0cee) (w 0xa9c07f816702a6 0xc6a037c1f300de 0xa940868c2300ea 0x3943d84075816e))) (q (q (w 0x35fc4b4819c81ff 0x43403a801a898f 0x1145d94075889a 0x1f243bf88270f62) (w 0x22561d08416821b 0x99c13a8a2d0ba5 0x16ec2b448b3854e 0x1fe43fa837b1886)) (q (w 0x1fec20b8c69017e 0x16ee43687270fde 0x263a47ac327103d 0xa8c18b491d86f6) (w 0x155443949ed80de 0x36bc1a7867e90e7 0x14940de89c10a26 0x13a42788593069f))))) (q (q (q (q (w 0x25e44388cf309e6 0x28e438a886d0e4e 0x1cea289c60b0d0e 0xfec25e879906f6) (w 0x26e233fc51307da 0x211441b85250d3a 0x1c9c0de8bdb0cfe 0x19fe51c871510da)) (q (w 0x1e4c41983fb1141 0x28c233fc67f107a 0x204c40a869d8a4a 0x1c9c33f881b1032) (w 0xb5c384467f90da 0x1c2629289b91152 0x206c1fd8b3912f1 0x1dfc024880d0aaa))) (q (q (w 0x1d2c39387090f32 0x131451c871510da 0x5fc30586871146 0x104a516c1bd17b6) (w 0x1a1c4518a2d10e6 0xe3c35d48738c16 0x13cc2788175033a 0x284c4bc85950b26)) (q (w 0x20543bc879307f6 0x19fc439883d107e 0x67643687410e4e 0x1afc26783330659) (w 0x1040cc817507ba 0x25e42ca80ab0092 0x284c4e688a317b6 0x1dec41d8d7907f6)))) (q (q (q (w 0x210c40b879513d2 0x1a1c485819d1082 0x224433a87410dc6 0x106436875b0c16) (w 0x1d8c3c88d250f11 0xcb61c4898e833b 0x9040208b6119f5 0x1fcc1088ccd0396)) (q (w 0xc6418b828b054a 0xcce01089ed00de 0xcca1c7c3891115 0xa745de4333973a) (w 0xccc35fc3170632 0x1fda199c06f13da 0x6f43fb48738d9e 0xb2c33a8bed1117))) (q (q (w 0xccc18589e98422 0x2ee42d3897493db 0x217c46c87270586 0x247c6318ba30d0a) (w 0x6845b18a5304a2 0x247e44e81f30d2a 0x7e44ba81bd0c95 0x2986285869f0d0e)) (q (w 0x9d4136817f0cc2 0x247c0be825505ce 0x844f6890d11f6 0x79c10882cb00de) (w 0x247e55e81f30666 0x20ac6398a2d0a25 0x2172020c041105e 0x20a4417882b18e6)))))) (q (q (q (q (q (w 0xdec50c467f8cfe 0x16542c984c710bb 0x1c2440a87931426 0x21b43a587410e4e) (w 0x32ca263ca390e2a 0x131426349ed8f9e 0x4ec3e444c78cfe 0x228c4fc80dd007a)) (q (w 0x33f43cc87b1058e 0x27b233fc81b107e 0xa2c0108041098e 0xbac33f81ed0396) (w 0x182c34382a3199a 0xc6c1528a3911b2 0x1bc19982cb123e 0x37457f8c048083))) (q (q (w 0x20ec6bc82c71146 0xb2c66682eb0082 0x1a1c51c88d90546 0x1bc48f831b0c16) (w 0xb5c5be40418666 0x149436781bd058e 0x21b43a587f705af 0x2df2263ca3911b2)) (q (w 0x284c36782c704b6 0x206c41f8cfd0f32 0x87410b87fb098e 0x1d04152828b0596) (w 0xc6c51c88d910da 0x1043fc833300de 0x11143514041923e 0x1f3c3d1864d13ce)))) (q (q (q (w 0x1a8a10ec8fb102a 0x193469484c781ca 0x169c41e87cf0f5e 0xbac07e88fb043a) (w 0xa8c4ed804102fa 0xccc037891f0636 0x31cc42689788083 0x2af4020421d913a)) (q (w 0x5d422886ba8083 0x19fe01e807c88a3 0x1f3e03789e90635 0x9b42f1817f14c1) (w 0x22740be874905ce 0xc6c10881e70f9e 0x1bc2268c210666 0x356a3e7c1f30082))) (q (q (w 0x1b3c4b182510c1a 0x29a22a1c7f70a86 0x150c0f789630c1a 0x1bc2268c210596) (w 0xccc3e7830b0082 0x279c1e38e268617 0x6f44518b550946 0xf1e30586d10d0e)) (q (w 0x150e40a83fb0f25 0x1a441fd821b0ec5 0x96c5aa809513ce 0x150c36781bd078e) (w 0x170c1f684b9086e 0xc9465984e712f2 0xe6c0be81cb077e 0x1fcc44a841706f6))))) (q (q (q (q (w 0xc2c3a485490bc6 0x21b451c874111b2 0x1bc22682cb0042 0xa7414580411842) (w 0x25619987cf054a 0x96e1b38343172d 0x1a7c24d8b8b0da2 0x1934285837b0736)) (q (w 0x22541df85e3082e 0x2274486817d0e92 0x1f3c14e82a5012a 0x1bc2268c210042) (w 0xb2c43940418082 0xc6c0d08a5304a2 0x25603782a3062e 0x4de36781371041))) (q (q (w 0x2e8c34288d909c1 0x294c04a889d18c6 0xa8c34a831b0342 0x25602085db00de) (w 0x1fcc185c2110b75 0xc5c15280210632 0xeb4348433380de 0x2d5421287ff04b2)) (q (w 0x66406e8b011486 0x128c5fd85c30276 0x228c5ed803d0826 0x24d44368741037a) (w 0xf1e30586871472 0xf1c41e854310e1 0x904474843708b2 0xccc631817d0396)))) (q (q (q (w 0x2543b780210fe6 0x84418b82a50516 0x1bc18c8b5b0b22 0x96a199c0410bb6) (w 0xe24344864d0da6 0x2e2c5d18b6308b2 0x318c12088e90936 0x2274486817d01fa)) (q (w 0x176c01083190666 0x1bc02080950ede 0x1bc3b780951262 0x1b343ba40958082) (w 0x2f7442688031a1e 0x1e5212dc811105a 0x39440f419d833a 0x279c7138aed0f52))) (q (q (w 0x27943ad886f0dc6 0x96c67d811107da 0x294c14382510156 0xb2c17782110342) (w 0xa8c34a83170636 0x141c2ed806f0042 0x2545b58b61113a 0x2fa43c441118082)) (q (w 0x96e404880b100a 0x20dc3be84130659 0x18f40ce43339082 0x204a0cec25b0666) (w 0x67440c88171a5a 0x182c39387410da2 0x252c2c8889d10da 0x1b6410881f3049e))))))) (q (q (q (q (q (q (w 0xc5c18c828b054a 0x2dac5b0806f0ede 0x24c40888041012a 0x1bc020876f0222) (w 0x1bc020876f167e 0x63c2ab8cea8083 0x25634e87f480df 0x44640983fb0f21)) (q (w 0x1eb20cecbaf1035 0x93e3ca87c51656 0x96e1fd82dd0f01 0x96e12d82dd0f45) (w 0x203466b804712a5 0x206c3e4877f0f32 0x8d4037433387f6 0x104e4ed817c878f))) (q (q (w 0x126e22687cd047a 0x8ec48980c10fe5 0x213422440c18f9a 0x1dd43c787270e82) (w 0x27dc4368831105a 0xa0c1028c8712d6 0x8ec44e80c104aa 0x8440208c7d0f9a)) (q (w 0x128e12a87b28183 0xc4406081451222 0x1df2060c0410f9a 0x3044178841161e) (w 0x1043e6823b18fa 0x128c0be40c1913a 0x8d418880c102a6 0x30602087cd045e)))) (q (q (q (w 0x343a251c9110f99 0x13a42b4839706f2 0x1eb404d87c489c3 0x13845a8409b9086) (w 0x20e41e8883289c3 0x21b4393809b09c2 0x2d7c13c896b0b22 0x80c10280cb190e)) (q (w 0x128c12a8283050a 0x227411d83110422 0x55c0a580410f9a 0x1bc3fd80c102ca) (w 0xc3c02087cd046a 0x21ec0ad87a88137 0x33cc060c8751476 0x22744bc84e9043a))) (q (q (w 0x8163fc80cb98fa 0x226420f815b0ef9 0x20bc420827993ee 0x31f443686f7040a) (w 0xee44dd4205913a 0x154c5af43b9954e 0xfb412d83b88947 0x13a42a1819d09c3)) (q (w 0x2cac3e0419d9142 0x142e40987910f52 0x1f1a127c24f102d 0x20643cb87af1656) (w 0x142c127819d0b77 0x21b4448874b1216 0xa94102815f02a6 0x1f3425183150516))))) (q (q (q (q (w 0x26e44e809b0082 0x28ec3c78b2b0f7d 0x2902102c8911216 0xafc058837b0ab2) (w 0x1e9c3c0879b10ea 0x28ec3d14205840a 0x20c2102c2051022 0xe5435d42bf8ce6)) (q (w 0x89e113817506a6 0x112414c89bb154e 0x136c3ba878f1056 0x1d2c3938205029e) (w 0x1d8a102c86d0e82 0xdec3b8876714ae 0x1bd444c87611d2e 0x21b437b89f710ea))) (q (q (w 0x1b360358aa68c7b 0x1efc41584491576 0x18f440887750f1e 0x8140ad8145021e) (w 0x310c12f82bf0b26 0xb2c17f84e90196 0x227443687410e4e 0x25043e240cb98fa)) (q (w 0x1eb441181450bc6 0x1e544168a3b0dea 0x20a2087c843102e 0x20ba060c8390182) (w 0x43c06080cb04f2 0x227443686f718fa 0x2a9c11384488197 0x43e3e187671376)))) (q (q (q (w 0x1d943d586cd0891 0x1c9c0588b2b0ebe 0x2244485886d0e82 0x11240358124840b) (w 0x20543b88c61154e 0x1c9c14c810f040a 0x242c436874b0e82 0x1ac518410f9122)) (q (w 0x14945538125040b 0x1e043c1879301be 0x1c9c2c9810f0ec6 0x13a4448890b10da) (w 0x43e4508c4304be 0x1ec43cc8b2b0f91 0x13842a142279036 0x89c2dd84e9021e))) (q (q (w 0x54c0b3850b049e 0x1d2c48580cb02be 0x1f34251886d1122 0x26c165889d0082) (w 0x18bc29282048197 0x1e9c3df882b154e 0x136c27488310eea 0x30643687270182)) (q (w 0x43e0b2814b0e9d 0x89e3d18dd70ee1 0x2aec2928205154d 0x89c1fa87751056) (w 0x55c0b082ff021e 0x21b439386f702ca 0xfd440d420589d2 0xfd441442799062)))))) (q (q (q (q (q (w 0x30413c8227040a 0x5940ab814b02c2 0x20b41fa84da8183 0x55c0b080c1102e) (w 0x107c4dd40c182ca 0x20bc4228841107a 0x594436874b0182 0x26c16580cb02ae)) (q (w 0x1043e684a3113a 0x26e02087cd1a26 0x1fcc3fa84e915ed 0x30618d82110476) (w 0x36940be81cb02e9 0x165427984f113ee 0xa8c6ef85c7043a 0x1c9c060828b053a))) (q (q (w 0x31f444e886d0e82 0x2094644880a8183 0x20bc43a86f5070a 0x1043e684a30182) (w 0x30663e889d0136 0x211441886731071 0x1cc2060cc7d0182 0x15643e28c1f00aa)) (q (w 0x208c2f18c871282 0x21d451d86f50f5a 0x210c40b8795105a 0x26c02087cd0182) (w 0xc6a060cc7d113a 0x30444e809b0616 0x2ddc0e584508197 0x164c3d48b6d02fa)))) (q (q (q (w 0x228427984f10b2a 0xa7415185c70b8a 0x1d2c3a080cb0516 0x2b92102c89d10da) (w 0x17b421b8d290b22 0x1ebc29282dd16ee 0x6740884227907a 0x89c06582050516)) (q (w 0x2364436874b0946 0x1043e6889d1472 0xa2c0ce41118182 0x44442288390196) (w 0x2274436874b0946 0x32e06080410f9a 0xc6c10880950fed 0x12f41bd8aa6812b))) (q (q (w 0x13a445083ed0a86 0x1c9c04a828b0fea 0x244a088c89d10da 0xa2c18d831705ce) (w 0x1e6467983fb12f2 0x32c3fd81111036 0x26c02087cd0946 0x240a060c0c1113a)) (q (w 0x3043fc40cb85d6 0x155c60a83188183 0xc5a088c3c7031e 0x2520cec2a519a6) (w 0x1fe43fd8d7f12d2 0xa9418d819d1226 0x26c088889d0182 0x25602087cd0946))))) (q (q (q (q (w 0x248c4c98c6b1a89 0x1e9a04dc54d047a 0x25ac03d883116ee 0x1ee436874b18fa) (w 0x17c2060ccdb10e1 0x30412d86031a6a 0x1ec0a985bb145e 0x21b4448874b1216)) (q (w 0xf42a6823d113a 0x3324105827b167a 0x5f44b1852303ca 0x26c145829d0546) (w 0x386a03dc54d047a 0x153460d8d45034e 0x44666d8dde8183 0x28bc0888d03105d))) (q (q (w 0xa2c13d88911216 0x5140af892318fa 0x227403d83bf05d6 0x794105803d1992) (w 0x153411e80c11776 0x1043e6854d190e 0x1f3203dc0951842 0x6762a4811199aa)) (q (w 0x1ee04a804100f6 0x248c04d82eb0181 0x26e61087cd047a 0x25403d82a5033a) (w 0x1145db407b8082 0x6763be87c7012b 0x8163e280950ef5 0x89e3bb80950f81)))) (q (q (q (w 0x81610883710409 0x53c0a988471059 0x170c06185c084b7 0x1cac329885900e6) (w 0x1ce1c48bfd0e66 0x30e41a82230eed 0x482039c4e900e5 0x1a743fc412181c2)) (q (w 0x374c10887f50fee 0xa660f989130ff2 0x85c18a82cb05ad 0x149451888a90422) (w 0x1f2450a87b0842f 0xa1c0a9815f0156 0x7e4165817f062e 0xb5e336890117da))) (q (q (w 0x88c18d81670efd 0x20c416b830b8422 0x85c3fb42d799fa 0x19d4320802105ae) (w 0x85e436874b0e4e 0x1a3435d83950459 0x22840cd866f02ea 0x25ac0e583b907da)) (q (w 0x13a4553835305fa 0x17b42ca89bb0782 0x3a5a16bc5250596 0x57c3f98371872e) (w 0x2a9c17f82d702b6 0x341c16589bb09d2 0xb2c2f6859111c2 0x28c4108831b062a))))))))) (q (q (q (q (q (q (q (q (w 0x21543e442d78a4a 0xa1441380ab0176 0xe5614c8255193a 0x52c1288d8f0f91) (w 0x24e415f441f9a46 0x37c70b42bf9062 0x54c3e48449942a 0x1904336841f057e)) (q (w 0x57c15f441f8cea 0xb2c20f87b102ae 0x19b41ca831b062a 0x21543e142bf8cea) (w 0xa1441080ab0176 0xe5614c8255193a 0x1f0a20fc4071475 0x107c41581530892))) (q (q (w 0x107e33a86410cda 0x43c1288ddd1055 0x107c3c98d2302ca 0x2262087c86d0dee) (w 0x1e4c3bc882b080e 0x1eac0ab815b02be 0xc6c18a82cb021e 0x1f3415f82d7072a)) (q (w 0x1bdc393874b042e 0x1ec33a886d0cda 0x1644470410f8fea 0xafe0de8bec842f) (w 0x43c16bc5a50fe9 0xfb45608852821f 0x43e08787f8872b 0xdec25e83931061)))) (q (q (q (w 0x2284518856907da 0x107e436872709d2 0x1024200816f069d 0x20cc3c885130e12) (w 0x1d2c38a841f1072 0x21b451c89010e4e 0xa643e680210cea 0x844152829d0516)) (q (w 0x5be16b810f0622 0x1d8a14ccc250f4d 0x227a1a7c407072e 0x1dd43df840180d6) (w 0x56c0a2834f103a 0x25ac5bb8298869f 0x10043cd434f869e 0x57c16e87a50eca))) (q (q (w 0xd3c0a983b902ce 0xd3e1f68aa70a4a 0xb2c4dd84970fe5 0x23841a78319097a) (w 0xdec2b185c30b22 0x19b43a0874b07da 0x21b44508aa712d2 0xa2c2928d7f0cea)) (q (w 0x13a40b7810f054a 0x43e3fa87fd0fee 0x43a0b7c27111c1 0x2f6a087c7f905ae) (w 0x9fc1f542718992 0x1f1c05d88b0869f 0x1fea1dcc03d008a 0x29d43bd410f821e))))) (q (q (q (q (w 0x54c0b387c5180a 0x43e55e810e8803 0x1026175822f0629 0x1df220fc03d113d) (w 0x54c0b387c71386 0x24fc26981fc8893 0x88c1c486871122 0x1df4334890b01be)) (q (w 0x59c22487c717f6 0xe3a224c80b02a6 0x29cc4b5438f8446 0x20ac06f86a3086e) (w 0x352a228c7a70f7e 0x1d5c1288821088a 0x236416e80df1ac2 0x3e224bc6030cca))) (q (q (w 0x125c264c7ab0a4a 0x125e30186650e2a 0x136e16e80df0589 0x136c3d58b6f0ec9) (w 0x199433488d90d0e 0x163c0558251146e 0x318c5fd87b71956 0x131a270cb6b0c26)) (q (w 0x1f0c3cd87bd088a 0xdbc25a8b72898f 0x249c3bc44f18c1a 0x944141875702fe) (w 0x236416e80df1ac2 0x180c33486870cca 0x180c33287150992 0x178c26384f117f6)))) (q (q (q (w 0x30ac228816709c2 0x43c5b587cd0042 0x242c6cf44c980f6 0x1d5c0b386a10ef6) (w 0x20ec60287c5105a 0x30ac26484e18f5a 0x43c5b587cd0042 0x11433544c980f6)) (q (w 0x59c3bf82230a27 0x20c42c9c7c901be 0x132442187b119fa 0x1f340108b6b1856) (w 0x36ca264c07b021e 0x96c416882b1436 0x2dac05d8153029e 0x3e454e875684b7))) (q (q (w 0x16565fd85251146 0x88c5fe84450255 0x1de4403882105ba 0x1a1c44885950f56) (w 0x236438a890912d2 0x180c33286691216 0x33b42f184f117f6 0x2dac22881670f6e)) (q (w 0x1f34010825b0992 0x96c270807b021e 0x43c3e6802116d6 0x54c2c9412b80f6) (w 0x210c3d88cfd1062 0x2dac3e680210256 0x4ae0878d13021e 0x240415f897103f9)))))) (q (q (q (q (q (w 0x37c0298e3c84b7 0x1e7c3fb87ed05ba 0x2a2c5aa44c98422 0x131e26387c489c3) (w 0x20b2278c4651405 0x201a228c83108a2 0x28dc50f866516f2 0x14943d6459381be)) (q (w 0x1eac12d871901f2 0x37fa12dc4c70b26 0x33f43e4880d01be 0x1144278825b0f62) (w 0xa14330817f0156 0x95413682750e26 0xb2c10881e705fa 0x2dac4e983170636))) (q (q (w 0x286a12dc7cd0042 0x13c62aa84e304fe 0x27bc24b860d19d5 0x180a24bc4c717f6) (w 0x84454e831915d6 0x125c0bf8e228b27 0x125e5fd84c70b26 0x20343bf8a45104d)) (q (w 0x210c41f87b10f92 0x18c03e4497892e 0x132418c897703da 0x1f3415182a5098e) (w 0xc644d386648993 0x209c06f824101d6 0x1ec467e817d0f92 0x13c40b784970992)))) (q (q (q (w 0xa7415189d30a0a 0x1ec5b587cd04b6 0x25da075c12b021e 0xc6c18c820903c2) (w 0x3ac0c78557078e 0x36ca075c10f0256 0x211c5b5882b0c12 0x57c0ad8831105a)) (q (w 0x1f3401080eb021e 0xc6c49d8aa48257 0xfac30685ae82df 0x1ec0b782a314d2) (w 0x21ac379416f821e 0x5bc34a886b199a 0x43c68980eb0256 0x43e2068ac081d7))) (q (q (w 0x20c2075c0eb0ff5 0x1dd2095c7d70042 0xa745d0416f964e 0x29741bb8bfa84b7) (w 0x2ed21bbc549007a 0x7c44bb43c78422 0xe8418d8a190afe 0x10362a48ab9049a)) (q (w 0x9440728c771039 0xb740de86cf16aa 0x20a43d3882b0b4a 0x125e3e680210256) (w 0x11b60bc82a308d9 0xb740de8d6d16a9 0x1f243e187bd0b4a 0xdca264c7c10f36))))) (q (q (q (q (w 0xef452e8bfb0622 0x190406685030c06 0x59c44886751216 0xdce075846d02a6) (w 0x207c3ab88db164d 0x20cc3d489670eee 0xdcc1dec5a51072 0x2a1c0b381530992)) (q (w 0x3ac3e68c21092e 0x13c66bd881c86e7 0x1d7c48580ab164e 0x1dd42d280451122) (w 0x56c0a288290f7e 0x1f34010837302be 0xee465b437380f6 0x1f1c3be80df0d42))) (q (q (w 0x54c0b387af1756 0x30841b9882f02be 0x3ac3e6802100f6 0x47c3ab876486e7) (w 0x3345cf8603008a 0x19d44858641021a 0x43626483bd1122 0xc6c62881ef12ed)) (q (w 0xef655c824d0742 0x2a1c3e68497021a 0x30841b9844d1856 0x22a086c07b01d6) (w 0x20bc3e38d29077a 0x30ac543810d108a 0x11343e6802100f6 0x1382045c0eb06e6)))) (q (q (q (w 0x4e44e680dd0422 0x43633a81bd0176 0xef61df825b02f9 0x3ac1b9844d0116) (w 0x235c50d8d628117 0x25ac0de82dd01ca 0x4ac3d3882b103a 0x8405d8153028a)) (q (w 0x1b5c0b743738f9a 0x235c3508d631216 0x25740de82dd1762 0x1e9c415881d12d6) (w 0x1f34010812b0f7e 0x29920b7c3730257 0x235c485834313a2 0x2d2c6b684450d42))) (q (q (w 0x1f0c3de81bd05ba 0x61a24bc79b0f92 0x191c348867b0002 0x7fc0e98259032a) (w 0x6f445180f3058e 0x14c435c8692832b 0x6e41ae826304a6 0x41c07185f10bde)) (q (w 0x136c22282c70212 0x20fc3d5879305ba 0x1d5c3d240e3832a 0x15d407188271042) (w 0x197446c89090d0e 0x125c30186650cd2 0x5940b380e386ee 0x1f34262855d02de))))))) (q (q (q (q (q (q (w 0x6520b7cc2106e6 0x199433488d90d0e 0x3bc0228b2703a7 0x1efc415881d0eea) (w 0xdcc0b7815f02b6 0x1f3401084c51842 0x43c20680e282df 0x16ac262855d0256)) (q (w 0x321c0b787cd1842 0x74a071c7490a92 0xef4071410f81de 0x16ac643816f13a6) (w 0x308404585490e92 0x3322045c0eb00f6 0x26c0608bbb069e 0x8f40f9807b0946))) (q (q (w 0x3354075808b0a9a 0x1ee075808b0a9a 0xde2045c4e91685 0x2a745aa409b80ba) (w 0x290a060c2bf037a 0x94432287bf0ea2 0xa0c12e85290176 0x60c2e18a31050e)) (q (w 0x21644b4817f0302 0x1d6c30582bf17b6 0x21342d281bd0cea 0x20b4414882f1056) (w 0x89c5478c4281c7 0x2d6c2c88205033a 0x10418a82110bb6 0x277a075c7cd00f6)))) (q (q (q (w 0xee4335412b950a 0x25d43d7877d01be 0x6f4289416f8f9a 0x169441989670eee) (w 0x59c0758b4902de 0x1644071815f02a6 0x8418a821116b6 0x1ec2ed87cd0082)) (q (w 0x207412880f281c7 0x170c2c888e10b12 0x19d43ad864110b2 0x20ac3df884d0b4a) (w 0x3ae4168829105e 0x1f020c0c5db0b0d 0x6763e287c710fe 0x103a0e9c27d07d5))) (q (q (w 0x2d54164809104b2 0x31dc2ba8603009e 0x216459181bd03a6 0x19d43ad890b0c82) (w 0x8162c8828b1122 0x672113c5db13c9 0x6762c8828b040a 0x21043be822302dd)) (q (w 0x368c40f42058f9a 0x169441987770186 0x89c0ce8b49040a 0x3ac0af81670302) (w 0x84071828b13a6 0x1ec2ed87cd0082 0x3ae01087f281c7 0x1e0c3b380730f71))))) (q (q (q (q (w 0x1ce3e287c70f82 0x1eba0cecbfb176e 0x57c2d288410892 0x16dc08080c684c7) (w 0xe245fe80710b6a 0x1e4440287a90eee 0xb141318837106a 0x236432c89690c9e)) (q (w 0x15d433286670cd2 0x2ac0ce8b491b82 0x6042c8822707d6 0x57c0b2816717f6) (w 0x4ac12889d301d6 0x2d8403d83150422 0x1c63e6804101c6 0x5f2080c1530fe5))) (q (q (w 0x326c03941819296 0x224c301407397f6 0x1ce5fd8073033b 0x1cc131c2630fe9) (w 0x59c0c08591044e 0xa8c08087f302be 0x2d84038829d054a 0x1ec3e6802101c6)) (q (w 0x9442d286ce80e3 0xa14414882f1056 0x38e01080bb02a6 0x16940de80df16a9) (w 0x20bc41587bf0f4e 0x30406641019052 0x1f3444886751216 0x1ddc06189808183)))) (q (q (q (w 0x8142ba85a51066 0x59c11380c11692 0x10401080e30202 0x274c02040c18f9a) (w 0x13a41c483e881c7 0x1f143e387670f72 0x89c5fd819d17f6 0x1ddc0618094833b)) (q (w 0x98c5b0819d0f82 0x2d8407187f302ce 0xb2c177830d0182 0x1ec3e6802100e2) (w 0xa1c055804e80e3 0xb14350890b036a 0x4dc04acb490aea 0x4ac0808251044e))) (q (q (w 0xc5c18d82cb05de 0x1f34020802113a6 0x74c2c740c180f6 0x1f3402080c10bb6) (w 0x2eda060c07b00e2 0x8443f687b700a6 0x3045b089d30636 0x2543e6804100e2)) (q (w 0x4ac12887f3044e 0xc5c18d82cb05de 0x1ec038802113a6 0x1ca04ac7cd0082) (w 0x1ce3e682270db2 0x30e22f8b1902f9 0x1cc071c2d70ff5 0x6042c887f30186)))))) (q (q (q (q (q (w 0x2d843b780210632 0xa8c4e982a50182 0x1f340208071012a 0x1694317407180f6) (w 0x1fd43cf87b700a6 0x1c417787fb0fda 0x1040608b6113a6 0x156a038c07b0f9a)) (q (w 0x52c63e87f3029e 0x2efc2ac889d02a6 0xc5a039c07b00e2 0x1ec5df80730d4a) (w 0x1cc48c409580e2 0x1ec04a829d0546 0x22643bb407380e2 0x2244462821d1142))) (q (q (w 0x1df204acc7d113a 0x1ee2060c82f1132 0xfd441640c395fa 0x16ea080c841102e) (w 0x142a09bc89d1126 0x1fd20c0c13717b2 0xa2c6478c411c42 0x56c17780c1012a)) (q (w 0x231448585db0302 0x2aea04ac89d1122 0x1efc3ba8803008e 0xbfc04a81610ab6) (w 0x19cc4084095913a 0x179c04a88191026 0x56c0b0824e812b 0x21d44488c1f1216)))) (q (q (q (w 0x25644e8095105a 0x1d7c3dd8cf10b31 0xb0c0db8207007a 0x19d460186d30c82) (w 0xb2c055886f1122 0x294c18a828704a2 0x323c0be82350312 0x31f408082a502ae)) (q (w 0x25668f889d012a 0x2274448890b0301 0x301454987948183 0x227406088170f8a) (w 0x2540b2815f0bb6 0x1cc2518bbf0ab2 0x2b12060c07b00e2 0x1e0c3b1878101be))) (q (q (w 0x4dc48583fb0186 0x2b12061c89d1122 0x1eec3ff877118c2 0x59c060889d0186) (w 0x156404a815f02ca 0x1c403d84a3177e 0x1dbc0be407380e6 0x31ec03d8905012b)) (q (w 0x5f2039c07100e6 0x10fc41240c198f6 0x56c2ac87af1252 0x22641c2877d1016) (w 0x231441789f710ea 0x19cc40240c39122 0x179c06187f31782 0x1ec0388bbf0ab2))))) (q (q (q (q (w 0x4de4318a148187 0x227c0558d7b1049 0x56c3be8047024e 0x274c3e381370f5e) (w 0xe1425087030cda 0x15643fa85a51016 0x1ec0398071177e 0x169441741378186)) (q (w 0x30e06181371052 0x307c0ad842d111d 0x16944fb8875086e 0x30c4208835105a) (w 0x1c45df85db0ab2 0x15645df40c380f6 0x21b455183850fda 0x1fec3fc85a509d2))) (q (q (w 0x1dbc63d87d10fea 0x1c40f985e70186 0xcac63240c380f6 0x2adc58f822d0a12) (w 0xb2c33e868f0b86 0x17ec30086bb0b22 0x15a429185270a52 0xd41c28a29086e)) (q (w 0x25a456087931336 0x231432088590e16 0x19d43ad860b0da6 0x101c1fe84031122) (w 0xfb464981f305fe 0x1ec5df85590bb6 0x2a5c50a413789d2 0x3bc05584f08303)))) (q (q (q (w 0x56c3ba8ac51cbe 0x32643df81810f4e 0x4dc40188911216 0x1ec5df855907da) (w 0x606647817c826f 0x6761f68ac1109d 0x5143be80470f8d 0x1b4c3d7836702b6)) (q (w 0xe141a188911bd6 0x20f4417880b104a 0x324c5df8559026e 0x2354580413780f6) (w 0x6d6072843f1896 0x1df43e380ef0e89 0x6d43d7815b028a 0x20bc40588250686))) (q (q (w 0x329c09b85a5107a 0x324c5df8559033a 0xfb403d807100e6 0x2b043c341378186) (w 0x31ec3e887fb080e 0xfb41ca81370ede 0x1cc0f985e70186 0x1ef2061c07b00e2)) (q (w 0x21bc09bcd6d0aea 0x162462082510596 0x310c1458591191e 0x6762ed85a51142) (w 0x1ddc40f8a451009 0x74e41987c10f52 0x1df44128a451015 0x67441e87c70f5e)))))))) (q (q (q (q (q (w 0x2efc113855903a6 0x54c03d80711926 0x2a3c061816702be 0x15d4437419d80e6) (w 0x1edc16582ef04a2 0x274c18b858911c2 0x2284621828b0b22 0x2c020e9c5db0b4a)) (q (w 0x117c3f8879f01ca 0xfb425c8ca7086e 0x2efc2ac87ed03a6 0x1fec2d288910dda) (w 0x324c0ce87f50fee 0x30c03d807100e6 0x1ce0af840080e3 0x1f32038c0710ff1))) (q (q (w 0x180c3db40c381d6 0x2fec0af88911216 0x207a075c15302ce 0x14d20cec833032a) (w 0x85410d82d506b2 0x5bc6c189a11602 0x1ebc3be88251016 0x1a1c0ce85a5107a)) (q (w 0x19a446c89350e2a 0x2d2430185750cca 0x89c2a58bfb01d6 0x54c0af8167177e) (w 0x1045e9855d0bce 0x30c3e6807100f6 0xb1c113857481d7 0x84418c82cb05de)))) (q (q (q (w 0x152c3f680531146 0x240432087b7177e 0x6f42d28675021a 0x3ac3fa87f70ff6) (w 0x1f340208bd30186 0x2efa075c07100f6 0x1ec03880eb0a9a 0x14c0878e2e80e3)) (q (w 0x300c328866a81d7 0x27943de410d97f6 0x33c464d8d730686 0x2fec2ed87c50f72) (w 0x1dca0b7c15302ce 0x3ac41185750dbe 0x57c0de816f021a 0x4360a9816717f6))) (q (q (w 0x13cc0c386790e35 0x159c0fe800f0a66 0x24fc0dc833d17fa 0x35dc3a289690d0e) (w 0x3bc33482230712 0x20f440387c30ef2 0x43441080cd1076 0x176c4958bfb044e)) (q (w 0x179c0a981670f9a 0x1ec03880af098a 0xbb46ca400f8186 0xc644d28600819b) (w 0x43622f82ef0976 0x1fc4029810f0c05 0x89c3fb87ed0f6e 0x176c49589d3021a))))) (w 0x30c00787cd0082 0x1ec03880af098a 0x1f 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289410566),(6,123160269013145),(7,74962256253167621242880094),(8,5679292589441038684265956960772106),(9,84629271881429188815798289),(10,8227824370959386148911),(11,222657211752454),(12,7121154851568265969711),(14,15637610633),(16,869265103337013295),(18,1826997),(19,1139543209829400749),(22,126033247002113479417102347),(26,7140022271288023457899419850752092),(28,66497856829283426775498896),(39,10552519480648845746198),(45,113811198697502),(55,1117024664486797480),(56,9150621010532976558174),(57,86447051553017396412153935),(58,8892344059557773041817),(61,9298276027915945640030),(62,53198934889711963091353740),(68,7969822190145161576592),(69,36574175493948582008651855),(74,1139516820140916896),(77,8781650092014154530960),(78,15772475565),(79,37783101309056312685486140),(82,76472675473257231524511897),(95,614090803520804293636640145464),(96,869293695874465952),(100,157783945461786),(101,869290946961080477),(102,1139516820207960209),(105,6973684499365963677840),(113,16644882551),(116,21270102359165663830893963223993933839),(117,3948062648968916885535),(120,136904768422069),(121,11585037213480861949983),(124,896339318646771018263444185116),(126,1117024663345487984),(127,1134992876326576155),(128,9150666047630171045977),(135,86744375619998610054438926),(136,15973802030),(144,2170450587824128617940059114618894),(149,1035929081311797422),(153,113810125021279),(155,119857371906075),(181,9298122867041077305433),(184,316944992586160599706234126383),(185,1139516820207952017),(186,222104838832168),(192,9334921797192266408104),(197,1121525515335098537),(201,139103120883931),(202,6369424363672882103141249841315854),(209,1071985366591201449),(210,136904097587353),(213,1013416031379914905),(216,1049444827861950624),(218,4169446099150908809245),(231,18438037404183536125165574),(235,96218610081942),(238,128452353101016640017219596),(239,98967926169768),(250,37783285717946954278101023),(263,1071985365920039054),(267,1794165),(295,708174245916332513053702488158),(301,106115020095645),(304,7707632599821051386424524930646088),(306,1085473625216540847),(308,12013764757),(310,12685058214),(312,2596440614854788404081367739392042),(313,264946977058585738129508089873),(316,9298167937122211668057),(332,9150593952648576835612),(340,9298212975316300472413),(343,1013416031648391321),(345,136903694655641),(350,1116998273120706712),(363,15436030071),(367,1004408832393552031),(368,1842040971433844776),(369,36272091635505065020039217),(380,138551351550108),(381,138555109933185),(389,623989788998456924400863551535),(398,1004416526961541271),(399,1121502421430018193),(400,220457719136328),(402,8892402627795620307104),(406,100949475365900790123339790),(409,2810206990353453234079735559823031660052144153),(413,316946806011900613832550375441),(420,12765628834200420605963),(421,1035947775424913498),(427,1135033564296872055),(429,72845455256526777952116878),(440,76170370064718250629636177),(442,8781650092566125076625),(454,4353940559834756120623),(455,37783101309046414060429326),(457,8634085101539662078048),(460,33853465102418673146593296),(467,8855446076609973706895),(475,1117021358435156071),(479,1085473624679514269),(483,1360184405452513294),(488,316950433342874388617702916188),(491,702640711069573136),(498,122060220317785),(516,869295894897729693),(519,1918691093087393038351),(521,869291496649851040),(523,74961702850856957110386840),(524,136354476048599),(527,157239760085023),(529,38689980141205272815878223),(536,15906078861),(550,132504104542368),(552,5111761502069503518053476667752495),(554,136903627317398),(565,4612217506961602338876),(566,1135039610201907356),(567,1585333595798102089),(568,4612122917624390869014),(569,827014676888993628745944915982),(570,1032536902664781937796702502943),(572,1999083),(573,15090724729618677481482),(589,1085473624612405294),(593,15772401839),(611,594281949060922058407084941342),(621,1414199005826768925),(623,130857387303081),(630,12802616916633994494044),(631,36573880323514957748928556),(634,13282196230454150496295),(639,8486353555403184652456),(645,708171223601783476480765640798),(648,15101321294),(653,1126030764498362541),(661,1080990368768385136),(663,37783101318056363772248104),(673,8634040080387332194393),(688,37783322697012292857897007),(695,1035945572509343772),(698,119857236664347),(701,616566985867709923647397003329),(715,16778174515),(728,37782510950181813489213480),(729,1035950524270952538),(735,1020099166546597750554042572848),(744,1121530463808970968),(747,1121523865060548665),(769,10552519480648845746190),(772,136355549864143),(773,233105055989854),(788,213856219643910),(789,616559428347343398083389521968),(790,216055242899462),(792,128451098641342737766514699),(793,222652312666118),(794,224851335921670),(795,224853617901608),(796,12953313375),(797,12359850011322946732070),(799,1292559484488826894),(800,3547451),(801,1121515066820534441),(804,9150589446846235230297),(805,1053959968670015594),(806,1117012568717582426),(810,2269453),(811,2351385),(812,3449113),(814,3416349),(815,1135026961186545691),(817,3383583),(821,28411527860067136033734670),(822,3547423),(824,1801505829632655446),(825,316950131222086433105555210328),(826,237503102500958),(827,139104932790456),(831,53198934889711963091337231),(832,3187043),(833,1445681871819456550),(835,3481903),(837,316946806048744545341571121166),(840,234215221122891794),(842,106114214789265),(843,1117010365802012700),(844,3350841),(845,1914089222441615402),(849,37783101309053560886108186),(853,139104127541437),(856,3547457),(857,3187015),(858,3099395317538511470598),(859,218258695880776),(861,222656742391880),(862,224306009833544),(863,1085473625686212768),(864,3318091),(865,596758433196655324194147631256),(866,55497418992198156086805039802011418694),(867,15503974569),(868,3318099),(869,9335178535360469106861),(871,38689980141206370246869039),(872,3481935),(873,3514703),(876,869293696008650897),(878,122601586933790),(880,127008559759532),(881,3449175),(882,3514711),(883,3383643),(884,2842911),(886,3514715),(890,563014831117656152),(895,34156139337732942140547119),(896,299615645461932319830211756057),(898,100949254004974105169363023),(900,63145794622824019616746155566787059756),(901,3449191),(902,3481959),(903,2957607),(904,36271648864101102483046444),(906,3416427),(907,123708950962321),(910,136905640738984),(911,1414199008578387997),(913,15503974566),(914,11622025295916583190588),(916,14020628948305098670140),(918,3023169),(919,1441222253865271325),(920,986376289995956366),(922,1085473625149415596),(923,1837537373954220104),(924,15772410026),(925,37783285803524145237590064),(926,38689795678261536532955184),(927,8486371572000918749358),(929,2596448046424512636449282098659384),(931,2914918868503522131982),(934,38690238445175095931158620),(938,138554573168781),(939,11585118287070046167066),(940,1139516820946133145),(941,230906032734302),(942,316950432973898964300431220765),(943,4722897959304801992718),(948,1080969473349263407),(951,139101174407328),(985,963871487273713816),(997,9335174029561080250545),(1001,12147957910),(1002,1116988373153439787),(1059,8264925050529462878257),(1060,11142049619144025038865),(1061,2629919),(1062,9150621011627119288416),(1063,9150621011629736509529),(1064,4722897959307084005424),(1066,157236269932566),(1067,316941062212147251161759662097),(1068,3449209),(1069,36574175471422335386845231),(1070,53198934889711963091337297),(1071,3383599),(1072,5111711971772919535653629929406612),(1073,14899929111),(1074,12986944725439260139551),(1075,13872496542763753201752),(1076,1053968771004162154),(1077,106114483200145),(1078,227057742037086),(1079,4722897959306748379162),(1080,38690090871222505315172408),(1082,4722897960958297833552),(1083,3383611),(1084,2892091),(1086,8855148803293056737310),(1088,10066796595),(1089,136355549921511),(1090,435603471565315064417894124929123397148728),(1091,38690090848697360352673840),(1092,37480722275684918531293224),(1093,15703859243),(1094,1441214007528063023),(1096,235304079245406),(1099,12349489175),(1101,126458199482487),(1102,136354878636151),(1103,157236269932558),(1104,316949224417041257691215495224),(1105,1360145914559586318),(1106,91280319559469721832374286),(1107,118208171557006),(1108,13577348635934796931113),(1109,777497075318132378094990147631),(1110,1139548161054187691),(1111,562985690770784282),(1113,9187564022333110132913),(1114,1139543212648366288),(1115,191870416814152),(1116,76171514163715173493579932),(1117,1414228696466161711),(1118,1139548160853393643),(1119,16643973207),(1120,4612172460519766753309),(1121,999887088878043289),(1122,3514721),(1123,2892097),(1124,4612122917624391147568),(1125,8855491076861515391019),(1126,2048051),(1127,2744623),(1128,10589007612394208985168),(1129,38690238400125902631960624),(1131,28413151371721600210911258),(1132,3416379),(1133,2580767),(1134,16711934133),(1135,8228112640919634370624),(1137,9298028309044847181980),(1138,186372858675272),(1139,3099395317540793450536),(1140,9335178522163108225184),(1141,1071983716719780010),(1142,1914056233065955342),(1143,1835103),(1144,138554573152487),(1145,14362984543),(1146,8486484108109022879815),(1147,2810143),(1148,292182262275129497287248789526),(1149,1135043459901522039),(1150,14631034975),(1151,14362591327),(1152,3547439),(1154,1139516820342284448),(1155,137454927306926),(1156,3416445),(1157,3514655),(1159,4722897960958297866320),(1160,106114953126063),(1162,8781582520977380950175),(1163,213310893555784),(1164,9334921794992907550880),(1165,1117010365936230430),(1166,12323366350190788861966),(1168,8633724794875492786192),(1169,1085473625686343855),(1170,10671546392),(1172,139104194642139),(1173,137454457462991),(1174,76473782543654718270832812),(1175,3383631),(1176,1139516821281865896),(1177,15772475562),(1178,3416411),(1179,1134993976173994014),(1182,2744607),(1183,2951834874649078087697),(1185,1117015863494451230),(1186,136355549806721),(1187,136354475802753),(1188,136904298733721),(1190,1139543209829310624),(1191,1085463728873529489),(1192,104576695564619044209549341),(1193,35666558697440186103701518),(1194,127005338452110),(1195,138548934615101),(1196,1035913683047817277),(1197,108203325499062034197168166),(1199,15973703895),(1200,28411527860064937010446350),(1201,74962293218737005958398120),(1202,1071962825931694222),(1204,3481969),(1205,1135030266030686301),(1206,9224444022771391242410),(1207,1126030764498460845),(1209,8191070527389791625366),(1210,1117021362126258219),(1211,1135011022362738844),(1212,38690090871215908245405752),(1213,15839617247),(1214,4722659249834128965658),(1215,4722659249834531635226),(1217,15717511525130361974661126),(1218,1360145914492403726),(1219,38688024574640084908064782),(1220,14967037982),(1221,8781704118167319969961),(1222,18135732184825431763140622),(1223,12322888959833724805134),(1224,12322906976431257542726),(1226,1126030764497805355),(1227,292184982358223635150694195214),(1228,1139543212648267957),(1230,3481963),(1231,1071960626908471438),(1232,13355929156955451023407),(1233,132504104698025),(1236,1085491220019667089),(1237,13577312602188029632529),(1238,1135044561695310002),(1239,10589300394199615922190),(1240,63145794043468081231188187460934246448),(1241,1085491220020134095),(1242,113810124955694),(1243,79171347423311),(1244,13356005721448725102639),(1245,14020088508102268911676),(1246,8634085150470546735193),(1247,14899962010),(1248,13577366650333239574576),(1250,869293695404581009),(1251,864776898751234109),(1252,864795044385005724),(1253,8302034753246813479069),(1255,13892968607),(1256,16175079631),(1258,13825728607),(1259,14631485535),(1260,126455783997590),(1261,106115020226720),(1262,136904298971351),(1263,1035929081311772840),(1264,1035934029315457198),(1265,106115221528736),(1266,1139548159779520731),(1269,129758144553130),(1272,1288077324264357913),(1273,186368428949510),(1274,8855401009271242760281),(1275,4722897960958297866328),(1276,3210003707894929006617),(1277,1121520017173307542),(1278,1441220604597829661),(1279,8892402629997260972201),(1280,9187564047074940551344),(1282,8633945489401927565418),(1283,1004398935513677966),(1284,27506272503542194532073478),(1285,104576031414278396255133725),(1286,9298244511517399384272),(1287,708147646965437005387473829903),(1288,100949106358957323512569887),(1289,113643749955257344492765209),(1290,1288081172555079702),(1291,9298163401634934923350),(1294,12802616901239355179096),(1295,2914801762269296582678),(1296,8191070525190499868814),(1297,38689205292379186219532358),(1298,4464503924087350042638),(1299,38689205292379182997913622),(1301,38689980096170376053850141),(1303,10552672637125332533262),(1304,13577348635934797389872),(1305,126455716888743),(1306,122114716181317359810437190),(1308,228707009478750),(1310,12987070839973862924305),(1311,15200693646216236204092),(1313,4722897959306077224986),(1314,34156102417216046910119953),(1315,16980517099),(1316,126455783800879),(1317,1013416031648415897),(1318,10551929466763308425241),(1319,111225344855148633803726895),(1320,97318121816214),(1321,106114818842790),(1322,130857454854313),(1324,16779255989),(1325,139104932954332),(1326,8892344068353730928655),(1327,316949224417054765191562715192),(1329,131957033582759),(1331,1558296054712582175),(1332,16913481976),(1333,100949475365906288218857546),(1334,12685000875),(1335,11622025295916583059516),(1336,1121528814205984976),(1338,1288072926217846801),(1339,136905573990593),(1340,14698602650),(1341,1288082825849069582),(1342,139104932790441),(1343,36572404376805884261924882),(1344,10551947485558790660121),(1345,9298280541963685781712),(1347,16913465563),(1348,4722897959304802025494),(1350,1950129011758170168),(1352,139104932913321),(1354,137454927306861),(1356,12348448791),(1357,132503232192657),(1358,72541379050645752696397851),(1359,129207516127374),(1360,710652846410155876390106005564),(1362,72542670448848202592682128),(1363,37783285803524145908793424),(1364,111225787599529900205940815),(1365,8892402629447505019053),(1366,12765709898993713274909),(1367,1121528813870096557),(1368,106115489833113),(1369,3173218328681575415826),(1370,38689205305889981880049678),(1372,1085473625686147217),(1374,16913465579),(1375,846851936530965895563809734663),(1377,16980369589),(1378,4722897951058464817169),(1379,12322848430735546228806),(1380,1012735900909727103666564030482),(1381,2454332511476070823318859647434767),(1382,6937420967582208273945560611455046),(1383,9261351020068693541037),(1384,1085473625149374624),(1385,37480131907821365445066780),(1386,136902151209136),(1387,316950433269001833483577524284),(1388,1121530463808970936),(1389,1139547607540310189),(1390,869295894763405469),(1391,8855491110951476633678),(1392,279803768429039432424491483185),(1393,1855553419583356976),(1395,563014830916116528),(1396,8486204883282321530908),(1399,65288783471745004876275848),(1400,72845492303137862524829848),(1401,111229846414662417812946992),(1402,4427745545029673123880),(1404,1085473625417711761),(1405,136904768422005),(1408,12765628834750780792858),(1409,139105000104171),(1410,2039989),(1411,12987070831177098764368),(1412,137455128633566),(1413,1121502421899804825),(1414,1139541563380826285),(1416,1441222257891876920),(1417,175930249584688),(1418,16711999657),(1419,16711876789),(1421,136904768684201),(1422,136904701575337),(1423,11584825525606275170344),(1424,1085498363892015185),(1426,1121528814004191399),(1427,1288079524361396241),(1428,130304208887976),(1429,10551960996357672771609),(1430,1842034374364004401),(1431,256733219259744274),(1432,7464543302034975121872213387386988),(1433,1139516820946133137),(1434,136902151209120),(1435,1117021358501781547),(1436,130857387212905),(1437,8892402627796627038377),(1440,13614273640482575417424),(1442,34230825868741358564086974826047332377),(1443,1121523315305160857),(1444,1117019162029252638),(1447,12349390899),(1449,1139548159443697845),(1450,4722897959306748313626),(1451,136905372844263),(1452,1121523865061171369),(1453,76473782561672416254722225),(1454,9335133471322622247056),(1455,15973834974),(1456,15772401871),(1457,1117010364996706320),(1458,1004422024519680151),(1459,999887088878035086),(1460,14966825141),(1461,15772475614),(1464,981863885684563984),(1465,14497276111),(1466,940909693458982192140555878460),(1467,14020102025498287898653),(1469,4612194984014522097681),(1471,36573585135081779058147353),(1473,1441220608355999797),(1474,14020966716625669070901),(1475,38689980096170375785341001),(1476,13429788193594314203180),(1478,1441222253865246745),(1479,1819489987075645487),(1480,16911966269),(1481,8892402596458196713614),(1482,9335178535359059763379),(1484,2072825),(1485,194069909463054),(1486,16644751479),(1490,596758433233548811791408177292),(1492,869295894964723857),(1493,777502516148493524019287359535),(1494,8117288054694580748432),(1496,11585118287072999104541),(1497,1288079523287638030),(1502,1085473625149415592),(1503,16980492510),(1504,38689980168229619560546383),(1505,2048181),(1506,127005942472854),(1507,8892402627794479456427),(1508,132504104632497),(1509,1053965464549842987),(1510,1008928376214077536),(1511,1441222253865205789),(1512,3947873475242431397902),(1513,139104396075230),(1514,31131758528153741401669642),(1515,9298086840441269624910),(1517,38689980082634285451132966),(1520,137455128633518),(1523,1441220604597755921),(1526,15975709063152478314538),(1527,137455128527055),(1531,114852675792886373922201660),(1533,927828394320977935),(1534,111225898279992691517685777),(1536,4169401058206027431950),(1538,1080950782457413659),(1539,106390195055573523063570461),(1540,1126032413765771434),(1541,13577366650333306880080),(1542,12322934001327489499150),(1543,911186135677808726171221499951),(1544,4612217494864826613802),(1545,8633927503594411835534),(1548,1085464278964977830),(1549,76171219038350535755694252),(1550,9335169526511208620205),(1551,1080977169931051089),(1552,16175161566),(1553,1013397337601654926),(1556,15680263944590666022950),(1557,1761439),(1560,96217938911248),(1562,129208119271463),(1563,1135026963334570077),(1564,139104932954300),(1565,27506272503543844001349638),(1566,1121502421899878560),(1567,8633787863964255625246),(1569,4464634545523806421080),(1570,1126032413765787821),(1571,9187577558973266985127),(1572,1067480120246526125),(1573,1585329197751697487),(1575,111225640025577860217970735),(1576,9150670557826466054312),(1577,1004422028345147558),(1579,122608231481512),(1580,1071983716719779883),(1582,1630362445917470767),(1583,9298140884736309698590),(1584,963856087935868955),(1585,137454457438415),(1587,1302614),(1588,136349643120727),(1590,136904768684225),(1591,15101321246),(1592,103915929870504),(1593,1008923974476701785),(1594,1117015863091470423),(1597,106114617516192),(1598,1117015867252736089),(1599,9298212923638247186507),(1600,7896134288640320413774),(1601,14899396694),(1602,123708011454494),(1607,1139516820946280621),(1609,139103993315503),(1610,9150670531985795309741),(1613,8855148803289835233310),(1615,1071984816164249742),(1616,76171514199768713148104873),(1618,130857387319447),(1619,14698610903),(1622,11806461196059701379097),(1623,136355549896935),(1624,132504104607790),(1626,131957302050987),(1628,130304812941480),(1629,16175194158),(1631,139101174407344),(1632,1139516820409385128),(1633,76473339794752808536105132),(1634,9298086833846011830353),(1635,7600761199081552486428),(1636,8781717660852106420390),(1637,106115490029744),(1638,106115288629416),(1639,137455664988328),(1643,9298194954321929101383),(1644,2048117),(1646,9150670557824318562474),(1648,9187577558970179903655),(1649,9335174029561080250535),(1650,16778584215),(1651,9298285036216658911388),(1652,9187577558970179903638),(1655,7121168378859754864656),(1660,14966579296),(1662,1135035757279698987),(1663,15973703839),(1664,1013416031379914911),(1666,869295895300268189),(1669,1004403884121399455),(1670,139104932921528),(1671,8265069165717538734161),(1672,12349513894),(1673,1892527),(1674,12349513767),(1675,76171551088753261006913706),(1678,13355924648408021327914),(1679,2072757),(1680,1008928926641356951),(1684,9150566931049000927325),(1685,869298094524981417),(1687,137454054662319),(1688,1085463727195668523),(1692,9224453031623134642346),(1693,136904701239465),(1694,1121520016837296279),(1695,137454725488810),(1696,76171551088753261006954666),(1697,138554572284001),(1699,127005942497455),(1702,619023821564592486148398088252),(1705,137454927143119),(1706,138005421367527),(1707,16175136999),(1708,16712081639),(1711,1053928081825456155),(1712,4746623636263194528103376615628814),(1714,3948017612972643049494),(1715,139104932995265),(1717,4464643543926364110928),(1718,86871888322587),(1719,3357523620038594256910),(1721,232756908816962640674497576974),(1722,8633787874405186363407),(1723,3357523620038594256913),(1724,1080992560945946667),(1725,14698602646),(1727,1909594969401598046),(1730,11806492730053185994799),(1731,614061785242683174648071667743),(1732,136902151127206),(1737,869298093920878737),(1745,3948013085731368198161),(1746,1824026575072108616),(1747,12013895848),(1748,130857387327660),(1749,37783396502000237560561704),(1752,9150269673130078494743),(1754,747746613255447441372409577512),(1757,8191142586633432547473),(1759,981897973699174427),(1760,86446239810655326795194390),(1761,1121530462734844057),(1762,8892402629996791070865),(1764,101166211129497),(1765,517286689427102108695301729244003095109658),(1768,28411970559400859276591118),(1770,136903694753973),(1777,139104932823228),(1778,113643491687329515422146616),(1783,15973834922),(1789,1139543212648169648),(1793,1292559484488859662),(1797,999886538988011673),(1799,12765628834750780792863),(1800,103915862761640),(1801,1414189110893363247),(1804,55615310478619115927240735),(1806,8781717660852106420263),(1810,132506923557038),(1812,100948774286038799349047313),(1813,111225898279992692725899312),(1814,4612217505312133357615),(1815,1288079526509010975),(1816,19646963250823612227272719),(1817,12349390871),(1822,3947873474142919671822),(1824,11142189231282564972561),(1829,16913465567),(1834,113252852031503),(1836,1999071),(1840,1080987064529297504),(1844,9187577550176100221080),(1847,10551960991960700018710),(1849,1071953480082858126),(1850,1071952929924194446),(1853,16980590841),(1854,16980582623),(1855,38689205319407381858934815),(1856,15033958529),(1857,56831352566433450180162032529039827017),(1861,1826994),(1868,8855419025868774957083),(1872,4722897959308828598294),(1876,14966972446),(1886,6604510904017817665562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c40078557177d 0x15245df400f80f6 0x3e03d8071001e 0x1f2020cb9b1479) (w 0x216a038c20b03c6 0x1f643fc8787052e 0xa5c3c3407b8fea 0x2e3c428407d8fb2)) (q (w 0x27dc39b8da505c2 0x30e02a8a20815f 0xc1a086c0b90fdd 0x1ac4446416f8d06) (w 0x6e65a08568833b 0x6e438185b70339 0x22320cec2210942 0x16d42dc85690e5a))) (q (q (w 0x74e11085bf10da 0x78e1fa84190fdd 0x18dc42881d91461 0xa3c1e086bd165a) (w 0x1c9c4508c43052a 0x27dc1c5839110da 0xde2102c5a51ad6 0x16dc2b442078ab2)) (q (w 0x78c10242158612 0x1fd424a800f0fb2 0xb3c27742058ff2 0xa5c6568b8d12f2) (w 0x86e2d2886d0d4e 0x28aa102c2050ff5 0x8763ee879d07ea 0x382c3e480e9145d)))) (q (q (q (w 0x1fac4b5821b0f32 0x10ec21c83f5092a 0x89e10d878081d3 0x3a63e680e91071) (w 0x86e492821b0fb1 0x50c0a482270439 0x86c09c813f00c2 0x127421d843f0872)) (q (w 0x1fb210dc86d0dee 0x1fd410d87b71c5e 0x242c0748bbf0a96 0x224437a86f7093a) (w 0x8143f787cd10da 0x78c24a8419001e 0x106444d40e9892a 0x1ff2074c49501d2))) (q (q (w 0x15345df889d0dea 0xfd4074820503c7 0x3a624a84190fde 0x153411c81890411) (w 0x2bc3648e828437 0x111c5c18219171e 0xfd443a89f715ce 0x2244372886d0d4e)) (q (w 0x31741808270815f 0x16442918a5f0b82 0xfd416585ff0c02 0x28e438a886d0e82) (w 0x221210ec1bd0b4a 0x1fc2113c86d0d4e 0x9ac5ca40e981d2 0x98e16882c6845b))))) (q (q (q (q (w 0x24a2074c9bf01d1 0x15344ec42718a9a 0x6f410e8b54857f 0x8763fb87d90fea) (w 0x37437a87fd0bb6 0x1f343f889f7086e 0xfd40f187ef07ea 0x3c44e87f10fde)) (q (w 0x125420c80e9040a 0x1ff405787d883c7 0x10dc10e40af8836 0xfd42f180dd13ee) (w 0x22743e687ef015e 0x106400780e903c6 0x9c454340af892a 0x2be10281e3015e))) (q (q (w 0x17841028bd314d1 0x15c09e40af815e 0x78e05787fa81d3 0x1a8418288810589) (w 0x181c4be421d8d5e 0x4cc47f427192ae 0x3d422c82708267 0x88421a842d01ba)) (q (w 0x23bc23487cd0ff2 0x18e43ec89d904a2 0x4cc47f89cf0bc6 0x116c07b413391e6) (w 0x2ec53c8271885a 0xfac2f188ef08d2 0x11f43f642d588d2 0xb5409942e18f6e)))) (q (q (q (w 0x1edc23b87f08267 0x4cc4eb80bb05ab 0x4cc4eb846907d6 0xaf615e82868267) (w 0x23ba186c3d70609 0x23cc099c13313a2 0x319c09982e08657 0xdba099c32b078a)) (q (w 0xcae099855508d2 0x8842b1434f91e6 0x319c19582e086bb 0x1e82195c34f078a) (w 0xb821a7c7b909b6 0xcae19588ef0736 0x23bc304840b194d 0xb5417081330656))) (q (q (w 0x24ac4ea82d591fe 0x23f409988ef0bc6 0x88c476413385aa 0xb86024838e85ab) (w 0x2a2195c1e90075 0x35406c80a984de 0x210435187ae81b3 0x210a137c83d108a)) (q (w 0x209a1b9c61d0c2a 0xdde41f880d1602 0x15fa07fc0ff104d 0x185c3ae438f9992) (w 0x1f943ed87eb0a4a 0x4cc3f3879d0fbe 0x1fb46b287f0872b 0xee605587b70fee)))))) (q (q (q (q (q (w 0xef630a86171081 0xf5e09980ef0849 0xfa640585a51009 0xf5e42a86e907ad) (w 0x235a200c0910d21 0x100e09983431ada 0x4cc07282dd11ad 0x383c3e2440d8686)) (q (w 0x2ec1dc44259046 0x10dc30785e107d6 0x4cc75e8d4c8893 0x11de0de840c88d3) (w 0x100a23ec54d0c25 0x16742e84403837a 0x13261248c3c892f 0x20346628e290efd))) (q (q (w 0x1ba458044e18266 0xe1c4688a7489df 0xa2c5ba44f18266 0x142627e8b1a89e7) (w 0x144e16285970bdd 0x149e3f485a50fc5 0x11a616e80e508d1 0x13b629284ed1601)) (q (w 0x199423ac8d908e9 0x14c661f87c48a53 0x14ce09980210f7d 0xade15b86431879) (w 0x20b21b9c3731089 0x169441a43938726 0x156e024876c8a6b 0x208a2c4c5251341)))) (q (q (q (w 0x20ea2c9c801070a 0x28745334425884a 0x16943d745958266 0x20ca2cbc95905a2) (w 0x14d442043b7876e 0x1ee41c287c48a6b 0x16ae46d82c88b33 0x16be401861f1015)) (q (w 0x16d63f9861f0ff5 0x6f44ba861f1055 0x187441a45b78f9a 0xe243be45b9906e) (w 0x251401a45bb8c3a 0x56c6c940358266 0x236416882c48b7f 0x285418b86650fb2))) (q (q (w 0xfac25980ab04fa 0x1e7c2fc848107c6 0x3bc128846508c6 0x1fc41e28c670f6e) (w 0x12044ee45c38266 0x118653484610b8b 0xee41f383ed0b29 0xf1463387b7128e)) (q (w 0x1fc43fb83430fe6 0x8f466e43b98fda 0xb243e681b7006a 0x190437b80211562) (w 0x1bbc37383b90c3e 0x184428c87f71602 0x117c3fd84190fe6 0x11842fa85f90b36))))) (q (q (q (q (w 0x9443db80ef0b86 0x1fb42c7858718ce 0x112421b83c50fe2 0x38413940358266) (w 0x31440d8858284e7 0xdce1de83728363 0xee609984ef0249 0x106640186191019)) (q (w 0x20c2224c5310dfd 0x398441843938726 0x6a43e544619a86 0x1656099874289df) (w 0xa24145825112fd 0x48a144c18f178a 0x4cc09341238266 0xf6609983d8824f))) (q (q (w 0x1272250c1330941 0x4cc092449d8266 0x4a60998128824b 0x127a213c133084d) (w 0x4cc24c449f8266 0xf7609983dc8933 0xf6a1efc13307bd 0x4cc21443db8266)) (q (w 0xd9e09983668853 0xd921b4c13306d1 0x4cc1b543658266 0x170e099875e86d7) (w 0x27da2e3c13312c1 0x4cc50a45d18266 0x17ee09987008bf3 0x21c2303c13310d9)))) (q (q (q (w 0x4cc33a462f8266 0x18f6099875a8c73 0x2242321c1331471 0x4cc30546458266) (w 0x191e0998ac88c17 0x2b32327c1331485 0x4cc54446518266 0x19860998ac68ca7)) (q (w 0x23022bdc1330af5 0x4cc362466f8266 0x19e60998b7e8ceb 0x21d233ec13315cd) (w 0x4cc60846838266 0x1a3e0998aa68d1b 0x310a348c133121d 0x4cc6b9469d8266))) (q (q (w 0x1ae6099874c8d4b 0x21ba301c1330c05 0x4cc46b46c58266 0x1b360998d7e8d93) (w 0x372a36bc1331ac1 0x4cc36746df8266 0x1bbe099873a8d9f 0x2142379c1331c59)) (q (w 0x4cc6e847018266 0x1c660998bda8e27 0x2d5238dc1331cfd 0x4cc42b472b8266) (w 0x7d609981f48e77 0xe3200ac1330029 0x4cc5c3438d8266 0x19ce09986728e87))))))) (q (q (q (q (q (q (w 0x82335c1330cd5 0x4cc00c40218266 0x1d1609988a08033 0x4821e8c13307a1) (w 0x4cc05f41218266 0x13e099804e817f 0x142a127c133049d 0x4cc595450b8266)) (q (w 0x1d360998c068e93 0x37023a7c13312f1 0x4cc00747518266 0x6e609981b8801f) (w 0x2b5a057c133015d 0x4cc102475b8266 0x1d760998bc0840b 0x6723afc133110d))) (q (q (w 0x4cc0e9419d8266 0x1d8609988f883a7 0x39ba3cec1331d41 0x4cc11347cb8266) (w 0x4ce09981e2844f 0x186c4a886ed0c89 0xfc0218a0883c7 0xd0c382836b06fe)) (q (w 0x2c43b047cf864e 0x82c3e647618c0a 0x1f5e01e80490fa3 0xf72409c4fd16b1) (w 0x7bc2bf48518dca 0x90c18d8ad5096a 0x1632429c2a70c1a 0x174c27e88531b4e)))) (q (q (q (w 0x215e2c38853854e 0x216e3fe861b0fb1 0x216a42bcb9910ae 0x216a39acc1b0e6a) (w 0x18342f08735159e 0x173c2e5859d1732 0x172c6ab473590ae 0x12ac309486d90ae)) (q (w 0x12d418d486f941a 0x2d143db48718ae2 0x21c425d816702a6 0x1fd442d87ed064e) (w 0xfb430287ef0f0e 0x254a438c54b0c22 0x21c43e6487380a6 0x102c436886f0a9a))) (q (q (w 0x173c2e58b990822 0x29b2436c73510ae 0x12d4255831308fa 0x216c2908bc90b02) (w 0x173c39a886d0a8e 0x2e6442b859d0b96 0x161c29c871c8627 0x204c2a385e10a32)) (q (w 0x17340f783148e3b 0x90c6b38a0d0afe 0xc942e6831a8e6b 0x1cd43098243095e) (w 0x204c2c3859d02fa 0x1db449f87b68e6b 0x54c1bd8d6d064e 0x1fd43f7816702be))))) (q (q (q (q (w 0xf8c25c84b70fe2 0x1cd430785e31aaa 0xc4c38e89b30fda 0x1edc05881208e6b) (w 0x29743f787870f3e 0x5940af815306f6 0x1fdc3f683e30fe2 0x10b425c84b70f9a)) (q (w 0x1cd4308860d0a9a 0xc4e18989b30e3a 0xc4e1898b9910b5 0xf7a38ec0e50d91) (w 0x57c232473591ee 0xefc23248579732 0x3754409817d10ae 0x215e1898b9910b6))) (q (q (w 0x215c2f1847f0c25 0x3dc1538d0090af 0x116c21a817d0486 0xefa436cdd51026) (w 0x100c3e1486f82be 0x1192438c7b90f7a 0x18344368ccf10de 0x216c40988570c22)) (q (w 0x5f2232c3131732 0x161c2ce85cf13c6 0x12cc5cc885b0992 0x214a409c31308ca) (w 0x18342f08a0d0b96 0x12c45cc885b1026 0x10d2189c31308ca 0x11cc40a446581ee)))) (q (q (q (w 0x236c5d944738686 0x203c3d187bb0e3e 0x11c093471f9036 0x181417285ee9027) (w 0xffc20286bc90af 0x1cc60a18730880b 0x1a961a181bd0d49 0x216e44f884b1621)) (q (w 0x204a436c2930c6d 0x5fc33682870156 0x14c5fe868b0e66 0x2f3c42581248d17) (w 0x233c1b4486f81be 0x127c1ac856690eb 0xd661c586f70e4e 0x21ee1be843b093d))) (q (q (w 0x49243fc93d06d1 0xac31a488581be 0xae24f83670e6e 0x49a443c54d1725) (w 0x2246022888f9c06 0x1ad61da80970d69 0x73a449c19703f1 0x23c014800b032e)) (q (w 0x49c09281fd03f6 0x2e12e866d1202 0x29c40f585491401 0x18140e9819c811f) (w 0x6764498db4832f 0xc1a0e7c69304a5 0x2e35883090016 0x18e20e9c8c50931)))))) (q (q (q (q (q (w 0x31b400741fb8cda 0x1266484864284a7 0x2122349c1bd0c9d 0xa9452548498446) (w 0x225649a84289127 0x1f8244cc2ab0509 0x1cd40944015802a 0xbc61788b528e6b)) (q (w 0x10a2450c6210ff5 0xc4c45046e98dd2 0x18943fc87d91d02 0x19b409248a18fb2) (w 0x2f1c44348b18daa 0x21fc40948c18466 0x368c3df487f808e 0x1b22467c7751056))) (q (q (w 0x74416348d185a2 0x30ec1b348d583b2 0xc8c37186d107b6 0x21fc33386690652) (w 0x235e0238605024e 0x12e243fc0b110fd 0x1fba25cc45f028e 0x24f453a48e187c6)) (q (w 0x22c41b348ed86ce 0x23be023876c9163 0xc9c43f48f38f6e 0x3bc374889e90ff) (w 0x12dc1bd836691ef 0xee433484370da2 0x2b8a25bc343024a 0xd2423d48f98c0e)))) (q (q (q (w 0xfcc49a890b0d7a 0x170c21c843b0796 0x1a4434186430c8a 0xf2e21b849e8693) (w 0xf6a23dc9690c15 0x11a247ec3fb0162 0x57c56e4469888a 0xf7e37283de91ff)) (q (w 0x23a21eac3d50245 0x23a6307845f02be 0x240e3fb8a0b0f3d 0x25b2239c47306cd) (w 0x2436308860f0386 0x2592151c2a31a55 0x57c12d490f80be 0x1e04058881284b7))) (q (q (w 0x244e0b381650eca 0x182a48fca8d0c71 0x10f424e469b8d36 0x13e42a48580924f) (w 0x1ef40da87c289f3 0x1e6c3dc87bf0f8a 0x3c615880f0836b 0x149430b8607147d)) (q (w 0x24ae1c284a08563 0xd9c49cc6d30c89 0x1a6e1a1869a9277 0x10a249bc9370f8d) (w 0x12642f8493d8686 0x7f446581fe8933 0xfbc1f986bc9283 0x23b602388ec928f))))) (q (q (q (q (w 0x2340918657018d 0x2efa049c3af0126 0x24e438240c78902 0xb444508700875f) (w 0x2144322465785fe 0xb4c24c4705864e 0x214650483d88933 0x18a426081bf1a39)) (q (w 0xcdc51a41bf8d02 0xd143028c3b0c66 0x22821a2c3ad0686 0x60c26c463393c6) (w 0x2841da81048d03 0xecc03680c49297 0xb1a050c0a11296 0x236449a89090dbe))) (q (q (w 0x20ec16e889f0cca 0x155c10249598bc2 0x2284321495d8c22 0x20fc22287aa92c3) (w 0x25b6480863892cf 0x136a4b8c0ef1045 0x236c094497991b6 0x293a46dc4db01be)) (q (w 0x22d2396cd850e5a 0x19aa45acdfb035a 0x56425d497f808a 0xe142fd44bb88be) (w 0x264e02285c69303 0x266e2058dc30179 0x2f24d2cd670ff1 0x1ff24d3c94913ba)))) (q (q (q (w 0x8430c8623134a 0x1e3a4d2c9a70fe6 0x20a43df8811132e 0x15162a28518932f) (w 0x21ca4d9c6110c1e 0x5ac40d879919ae 0x21ce1af88310f92 0x270e3bb87050ee1)) (q (w 0xd724e6c8a10c89 0x22843f0882d0726 0x274e4fa882c86bb 0x303a4eac6230041) (w 0x2b7c010866912d2 0x202440688030246 0x1faa4ebc4610f72 0x17524ecc8430442))) (q (q (w 0x317c3df499b9336 0x307c687882c93bb 0x1f244ee844893c7 0x1f143dc87bf0f6a) (w 0xc76006831c8893 0x22843ee84810029 0x1fcc4ea87cc8fbb 0x187c01049d58ff2)) (q (w 0x27763f987cd0ff6 0x279e307859f0bf9 0x183c4af8d530069 0x2ce42e4495f8c22) (w 0x226c37d818f10b2 0x187c3088595093a 0x31f40c0828b0b22 0x279c0c082a512be)))))))) (q (q (q (q (q (q (q (w 0xa8c2fe8601086e 0x14640e341818c1e 0x183c11a81890412 0xba40be85958c22) (w 0x34420c0c18105da 0x183c69c45c9853a 0x172410085fd8c22 0x5f414e8cbf1246)) (q (w 0x8060c086ab0546 0x123463e889d017d 0x323c145861f00be 0x79410581310a7a) (w 0x2fe4828611045e 0x1e1c3fc89810fd9 0x82c05f80590fea 0x31240f2828b054a))) (q (q (w 0x804647822f0a7a 0x392c3fd86110302 0x267a0c0c7cd017f 0x184418d83150262) (w 0x16cc44d4131845e 0x70c39c41e58b4a 0x25ac55087fc8403 0x323c16584090912)) (q (w 0x16ce1178ad5054e 0x127c40683851085 0x20e237dc5ef0b93 0x121c2d4856f089e) (w 0x191437d8c37142e 0x113e0c78ce10b22 0x2f5c32283cd06d1 0xdec250849f142e)))) (q (q (q (w 0xf40f786110afe 0x274c1c28c808df7 0x242437d844e8e73 0x1bdc33486d10cca) (w 0x323c16584090cc6 0x784104899f054e 0x16cc117861115aa 0x20fa227c90b017e)) (q (w 0xd9c4b782c70a1a 0x139c1bd80df09ae 0x15fc3d887c91072 0x118420c86190afa) (w 0x63c2d9844f0c0a 0x267c104803d02fe 0x4c416581e103de 0xa9c56a8c8f0812))) (q (q (w 0x236438586d1017e 0x183c33286670cd2 0x1f22227c22f0c22 0x1eda26bc7b1110a) (w 0x267c01e8131110a 0x584663450d8c22 0x1b4437b802b0f02 0x181c3a180b1016a)) (q (w 0x121c2b78c610c16 0x494093860301ce 0xc6c286879b0f42 0xf426b8619045e) (w 0x10240988611133e 0x6c06b402b991e 0x1d6c134828107da 0x15fc67085911d16))))) (q (q (q (q (w 0x1641b6896b02d2 0x135c30c802b0912 0x267c104803d031e 0x4c416581e103de) (w 0x2b5464784090636 0x8bc0bb8611054e 0x2c4093402b889e 0xae01580be81af)) (q (w 0x1fca073c1fb113d 0x1234408402b8056 0x1e7440185a90263 0x16a42e141618676) (w 0x121c4018811008e 0x1efc0b0881d0912 0x170a0b0c0ab025e 0x2fc3f9433b808e))) (q (q (w 0x5f2227c8dd017f 0x30226bc44f0056 0x243a060c02b089e 0x165435582fd063e) (w 0x123c308817d0546 0xac0f98181091a 0x2f20c0c44f0fe6 0xbf4143813502ae)) (q (w 0x6244b285950d56 0x2fc15384d70546 0xac22780c10302 0x3405e402b8c22) (w 0x105458d40bf8056 0x3405f8287034e 0x2fe153817d0056 0x1dd43df804517a1)))) (q (q (q (w 0x11844bd80191056 0x9440bf81a713fe 0x1f343088899050e 0x30616582a70056) (w 0xc5417e8145017d 0x58441440bf854e 0x6426f8775105a 0x92416f828708c2)) (q (w 0x84418781a1048e 0xac3e68611017e 0x1dd205fc2a702fa 0x20a418f884702c2) (w 0xc5400c82fd105a 0x142458e81ad08c2 0xac3e683e11636 0x2fc24782a702fa))) (q (q (w 0x6dc4238d76826b 0x345c416881d0eea 0x118429f80190a66 0xac3e686110c1e) (w 0x645f08ca08033 0xc5417e831f0182 0x121c09a82870342 0x184430780bf091e)) (q (w 0x66153817d0056 0xa1a05fc6cf1055 0xadc61e81a11a42 0x5f4015800d0032) (w 0x2a442774019854e 0xa1c0978b648183 0xc6c53e802b001a 0xa9c0be8d670182)))))) (q (q (q (q (q (w 0x359c5488ce30032 0x66153817d0032 0x215440180b10261 0x211c72040c19c5e) (w 0x162441881730eea 0x4c60de84911006 0x1e3c09880c10f7d 0x21ac3d34131801a)) (q (w 0x204442489f90eea 0x207424584870f7e 0x1a1c4ce890b0262 0x6f4709869f0d42) (w 0x2b52098c00d0f1e 0x2a940b482eb0a36 0x5dc15386110c1e 0x4d6015800d0916))) (q (q (w 0x1e9c17688db1061 0x4d4120886b062a 0x200c40880530162 0x122c24484870f7e) (w 0x343c782a70f9a 0x242c06041618056 0x1e3c07782c50d42 0x6061208ba882e7)) (q (w 0xa1c072817f1319 0x51409780490f4e 0x6045528775108e 0x5cc3df84911006) (w 0x4c44158161103a 0x20b40bb82a7001a 0x20aa098c02b0f9a 0x343c02486a50a36)))) (q (q (q (w 0x122c248881d1006 0x1dd410886110c1e 0x146c46741618482 0x58410886110c1e) (w 0x90401587cd105a 0x5ce00c82cb15aa 0x204441589af1499 0x122424381351006)) (q (w 0x1efc0228173103a 0x2b54120877502c2 0x6415387cd0596 0x20b4015800d0f1e) (w 0x1dd44238992826b 0x1d5c4bd882a82c3 0x17e4418866511b2 0x1e9c17681ef01be))) (q (q (w 0x584120886b062a 0x5fc015882d0f9a 0x94414280ab0506 0xa9c00c81350262) (w 0x6040978aa482e7 0x94414281730f7e 0xa9c01581350262 0x20aa098c01902ee)) (q (w 0x1244b7817f17a2 0x4bc4018775050e 0x184430784910302 0x4be165802b0f9a) (w 0x1a84029890b1109 0x1efc36184db1006 0x1e9c4ef8251025e 0x20c417581ef155e))))) (q (q (q (q (w 0x90c013831b062a 0xac00687cd0262 0x4be00c8177054e 0x8430c80270ff9) (w 0xa9c01587cd025e 0x2b6c56a40278032 0x84013846105da 0x6401587cd025e)) (q (w 0x1efc4a180208033 0x4be01087f2804f 0x277205fc021017d 0x30200cc0190056) (w 0x25d46c3413183f6 0x1f34010861f104a 0x4d4467881c826b 0x359c108824d004e))) (q (q (w 0x332a09ac7cd197e 0xb1c3bf82cb049a 0x19944d788d9008a 0x206c32f8cfd13e2) (w 0x186450287c90f32 0x4d43f980210c3e 0x343e68491091a 0x157400c829d0056)) (q (w 0x14c4d78a2e82e7 0x186420c8a050f92 0xac3e680210c3e 0x3020c0c019053a) (w 0x20ac4018053135e 0x6043c787bf103a 0xa74015800d0f9a 0x11dc3d340c18032)))) (q (q (q (w 0x207441588311006 0x934270418192d6 0x1bac16586d11996 0x1ec41a183770e3a) (w 0x209c41f8cfd01fe 0x60401086190832 0xa740608d0512d6 0x1f340b9855d0032)) (q (w 0x342c09a40c18056 0xa7401580c10ede 0xac5f040c18032 0x30606081358c1e) (w 0x2ac1088a1f0f91 0x332c30c841902fe 0x9d40108283050a 0xac3e687f304d6))) (q (q (w 0x12242458019053a 0x8450f880282e7 0x5fc17d80270156 0x99c13688b3050a) (w 0x1dbc4ed83170422 0x122c244829d0f9a 0x60601580190182 0x14c4d781351055)) (q (w 0x1efc4088803149a 0xa743e680210f1e 0x30424584870912 0xa8e015800d0032) (w 0x21cc1f68619132d 0x5cc17d8ad914ee 0x122c243829d0f9a 0xac00680190182))))))) (q (q (q (q (q (q (w 0x223a0b9c2a30c0a 0x11742db822d112e 0x4d4108824d02d2 0x14c0b98cbf1ace) (w 0x122c14e87cd0c1e 0xac00680190182 0x106209ac2a30302 0x1f220b9c5af1ace)) (q (w 0x9c3df8d670c32 0x12241518173026a 0xac3e680c10916 0x39a42438462804f) (w 0x16845ae85ff1666 0x183c4a2846105d2 0x6414e802b001a 0xdbc3f64019804e))) (q (q (w 0x3841ea8aac8183 0x1edc09ac6e70cc6 0xf0c57a41738d4e 0x215c5c285f103b6) (w 0x196c3a58109020e 0x169c3db80e1026a 0xb94183819b088a 0x22840b987d913fa)) (q (w 0x5ce21e871a826b 0x43e077810f0249 0x2b620c0c38906d1 0x16320edc2a10b3a) (w 0x10442ec422d8b96 0x8ec18d42a3855a 0x16a43fa42df82ce 0xf566ac87f88787)))) (q (q (q (w 0x1f3220cc2250ff6 0xac309444f9a26 0xac2231c5591a5e 0x203440387ff0b52) (w 0x118c404880507d6 0xc5416584a30b0a 0x9ac0be822f191e 0x33a45e281890b22)) (q (w 0x3c1538287050a 0x135e4c5817c88ef 0x1d2c3e48bf70f85 0x5a226fc6070b86) (w 0xf0c007810d134e 0x2562086c0ab09be 0x3a643d68843088a 0x4342f187c51046))) (q (q (w 0xf402c8ce10b22 0x7844cf8209122a 0x2efc58284d70812 0x156468984630946) (w 0xa9c18a82cb0636 0x1674488410d801e 0x8bc6d38d8919c2 0x11dc3f6810d046a)) (q (w 0xbf2086c00f054e 0xc7e0bb831f19c6 0x2ec38c85a91021 0x58441587bf037a) (w 0x1f34414882d108e 0x54c69e41618156 0x94c18f816108c7 0x28cc4ef831b034e))))) (q (q (q (q (w 0x15442aa89e10e7e 0x1f34010800f054e 0x582129c28102fe 0x5dc17e85e102be) (w 0x277c62385f30636 0x84153873f1466 0x586140817f0f9a 0x634552812d00b9)) (q (w 0x9d40b0405d854e 0xa9c02e873f188e 0x1dc59a405d8502 0x9d42c6407795aa) (w 0x184c02e80770502 0x586007825306f2 0xc7e34a8c710635 0x37c2f08bcb0e25))) (q (q (w 0x59c0ad8cef0f4e 0x1dc1658161063e 0xf402e806500ae 0xa9c129861306f2) (w 0x2ac3e68021001e 0x91c1208da680bb 0x1966c482a71752 0x1a5459a8e110635)) (q (w 0x384c5e64077854e 0x1944d241618596 0x166c5ad4065801e 0x1ca459842478bb6) (w 0xb745f687330ea6 0x5143d388310726 0x20ac0de88910f7e 0x841538775105a)))) (q (q (q (w 0x18aa129cad50422 0x1e6c21682dd0966 0xc7e3e284c70a62 0x224223bc9790bf1) (w 0x11dc3b287ab037a 0x22443e4431f863e 0xc7a263ccfd0efe 0x944055800f054e)) (q (w 0x266a18fc15302be 0x131c18f84df8b0a 0x2d84123825302a6 0x2ac1538ad50422) (w 0x174032800f1b12 0xa9c26f42538f9a 0x16ac09144df801e 0x138664d8a9d1196))) (q (q (w 0x2ac270831f098d 0x54c26f815f04a2 0xc7e5b0800f1732 0x33fc418896b1375) (w 0x16a44148555177e 0x1efc05d81451022 0x6f443b88910e96 0x211c4158161017e)) (q (w 0x2d8418f8775105a 0x2ac01082530596 0x1940078d8904a2 0x1c92129c7cd00ba) (w 0x840b088310726 0x2d841658d8904a2 0x14944344161801e 0x1d2c32185ed0a56)))))) (q (q (q (q (q (w 0x1fda18fc87711b2 0xe4e2f687f90a4a 0xe4c3a588ab0c0d 0x1b3a18fc40b063e) (w 0x20e440d83938b52 0x584205831f107e 0x34342c8858518c6 0xb2c0d68b610ba6)) (q (w 0x2cd418d8aa5056e 0x3624128806504a6 0x1f3400782a700ba 0x1a1c18581f880bb) (w 0x33f442182c30d3e 0x17b410b877280cb 0x1d943518525088a 0x7fc022877b0ef2))) (q (q (w 0x1a7c43b86870e96 0x326c4658a9d0586 0x7e46ba894082c3 0xb146af87c2842f) (w 0x85c34288d91c26 0x57c0a9816104a7 0x684638416182ce 0xb2c03281610636)) (q (w 0x3a032c25102fe 0x11406b416193f6 0x1e6c3b287810f46 0x1f243a4881a81af) (w 0x35c12982dd0f32 0x54c10b86891216 0x2cd4108816702be 0x19210bc94915aa)))) (q (q (q (w 0x5fc3e6821704ce 0xa9c1428251050e 0x19602e8161001e 0x205c3b8822304a5) (w 0x242c50781fe842f 0xb0434f86a10d0e 0x94c64d88cb153a 0xbbc59a4217842e)) (q (w 0x91c56a425382be 0x5fc3e682170596 0x5844a4828504a2 0x94c153805d050e) (w 0x2520b0c00f00ca 0x85e0b38695019a 0x91e18d81a11549 0x85c123815302c1))) (q (q (w 0x3c153828700ca 0x20c2032cb6100ba 0xb74072881d1252 0x1a1446c82c30592) (w 0x2d8441581bd03f2 0x58601087a70aaa 0x338c16182dd1061 0x6f40fc868511b2)) (q (w 0x1e9c0b08bcd02fe 0x5fc1238847028a 0x1741428251050e 0x194416800f054e) (w 0x3a20a2c7cd0042 0x3a602e8145029e 0x11420a2c1a10db1 0x1f340be82ed16c2))))) (q (q (q (q (w 0x69c68682fc829f 0x51418a814f02ee 0x1dc0ad80e9050e 0x3c153805d050a) (w 0x5163e6802100ca 0x2b54623821102c1 0x56c0a2826704d6 0x944143817f00ee)) (q (w 0x3c153805d050a 0x204203bc7cd00ca 0x55c3c780b11af6 0x221459387a7103a) (w 0x171c0fe86891216 0x91c3ba8847008a 0x20b407487bf00ee 0x174143817f00ca))) (q (q (w 0x1f34010800f054e 0x1fea022c10d0fda 0x1ff202ec7f90c3a 0x1145cc87f90c2e) (w 0x11da022c04500ba 0x362414382510156 0x298c6c44065854e 0x362203bc25501e2)) (q (w 0x4b41bc40e984aa 0x33c17581ef0d86 0x5f41218633062a 0xa1c2c28a7701d2) (w 0x2fbc2a582a71b12 0x18543fd40e9808a 0xa74136831681e3 0x5161cd80c0821b)))) (q (q (q (w 0x152c074814f85f6 0x2ef418d40e9808a 0x2ec4084157821a 0x20a405f86c30b52) (w 0x214c16581ef05d6 0x5f41218b6115aa 0xa9c56c82510042 0x2fbc2c28a77019e)) (q (w 0xa1c0ab8255001e 0x3a400782a71b12 0xf5409540bf808a 0x3a6153855d04aa) (w 0x99c13a8ad913bd 0x3a615380e915aa 0x2fbc0be8b25159d 0x35a074c0e9054e))) (q (q (w 0x1a2448580d7910a 0x53c007415783fa 0x152c3e680bf01d2 0xbec00740bf808a) (w 0x3a45b08ca081d3 0x11b4124844d02be 0x2fe022854b017e 0x25fa0a7cd670b69)) (q (w 0x2efc05f416181be 0x2fe3f680450a96 0x7e63298a990d89 0x3c4e88bbf05f5) (w 0x330210bc54d054e 0xdd40b44253991e 0x273c53b80cf15e2 0x99413a82e7050a))))))))) (q (q (q (q (q (q (q (q (w 0x85c18d89230a9a 0x2ad2067c0e9047a 0x10bc3f8879f0c32 0x1ff43f980f70f6e) (w 0xf42bf837b08ce 0x7844cf81ef122a 0x94c067817d0812 0x8f410b89230a9a)) (q (w 0x5dc25184d6819f 0x8f42a680cf02f2 0x2fc2a687ed028a 0x12a44cc4045808a) (w 0x1f3205fc0270ede 0xac00c80cf825e 0x3a022c0450a22 0xfd443340f780ba))) (q (q (w 0x5162a68580825f 0x5120b4c3f50939 0x64450414589fa 0x85e2ac89148033) (w 0xafa129c6190e99 0x186c58842558a92 0x9ae3128d8484cb 0x23f2136c45f1395)) (q (w 0x186449342bf8b4e 0x5600c80148583 0x24aa0a7c14f1141 0x53403a42c98c46) (w 0x2be30f80ae80eb 0xd62173c4450819 0x15344ae42eb8c46 0xc56241831c8617)))) (q (q (q (w 0x6e218ec5a50e89 0x177445e41b98c46 0xd6630d885a863f 0x1cb21bac5a90e09) (w 0x185c1e843d58c4e 0x103630e875e87a3 0x1bca1c7c54d071d 0x5dc03844518ac2)) (q (w 0x89e310822680e3 0xc1a1a2c3610689 0x1a9c233c2ff1142 0x12e2236c1270cc6) (w 0x121413644b9890a 0x131e2d2895a84db 0xc52057c5ad015d 0x187418e43158922))) (q (q (w 0x126630d8498863b 0x13b226fc6230eb9 0x16a41d744e18c2e 0x1c61188070875f) (w 0x25ca0cac0ef0329 0x2b4a276c48b01ea 0xff623783fd067e 0x9c074814f001d)) (q (w 0x3c01580ce81d3 0x33c0748944819f 0x3a627f88e2819f 0x206a0a7c6bf06e5) (w 0x18543cc86050666 0x13fe30a87fc8667 0x33c23f800f08b2 0x59c19944598ff6))))) (q (q (q (q (w 0x1fea199c16502a6 0x11fc27fc00f09fe 0x16ec3fc450d819e 0x1df430e877a8a37) (w 0x11640c9850c8a57 0x330a0c9c0cf08fe 0x116611e854d183a 0x33a268c4d11a39)) (q (w 0x244c3d1450d990a 0xcea299c48102be 0x1e343b9864d0162 0x2ecc299433b901e) (w 0x14fe725800e8a67 0x1fea2b0c18f071d 0x1204022835f0666 0x1636689853f019e))) (q (q (w 0x13e40be8b691995 0x14fc06784af06e6 0x3c6078853e89f3 0x206c0588d15143d) (w 0x9240be80f10f32 0x59402282110622 0xdcc06784810a1a 0x3c629f858d0f9a)) (q (w 0x1d1c38586810689 0x21fc19386670e6a 0x20940588a4d01c2 0x1ebc3be88371032) (w 0x13e427383330f2e 0x64c1af80f10b02 0x18140b3815f02ca 0x12bc240861106e6)))) (q (q (q (w 0x16343e68053019e 0x3c628680450a7e 0x1ebc41289511079 0x268441f4311908a) (w 0x1c541888615104e 0x199406b4311926a 0x15fc29185390622 0x1f3402980f10486)) (q (w 0x184424084af0b1a 0x54c0b28193008a 0x1434067816702be 0x20f2078c53f06e6) (w 0x1df44128d2904e6 0x209a139c8450f5e 0x1aea188c8250c2a 0x40a199c4430882))) (q (q (w 0xa44036817505b2 0x2340498013018a 0xccc55986db015a 0x19641c184290642) (w 0x11041f6865d126a 0x199433388ed0886 0x2ecc1a183b9096e 0x1ec43bf883f01c2)) (q (w 0x308413986150f32 0x59c0af8165008a 0x3c41b9850d019e 0xf140c9853f0622) (w 0x1dfc30a877c80db 0x185461082728127 0x64c078837302be 0x11406781670a7e)))))) (q (q (q (q (q (w 0x70401640ad8a1a 0xca441f8a09005e 0x30841bf838306c2 0x289433288d712a6) (w 0x3845d983fb0162 0x21143cc87b11036 0x24c023806d015a 0x18141b980f10622)) (q (w 0x5940c980450a7e 0x1434067816702be 0x23640ca8832805b 0x1b633486870cca) (w 0xd0c3c985430ec1 0x2052056ca11064e 0x94403680ad01e6 0x15342a4858f0f9a))) (q (q (w 0x3840228bbf0bb6 0x19a4368866511b2 0x1524574406d9766 0x1e041fd8bbf12a6) (w 0x2b630280450f46 0x2efc4a9854911e9 0x1b4407878d07f6 0x1b63028045015a)) (q (w 0x2b628781d11711 0x1c1c39084c10a2a 0x23b41bf80a10d76 0x114c04681048143) (w 0x239c37886290062 0x260a018c6b7122e 0xa44018894b0756 0x2841a3833f0022)))) (q (q (q (w 0xfec05880130c3a 0x197438a86590aea 0xc9c19486650cce 0x28944a981270646) (w 0x1dcc41083fb0162 0x114407878d0f4a 0x57c0b28193092a 0x179c28680cf02ce)) (q (w 0xe62008c605005a 0x282c09084430142 0x1c5449a865d0686 0x38433386590cca) (w 0x1f3465885608027 0x282401786310376 0x20cc61d88d706fe 0xc9c19480130ef2))) (q (q (w 0xafc4a983a90646 0x179c02283fb0162 0x1b8c334861d0c0a 0x3162009c0e10cce) (w 0x6fc31887cd1962 0x282448b8791005e 0xe0c1938329075a 0x1d1c21484430882)) (q (w 0x1d8c1a18a0b11da 0x24d433480130f26 0x11407086650e2a 0x116407987cc8027) (w 0x404c832f098a 0xe0c48b8ab30d66 0x1d1c21484430882 0x20541a18a0b11da))))) (q (q (q (q (w 0x125407080130ee2 0x24d446c84af0c22 0x1b400885330cca 0x5940af8167005a) (w 0x114067850d0326 0x1bc422b83b88003 0xdfc50486b701da 0x254c46b8abf0646)) (q (w 0xfec05883430752 0x1d943c087ab144a 0x1b8c36880010f46 0x1b429986670cd2) (w 0x5940c98495008a 0x1434067816702be 0x44302802d0bce 0x235a000c61d0ff2))) (q (q (w 0x14ac3ca83fb0162 0x11458180118c3a 0x1434067816702ca 0x146a009c02d0bba) (w 0x33c0b380451606 0x4e009802d0bba 0x2fc30088b51261 0x14dc5e984a9095e)) (q (w 0x37ea017c5dd102e 0x2efc25780bf1792 0xbc00988230a8e 0xb406781930002) (w 0x94436b40018c3a 0x31442c181a714a6 0xd430082cb061e 0xb4286815f0326)))) (q (q (q (w 0xd7c2a687cd0c1a 0x31c0678001008a 0x4e00080cf005a 0x161c0be85f71345) (w 0x31c306856b197e 0x33c01680130a7a 0x12d41f140138002 0x406784810026)) (q (w 0x1fe2009c61d0ff2 0x4240801317a6 0x630e802d019e 0x11cc1b488f5101d) (w 0x600087fa8027 0xee447683830665 0x1462017c0e10686 0x25ec00740318c22))) (q (q (w 0x227431c40358002 0x3c299866d0902 0x114067850d0002 0x4007817d0d8e) (w 0x1fc401680350a76 0xba45a940358326 0x12a4307802d006a 0xd60678001001e)) (q (w 0x1e32036c5a703f5 0x59409385330162 0x14340c9804500da 0x1b6000800f019e) (w 0x169426080ad1a39 0x23b438387210e2a 0xbc332866d0c72 0x205429980e10686))))))) (q (q (q (q (q (q (w 0x1b440787710f46 0x59c0af8193008a 0x120401685e70a1a 0xd40678001001e) (w 0xf4c44a402d8aba 0x194c017c6650e8e 0x2c40708bb30686 0x1ebc4128819107a)) (q (w 0x291440a406d8f2e 0x3f45b186970b4e 0xcec299890b0c8a 0x57c240806d02ce) (w 0xd4036802d02ca 0x1434000800f0902 0x64c067816502be 0x143402288ef008a))) (q (q (w 0x5f2000c0cf02ce 0x2ae404189db03da 0x17434a83a1049a 0x126a016c001019e) (w 0xf401680450ab6 0x221c3e640358002 0x24c0a7804903c2 0x1142268035129a)) (q (w 0x17401e802d0002 0x11424288f2805b 0xd6067802d001e 0x126117899f0631) (w 0x104a036c3fb0639 0x184401e823b0092 0xd434a802d001e 0x14c3db40358002)))) (q (q (q (w 0x121402280350f9a 0xb6067802d001e 0x412689db15a1 0x7b40f78ba4806b) (w 0x2ae418d82a5006a 0x406783a1049a 0xc640f781b0806b 0xd0c38e40498486)) (q (w 0x20e3d8883f19fa 0x1ebc41e87d505cd 0x20e0f980830c2a 0x41218c950631) (w 0x3fc30a87ae811b 0x13fa049c31101ca 0x20a04cc001129a 0x3ac04e808392ce))) (q (q (w 0x2862628311126e 0x20542a185a70e9d 0x2b61a1896f107a 0x19b430586031235) (w 0x1ef205fc6d50da2 0x2fc1b380ad0676 0xc944b184e70142 0x183c3088481090a)) (q (w 0xdec04680990f9a 0xa9416581ef0092 0x90c47183190516 0x1140bd83bf129a) (w 0x11340168193019e 0x25b2024c0350002 0x5fc0ab81fd1236 0xbf418d810d0422))))) (q (q (q (q (w 0x12424d802d12ee 0x3c24284810002 0xc5a046c035019e 0x124226808d199a) (w 0x15d4094408d8002 0x1a1c485860b1236 0x5fc05581fd0d12 0x84417e810d01a6)) (q (w 0x23444982a50636 0x33c0078481090a 0x126c01a802d0326 0x4a2007c0010092) (w 0xa14055817f0c7e 0x84414e802d021a 0x24dc01ac00113b6 0x99c24d80cf00ea))) (q (q (w 0x1134049817d029e 0x64c00780490002 0x99c01a849a80eb 0x1134049814f02fa) (w 0x64c00780490002 0x15c45af8082806b 0x24dc2428c2b082e 0x24c71e8075006a)) (q (w 0x53c4ed82cb0422 0x33c007817d0622 0x126c226802d0326 0x25402280010092) (w 0x3e0008049089a 0x33c007825b02f9 0x3e0248001089a 0x88c2c48af31079)))) (q (q (q (w 0x169c38a89690712 0x19a444e80fd16c6 0x1d442e1833b0cca 0xd605883bd06be) (w 0x1e4c2b389951091 0x1b3417089690d0e 0x1e541c482230b4e 0xef401a87630f2e)) (q (w 0x126196881e806b 0x1b1436880ef12e2 0x1d61de889d0c16 0x4a2041c61109c5) (w 0x1914485807516e2 0x9440558083113a 0x91c0d68a53050e 0xa94165831b154a))) (q (q (w 0x43f780351126 0x1204308860f005a 0x64c00783bd019e 0x12143db804503e6) (w 0x32c0be4035819e 0x463d80cf04b6 0x246c234879a80eb 0x1ba041c3bd0f7a)) (q (w 0x1be0008c7b001e 0x203c3b980491045 0x12630586d108d2 0x1eb43b2832d0f51) (w 0x182c02486d10f46 0xb4022806f113a 0x3c1de84810c1e 0xd43e680750326)))))) (q (q (q (q (q (w 0x9ec4d64035819e 0x276c17e81e10412 0x8ec6c982df00ea 0x179c06786110c1e) (w 0xc62024c001006a 0xc5a03ac24112de 0x2172046c00101d2 0x1d418c801303da)) (q (w 0xa74152817d0482 0x183c0168193011a 0x179c06784810c22 0x12400080350d2a) (w 0x96c4e24013808a 0x401a8695019e 0x276c1e3810c811b 0x1eaa049c02d0002))) (q (q (w 0x256307882108d2 0xac44548dab1371 0x2eac16580950a4a 0x90403a824f0632) (w 0x238c0be82a50396 0x242c00984c50126 0x1c544b486870da2 0x190c305864511b2)) (q (w 0x121424086110c1e 0x179c00783bd019e 0x401a86950326 0x4e04680490f9a) (w 0x100c478864b04dd 0x1a5c2ba82dd088a 0x20c009889d0c9a 0x1214240860f008a)))) (q (q (q (w 0x64c2f3800f019e 0x4e04680490f9a 0x23ec67e817f0e31 0x1dbc086821106e6) (w 0x1204007800113b6 0x65201ac013019e 0x236434386d11422 0x20fc321860b0686)) (q (w 0x209c47d87c91036 0x13440ff404986e6 0x2682041c1bd032a 0x20c3e288a50abe) (w 0x7cc1a1836706d6 0x1cac16588928107 0x1d242ba81bd0f1a 0x20c40787bd0f4a))) (q (q (w 0x1204007802d0326 0x190c38a88d9090a 0x242c30586d10d0e 0x20e06780450c8a) (w 0x23634a80cd02f9 0x1f0c2ba8ac50ef2 0x12401a80010106 0xb400784850026)) (q (w 0x33c24080450326 0x236000808c8107 0x2d8c2d38a451079 0x3f434b808d0fde) (w 0x174041891b0c9a 0xb40c980350092 0x33c2428481001e 0x24ca01ac0450026))))) (q (q (q (q (w 0x88c0b08049836e 0x1a5c68f808d16c6 0x227447d891b01fa 0x33c2428481001e) (w 0x16e2041c0350026 0x148c2b38565099e 0x1a1c28f893303fa 0x19ac33481b712d2)) (q (w 0x88c1c48125127e 0x16e417686e0812b 0x146c008898f1126 0x208c40b86d10c8a) (w 0x254334890b1082 0x3c0168575024a 0x64c01a80cf0902 0x20c30780450c22))) (q (q (w 0x2b12008c0010ede 0x441b980958cbe 0x3c0c980450f6e 0x20c00980cf090a) (w 0x191448586028023 0x443b3852b0133 0x1214007802d0326 0x5f2008c083019e)) (q (w 0x18e448080750126 0x3c02e860f0c22 0x20c00880010d2a 0x1b43cc4011806a) (w 0x20e442288431036 0x1204007806f011a 0xb7c152828b0026 0x411d89db019e)))) (q (q (q (w 0x1dfa016c0110f9a 0xdcc01ac7c9012a 0x64c022876f00bb 0x4c242800f0002) (w 0x1f34037889d005a 0x1b606784810022 0x2274036891900b9 0x1f3463d802d00de)) (q (w 0x40c980450022 0x33c2428481001e 0x6a40be40118026 0xbbc4748319062e) (w 0xdcc47d8034805b 0x40c98045005a 0x4c2428481001e 0x4e067801104b6))) (q (q (w 0x96c00986951389 0x3dc00080cf0022 0x3e5cc8001801e 0x1fe430b80118ffa) (w 0x79c582817c8027 0x459a82a70636 0xfb41ba87f4805b 0x2ac58a87ef008a)) (q (w 0xa9c18d81a1050e 0x401682b70816 0x11dc3e0402d8026 0x1eea01ac7a91072) (w 0xdd43d1881b08ee 0x118c142405d806a 0x4c153805d04a2 0xfb4022815f02a6)))))))) (q (q (q (q (q (q (w 0x17601680010816 0x1dc43dd80470e3d 0x1e442d48ac480db 0x1be2ba80b10ec6) (w 0x1f243de85a908d1 0x1b4037879b0f82 0x9446238585085a 0x1740558285050e)) (q (w 0xa9c20584b3095a 0x54c00089490026 0x114016815f02ce 0x140403b88b880bb) (w 0x2c401a406d8bb2 0xa9c03640358f22 0x174016815f0002 0x415387b280bb))) (q (q (w 0x1b42408b6a80db 0x136c16382511af2 0x19940c788d90f9a 0x1f1460282dd00ca) (w 0x1143d680731086 0x57c0a980011292 0x2036c05d005a 0x3214016406f8b8a)) (q (w 0x19a416a87cc80e7 0x194442817f031e 0x1d602280470002 0x1d43d582e1089d) (w 0x1d63fe804502be 0x88c3458c3502ad 0x11c03a8d130f9a 0x4c153806f00e6)))) (q (q (q (w 0x59c0a980011292 0xe2402e802d02be 0x2502009c04500da 0x236434382c70092) (w 0x2fec44286650cd2 0x1940bf818f0f9a 0x1dfc67780df05ba 0xd7c02e80130eca)) (q (w 0x54c0008495008a 0x3c016815f02ce 0x2b52016c9d50027 0x1e7a024c0011826) (w 0x4b4337805f02b6 0x1494488831b0092 0x1ff43fc87f7070a 0xa1c03b84a30fe6))) (q (q (w 0x4153804506be 0x4c0158d13001e 0x14943374049805a 0x1fe43fb879f070a) (w 0x5f420487f30ffa 0x4153804500ee 0x344c0248189001e 0xac251802d0026)) (q (w 0x82007c013005a 0x4600887f30c32 0x4e00780271841 0x415381db0255) (w 0x3c121824902fa 0x90c1248da68043 0x2c140004027801e 0x15fc03c83a28057))))) (q (q (q (q (w 0x5f44cf831b03de 0x359c0098ca10056 0xd7c00082a71246 0x1f3411e854d008a) (w 0x263a008c00f0022 0x4e19385a90c76 0xae3fe82530f3d 0xb7c18d815300bd)) (q (w 0x3c022835f047a 0xb600082a70022 0x5f2024c16715f1 0x132418d81e71166) (w 0x3c00082a7166a 0x3c11e802080bb 0xb44434021804e 0x8456a81e1001e))) (q (q (w 0x35c3db40278002 0xd7c5fd86451216 0x1962d487ba805b 0x1f02036c50b01ae) (w 0x3184162406580ca 0x1bc2d4803480df 0x1b433288d900ca 0x1f341af8bfb005a)) (q (w 0x359c02282fd004e 0xc4c15380491292 0x4402e815302be 0x99c12882cb001e) (w 0x1714000802115aa 0xbf455780010022 0x57c0078d6704ce 0x8456a801100ba)))) (q (q (q (w 0x118c636402d8002 0xb4142801100ba 0x266a01ac001054e 0xd427e817d04ea) (w 0x4402e8153001e 0xb4142802115aa 0x277a008c001054e 0x35640088177004e)) (q (w 0x4153800f005a 0x3742d486c48003 0x1fbc05381130fea 0x102c25a84110962) (w 0x1fda007c17b1142 0x463fa87ef0726 0x16143098c090902 0xb2c450800f0baa))) (q (q (w 0x9440f681e1155e 0xbe40f781e70afe 0x863e587b6801f 0xc54633890b0fda) (w 0xa1c2d486a10156 0x1fdc0c886cf1c26 0x277c12888a10fea 0x1d9a013c7cd0002)) (q (w 0x3024013402d97ce 0x78416585850c26 0x9e557817713be 0x384c21e81d30d41) (w 0x14742f187f70fe2 0xfb43fe87f30b0e 0x1f3400780270baa 0x78416580011142)))))) (q (q (q (q (w 0x2abc0bb89df04a2 0x7bc0f3857f06f6 0x171400887cc801f 0x94416580011142) (w 0x151c557817713be 0x1b3c3fb4011801e 0x5c1be834c804f 0x1c1c4c7836b0d82)) (q (w 0x136426181f70306 0x20cc403832709aa 0x1b3c16180291056 0x1b4c320870d0d8a) (w 0x228432286390c16 0x1fbc1e180010fde 0x4f408588a6802f 0x55400e40298176))) (q (q (w 0xa45fd808106b6 0xa60f681e7007a 0x49c3e4802d0f69 0xb40318080805b) (w 0x2ac05d80b9003a 0x5fc48586a7050e 0x384c5e886a110ee 0x4400b802903ce)) (q (w 0x1f3400082f909ce 0x18442a3854b0ada 0x5dc4ef8251001e 0x1fdc1658aaf03da) (w 0x82007c00f0a8e 0x1a8463380ab1216 0x64470985a9050e 0x1fd43fb87ed004e)))) (q (q (q (w 0x151c12882cb1142 0x7bc0f3857d0a96 0x2abc00789df0f9a 0x3e5cc800102ee) (w 0x15342be85cb0b0d 0x1fb2008c1ef03ce 0x1fbc009c7f50026 0x30640bf8aaf07d6)) (q (w 0x139c0f08887007a 0x15342bf837b0afa 0xd2200bc1ef03ce 0x1fdc3f88c830b52) (w 0xe6c02d87f50fe6 0x178c1168281002e 0x2284008860f0bc2 0x30642be8aaf0002))) (w 0xdec0f08887007a 0x7bc007854d0afe 0x1183ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,193),(1,220453289410566),(5,130870942632526845019676686),(6,123160269013145),(7,9187564020133751275693),(8,9187564035527249690797),(9,69520835154821741252231182),(10,1008928924962914351),(12,15034212481),(18,1826997),(21,1585405617769291864),(23,5821346213483651817704980870283278),(24,137454793089247),(28,66497856829283426775498896),(32,37783101264017013782749198),(39,1288149350664626198),(45,113811198697502),(56,71937543406706940905136270),(61,72544035543926356335853615),(62,105563317805113),(68,7969822190145161576592),(69,36574175493948582008651855),(71,1121528813870252205),(76,8043483048055897579534),(77,8781650092014154530960),(78,15772475565),(79,37783101309056312685486140),(82,76472675473257231524511897),(84,12416417941),(87,126458736353377),(96,130856783577166),(97,8191142586083274047633),(99,139104194666711),(100,157783945461786),(108,7969714101555081429128),(113,16644882551),(115,576525629596622862),(117,3948062648968916885535),(124,896339318646771018263444185116),(126,1117024663345487984),(128,9150666047630171045977),(135,3948062648966769270798),(136,15973802030),(145,157232243359766),(146,157232243359758),(147,157232243326990),(151,113643491678320666228826199),(152,4543811911165475546231913503252505),(153,1117019166324293729),(154,58034269075644873074991133),(155,119857371906075),(162,9187564030578574876841),(180,12987084355170791555159),(181,9298122867041077305433),(183,38688024574640084908064806),(184,316944992586160599706234126383),(185,4722929486155488092191),(192,12322933991431280402446),(197,1121525515335098537),(203,36574396877392164984201263),(206,747746613439932897057971732522),(209,1071985366591201449),(210,136904097587353),(213,1013416031379914905),(218,594281949282553230759247970334),(220,4169432588351825379376),(231,219905815633938),(235,96218610081942),(238,128452353101016640017219596),(239,98967926169768),(241,309520677081036803060441276445),(242,1035950517962858586),(250,4612217493215559147551),(252,6788978344752631242778),(253,19261292662),(256,129207582974125),(258,9150666050929242931297),(259,122059683651726),(263,1071985365920039054),(266,7464719054459048235112978648145968),(267,932341891634380959),(269,132502896591017),(270,15791088537412588503066),(275,626473225859240726286582685752),(278,136904835801266),(298,132507191623830),(304,7707632599821051386424524930646088),(305,1414166019941048346),(306,175930249584696),(308,12013764757),(309,1441214007528095791),(310,1139534414742806685),(312,9224385468831422988443),(316,9298167937122211668057),(324,69821923118780950394667034),(332,9150593952648576835612),(337,136904768757913),(340,9298212975316300472413),(343,1013416031648391321),(344,4612217506962676211772),(345,136903694655641),(347,1121515067424448672),(350,9150449846807289856150),(352,1585335794821455960),(356,1585329197751664719),(363,15436030071),(369,36272091635505065020039217),(371,4612167953620597555229),(373,1855545175393804336),(376,1139548159443640477),(381,138555109933185),(389,1117024110972502113),(390,96719821601910050804662288),(398,544997684231733304),(399,139104396099819),(400,220457719136328),(405,11879547021),(421,1035947775424913498),(423,94908277609961269970452530),(427,1135033564296872055),(428,4612095881731364872206),(430,7464550728467797809687260811755567),(434,1504246261309063238),(435,1504246261309063182),(436,1504246261309030414),(437,1504245711217672206),(440,76170370064718250629636177),(442,4722830402015615115286),(443,856730678146176996341057290266),(454,531486882799255599),(455,8892384600201830457510),(458,623994323983066660777061744704),(467,8855446076609973706895),(471,38689574294820702671994959),(475,1117021365884346474),(476,32342160285471891861487630),(481,15436013655),(485,1585388573460013136),(488,4612217506962676211804),(490,34156139337725794375401519),(491,414381199000330262),(492,12618104419557713788998),(493,12618104419557713788950),(494,12618104419557713690646),(495,15827837887833084313622),(498,122060220317785),(500,1117019165250478158),(510,479138178113052533282603274375177301483548),(512,234215221122891799),(513,391236204469162750378580082735),(514,1837521980254421017),(518,544997684231667760),(519,1918691093087393038351),(523,74961702850856957110386840),(524,1040397488982728749),(527,157239760085023),(529,38689980141205272815878223),(530,856727051368718126064448798799),(531,1558296054712582170),(536,15906078861),(548,41875550224953372672536320850035859486),(551,1892398),(552,4612194984015662948399),(554,136903627317398),(560,138554573062273),(562,1126021967331442844),(563,175926223011888),(565,4612217506961602338876),(566,2398346971950243561486),(567,1585333595798102089),(568,4612122917624390869014),(570,126039740629865232081584159),(572,1999083),(573,24764219510),(574,137455128527023),(587,1121528813870317749),(588,563014831855861825),(590,1585337444088905816),(591,1585337444088905808),(592,1585337444088873040),(593,15772401839),(604,1139534415279677597),(605,9335065933272942092441),(611,13208413754460270542886),(619,8781704120366410358956),(623,531486884946968655),(624,309520072839559989372977274906),(630,986375740105891990),(631,9335174029561080193193),(632,38689205310393031751581713),(633,940909693458729988909940834361),(634,13282196230454150496295),(644,136905372663977),(648,15101321294),(649,940929339757677323646279319578),(659,1117019164310954048),(660,86749651492389783903633439),(663,37783101318056363772248104),(664,8855491084563197567006),(666,1117024664419229808),(674,9298285045013825806508),(685,79170139185167),(695,1035945572509343772),(698,119857236664347),(701,75264524642054434038972481),(713,8855419053355559501905),(715,9150620974244126269501),(716,8855364983771751915550),(728,37782510950181813489213480),(735,869298093920854161),(737,576525625570017294),(738,16711950551),(740,871585958838908402447879512156),(744,576525629999775832),(747,1121523865060548665),(765,36574175471427284195803161),(766,1080994217663496362),(769,1288149350664626190),(771,27717009526),(772,136355549864143),(773,28455207030),(790,216055242899462),(791,4722911483303528431672),(794,224851335921670),(795,224853617901608),(796,28992077942),(798,28186771574),(800,3547451),(801,27918336118),(802,28723642486),(803,123624987840968476690931730),(804,9150589446846235230297),(806,1117012568717582426),(807,576525626845249562),(808,846853145456794517942531948614),(809,576525625570050070),(810,2269453),(811,64875548508189),(815,1135026961186545691),(816,1504253408134668358),(817,3383583),(821,1771099123350428139534),(822,3547423),(823,563009333559427101),(824,1801505829632655446),(825,38690201565196097791205464),(826,6774587278111916776881606179225670),(827,139104932790456),(828,4464548965583463874585),(830,68727396114480),(831,53198934889711963091337231),(833,576525629999743056),(835,3481903),(838,563014828969836586),(839,4612217505313006092368),(840,576525629999775824),(841,4722897966452902846490),(843,1117010365802012700),(844,3350841),(845,38689980145717118780432426),(846,544999334170386520),(856,3547457),(858,28110587807869520008265734),(859,218258695880776),(860,4722929497702038077532),(862,224306009833544),(866,576525627516403738),(868,3394610777814605316122),(869,9335178535360469106861),(872,3481935),(873,3514703),(878,122601586933790),(879,63145347830456800377835441619514777626),(881,3449175),(882,3514711),(883,3383643),(884,1292583126337929242),(886,3514715),(887,4612217505313005895728),(889,563014832191184943),(890,563014831117656152),(895,34156139337732942140547119),(896,576525627852030000),(900,63145794622824019616746155566787059756),(901,3449191),(903,2957607),(904,36271648864101102483046444),(906,3416427),(907,123708950962321),(908,4722897934017108459558),(909,4722803382617142648863),(913,15503974566),(917,576525627516338202),(919,1441222253865271325),(920,986375740105826446),(923,1837537373954220104),(924,594278926599015239825683587153),(925,38688024556625135568863249),(926,38689795678261536532955184),(931,2914918868503522131982),(935,4722911483302723125304),(936,10552519508133482323990),(938,138554573168781),(940,1139516820946133145),(948,1080969473349263407),(974,576525629596622870),(997,1288072927291629590),(999,6774589757921262547334129345167377),(1000,1071953479747092526),(1001,12147957910),(1003,8781442906083953877007),(1006,1004408275791773743),(1033,1288072926217814033),(1061,2629919),(1062,9150621011627119288416),(1063,9150621011629736509529),(1064,56826890369470071191794291460379066374),(1066,157236269932566),(1068,3449209),(1071,3383599),(1072,5111711971772919535653629929406612),(1073,14899929111),(1074,12986944725439260139551),(1076,1053968771004162154),(1078,15089729417609763717145),(1079,4722659243235783974926),(1080,4746623651377128888896330966360094),(1082,1364634672860545038),(1083,3383611),(1084,2892091),(1085,12987084341976249262157),(1086,8855148803293056737310),(1088,10066796595),(1089,136355549921511),(1090,157232243384334),(1091,1085463729074946190),(1092,37480722275684918531293224),(1093,15703859243),(1094,1441214007528063023),(1095,1771099123350428106766),(1102,136354878636151),(1103,157236269932558),(1104,1572993),(1105,1360145914559586318),(1107,118208171557006),(1110,1139548161054187691),(1111,562985690770784282),(1112,2951834876848101343246),(1115,191870416814152),(1117,1414228696466161711),(1119,16643973207),(1120,8892402627794412347534),(1121,999887088878043289),(1122,3514721),(1123,2892097),(1124,4612122917624391147568),(1126,2048051),(1128,27808651491859995528765466),(1129,38690238400125902631960624),(1130,172630640795674),(1132,3416379),(1134,16711934133),(1135,8228112640919634370624),(1136,14899937366),(1137,9298028309044847181980),(1138,186372858675272),(1140,9335065933821691404445),(1141,1071983716719780010),(1147,409872651033763854),(1148,576525627851997232),(1149,1135043459901522039),(1151,1013416031379890333),(1152,3547439),(1153,104580717175504045194469407),(1155,137454927306926),(1156,3416445),(1157,3514655),(1158,1058468520663572653),(1166,12323366350190788861966),(1167,576525627852030008),(1168,8633724794875492786192),(1170,10671546392),(1172,139104194642139),(1174,76473782543654718270832812),(1175,3383631),(1178,3416411),(1180,22482518134),(1181,4722897951611442249742),(1182,12765628834200420999194),(1186,136355549806721),(1187,1837521980254511180),(1191,1085463728873529489),(1194,127005338452110),(1195,138548934615101),(1199,14967087319),(1200,27918860406),(1201,74962293218737005958398120),(1204,3481969),(1205,1135030266030686301),(1214,4722659249834128965658),(1218,1360145914492403726),(1219,38688024574640084908064782),(1220,14967037982),(1223,12322888959833724805134),(1224,12322906976431257542726),(1230,3481963),(1231,1071960626908471438),(1232,13355929156955451023407),(1236,1085491220019667089),(1237,13577312602188029632529),(1238,1135044561695310002),(1240,63145794043468081231188187460934246448),(1241,1135039063265108140),(1242,113810124955694),(1243,79171347423311),(1245,14020088508102268911676),(1246,8634085150470546735193),(1247,14899962010),(1248,13577366650333239574576),(1249,4665484090702750744348184398708752),(1251,864776898751234109),(1252,864795044385005724),(1254,28724166774),(1255,13892968607),(1256,16175079631),(1257,8855446079355061403737),(1259,343044507442818025304868797767782446088214),(1260,9298239982621621100591),(1265,1080987069696835665),(1266,1139548159779520731),(1269,129758144553130),(1272,1288077324264357913),(1273,186368428949510),(1277,1121520017173307542),(1278,1441220604597829661),(1283,1004398935513677966),(1285,104576031414278396255133725),(1289,113643749955257344492765209),(1297,38689205292379186219532358),(1299,38689205292379182997913622),(1303,10552672637125332533262),(1304,13577348635934797389872),(1315,16980517099),(1316,126455783800879),(1319,111225344855148633803726895),(1320,97318121816214),(1322,130857454854313),(1324,16779255989),(1325,139104932954332),(1332,16913481976),(1333,100949475365906288218857546),(1335,11622025295916583059516),(1338,1288072926217846801),(1341,1288082825849069582),(1342,139104932790441),(1343,36572404376805884261924882),(1344,10551947485558790660121),(1345,9298280541963685781712),(1352,139104932913321),(1354,137454927306861),(1357,132503232192657),(1359,129207516127374),(1364,111225787599529900205940815),(1365,8892402629447505019053),(1366,12765709898993713274909),(1367,1121528813870096557),(1374,16913465579),(1377,16980369589),(1381,2454332511476070823318859647434767),(1385,37480131907821365445066780),(1391,8855491110951476633678),(1392,279803768429039432424491483185),(1399,65288783471745004876275848),(1405,136904768422005),(1411,12987070831177098764368),(1412,137455128633566),(1413,1121502421899804825),(1414,1139541563380826285),(1417,175930249584688),(1418,16711999657),(1419,16711876789),(1421,136904768684201),(1422,136904701575337),(1423,11584825525606275170344),(1424,1085498363892015185),(1428,130304208887976),(1431,256733219259744274),(1435,1117021358501781547),(1437,8892402627796627038377),(1443,1121523315305160857),(1444,1117019162029252638),(1447,12349390899),(1451,136905372844263),(1455,15973834974),(1456,15772401871),(1457,1117010364996706320),(1459,999887088878035086),(1460,14966825141),(1465,14497276111),(1467,14020102025498287898653),(1469,4612194984014522097681),(1474,14020966716625669070901),(1478,1441222253865246745),(1480,16911966269),(1484,2072825),(1486,16644751479),(1494,8117288054694580748432),(1496,11585118287072999104541),(1497,1288079523287638030),(1503,16980492510),(1505,2048181),(1506,127005942472854),(1511,1441222253865205789),(1514,31131758528153741401669642),(1515,9298086840441269624910),(1520,137455128633518),(1523,1441220604597755921),(1533,927828394320977935),(1536,4169401058206027431950),(1541,13577366650333306880080),(1542,12322934001327489499150),(1548,1085464278964977830),(1550,9335169526511208620205),(1553,1013397337601654926),(1556,15680263944590666022950),(1557,1761439),(1560,96217938911248),(1564,139104932954300),(1570,1126032413765787821),(1573,1585329197751697487),(1575,111225640025577860217970735),(1577,1004422028345147558),(1579,122608231481512),(1587,1302614),(1588,136349643120727),(1591,15101321246),(1593,1008923974476701785),(1594,1117015863091470423),(1598,1117015867252736089),(1599,9298212923638247186507),(1600,7896134288640320413774),(1601,14899396694),(1609,139103993315503),(1615,1071984816164249742),(1616,76171514199768713148104873),(1618,130857387319447),(1622,11806461196059701379097),(1623,136355549896935),(1626,131957302050987),(1628,130304812941480),(1629,16175194158),(1634,9298086833846011830353),(1636,8781717660852106420390),(1639,137455664988328),(1644,2048117),(1649,9335174029561080250535),(1650,16778584215),(1651,9298285036216658911388),(1660,14966579296),(1662,1135035757279698987),(1663,15973703839),(1673,1892527),(1687,137454054662319),(1688,1085463727195668523),(1693,136904701239465),(1695,137454725488810),(1696,76171551088753261006954666),(1699,127005942497455),(1708,16712081639),(1714,3948017612972643049494),(1718,86871888322587),(1719,3357523620038594256910),(1724,1080992560945946667),(1748,130857387327660),(1752,9150269673130078494743),(1757,8191142586633432547473),(1759,981897973699174427),(1761,1121530462734844057),(1762,8892402629996791070865),(1764,101166211129497),(1777,139104932823228),(1778,113643491687329515422146616),(1783,15973834922),(1804,55615310478619115927240735),(1806,8781717660852106420263),(1810,132506923557038),(1813,111225898279992692725899312),(1815,1288079526509010975),(1816,19646963250823612227272719),(1817,12349390871),(1824,11142189231282564972561),(1829,16913465567),(1834,113252852031503),(1836,1999071),(1844,9187577550176100221080),(1849,1071953480082858126),(1850,1071952929924194446),(1853,16980590841),(1854,16980582623),(1861,1826994),(1876,14966972446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400953 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23842f181730fe1 0x1edc23e87fd0fe6 0x22841cd821706da 0x5e2a6857f0002) (w 0xf9c00ec60f19c9 0x5fc00987ef11c2 0x4400b837b007a 0x7844438c19155e)) (q (w 0x2e642bf857d09ce 0x79c0f7800f0a9a 0x144c154882a801f 0x24241638cfd037a) (w 0x46092866511b2 0x4e2d483f70de9 0xfdc0b5843d0f19 0x5e1e284a1093e))) (q (q (w 0x255c43885750021 0x120400c860f12d6 0x1f341e287dd090e 0x46246848f0002) (w 0x19dc41e82970f25 0xc141f081bd0516 0x120400c821d058e 0x8600083c50fba)) (q (w 0xb44300852301f1 0x1c5435380210596 0x1994331890b11b2 0x123430785750c06) (w 0xf143ee895f090e 0x10fc46840218002 0x1e6c6b681bd0686 0x1ee43de87bf0f86)))) (q (q (q (w 0x9c0108010804f 0x43e683c50fba 0x1234243848f0902 0x1e8414c82c88023) (w 0xb446f187ad0f4e 0x233416240218596 0x257c246860f0042 0x144c1bb40218902)) (q (w 0x844b58957004f 0x24d448486f70fb2 0x180c332866311b2 0x123430781b50aea) (w 0x1204000848f0032 0x24240134021890e 0x180c33288d9126a 0xbfc45089570aea))) (q (q (w 0xa600087d8804f 0x9e3db896b004e 0xb6169852914f5 0x1b1201acd410415) (w 0x1f8416980ef0b4a 0x20c440e8829105e 0xdda022c2fb0f7e 0x42024c7c90cbe)) (q (w 0x1764c487cd00a6 0xf9a032c8610229 0x1ed2036c5870b96 0x1be3de87c91192) (w 0x24f2039cdbf0f71 0x14f4441407581de 0x10fc33c40778c22 0x200c40587a10f12))))) (q (q (q (q (w 0x1f3402e80151002 0x1204243848d001a 0x27ac47580798002 0xb2c17981e103ce) (w 0x183c2cd80770c02 0x137203bc95f0c22 0x1844391828100da 0x1dc6d4406d8c1e)) (q (w 0x3a2c308806d0b46 0x1462036c60f0b0e 0xb43f340778eaa 0x241a040c8431046) (w 0x20c2041c60f0c22 0x242437b85eb0b92 0x23623086650cc6 0x232049c1e51049))) (q (q (w 0x1204308860f152a 0x70c01a408d891a 0x2ac01e8a0702fa 0x2624046804f0c06) (w 0x121c041860f0c22 0xd6240848712d6 0x462046c90d05ed 0x257c053803500ee)) (q (w 0x183c308848f01f6 0x40418487011a 0x1de100817c806b 0x20c01a80b903ae) (w 0x389401ac60f19b2 0x1ff401687d88107 0xf43f887b70fe6 0x40c4820d011b)))) (q (q (q (w 0x14e40be80830472 0x184430780350a32 0xd6240848f090e 0xaac28481a118a5) (w 0x2942041c6111942 0x20c53440958342 0x1cc4eb40838c1e 0x2041108e2a8143)) (q (w 0x25a41ae80a100a6 0x139c22487510cd2 0x1f3453480150bb2 0xa1c26b80ab07c2) (w 0x121c24686110c1e 0x123c00084810032 0x28601a808302ee 0x1a9c1db885f1145))) (q (q (w 0x204110888d11f2 0xfa40fa880c815b 0x112405680531002 0x9443e68045002a) (w 0xa2c15589ad09ae 0x400c86110c1e 0x1144404404582ee 0x14c4018807101a)) (q (w 0x1a9c5898a2e815b 0x7f4344885f1216 0x206040882c817f 0x2b40408221017d) (w 0x121c246860f0892 0x120424787cd002a 0x20c0bf81890002 0x6b40504081806a)))))) (q (q (q (q (q (w 0x163c534827d0bb2 0x286040860f07c2 0x28404a8045050d 0x121c24680830102) (w 0xd40368481091e 0x29a42e783e6808b 0x206143860f0b0e 0x5b45fd811b0021)) (q (w 0x7a40f382450f9a 0x257c240848d0466 0x34053848f0002 0x462041c4810466) (w 0x3ec5d640a181f6 0x1402056c03702da 0x120405680a1001e 0x4243806d12be))) (q (q (w 0x1140be80a7091e 0xf842c7827d0bb2 0x20405c860f14d2 0x12343078026801f) (w 0x9e240848f090e 0x174013803d041d 0x236449a8049069e 0x25ac4c4804f0cca)) (q (w 0x2e42c78251001e 0x184430780810156 0x121c01a8481091a 0x255c4be400f891e) (w 0x82c10883950aea 0xb9c3fb404f910e 0x1e7c3fe87f10fda 0x13e000804f036e)))) (q (q (q (w 0x5f4027805d0fd9 0x9c01e8e8b04a2 0xd424686111312 0x120424380450032) (w 0xd622a85a2804f 0x9c2c3800f003a 0xd0c47b40278c1e 0x20343e48827107e)) (q (w 0x7401a8e58809f 0x3ec0324035801e 0x2b44cf80a080bb 0x5f40c88001011a) (w 0x1b44af84870c22 0x3c022848f0902 0x183c01a80a7004e 0x9e30888c0801f))) (q (q (w 0x209a01ac611041d 0x296c4b1404598fe 0x18440bb853d0106 0x196007806d12be) (w 0x1fea040c0ef0125 0x18ba041c00100fa 0x1e1c3fd84070b4a 0x3404187f50fe6)) (q (w 0x64036861109ae 0x2d22041c0650902 0xe4165870108da 0x2fec05380150022) (w 0x2ac05c87cd02da 0x123404a82390496 0x4247806d12be 0x84403284810032))))) (q (q (q (q (w 0x2e64032808302fa 0x463078cd9001e 0x261a01cc0ef1039 0x2d2411081bd00a6) (w 0x19629a83e9076e 0x20b44208cad0f29 0x19431c86b1071a 0x1960008019002a)) (q (w 0x242c3da88550fbd 0x24a041c6450e02 0x20c2938b491c32 0x68c10880950156) (w 0x184403287cd09ae 0x20e0bb80010032 0x120400680b903ad 0x46406e866a811b))) (q (q (w 0x8842cb81bd00a6 0x14d41f483b71692 0x26843e140938596 0x242c3a887b90f7a) (w 0x24c4b089cd0e2a 0x24b2049c001002a 0x1b44af80830596 0x44243848d001e)) (q (w 0x2340bb848f0902 0x20e0078b990c1e 0x2866f18cb914b5 0x180c2ba890b0439) (w 0x82401e801d0fb2 0x78403c81b50416 0x184416582f303ce 0x120400c8487091a)))) (q (q (q (w 0x87203cc48f0002 0xb22040c6450102 0x20946068c4b07fa 0x207441088011046) (w 0x1b4c462889f110a 0x20600c80811216 0x16645a483431275 0x1ee43de87bf0f86)) (q (w 0xd0c07788b0815b 0x1f943ef87db070a 0x2b404087e70fc2 0x2060008019007a) (w 0x82c00680650f99 0x642040c6110102 0x2ca403686110416 0x4403c860103d6))) (q (q (w 0x257c050817d0c1e 0x8205fc00f0106 0x18040f880a70232 0x2840be801100f2) (w 0xf4007808312be 0x183c243848f01f6 0x45c06883e68043 0x7ea062c95f0232)) (q (w 0x3143ec86030b2e 0xf407d80ad0042 0x7ac04080010032 0x183c3008b2903e2) (w 0x20c050817d00f2 0x1b400785e70022 0x121c247848112be 0x3415e4019891a))))))) (q (q (q (q (q (q (w 0x184400c820b017e 0x7ac59480010902 0x183c00880790c02 0x20c4af80a102fa) (w 0x24c0324019801e 0x740538cc90f9a 0x7ac00c80ab0172 0x1e4300852303e2)) (q (w 0x183c04180a102fa 0x257c240848f0c22 0x1234243800f00da 0x2ac50340118022) (w 0x39c3ce87cd007a 0x20bc3c785a50262 0x663df881d1052 0x540298c4f1011))) (q (q (w 0x2ac3938a070f9a 0x39c3ce8607007a 0x192404540158002 0x251400a88011046) (w 0x20d442784de802b 0xa5c2fd401d900a 0x1f142cc87b50f06 0x251400c801d002a)) (q (w 0x19b420f40158002 0x1f3438180ab140e 0x213c0cb84a1144e 0x7942d2838501de) (w 0x14d429383e91692 0x44a28019002a 0x14ec0be808d0ff6 0x121c52385190a46)))) (q (q (q (w 0x12043078611091a 0x3c008806d091e 0x2102007c00f1732 0x242c092401189be) (w 0x378c0f78a5a802b 0x1f1411587668033 0x203200ec06f0f6a 0x14c4044021887a)) (q (w 0x3ec08a40658f8a 0x86010880080db 0x3e3078bc3001d 0x234a037c32707b1) (w 0x2ca4290407985a6 0xc425e40818a32 0x1f9c1c287da8063 0x22e11c81448107))) (q (q (w 0x2361b283510ce9 0x1cda049ca590101 0x2b624e84a10702 0x2e63c182970f8d) (w 0xaba05fc2ad1b85 0x120447040c585d2 0xd0c1b340cb8fde 0x33e2928c0a819b)) (q (w 0x212068c47f0fe1 0x1e7a03fc07f0656 0x2ac06c408588be 0x117c3cf80e10246) (w 0x198c06884a50952 0x21a069c4850f6e 0xa0c01d80630406 0x36c577826902f6))))) (q (q (q (q (w 0x129c22f8483090a 0x1f6201dc4a50952 0x34c35388a10612 0xee108803b0516) (w 0x146407083b90fed 0x21c28884310f3e 0x1844307803d0076 0x12a4253845f086e)) (q (w 0x117c03f8c6f01a2 0x21ba01dc4a9094e 0x1f643f6876d008e 0xec24182111142) (w 0x12143db845f0f3e 0x9dc134858a80c7 0x12a430780db15de 0x2a203fc45f094a))) (q (q (w 0x1cec186408788be 0x9fc10687cd0fb2 0x2ac42a86630d4e 0x1fc145808701aa) (w 0x228425284a90c22 0x18c22f803b01a2 0x120c01d805f18de 0x204481403b890a)) (q (w 0x1cbc35386e70fda 0x10dc24186110c1e 0x21424287b708be 0x6bc14f88a10fb2) (w 0x17e01d80d10516 0x1b2401e8d310f99 0x1fdc1a183b90806 0x18e3f68d6d148e)))) (q (q (q (w 0x6c03186770a09 0x129421b84830366 0x6e24287b708be 0x184426e889d03f1) (w 0x1edc22f8d6d0902 0x6c25285d9090a 0x344450808505a2 0x43ec805f0076)) (q (w 0x36c46b2883c8037 0xee3f785a70c9a 0x1ac43c2872f0f01 0x228432986390162) (w 0x2e6401d405f8fde 0x421b851100be 0x31bc2ba84810036 0xc2031c47f08be))) (q (q (w 0x129c031807f8a76 0x183c0be84a50952 0x12a4253807e80c7 0x1fe252860f02fa) (w 0x1e343c08a0b0f25 0x194c32280b10dda 0x1fc01dc5110076 0x15d4031828b0cee)) (q (w 0x10dc23f84810fde 0x6c00088a1094a 0x1fba031cc6f08be 0x11fc2ba84810076) (w 0x6c00088a1086e 0x18c53e845f18de 0x17d4018401b894a 0x1294254860f1cb2)))))) (q (q (q (q (q (w 0x6e56184a70036 0xbd2018c2970ff5 0xc400c8de314b2 0x1eba018c01b0c1e) (w 0x378c2c88a130e5e 0xc418282cb0bfe 0x2164450801b0c1e 0x27c433186a70cce)) (q (w 0x11fc2ba84810fde 0x378c00c8c568063 0xee2d387e911be 0x6c05880310ca6) (w 0x15d445084810fde 0x2ac440403188fe 0x2284329805f0d8a 0x18e5488c5680bf))) (q (q (w 0x6403185a90f21 0x17c2d387971bc6 0x1e1416885750fde 0x120400d80310f02) (w 0xa2c0fc403188fe 0x2da458682f480bf 0x262031c01b0c22 0x20f203fc0531142)) (q (w 0x1fc32685a7021e 0x1fbc68987cd00a6 0x120417a8019098a 0x18c23f85110036) (w 0x14c3e8406396d2 0x180c03fc611007a 0x22740f086451216 0x2da45cc82f51392)))) (q (q (q (w 0x228423f848100c6 0x22fc32240638a22 0x1fbc23f86031216 0x18c6f188a10902) (w 0x2ac0eb40878036 0x184473a8b630ca6 0x11fc2ba88a10902 0x14c3e680471bc6)) (q (w 0x18c043803d0a22 0x1fa018c0310036 0xc40be8b2903d6 0x18042ff859f010e) (w 0x183c00d851100c6 0x5e411c84d68063 0x6f434d406382ee 0x1fb43fd87f70b4e))) (q (q (w 0x18e03187cd0fe2 0xc624280310f6d 0xc2043c1bd0e55 0x3bc3f840318002) (w 0x1fbc4f8847f0133 0x1e1c054cc6f0902 0x1fea068c6451216 0x34e3f785a71bc6)) (q (w 0x3bc0c68b4f0589 0xa2c73d864d113a 0xb2c179830502fa 0x198c46c86a701a6) (w 0x31bc17880a90cca 0x445080d10076 0x6c30787ef0062 0x28201dc48108fe))))) (q (q (q (q (w 0xec3c887971522 0x1fbc06885a90b4e 0x6c30782f10902 0xee01880011142) (w 0x23a406282b502f9 0x286018803b0eb2 0x11fc0f880fb022d 0xc401d8159090a)) (q (w 0x2a6307801b0c02 0x169c0db82510c9d 0x1fec2fe858f01de 0x121429b87f10f6e) (w 0x12043f7860f08fe 0x1502062c0a11142 0x5f4062852300c6 0x120c30886010152))) (q (q (w 0x1fbc307801b08fe 0x18e05088a10902 0x3bc2d382510d89 0x1fc43db87fb0b1e) (w 0x12043f7860f08fe 0xb2c05088a1090a 0x3ec052406380c6 0x56400d847f090a)) (q (w 0x18a050c0310076 0x6e00d80a11bc6 0x5f2052cc9f0f99 0x104400d82f314fa) (w 0xc401d80a100c6 0x1f2c01e80a48037 0x191448586110b86 0x202c008882e8063)))) (q (q (q (w 0x394168872a8023 0x1ebc0a1877c8077 0x28630c86b880c7 0xb1a052c3f50d05) (w 0x1b4c1b540a994de 0x3462a784e4818b 0x2702069c59107a1 0x15a206ac7e70ed2)) (q (w 0x212c42a40d788f6 0x197c4f840d984ca 0x1fba06dc7990f92 0x157c24c40e58786) (w 0x23e2074c67d0d22 0x255c48f40ed8442 0x223446382c881e3 0x13f459d85d881e7))) (q (q (w 0x1fdc22887d881ef 0x4ea07cc7fd0ff2 0x230a07dc147090a 0x3c1f540ff829a) (w 0x84403f41038156 0x2c2203fc6ef019a 0xe0435e40cd8bca 0x10142e886830872)) (q (w 0x41632288c510f6 0x42e10c829311f1 0x43619383f507b9 0x198c37b83cb0859) (w 0x43e21a80dd024a 0x2f12089c3551111 0x169c0524115816e 0x45e3b488a2814b)))))))) (q (q (q (q (q (q (q (w 0x264208cc2511a8d 0x8ac33e411b9272 0xb4c27982648243 0x1df4023880a8253) (w 0x4b64e887ec8257 0x2efa098c01b13c9 0x13743fa413b8036 0x53600088a0828b)) (q (w 0x5f200ac0150c89 0x39620a7c08f092e 0xdec25f843701a6 0x149434d81b700fe) (w 0x1fe0a6860b0da2 0xa3c14a852f1361 0xca069c14d0606 0x7c03380a30caa))) (q (q (w 0x17c45c283a903aa 0x2ab43808109020e 0x196c35382e5088a 0x190c49a86070e96) (w 0x19144858a811766 0x53407086530166 0xce0a681f8803f 0x17e4ab805f01e1)) (q (w 0xcf42134067829a 0x20fc22280e1003e 0x24d43d588151042 0x1ff2051c14d0c86) (w 0x15d401940f183c6 0x209c17289fd0516 0x1a9c00d847f01e2 0x19a078c14d0c0e)))) (q (q (q (w 0x28c07887a501de 0x6c23f800f0fb2 0x7c1a0842680cf 0x1ffc403844501c2) (w 0x19c40688010f42 0x1f640078643126a 0x53400d847f0906 0x1e8409a87fe803f)) (q (w 0x1fba033c80d1002 0x29640ef40a3826a 0x34ec0c78955041a 0x183c01e80530f9a) (w 0xbc5d940f18c22 0x206c2d4883901e2 0x38405188fb008a 0x1fc400d847f001e))) (q (q (w 0x11fc00d801f00ce 0x1d1a017c00f0906 0x4dc07888f707a6 0x1e8c3d287ab0686) (w 0x19c017856f0d2e 0x11fc241800f003e 0xca00fc7b70036 0x6c534402f8516)) (q (w 0x11fc2ba40338c1e 0x17c3ec40a38f6e 0x53405187b70036 0x1fea02fc00f01ca) (w 0x1eb2051c12501e2 0x3864ec8823026a 0x9ac0708b570ff5 0x1a9c1838d130f9a))))) (q (q (q (q (w 0x19c2d380a30cc6 0x255c3f786110906 0x17c2ba801b0fb2 0x5343db847f001e) (w 0x534029801480cf 0x20340fa8800802b 0x63c06840a3802a 0x15d403380a30f9a)) (q (w 0x11fc241801b0fb2 0x7e00f805f0f6e 0x17e00680590925 0x183c04981771365) (w 0x19e1d0801b0c22 0x28e11b823102f9 0x14640a283af0fed 0x15dc06587ed0fe2))) (q (q (w 0x120c308860f0af2 0x534255837b08fe 0x224652858e81c3 0x12bc25586110c1e) (w 0x41e24183a48113 0x14643fb83af0fe9 0x32c084c7ed0fe2 0xab408380890ae6)) (q (w 0x120c308860f0546 0x534255837b08fe 0x13dc2b981088113 0x11fc24186110c1e) (w 0xd9a083c14d06f6 0x1c9c3fa892f01e2 0x1fdc1a180cf075e 0x1edc3f887fd00ce)))) (q (q (q (w 0x176427387f90196 0xdec242801b08fe 0x12ac04483a10a22 0x23aa044c2ad029a) (w 0xebc0a240cf8c22 0x1fc42c387f70b9a 0x11fc308860f0196 0x53428884ab06f6)) (q (w 0x2aaa033c0670213 0x120c1d2861101c2 0x38458d817c81c3 0x19c2558e590b9a) (w 0x32a033c2a10212 0x12ac03385d9020e 0xbdc053806c8197 0x5dc15b801f00db))) (q (q (w 0x11fc242850102f2 0x22425784a70036 0x32c03384ab0bb2 0x167404480a68197) (w 0x22625580670baa 0x121400d88ff00b9 0x11fc0be84af094e 0x176406584fb0b3a)) (q (w 0x22425580670baa 0x174471801e80bb 0x12bc00d84850b3a 0x392c25580670baa) (w 0xb4c162405d8036 0x156c3f6406781de 0x29e72a87b68113 0x1282065c14d0611)))))) (q (q (q (q (q (w 0x53424e40e1829a 0x4260a685c0820f 0x17c209ac14d0acd 0x5342b14137829a) (w 0x54e0a685ec828b 0x17ba0aac14d093d 0x5341824157829a 0x57e0a6856882b7)) (q (w 0x17420b0c14d0b85 0x5345114165829a 0x5b60a68a2682cf 0x18ba0bac14d0c0d) (w 0x53431c4183829a 0x64e0a6863c831b 0x19120cac14d0c85 0x5343054197829a))) (q (q (w 0x68e0a684228343 0x194a0d3c14d0c9d 0x53413041a9829a 0x6c60a68b8c835f) (w 0x1a0a0d9c14d130d 0x5345e741b5829a 0x5c60a681708377 0x1ae20dfc14d0d21)) (q (w 0x53436241c1829a 0x74e0a686de83a3 0x1c620edc14d0e01 0x53438d41df829a) (w 0x7960a6872a83c7 0x1d3a0f3c14d0ce5 0x5345bb41e9829a 0x7be0a6820483db)))) (q (q (q (w 0x8720f8c14d0429 0x5340b741f5829a 0x7de0a6879c82df 0xa22099c14d0265) (w 0x53427841f9829a 0x8060a6887a83f7 0x23e2005c14d0015 0x5343974203829a)) (q (w 0x8260a68374840b 0xeba107c14d0615 0x5340b44215829a 0x85e0a689c282d3) (w 0x5a0b9c14d02e5 0x53401d4017829a 0x8660a6891e8077 0x1e210ec14d0e79))) (q (q (w 0x5340184079829a 0x88e0a686928063 0x2b2073c14d01cd 0x53408540ad829a) (w 0x21e0a680868217 0x3a2076c14d01d9 0x53405440e9829a 0x4160a681048153)) (q (w 0x43a06bc14d01ad 0x534052410f829a 0x46e0a6811a814b 0x692094c14d0251) (w 0x222c0ff414d8c1e 0x26aa0d2c13d007a 0x30a40d041ff909a 0x200c40883270b52))))) (q (q (q (q (w 0x2092115c491091e 0x2b8211dc81d07ea 0xe140b3423d8722 0x90620882b282cf) (w 0x6ba121c43d037d 0x2840b283910b7a 0x2860ba874b037e 0x4d419b819f0b61)) (q (w 0x80c17581450142 0x2860ba872703b6 0x1fc43f98a7b00b5 0x25a40a2419f807a) (w 0x51613582210d5a 0x14942738afb02a5 0x242437e89691552 0x53c39c41538df2))) (q (q (w 0x1faa101c3ed06f6 0x652122c957138e 0x312a123c9bb1212 0x3bc3744249886e) (w 0xf7c0cb424b90aa 0x1efc29880a0849b 0x2863da87c50f92 0x1e12127c2791089)) (q (w 0xfdc4de816b08a2 0x27cc1d8416b93a6 0x82412683b3012e 0x6a40118051064e) (w 0xf04171425382c2 0xac4123821903b6 0x96e05b84ec848f 0x241a094c3ed0251)))) (q (q (q (w 0x3440c7854f0bc2 0x1fdc07784e081a3 0x1fe43fe87f10f6e 0x16445348a830a22) (w 0x121402e8e5901a2 0x124a130c43708fe 0x7dc40e4267801e 0x324091426982ca)) (q (w 0xaec0c48dc88193 0xdc44214123801a 0x1bdc07086f502ca 0x7dc050418982ea) (w 0x1fc404a80ab01ca 0x8d469d8211001e 0x184426b40958472 0x39f404a817702f2))) (q (q (w 0x20b204ac123001a 0x1f843ba88310242 0x343088e728143 0x7643e801c84df) (w 0x2840cb890b113e 0x62c00787f101ca 0x17c01e80950002 0x9bc1b6808b001e)) (q (w 0x39ec006812304ce 0x624050405f8c1e 0x13bc2ec83ed01ca 0x8e411a8237035a) (w 0x3404a818b00be 0x17e15d87f1001e 0x1514072807f0fed 0x5643db87f90ffa))))))) (q (q (q (q (q (q (w 0x14440d681ab003e 0x104407b8b470bb2 0x17c242801b00ba 0x3c308860f0576) (w 0xc202fc7f102ee 0x17643db87870162 0x1b2018c4850a22 0x7c00d817702f2)) (q (w 0xc425684a5090a 0x17c3f780e50556 0x184452a4031801e 0x4018806d89f6) (w 0x1fe07780c88063 0x1052045c5a909bd 0x256018800f00be 0x1fcc3fa80130ff9))) (q (q (w 0x3c58e87ef0f0e 0x39f4018805f0fe2 0x42c31b4013812a 0x2e6407e405f820a) (w 0x1e54169884300be 0x125416782cd105a 0xdac03580ca812b 0x68436883430236)) (q (w 0xb02050c18d0d62 0x35e40b58b1f10f2 0x106468987cd04d6 0x41328b130336) (w 0x80a07bc2d3092a 0x41c00b85310922 0x1abc48488c5026e 0x78c2bd80f70d52)))) (q (q (q (w 0x4c2d6800f05a6 0x1254014843d0836 0x183c66c8156802f 0x1be4484843d01ef) (w 0xc8207ec02905a6 0x31cc338878b07fe 0x13142f38017092a 0x53c4e9838b066a)) (q (w 0xfb420d801306f6 0x554007810718fa 0x5e21e849501fa 0x5c0ca8909035d) (w 0x53c4e985250716 0x31f41bd83350026 0x5541f689bd18e6 0x106c00780fd020e))) (q (q (w 0x1eda00bc43d092a 0xbc10c40fd8916 0x416689800c805f 0xba085c3f701c1) (w 0x2c7a091c2d101be 0x1904233815b0336 0x38c40ef41578d62 0x5ae0d08687130a)) (q (w 0x17a0bbc1431b75 0x12044fd405f8362 0x4c62ef813082f3 0x3fa0c5c01b0975) (w 0x121400f40ff890a 0x1be2d4806e803f 0x4320d5c5a51bc9 0xfbc569410d8b4a))))) (q (q (q (q (w 0x6fc432866107e6 0x5d437b81a10da2 0x6be1b183dc835b 0x80e022865f0e8d) (w 0xda210fc21f1c81 0x240449781fd09a6 0x7f211ac7330e4e 0x57c26684cb10ea)) (q (w 0xd4c35a41fd846a 0x73459742358662 0x128c3e6419b8336 0xb6c46a8136839b) (w 0x1edc055807e846f 0x71211ccc671906 0x9be68981c9013a 0x1fca087c385021d))) (q (q (w 0x1804168820f010a 0x19043fe82c31732 0x163c128818d0d1a 0xb4c0a9420f8c1a) (w 0x2e643f982c90ffa 0x1fec2e2827d07da 0x16943f78c8311c2 0x163c014820f0b52)) (q (w 0x1fdc3fc8cb503c2 0x154c2a687ed038e 0x9bc3fa81b70ab2 0x223a0a9c60d0c22) (w 0x320c3db80a70156 0x29e3fa85a918ce 0x4c4042803b0fe1 0x2e6430081ef0fe6)))) (q (q (q (w 0x884053868d0ffa 0x163c00082510fb2 0x154428b81e10ff2 0x1f340e481c517c2) (w 0x6dc308860d02a6 0x241c0e4408584de 0x29c2f081c8814f 0x3bc0d340a7810a)) (q (w 0x1fbc3f882510b52 0x183c00784890b1e 0x1edc13787f5036e 0x184c0a9c0a7139e) (w 0xb4c01441c5810a 0x1fc407385a90472 0x7142ed85e30ffa 0x1edc13787f5036e))) (q (q (w 0x54c1bc803d139e 0x7163f680a7010a 0xb4c2c785db0ff9 0x1f640d381e504a2) (w 0x7260db80ef0002 0x16943f785c50ff5 0x7240f0c7f50b52 0x73a0e4c7f104de)) (q (w 0x79404882590006 0x6dc07781f7034e 0xb4c03f40038fe2 0xa45cc80ab0ffa) (w 0x16943f787fb07d6 0x72413380030b52 0x6dc08e8051009a 0x7141af826f0fea)))))) (q (q (q (q (q (w 0x7540ab40038fe2 0x10f4169867d0932 0x1f643fd8b990ffa 0x6340db8001015e) (w 0x1fc461587ef0b52 0x2142028c26f0fea 0x4341fa846f000a 0xb4c3fe8b990ff6)) (q (w 0x69c16187d90046 0x183c2c782510002 0x2314320820100a2 0xc9c0cb818d0dca) (w 0x6dc61587ef0b52 0x1fc413787f5038a 0x1ff2002c0030f6e 0x82416983ed0972))) (q (q (w 0x4f406e80ab03ca 0xec3cf814701f6 0x121400087d918ce 0x6dc00287f303c2) (w 0xf413787f5038a 0xe00187b70fe2 0x16a43f7800f0c25 0x94408f81a6800b)) (q (w 0x1edc20d858f04a6 0x1fd40e281b70006 0x14600185e304de 0x59403fc0ab07c9) (w 0x10b406e84370352 0x1fbc24385e3086a 0x14600187b700a2 0x163fa85e30009)))) (q (q (q (w 0x43623f82710869 0x1443f9811f8bc6 0x9bc0428003000a 0x794168802880a3) (w 0x10d406e80f50f3e 0x1424581b7034f 0x9bc042800300a2 0x1442f1800280a3)) (q (w 0x79416e879e8007 0x1464df80dd01ea 0x122c00285e3034d 0x69e1378085036e) (w 0x726216845d08c9 0x8fc2bf853d038d 0xe1c3fc876d063e 0x1fbc4c7837b070a))) (q (q (w 0x9bc3fa81c9090e 0xc0e280a7010a 0x71e0d3810d0fe6 0x4dc3ec82cb0b7d) (w 0x4de0ba874b0932 0x10cc0e7c0dd0249 0x4dc3cf41d5886e 0x15fc29181d503da)) (q (w 0xe1c3fc876d047e 0x1fbc4c7837b070a 0x65c369890b090e 0x10d209bc1750e96) (w 0x71c3fe8137039e 0x7140cb890b0da6 0x143db80030fea 0x1fcc1378085014e))))) (q (q (q (q (w 0x162f181a7021a 0x16a419380c5032d 0x4365cc8b90818b 0x3c3fd82390052) (w 0x1fd42d485a50fde 0x39d46678a68826f 0x30c40e185e1148e 0xe1c3fb87f90eda)) (q (w 0x3144c78343070a 0x21453d87b718ce 0x65c369890b0006 0x140db87f1026e) (w 0x9bc3fa81c5014e 0x314210824c814f 0x2ac61587ef064e 0x1edc24281470272))) (q (q (w 0xb4c0f280dd01de 0x1eda09bc7f503c2 0x4e60cb890b113e 0xdec4c780c70fdd) (w 0x4dc3fe813904da 0x1b4c3ec803b0f3e 0x43fa81e1032e 0x143f880a70fe6)) (q (w 0x9bc04281c50006 0xce43884003836e 0x119c06582c904ba 0x89a042c6a70dee) (w 0x28c10640a7886e 0x4d40ec80848147 0x8843e640c782be 0x4de2c8846a826b)))) (q (q (q (w 0x1f3209cc94f0f99 0x24841b5405980b2 0xf1447041818302 0x1a9c02f41a7801e) (w 0x2c0c6405f82ea 0xcc4070400b8442 0x112c39b894707ba 0x2cc1e7864681c3)) (q (w 0x1bb405581f4838b 0x73e00787ee838f 0x3c3c383f70fdd 0x63c01a41d58fe6) (w 0x9941028456806b 0x6c431b86f10526 0xd4435386bd0d6e 0x92c42a83d70cc6))) (q (q (w 0xcc0ea418f8162 0x5841e483d683db 0x7da100c1cf01e2 0x10dc100820d81ca) (w 0x60441d4201801e 0x19a449a86d100ea 0x49c1e683c90cca 0x3c40a780d102c2)) (q (w 0xc40e7805d07da 0x12fc0ae820d08fe 0x1741f6800f0402 0x1d60ea8001003e) (w 0x1f6c0d483c9031d 0x121424a807500e6 0x2c41f883f90906 0x5f40e58001039e))))))))) (q (q (q (q (q (q (q (q (w 0x7b401883ed162e 0x11fc3f881d508fe 0x1e1c0ea8c6f03aa 0x183c05381648063) (w 0x29e167819c80eb 0x8620a7c2cf08cd 0xa5c0b281830bd2 0x1d43fe41818b4e)) (q (w 0x169c01882970302 0x43fd81cf0fb2 0x1b940d740758fe6 0x6060da819702c2) (w 0x1d63c3803300e9 0x240b282350369 0xf6c0d481610046 0x1d20c1c1970dca))) (q (q (w 0x22343e6418f91ba 0x75673e8074835f 0xe44065886d0d79 0x6c40478843047a) (w 0x1a9c1bd83530872 0x197c331816d03c6 0x1d4018801701b6 0x1fc40e580b1023a)) (q (w 0x75407287f3013a 0x3c014818f02fa 0x23e03a8013039e 0x80a06dc60f199d) (w 0x13e08e804f07a6 0x3bc16980bd03e9 0x49c485811d001e 0x13c01487f10162)))) (q (q (q (w 0x394068851101e2 0x3c047801b0906 0x1d2027c1cf00ea 0x1b43fa408f81b6) (w 0x1f32036c5a900ea 0x3564689808101f2 0x5ec03a86110c1e 0xf401a87cc8103)) (q (w 0x11fc04087f2806b 0x754036808f0fea 0x13e02781cf0b52 0x9a2036cd5900e9) (w 0x382040c019086e 0x197c20e881d0c6a 0x25c01188c504d2 0xf7400481a907b6))) (q (q (w 0x2040b081970dca 0x4c018818f02fa 0x574038400980ea 0x11c07887cd042e) (w 0x584039803d00a6 0x47401886110352 0x3c46e817d0906 0x2400f80750026)) (q (w 0x200c0c183dc8013 0x8e0cb82090dca 0x8c40281811051 0xf740c187f28047) (w 0x11fc01881970dca 0x73c058804f0012 0x252023c7b70013 0x1b2c06787cd111a))))) (q (q (q (q (w 0x56c06582cb0422 0x41c14587030d62 0x6445684371cd2 0xc4007860f0b36) (w 0xa34388404f80ea 0x59c07981b90646 0x1c642189d9070a 0x210c03880351801)) (q (w 0x27400b804500da 0x13142d68031009e 0x63c0be81cb039e 0x121401480750026) (w 0x11c24287f3008e 0x33c0d78808806b 0x32c16582110d96 0xa2c38186b102b6))) (q (q (w 0x22b421b8e69020e 0x3c307859b0032 0x13e40180750062 0x13c406809d002d) (w 0x63c0be80351006 0x121401480750026 0x2407e87f1008e 0x55c0db851c802f)) (q (w 0xd5c160870305a6 0x14e40e580310c22 0x4c00788dd02fa 0x17c406403580ea) (w 0x31143e680350dea 0x23740be81cb0062 0xd603a80130c1e 0x1be4169890901ed)))) (q (q (q (w 0x3c1ab843d0582 0x50c54d867e809f 0x25ac66280c5006e 0x6d441c880d008a) (w 0x1fbc02786f502ca 0x23740be8031006a 0x121403a8013001e 0xde018804e806b)) (q (w 0x20e4406808b1085 0xd401b86f51036 0x194201ac031001e 0x1984223838111ca) (w 0x5940da86e30da2 0xc9c01bc1930342 0x1b741a5881f104e 0xc40078035101e))) (q (q (w 0x5c00481d50052 0x3f40238cf9008e 0x40048ea90012 0x22bc41840098f0e) (w 0x1429040178072 0x1482018c6110c1e 0x2c8426c40358006 0xe63088327131e)) (q (w 0x136401e84e7004d 0x9e11983270072 0x202c41e834314d5 0xe61fa81010476) (w 0x11641381210ee5 0x86a023c1050011 0x3074534404f8006 0x13e307804f02fa)))))) (q (q (q (q (q (w 0x17e1fa817303cd 0x7ac300824f0311 0x34007860f0462 0x54c105406d8012) (w 0x18440f1843700da 0x75c0be80e7007a 0x3444e81f70156 0xb4c3f9800f0012)) (q (w 0x1fbc077802f0596 0x2274004800d009e 0x8f4069406d801e 0x97c1e085e90722) (w 0x2940b481e7063a 0x209411d8823025e 0x1d04036881d103e 0x242435386f70e4e))) (q (q (w 0x22743f7896102ea 0x11c012804f001e 0x1b6004800d04ce 0x1f8c3f4805f0fcd) (w 0x13c03687e10fbe 0x1fbc004800d004a 0x15fa012c047001e 0x2e643fe405f8466)) (q (w 0x10dc00c87fc80db 0x5f43f7817303c6 0x9446e800f0026 0x91a00cc7f10fe6) (w 0x643db402585a6 0x2dc3e940198002 0x32038c0190012 0x1c40238009009e)))) (q (q (q (w 0x70c29d851c809f 0xfd441b803900e7 0x1fbc004800d0c22 0x11c00c8491001e) (w 0x18440394039809e 0x20f41c2821480e7 0x202c4128841106e 0x1fd434e87f880eb)) (q (w 0x1cc2c3859100ea 0x2dc0eb817d0072 0x1fbc004800d0c1e 0x22740cb86d300e2) (w 0x1244023804f001e 0xe63078a690032 0x7fc3ba80550145 0x5d4115872702fe))) (q (q (w 0x20a4417882d09d2 0x1c401c87e11006 0x1844023889d009e 0x1244004800d001e) (w 0x45201cc0010032 0x64004800d055a 0x39f401c404f8072 0x16a4169813680e3)) (q (w 0x1f643f887fd0b0e 0x3c3f7860f0fea 0x13e3f98071009e 0x2c2c18b822f18ad) (w 0x4c027814b0572 0x2400680190072 0x202c409877c8033 0x65c052890b0f8e))))) (q (q (q (q (w 0x202c09583688073 0x29436983cf0f8e 0xe60cb8039036a 0xe2018c0310031) (w 0x122c007889d136e 0x1fbc3f680190912 0x11c00780190912 0x20dc129880a8073)) (q (w 0x1fbc20d802307ea 0x3c44e80190912 0x13e02387f48047 0x135c4b18e1d004d) (w 0x22743f78611047e 0x48c0d64071801e 0x1fa441e8385004a 0xc9c20d83f50202))) (q (q (w 0x1c2c02780710fde 0x22740cb86d30326 0x2ac0eb87d3001e 0xc400c80390046) (w 0x1ce004800d008e 0xed401b812315a5 0x1bc237837d0106 0x1cc00881b502ca)) (q (w 0x1fbc20d832700e2 0x65c46286e50da6 0x6424481930e16 0x1f4c027800f113a) (w 0xc401180ab03ae 0xe4004800d008e 0x1fcc00c84890fda 0x4600c848b0f6e)))) (q (q (q (w 0x8e023800f01c9 0x1ff42ec83ed006d 0x9c26c8ce309ce 0x75c143817d02fe) (w 0x13c19382530156 0x3c3f7841b001a 0x183c52c8009055a 0x64c38581970da6)) (q (w 0x4402380190046 0x1edc00c84890fda 0x363f980190916 0x4636981c5128d) (w 0xcc006c0010019 0x8e10981568033 0x642088261097d 0x56400d805d0c1e))) (q (q (w 0x9e0068009003e 0x11fc009824100ed 0xc600c8009001a 0x1f340c88e330ea1) (w 0x11fc00980270906 0x6400482ad001a 0x148c02f85008067 0xcc01880490382)) (q (w 0x25840cb89351216 0x9c07284830c22 0x9040be84850036 0x10dc23f8013001e) (w 0x56402e8411097e 0x2fc2c882a3003e 0x1edc00680190012 0x26000800d090a))))))) (q (q (q (q (q (q (w 0x1fda006c2970409 0x38bc3e6400f81d6 0x65c48580139a26 0x6e05581f88033) (w 0x1314689800f0f99 0x462007c7f101a2 0x236406c80670516 0xb4c00d88550cca)) (q (w 0x3c3f6401b81de 0xdbc1cf809a801f 0x474689801f8012 0x1fba007c00f0a92) (w 0x9e1f683f516e6 0x57a018c00f0ff1 0x2382019c385010a 0x1bdc2d382c907da))) (q (q (w 0x1fcc00488550cc6 0x169c3f788630ff6 0x215201bc0090ff6 0x1fb201cc6630206) (w 0x1fb400c87f1006e 0x1eaa01bc0310fe2 0x33f41bd87930316 0x35bc0f8829705a2)) (q (w 0x2234135883d1626 0x1f34075822100a6 0x198c4b486a71a26 0x34401884c50cd2) (w 0x4e3f68013006e 0x1fc400980190fd9 0x3e014800f0c12 0x4e1be844b02a9)))) (q (q (q (w 0xa3431b84050159 0x1c9c01940138026 0x1f3200cc6a7029e 0x6f40ab40318aae) (w 0x72453440338426 0x3c01bc0090bc6 0x14c005400f823a 0x19f416980228017)) (q (w 0x6344218d790047 0x12600480ae808f 0x13e004803d040d 0x44a02ecbd502d5) (w 0xc04518815f03b2 0x17e274828f052a 0x3b2037c0e70fbd 0x262038c38d00be))) (q (q (w 0x1ce00480dd137e 0xfa41db80eb103d 0x24402e40758b4a 0x88c02582cd059e) (w 0x201c09281bd010e 0x6a400a890b100a 0x291c025c075032e 0x242ed847d0f9a)) (q (w 0x1742a5801e80bb 0x242ed811d08fa 0x17c402405d801e 0x19400a826b111a) (w 0x5d439386a7023a 0xb5c08181a880bf 0x1d603987fb001e 0x494283805f0399))))) (q (q (q (q (w 0x17e00481971216 0xc9c14a8185098d 0x19ec3fc87f50356 0x1d04007804d0c5a) (w 0x2d40c9870b02ea 0x242c09281a90166 0x161c2c887ed032e 0x1fbc44e805f0096)) (q (w 0x1742ed800f00ea 0x4ca025c0730ff6 0x2a7a026c009001e 0x65c4858125007a) (w 0xb3c53f405f8012 0xe340768223059a 0x494415804f0f9a 0x1fbc05981971216))) (q (q (w 0xb3c565404f8352 0x1f341c680ed059a 0x17c3fc804f1a5e 0x13408187ef0166) (w 0x65c0d4890b024a 0x1742ed800f05ae 0x1ff402580730ff6 0x12c08e80368097)) (q (w 0x136004810e8097 0x99458980910335 0x23643538067058e 0x3bc16986650cc6) (w 0x264071802e809f 0xdc025800f05a6 0xdba007c7d9023a 0x22dc22b402f8012)))) (q (q (q (w 0x12e6ac800e806f 0x3ac01685e11075 0x210c00d87cd00ca 0x176262811d1012) (w 0x164c02e83850fd9 0x6c09a88c880bf 0x17c3f8805d0ffa 0x3c0258b990fe6)) (q (w 0x215403f82c08037 0x178423a86650df2 0x8b2025c00905a6 0xe3c47083eb0502) (w 0x15343b6823f0b02 0x4a02ec0090fde 0x242437b8293046e 0x198c0a6879311b2))) (q (q (w 0xd6401683b90cca 0x1743e680531c5e 0x12c21e80ef03f6 0x7d2009c7ed0fde) (w 0x554016c0ab118a 0x10f4009837b08e2 0x3bc03682d302e6 0x324a009c7f1001e)) (q (w 0xb4238404b8012 0x175a016c3851896 0x1a3c158826509ce 0xe143fc405d85a6) (w 0x12e02587fc80bf 0x10f423a86f902a9 0x178402f804b05a6 0x7f400c404b8fda)))))) (q (q (q (q (q (w 0x198c3fc83850442 0x16b400a8e2f00a6 0x12c3e687ed01de 0x7dc00884de802b) (w 0x210c1ab8385032e 0x460f1843b02e6 0x560098015001d 0x1bdc16483ed034d)) (q (w 0x359201cc8430072 0x47441d8425038e 0xb4c21e802d01de 0xb60778b990072) (w 0x215403382570801 0x1ac4336864104ca 0x1e43a98229044a 0x841698adf1376))) (q (q (w 0x2e644038809101a 0x44406402d805a 0xb43f781731732 0x4c007801b002a) (w 0x11f2008c7f30fe2 0x27c3fb40138012 0x1469f843705a6 0x10b40e487f90ffa)) (q (w 0x442f1811d0026 0xb4c05440058012 0x164406e8437037a 0x1fe45f087f70ffa) (w 0x10d421681c9009a 0x143e680530b0e 0x2400885e3023a 0x76a002c7f30fda)))) (q (q (q (w 0x460ba8727018e 0x24412c840f0249 0x88c04381a91216 0x116c2174015832e) (w 0x3bc06f87f10f3e 0x77200dc00901ba 0x1c2445182db00d2 0x312c193808c805b)) (q (w 0xe61f983ef070a 0x15441b783a706f1 0x24028404b8012 0x1462a38dee809b) (w 0x178c21a80f519cd 0x2425e40538012 0x196004861280bf 0x4fa033c009085d))) (q (q (w 0x2449440698012 0x1ce004837880db 0x2efa03ac00916bd 0x2420b40778012) (w 0x1fe00481ee80f3 0x4ca040c0090279 0x2410340838012 0x22e00480c2810b)) (q (w 0x332046c0090181 0x245b3408f8012 0x25600484a28123 0x26a04bc00916c1) (w 0x240d240998012 0x27600481768137 0x1f32004c0090391 0x7cc03040a38aa6))))) (q (q (q (q (w 0x15602a87cc80c3 0x241a054c5590f99 0x273c3e640ad83e6 0x16e02d87cc815f) (w 0x1f32058c21b0f99 0x22c3e64085810a 0x25604a87cc8117 0x1f3204cc1f30131)) (q (w 0x2743e640b3833e 0x7e0f9801e813b 0x1f22009c0130f99 0x1bd205ac7c50de6) (w 0x1d2c353843d0252 0x743df40bd82ea 0x104402f401d8002 0x23141248a5a80bf))) (q (q (w 0x9ac1ea86af0a46 0x10dc29186fe817f 0x2fc1658de31872 0x27607a809c817f) (w 0x1f243e280250f85 0x354518802c8183 0x14940de87690ed6 0x20ec379883e805b)) (q (w 0x20ac05e88208187 0x39c0228822818f 0xd2022c03d00b2 0xe5c5bd40358bc6) (w 0x1ff43f9876d0fb2 0x43fc80350fee 0x1043b640cb80ee 0x1fe43f887fd0fe6)))) (q (q (q (w 0x32c00e8059007a 0x2a403b808500b2 0x744da8072803b 0x2a4088401d8152) (w 0x4022806e8083 0x2a403a4045807a 0x400787b680b3 0x11406087b480df)) (q (w 0x178c04285c501ca 0x403785ad00ca 0x2a400e807700b2 0x32200ec041015e) (w 0x10f449a890903a6 0x199402782d301de 0x1fcc3ec87fd0fe2 0x43fb805b0166))) (q (q (w 0x392020c0a900ee 0x1fc402080e70b8a 0x178c042803d00b6 0x740378013012a) (w 0x1c200ec44f015e 0x1fc3df40418de6 0x2e41bd879b0316 0x3b405a840d0cae)) (q (w 0x1ed45a487c10442 0x400787c50f8e 0x1044194045803a 0x1060ba87271076) (w 0x88a027cc6900f5 0x16652480dd04a2 0x1a202dc0bb114e 0x15c08b405980b2)))))))) (q (q (q (q (q (q (w 0xedc0204057807a 0x40274041907a 0x16405b805b0fde 0x7404b80290082) (w 0x240402b87fb008a 0x1040228001031a 0x10600e80970052 0x1140208c2b1139)) (q (w 0x20c09687f28083 0x7a020c04106be 0xb34053401f8a96 0x6341c680ed1202) (w 0x12c03740458442 0x13c5238abc809f 0x1160de8044809f 0x9c0da837b005d))) (q (q (w 0x20c2013c0410aaa 0x6340de80770046 0xbe000882b0fc2 0x63403b80231089) (w 0xbc01387e9166e 0x1042aa801d0002 0x1bc6158b9d009e 0x9e06880408047)) (q (w 0x1f943f587170059 0xb600e80010fce 0xb402380450185 0x1c9c3a589010e2a) (w 0x5d40c681950342 0x1dc01384c5003a 0x1bc01180410aaa 0x1fec011835f025a)))) (q (q (q (w 0x1bc2d38c668047 0x232011c7fb0046 0x8a013c099073a 0x54061402d9732) (w 0x2407c40158cbe 0x7400085e30fe6 0x407c4009812e 0x1fdc0de8017003a)) (q (w 0xa400e8221005a 0x1edc3fc80970012 0x5e07c87f28013 0x8a017c11f0011) (w 0x1bcc00a40418b8a 0x2e6400e804101ca 0xbc01180970012 0x9a00ac7f90052))) (q (q (w 0x7400a855506be 0x1c3c27a40098012 0xcdc00384cd030e 0x8740d9816f0332) (w 0x1f2429882d3028a 0x8840de8b99016a 0x243da87c50f86 0x25c01185ad0002)) (q (w 0x2f9c3b64007803a 0xf40d940098ffa 0x7400f8006802b 0x5a00fc04b000f) (w 0xb400e80178002 0x152c03a401f803e 0x152c03b4027803e 0x19f2016c7fd003e))))) (q (q (q (q (w 0xb406382d30066 0x9c00e87d9031a 0x152c011800719fe 0x1fbc1e18001003e) (w 0x7c6ac80071856 0x2ec0bc401f8046 0xa438b8008804f 0x1c00e81750d4e)) (q (w 0xf0c011801f1732 0x1c01180270fde 0xb4c00a4007803e 0x1ff40398221037a) (w 0x25c01487f90fee 0x155400f801d0276 0xd7c00f812d000e 0xa400287b6800f))) (q (q (w 0x2f5a002c0070002 0x26640802104b6 0x1ff412180390fe9 0x1bdc0da81bf0012) (w 0x260cb86d302ea 0x154010873117ad 0xe144f1880d01d2 0x22a00ac005000e)) (q (w 0x1a6414d401d816e 0x42c008894709d6 0xbac1c284df01ae 0x5d4076838d04ba) (w 0x30ac00240118442 0x1fc0188882803f 0xfb402e87fc8043 0x5435381b50012)))) (q (q (q (w 0x1c3f7802902ea 0x1400f80211732 0x15bc04e87768013 0x14941c2866f16f6) (w 0x16a44348357100a 0x1fbc01480070012 0x1400f80211732 0x10f404f4015812a)) (q (w 0xd5c1a5880505a6 0x5400485a910d2 0x1fbc0148007012a 0x113c00f80211732) (w 0x5600387ec8013 0x44e688c50021 0xfcc1e686748023 0x14b446282c9160e))) (q (q (w 0x2c4c49783d50d5e 0x1144464801905a6 0x2fc00885a906ae 0xa41108015070a) (w 0x7c3f7807f0b5a 0x37413140118012 0xf4040806900c6 0x217c43b88a3043e)) (q (w 0x29459b883d0032 0x131465783850442 0xa400a80050fde 0x660048011003e) (w 0x6f44f580a51079 0xb3c291819d036e 0x25a41358a4f04ba 0x1c0c37e86b11202)))))) (q (q (q (w 0x2dc63a80f30592 0x1400a83850032 0x7c3f78011098a 0x6600480290442) (w 0x153c2f08b150125 0x7c05f8016803f 0x440148019002a 0xa0a004c7f90012)) (q (w 0xa2c0bf88771176 0x9ac0b8816f0d4e 0x1fca008c1bd0442 0x28c01a40098012) (w 0x5e2e28008802b 0x663fe80250fed 0x1fbc2d480290b5a 0x1bc04a80171732))) (q (q (w 0x9441c401f8ff2 0x2544198b9901ca 0x1f8c00780170b5a 0x400f87c1106a) (w 0x178c0988a68802f 0x4c400c401f8012 0x542d680010fb2 0x2400f87f903c2)) (w 0x2b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,193),(1,171),(2,1835166),(3,207),(4,1966304),(5,4353940551588418805791),(6,1441218405574352921),(7,16644571167),(8,4169446101897942892591),(9,16779190318),(10,131956832165934),(11,131956831666222),(13,15099748379),(14,87421443252270),(18,4612226515261442580545),(21,1585405617769291864),(27,37480242601796606584487964),(29,531474788171202589),(34,4353940566984064770095),(36,15436030049),(38,986375737958121514),(40,16175161514),(41,138553499279519),(47,1121520016233332889),(48,113259362508847),(51,14765744282),(54,16980492507),(60,9150598488137800089752),(62,105563317805113),(67,531483583928721434),(68,113259361722383),(71,16175161563),(72,87971601784974),(74,1925166),(77,91282533177794360380874790),(80,292186191394687680479586877457),(86,137454927306799),(88,132502561038382),(94,9187041563538474360897),(98,463918595677175822),(104,1925351),(125,1013397337870123150),(127,123705729695897),(132,13872496543863466164312),(134,16710639677),(141,4353913536588731244614),(152,16980386011),(156,1085460979356147758),(186,3383414),(198,3539062),(203,3506294),(208,3473526),(209,4353913537139225280591),(221,175926222913565),(232,64875212980250),(239,531451147463245862),(240,15436882039),(242,64875212914714),(244,545000433077911608),(260,463919145969901590),(266,3948067152569081397327),(271,11142189240628413808657),(290,138551351279677),(298,132507191623830),(310,1139534414742806685),(454,531486882799255599),(518,544997684231667760),(551,1892398),(572,1999083),(630,986375740105891990),(738,16711950551),(800,3547451),(811,64875548508189),(822,3547423),(830,68727396114480),(838,563014828969836586),(872,3481935),(882,3514711),(889,563014832191184943),(999,6774589757921262547334129345167377),(1003,8781442906083953877007),(1064,56826890369470071191794291460379066374),(1089,136355549921511),(1152,3547439),(1166,12323366350190788861966),(1170,10671546392),(1218,1360145914492403726),(1230,3481963),(1232,13355929156955451023407),(1236,1085491220019667089),(1272,1288077324264357913),(1316,126455783800879),(1338,1288072926217846801),(1484,2072825),(1496,11585118287072999104541),(1553,1013397337601654926),(1557,1761439),(1587,1302614),(1629,16175194158),(1663,15973703839),(1708,16712081639),(1762,8892402629996791070865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2400953 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x1db40a8801d00f1 0x30ac10a837b0712 0x1fb43fa87f10fee 0x2404a8c670ff2) (w 0x5600a8017000e 0x1fdc5cc80250ff9 0x16b400087d90ff2 0x240f08015012a)) (q (w 0x1fb40f0800a802b 0x43ec87f90f6e 0x2e00a8009000e 0xdec2068b990ff5) (w 0xe34168879f04da 0x78411086f30ffa 0x2c3ec87f90fea 0x260048001002a))) (q (q (w 0x319c3fb85a70089 0x1fec44187b70a9e 0x43ec84c5001e 0x2e004844f0ff2) (w 0x3443fb810d0021 0x1f643fc844f0016 0x260008009098a 0x2e07a845b00cd)) (q (w 0x87c3b9803b0ec9 0x822008c18d1202 0x1fb43c387f507ee 0x1fbc00380ab016e) (w 0x2e6402940159856 0x143f980490ff6 0x2494276802a802f 0x5d414b807d0dee)))) (q (q (q (w 0x139c2d383f503d2 0x356426e806d0ff6 0x30ac3f780170a92 0x43ec8009000a) (w 0x17743fb40178fe6 0x2f41c387fd0236 0xc09c80130eda 0x5c3f880010fb2)) (q (w 0x1fb43fa83270b52 0x1461587ef000e 0x1fcc02487fb0012 0x1ff40de868c8027) (w 0x1445cc82510fee 0x16a43fd80131492 0x243fa8049002a 0x1fcc00087d90006))) (q (q (w 0x4e0028c2b0fde 0x1d04084859108f1 0x152426e84e702ea 0x1fec2d387f307ea) (w 0x1fbc00480131ab2 0x4200ac0051856 0x26c0de81410292 0x240449280150fee)) (q (w 0x7a40c6829700fa 0x5fc27385a707ea 0x113c27284dd0ff6 0x1fbc00985491ab2) (w 0x1fcc00b80051856 0x1fb400087d90012 0x58c02f4005800e 0x27c43b687870742))))) (q (q (q (q (w 0x6343f7866d14ea 0x4007801b0b8a 0x1fb400281e10012 0x1f5c48e4011800e) (w 0x195c36882110b02 0xc005879f0342 0x78400480010fb2 0x1c3f687f5000a)) (q (w 0x443db8c2b0fde 0xf44928c228027 0x284062829700fa 0x1fc404a87f70686) (w 0x4e4281876d0026 0xc0048cbb0162 0x140f080010fb2 0x1edc61587ef064e))) (q (q (w 0x1fd400387ed0022 0x95405640138ff6 0x26a412887f70856 0x37403081d1010e) (w 0x1e1c49280ff1846 0x9140ba86a7001a 0x24098800b0f3e 0x140f080010fb2)) (q (w 0x1fec00887b7000e 0x144004400b8026 0x24403c400d8006 0xdec3cf803d028e) (w 0xd0c10a803b018a 0x1fc400687f7037a 0x43ec80130016 0x1fb43fa800503c2)))) (q (q (q (w 0x1edc61587ef000e 0x32ec67f400b8022 0x4e00887b70012 0x19f40d183bb006d) (w 0x10c3e788510376 0xdfc1c1806b007e 0x1fdc1a18215018a 0x1db400987f1012a)) (q (w 0x1f6400180090272 0x1fbc19384950002 0x1a9c00887b71856 0x1b940d086d102ea) (w 0x1fd400281e1032e 0x132009c0070fda 0x23c3fe87f7037a 0x443db80090262))) (q (q (w 0x56009800503c2 0x1e7c06e803d01f5 0xb4c5d881e5018a 0x1fdc3fe81bd0686) (w 0x543f880511732 0x2c0c686410026 0x443db8c2b0fde 0xc00487f503c2)) (q (w 0x1c3f680010fb2 0x152467f4003800a 0x3564000800f0f6e 0x3712005c0090006) (w 0x77c29180890422 0x1fdc0de89a1130a 0x267400587f1001a 0x169c0c681a11202)))))) (q (w 0x1fec0bf87b718ce 0x356422784e5001e 0x1fb400280030a92 0x80070012) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h27 h29 h31 h55 h57 h61 h95 h97 h105 h113 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u91 := (R u97 (R Z4037 u27 27) 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u121 := (R u97 (R Z4098 u57 57) 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have good : Claims4 f s2400953 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4104,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1156,Z2239,(R Z3227 u128 128)⟩,⟨Z402,(R u91 Z1381 91),(R u127 Z2414 127),Z3531⟩,⟨Z688,Z1617,(R (R Z2696 u100 100) u114 114),Z3763⟩,⟨Z924,Z2016,(R Z2910 u128 128),Z3918⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4128,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1191,Z2294,(R u63 Z3271 63)⟩,⟨Z472,(R u91 Z1424 91),(R Z2460 u16 16),Z3595⟩,⟨(R Z746 u16 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2752 u101 101) u113 113),Z3816⟩,⟨(R u82 Z997 82),Z2057,Z3004,Z3949⟩⟩,⟨⟨⟨Z306,Z4163,Z306,Z306⟩,Z1222,Z2336,Z3339⟩,⟨Z569,(R (R u29 Z1468 29) u31 31),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u57 57),Z3649⟩,⟨Z804,Z1860,(R (R Z2802 u102 102) u114 114),Z3858⟩,⟨(R u29 Z1043 29),(R u34 Z2134 34),Z3092,Z3975⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u18 Z1306 18),(R (R Z2376 u102 102) u106 106),Z3458⟩,⟨Z622,Z1513,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3716⟩,⟨Z820,Z1959,(R Z2880 u55 55),Z3886⟩,⟨(R u82 Z1107 82),Z2203,(R u127 (R u121 Z3161 121) 127),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4110,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1177 u95 95),Z2243,(R u63 Z3242 63)⟩,⟨(R u1 Z408 1),(R (R (R u91 Z1393 91) u95 95) u123 123),(R u127 Z2422 127),Z3542⟩,⟨(R Z695 u16 16),(R (R Z1631 u16 16) u31 31),Z2707,Z3774⟩,⟨(R u91 Z948 91),Z2021,(R (R u121 (R Z2960 u113 113) 121) u123 123),Z3928⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4135,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1200,(R Z2302 u61 61),Z3317⟩,⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R u91 Z1428 91),Z2465,Z3615⟩,⟨(R Z750 u31 31),Z1764,Z2757,Z3827⟩,⟨(R u82 Z1007 82),Z2065,(R u63 Z3035 63),Z3955⟩⟩,⟨⟨Z310,Z1226,Z2342,Z3372⟩,⟨(R Z590 u16 16),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2598,Z3668⟩,⟨Z808,Z1872,(R u127 Z2837 127),Z3868⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),Z2173,Z3097,Z3980⟩⟩,⟨⟨Z357,(R u82 Z1322 82),Z2382,Z3464⟩,⟨Z631,Z1539,Z2652,Z3735⟩,⟨Z825,(R Z1983 u55 55),(R Z2884 u55 55),Z3900⟩,⟨(R u82 Z1114 82),(R (R Z2221 u99 99) u123 123),Z3196,Z4077⟩⟩⟩,⟨⟨⟨⟨Z146,Z4115,Z146,Z146⟩,Z1182,Z2268,(R u127 Z3260 127)⟩,⟨(R u1 Z420 1),Z1410,(R u127 Z2428 127),Z3553⟩,⟨Z716,Z1649,(R (R Z2722 u55 55) u61 61),Z3800⟩,⟨(R (R Z966 u67 67) u81 81),Z2028,Z2965,Z3934⟩⟩,⟨⟨⟨Z261,Z4140,Z261,Z261⟩,Z1211,(R Z2325 u105 105),Z3323⟩,⟨Z519,Z1433,Z2472,Z3619⟩,⟨Z759,(R u34 Z1800 34),(R Z2776 u50 50),Z3831⟩,⟨(R u82 Z1011 82),(R (R Z2089 u33 33) u57 57),Z3074,Z3960⟩⟩,⟨⟨Z318,Z1235,Z2349,Z3397⟩,⟨Z604,(R u29 Z1503 29),Z2610,Z3684⟩,⟨Z812,(R u34 Z1910 34),(R u127 Z2846 127),Z3878⟩,⟨(R u18 Z1083 18),Z2180,(R (R Z3118 u123 123) u128 128),Z4025⟩⟩,⟨⟨(R Z377 u16 16),(R u82 Z1329 82),(R u63 Z2392 63),Z3489⟩,⟨(R u29 Z637 29),Z1545,Z2664,Z3745⟩,⟨(R u18 Z891 18),(R (R Z2006 u99 99) u101 101),Z2895,Z3907⟩,⟨(R u82 Z1121 82),Z2227,(R Z3201 u61 61),(R u97 Z4084 97)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z4122,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,Z1187,(R (R Z2275 u100 100) u106 106),(R u63 Z3267 63)⟩,⟨(R u1 Z426 1),Z1414,Z2456,Z3587⟩,⟨Z722,(R (R Z1656 u95 95) u128 128),(R (R Z2747 u101 101) u113 113),Z3809⟩,⟨(R u18 Z974 18),Z2037,(R (R Z2990 u50 50) u57 57),Z3939⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z4157,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,Z1215,Z2330,Z3331⟩,⟨(R u91 Z548 91),Z1439,(R Z2484 u128 128),Z3637⟩,⟨(R Z773 u95 95),(R u34 Z1813 34),Z2783,Z3850⟩,⟨(R u29 Z1025 29),(R u34 Z2126 34),Z3081,Z3969⟩⟩,⟨⟨Z336,(R u18 Z1293 18),Z2358,Z3434⟩,⟨Z616,(R u29 Z1508 29),(R Z2619 u55 55),Z3697⟩,⟨Z816,(R u34 Z1922 34),(R u127 Z2852 127),Z3882⟩,⟨(R u18 Z1094 18),Z2191,(R (R Z3122 u123 123) u128 128),(R u97 Z4066 97)⟩⟩,⟨⟨Z388,Z1337,(R u63 Z2399 63),Z3498⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R Z1549 u93 93),Z2680,Z3759⟩,⟨(R u82 Z907 82),(R (R Z2010 u99 99) u101 101),Z2904,Z3913⟩,⟨(R (R Z1151 u31 31) u55 55),Z2232,Z3222,(R u97 Z4096 97)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4105,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1161,Z2240,(R Z3229 u128 128)⟩,⟨Z403,(R (R (R u91 Z1389 91) u95 95) u123 123),(R u127 Z2416 127),Z3536⟩,⟨(R Z692 u16 16),(R Z1628 u31 31),(R (R Z2697 u100 100) u114 114),Z3764⟩,⟨Z936,Z2018,(R Z2911 u128 128),Z3919⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4129,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1192,(R Z2297 u61 61),(R u63 Z3272 63)⟩,⟨(R Z483 u2 2),(R u91 Z1425 91),(R Z2461 u16 16),Z3596⟩,⟨(R (R Z747 u16 16) u31 31),Z1751,Z2753,Z3817⟩,⟨(R u82 Z998 82),(R (R Z2059 u100 100) u102 102),(R (R Z3017 u106 106) u114 114),Z3950⟩⟩,⟨⟨⟨Z307,Z4164,Z307,Z307⟩,Z1223,Z2338,Z3341⟩,⟨Z585,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u57 57),Z3651⟩,⟨Z805,Z1866,(R (R Z2804 u102 102) u114 114),Z3860⟩,⟨Z1053,(R u34 Z2137 34),Z3093,Z3976⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u18 Z1308 18),(R (R Z2377 u102 102) u106 106),Z3460⟩,⟨Z625,Z1515,(R (R Z2645 u99 99) u123 123),Z3719⟩,⟨Z821,Z1965,(R Z2881 u55 55),Z3895⟩,⟨(R u82 Z1108 82),(R (R (R Z2217 u99 99) u105 105) u123 123),(R u127 (R u121 Z3162 121) 127),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4112,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1179 u95 95),Z2255,(R u63 (R (R (R Z3247 u31 31) u55 55) u61 61) 63)⟩,⟨(R u1 Z414 1),Z1394,(R u127 Z2424 127),Z3543⟩,⟨Z700,Z1643,Z2710,Z3787⟩,⟨Z950,Z2025,(R (R u121 (R Z2961 u105 105) 121) u123 123),Z3929⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4136,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1202,Z2312,Z3318⟩,⟨Z512,(R u91 Z1429 91),Z2466,Z3616⟩,⟨Z751,Z1765,Z2762,Z3828⟩,⟨(R u82 Z1008 82),Z2068,(R (R Z3042 u27 27) u57 57),Z3956⟩⟩,⟨⟨Z314,Z1227,Z2343,Z3375⟩,⟨Z592,Z1500,Z2602,Z3670⟩,⟨Z809,(R Z1874 u33 33),(R u127 Z2840 127),Z3873⟩,⟨Z1076,Z2174,Z3111,Z4019⟩⟩,⟨⟨Z363,(R u82 Z1323 82),(R u63 Z2385 63),Z3465⟩,⟨(R u29 Z632 29),Z1540,Z2654,Z3738⟩,⟨Z827,(R Z1984 u55 55),Z2889,Z3903⟩,⟨(R u82 Z1115 82),(R (R (R Z2222 u99 99) u105 105) u123 123),(R Z3198 u61 61),Z4078⟩⟩⟩,⟨⟨⟨⟨Z158,Z4118,Z158,Z158⟩,Z1184,(R (R Z2270 u100 100) u106 106),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128)⟩,⟨(R u1 Z421 1),Z1411,Z2430,Z3559⟩,⟨Z719,(R Z1653 u95 95),(R (R Z2724 u55 55) u61 61),Z3801⟩,⟨Z970,Z2029,Z2977,Z3935⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4153,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1212,(R (R Z2327 u101 101) u105 105),Z3325⟩,⟨Z525,Z1436,Z2474,Z3620⟩,⟨Z761,(R u34 Z1802 34),(R Z2778 u50 50),Z3832⟩,⟨(R u82 Z1012 82),(R u34 Z2119 34),Z3075,Z3963⟩⟩,⟨⟨Z320,(R (R (R Z1259 u17 17) u27 27) u57 57),Z2350,Z3399⟩,⟨Z612,(R u29 Z1504 29),Z2614,Z3686⟩,⟨Z813,(R u34 Z1916 34),(R u127 Z2847 127),Z3879⟩,⟨(R u18 Z1087 18),Z2184,(R (R Z3119 u123 123) u128 128),Z4030⟩⟩,⟨⟨(R Z378 u16 16),(R u82 Z1331 82),(R u63 Z2394 63),Z3491⟩,⟨(R u29 Z638 29),Z1546,Z2665,Z3747⟩,⟨(R u18 Z894 18),(R (R Z2007 u99 99) u101 101),Z2897,Z3908⟩,⟨Z1129,Z2228,Z3210,(R u97 Z4086 97)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4123,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,Z1188,Z2276,(R u63 Z3268 63)⟩,⟨Z459,(R Z1418 u27 27),(R Z2457 u16 16),Z3589⟩,⟨Z723,(R (R Z1657 u95 95) u128 128),(R Z2748 u113 113),Z3810⟩,⟨(R u18 Z981 18),Z2045,(R u121 Z2992 121),Z3940⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z4158,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,Z1216,Z2331,Z3333⟩,⟨(R u91 Z557 91),Z1440,(R Z2485 u128 128),Z3639⟩,⟨(R Z774 u95 95),(R u34 Z1814 34),Z2788,Z3854⟩,⟨(R u29 Z1037 29),(R u34 Z2128 34),Z3086,Z3970⟩⟩,⟨⟨Z346,(R u18 Z1297 18),Z2359,Z3451⟩,⟨Z617,(R u29 Z1509 29),Z2627,Z3703⟩,⟨Z817,(R u34 Z1923 34),Z2855,Z3883⟩,⟨(R u18 Z1095 18),Z2193,(R u127 (R u121 Z3151 121) 127),Z4067⟩⟩,⟨⟨Z399,(R u91 Z1369 91),(R u63 Z2401 63),Z3500⟩,⟨(R (R (R Z670 u69 69) u73 73) u93 93),(R Z1550 u93 93),Z2682,Z3760⟩,⟨(R u82 Z910 82),Z2011,(R Z2906 u128 128),Z3914⟩,⟨(R (R Z1153 u31 31) u55 55),Z2233,(R Z3224 u128 128),(R u97 Z4100 97)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4108,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1162,Z2241,(R u63 Z3233 63)⟩,⟨Z404,(R (R (R u91 Z1390 91) u95 95) u123 123),(R u127 Z2418 127),Z3538⟩,⟨(R Z693 u16 16),(R (R Z1629 u16 16) u31 31),(R (R Z2699 u100 100) u114 114),Z3765⟩,⟨(R (R Z938 u17 17) u27 27),Z2019,(R u121 Z2945 121),Z3925⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4131,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1197,(R Z2299 u61 61),(R u63 Z3273 63)⟩,⟨Z497,(R u91 Z1426 91),Z2462,Z3613⟩,⟨(R (R Z748 u16 16) u31 31),Z1754,Z2755,Z3823⟩,⟨(R u82 Z999 82),(R (R Z2060 u100 100) u102 102),(R u63 Z3023 63),Z3951⟩⟩,⟨⟨⟨Z308,Z4167,Z308,Z308⟩,Z1224,Z2339,Z3363⟩,⟨(R Z587 u16 16),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2594,Z3661⟩,⟨Z806,Z1867,(R (R Z2805 u102 102) u114 114),Z3861⟩,⟨(R (R (R Z1070 u69 69) u81 81) u93 93),Z2170,Z3094,Z3977⟩⟩,⟨⟨Z353,(R u82 Z1316 82),(R (R Z2380 u102 102) u106 106),Z3462⟩,⟨(R u29 Z628 29),Z1516,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3722⟩,⟨Z822,(R Z1979 u55 55),(R Z2882 u55 55),Z3896⟩,⟨(R u82 Z1109 82),(R (R Z2219 u105 105) u123 123),(R u127 Z3164 127),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4113,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1180 u95 95),Z2256,(R u127 Z3254 127)⟩,⟨(R u1 Z415 1),Z1406,(R u127 Z2425 127),Z3547⟩,⟨Z703,Z1644,Z2719,Z3789⟩,⟨(R u91 Z952 91),Z2026,(R (R u121 (R (R Z2962 u105 105) u113 113) 121) u123 123),Z3930⟩⟩,⟨⟨⟨Z218,Z4137,Z218,Z218⟩,Z1203,(R (R Z2323 u101 101) u105 105),Z3319⟩,⟨Z513,(R u91 Z1430 91),Z2468,Z3617⟩,⟨Z755,(R Z1769 u33 33),Z2767,Z3829⟩,⟨(R u82 Z1009 82),Z2077,Z3071,Z3957⟩⟩,⟨⟨Z315,Z1228,Z2344,Z3378⟩,⟨Z596,(R u29 Z1501 29),Z2603,Z3680⟩,⟨Z810,(R Z1877 u33 33),(R u127 Z2841 127),Z3874⟩,⟨(R u18 Z1077 18),Z2178,Z3112,(R u97 Z4021 97)⟩⟩,⟨⟨Z366,(R u82 Z1325 82),(R u63 Z2388 63),Z3467⟩,⟨Z633,Z1541,Z2655,Z3739⟩,⟨Z828,Z1993,Z2891,(R u97 Z3905 97)⟩,⟨(R u82 Z1119 82),Z2223,(R Z3199 u61 61),(R u97 Z4080 97)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4119,Z159,Z159⟩,Z1185,(R (R Z2271 u100 100) u106 106),(R u63 Z3265 63)⟩,⟨(R u1 Z423 1),Z1412,Z2435,Z3560⟩,⟨Z720,(R (R Z1654 u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3803⟩,⟨(R u18 Z971 18),Z2030,Z2978,Z3936⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4154,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1213,(R (R Z2328 u101 101) u105 105),Z3327⟩,⟨Z530,Z1437,Z2479,Z3632⟩,⟨Z768,(R u34 Z1810 34),(R Z2779 u50 50),Z3848⟩,⟨Z1021,(R u34 Z2122 34),Z3079,Z3966⟩⟩,⟨⟨Z334,(R u121 (R u91 Z1265 91) 121),Z2354,Z3415⟩,⟨Z613,(R u29 Z1506 29),(R Z2615 u55 55),Z3688⟩,⟨Z814,(R u34 Z1917 34),(R u127 Z2849 127),Z3880⟩,⟨(R u18 Z1089 18),Z2186,(R (R Z3120 u123 123) u128 128),Z4032⟩⟩,⟨⟨Z385,(R u82 Z1332 82),(R u63 Z2396 63),Z3495⟩,⟨Z648,(R Z1547 u93 93),(R Z2671 u50 50),Z3756⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2008 u101 101),Z2898,Z3909⟩,⟨Z1132,Z2229,Z3220,(R u97 Z4092 97)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4124,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,Z1189,Z2283,(R u63 Z3269 63)⟩,⟨Z460,(R u91 Z1421 91),(R Z2458 u16 16),Z3591⟩,⟨Z724,(R u34 Z1719 34),(R (R Z2749 u101 101) u113 113),Z3813⟩,⟨(R u18 Z984 18),Z2046,(R u121 Z2995 121),Z3946⟩⟩,⟨⟨⟨Z300,Z4160,Z300,Z300⟩,Z1217,Z2332,Z3335⟩,⟨(R (R Z560 u67 67) u73 73),Z1446,(R Z2486 u128 128),Z3641⟩,⟨(R Z775 u95 95),Z1854,Z2794,Z3855⟩,⟨(R u29 Z1038 29),(R u34 Z2131 34),Z3087,Z3971⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u18 Z1299 18),Z2365,Z3452⟩,⟨Z618,(R u29 Z1510 29),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3704⟩,⟨Z818,(R u34 Z1924 34),Z2859,Z3884⟩,⟨Z1100,Z2195,(R u127 Z3152 127),Z4068⟩⟩,⟨⟨Z400,(R u91 Z1370 91),(R u63 Z2402 63),Z3505⟩,⟨Z671,(R Z1551 u93 93),Z2691,Z3761⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2013,(R Z2907 u128 128),Z3916⟩,⟨(R (R Z1154 u31 31) u55 55),Z2235,(R Z3225 u128 128),(R u97 Z4102 97)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4109,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1176 u95 95),Z2242,(R u63 Z3235 63)⟩,⟨Z405,(R (R (R u91 Z1392 91) u95 95) u123 123),(R u127 Z2420 127),Z3540⟩,⟨(R Z694 u16 16),(R (R Z1630 u16 16) u31 31),Z2700,Z3773⟩,⟨(R (R Z941 u17 17) u27 27),Z2020,(R (R u121 (R (R Z2959 u105 105) u113 113) 121) u123 123),(R u97 Z3927 97)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4132,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1198,(R Z2300 u61 61),(R u63 Z3274 63)⟩,⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R u91 Z1427 91),Z2463,Z3614⟩,⟨(R (R Z749 u16 16) u31 31),Z1763,Z2756,Z3826⟩,⟨(R u82 Z1000 82),(R (R Z2063 u100 100) u102 102),(R u63 Z3024 63),Z3952⟩⟩,⟨⟨Z309,Z1225,Z2341,Z3366⟩,⟨(R Z588 u16 16),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2597,Z3665⟩,⟨Z807,Z1868,(R u127 Z2834 127),Z3866⟩,⟨(R (R (R Z1074 u69 69) u81 81) u93 93),Z2172,Z3096,Z3979⟩⟩,⟨⟨Z356,(R u82 Z1319 82),(R (R Z2381 u102 102) u106 106),Z3463⟩,⟨(R u29 Z630 29),Z1538,Z2647,Z3733⟩,⟨Z823,(R Z1982 u55 55),(R Z2883 u55 55),Z3897⟩,⟨(R u82 Z1113 82),(R (R (R Z2220 u99 99) u105 105) u123 123),Z3177,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1181 u95 95),Z2259,(R u127 Z3255 127)⟩,⟨(R u1 Z417 1),Z1407,(R u127 Z2427 127),Z3550⟩,⟨Z713,Z1646,(R (R Z2721 u55 55) u61 61),Z3793⟩,⟨(R u91 Z961 91),Z2027,(R (R u121 (R (R Z2964 u105 105) u113 113) 121) u123 123),Z3931⟩⟩,⟨⟨⟨Z249,Z4139,Z249,Z249⟩,Z1210,(R (R Z2324 u101 101) u105 105),Z3321⟩,⟨Z517,Z1432,Z2470,Z3618⟩,⟨Z757,(R Z1770 u33 33),Z2768,Z3830⟩,⟨(R u82 Z1010 82),(R (R Z2088 u33 33) u57 57),Z3073,Z3959⟩⟩,⟨⟨Z317,Z1231,Z2345,Z3395⟩,⟨Z598,(R u29 Z1502 29),Z2604,Z3683⟩,⟨Z811,(R u34 Z1906 34),(R u127 Z2843 127),Z3875⟩,⟨(R u18 Z1081 18),Z2179,Z3113,Z4023⟩⟩,⟨⟨(R Z375 u16 16),(R u82 Z1328 82),(R u63 Z2390 63),Z3488⟩,⟨(R u29 Z634 29),Z1542,Z2656,Z3741⟩,⟨(R u18 Z890 18),(R (R Z2005 u99 99) u101 101),Z2892,Z3906⟩,⟨(R u82 Z1120 82),Z2224,(R Z3200 u61 61),(R u97 Z4082 97)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4120,Z184,Z184⟩,Z1186,(R (R Z2273 u100 100) u106 106),(R u63 Z3266 63)⟩,⟨(R u1 Z424 1),Z1413,Z2446,Z3561⟩,⟨Z721,(R (R Z1655 u95 95) u128 128),Z2730,Z3806⟩,⟨(R u18 Z972 18),Z2031,(R (R Z2989 u50 50) u57 57),Z3938⟩⟩,⟨⟨⟨Z287,Z4156,Z287,Z287⟩,Z1214,Z2329,Z3328⟩,⟨(R u91 Z544 91),Z1438,(R Z2482 u128 128),Z3635⟩,⟨(R Z771 u95 95),(R u34 Z1811 34),Z2781,Z3849⟩,⟨Z1023,(R u34 Z2125 34),Z3080,(R u97 Z3968 97)⟩⟩,⟨⟨Z335,(R u18 Z1290 18),Z2355,Z3432⟩,⟨Z615,(R u29 Z1507 29),(R Z2616 u55 55),Z3691⟩,⟨Z815,(R u34 Z1918 34),(R u127 Z2850 127),Z3881⟩,⟨(R u18 Z1093 18),Z2190,(R Z3121 u123 123),Z4033⟩⟩,⟨⟨Z387,(R u82 Z1334 82),(R u63 Z2398 63),Z3496⟩,⟨(R (R (R Z665 u69 69) u73 73) u93 93),(R Z1548 u93 93),Z2678,Z3758⟩,⟨(R u82 Z906 82),(R Z2009 u99 99),Z2901,Z3912⟩,⟨Z1141,Z2230,Z3221,(R u97 Z4094 97)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4127,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1190,Z2285,(R u63 Z3270 63)⟩,⟨Z471,(R u91 Z1423 91),(R Z2459 u16 16),Z3594⟩,⟨Z735,(R u34 Z1723 34),(R Z2750 u101 101),Z3814⟩,⟨(R u18 Z985 18),Z2047,(R u121 Z2998 121),(R u97 Z3948 97)⟩⟩,⟨⟨⟨Z304,Z4161,Z304,Z304⟩,Z1218,Z2333,Z3337⟩,⟨Z565,(R u29 Z1455 29),(R Z2487 u128 128),Z3642⟩,⟨(R Z776 u95 95),Z1855,(R Z2801 u114 114),Z3856⟩,⟨Z1039,(R u34 Z2132 34),Z3091,Z3972⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u18 Z1303 18),Z2371,Z3456⟩,⟨(R u29 Z621 29),Z1512,(R (R Z2642 u113 113) u123 123),Z3706⟩,⟨Z819,Z1958,Z2875,Z3885⟩,⟨(R u82 Z1103 82),Z2196,(R u127 Z3153 127),Z4069⟩⟩,⟨⟨Z401,(R u91 Z1375 91),(R u127 Z2411 127),Z3506⟩,⟨Z679,Z1606,(R (R Z2694 u100 100) u114 114),Z3762⟩,⟨Z917,Z2015,(R Z2909 u128 128),Z3917⟩,⟨(R (R Z1155 u31 31) u55 55),Z2236,(R Z3226 u128 128),Z4103⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
