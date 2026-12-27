import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1908857 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1335397) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1080961229026328744) (lf 14430134471) (lf 1153060609204125884)) (node (node (lf 7674638256168252833928) (lf 16644595832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1414164371814629402) (lf 6376087583) (lf 3359023)) (node (lf 121506572230805) (lf 113812943986823) (lf 131407546245347) (lf 3424615)) (node (lf 7046897705) (lf 1071971074416656582) (lf 1666395641519816754) (lf 138548129792016))) (node (node (node (lf 1368199) (lf 128654538260526) (lf 1368199) (lf 1368199)) (lf 133602945163411) (lf 136903762026649) (lf 8658034785)) (node (node (lf 14429659283) (lf 128657222615126) (lf 14429659283) (lf 14429659283)) (lf 139100906021021) (lf 827491) (lf 3473723)) (node (lf 88521357631641) (lf 15638077641) (lf 68726792233005) (lf 3285391)) (node (lf 32438747488267) (lf 114912858284177) (lf 66528305913909) (lf 138548666662936))) (node (node (node (lf 24740957921293) (lf 133053121708086) (lf 24740957921293) (lf 24740957921293)) (lf 1499191) (lf 990912328639266970) (lf 3350935)) (node (node (lf 1253401) (lf 15435874400) (lf 1253401) (lf 1253401)) (lf 175930450886712) (lf 127008828350631) (lf 3342663)) (node (lf 434217) (lf 1053955576194228418) (lf 16175194287) (lf 3375481)) (node (lf 12684992683) (lf 133605092925651) (lf 66528305946681) (lf 10940039198))) (node (node (node (lf 113810124972175) (lf 138550948364346) (lf 113810124972175) (lf 113810124972175)) (lf 8120639541) (lf 139103053766861) (lf 3522845)) (node (node (lf 50031738707979) (lf 133056342933606) (lf 50031738707979) (lf 50031738707979)) (lf 1679561) (lf 136904835915977) (lf 3359067)) (node (lf 56628003266567) (lf 14832738445) (lf 132507192074417) (lf 3441023)) (node (lf 96218744414351) (lf 7852499029) (lf 1121530463204868280) (lf 136350046027806)))) (node (node (node (node (lf 1335443) (lf 16241680498) (lf 1335443) (lf 1335443)) (lf 63225610018867) (lf 66526963769431) (lf 1056863)) (node (node (lf 5570256915) (lf 13825212494) (lf 5570256915) (lf 5570256915)) (lf 103916399648923) (lf 53332690051161) (lf 3506479)) (node (lf 121508719730837) (lf 127007486173319) (lf 131407411962027) (lf 3178857)) (node (lf 15637749927) (lf 1071970524325265550) (lf 134706483716275) (lf 100065759117336))) (node (node (node (lf 40133852274697) (lf 102266795671606) (lf 40133852274697) (lf 40133852274697)) (lf 8929061900174174208146) (lf 1117012018828214424) (lf 1056865)) (node (node (lf 12282175623) (lf 138552827412566) (lf 12282175623) (lf 12282175623)) (lf 1135011022027194524) (lf 1876195) (lf 3375425)) (node (lf 88521290514584) (lf 8560262142083443769480) (lf 139104127639757) (lf 3457393)) (node (lf 90067113590792198824411146) (lf 941365585509941392) (lf 139104933028083) (lf 100066027552796))) (node (node (node (lf 43431850270727) (lf 13087752250) (lf 43431850270727) (lf 43431850270727)) (lf 1396149973036711974) (lf 120410617757850) (lf 3514795)) (node (node (lf 12416458905) (lf 16643981408) (lf 12416458905) (lf 12416458905)) (lf 581699) (lf 1071984270166769830) (lf 3408207)) (node (lf 1482915) (lf 6241755211) (lf 16040911055) (lf 3539321)) (node (lf 15906349229) (lf 120410953375891) (lf 13872528070710125068344) (lf 10603749406))) (node (node (node (lf 113811198697607) (lf 14630469699) (lf 113811198697607) (lf 113811198697607)) (lf 66524279021593) (lf 139103053652125) (lf 3473695)) (node (node (lf 120407194837147) (lf 136355146301546) (lf 120407194837147) (lf 120407194837147)) (lf 1876173) (lf 136905372803241) (lf 3490139)) (node (lf 127005338443943) (lf 12322848423588720623686) (lf 141303419314385) (lf 10939924496)) (node (lf 1071953480082866342) (lf 14832836821) (lf 14020102025498824900700) (lf 12215148598)))) (node (node (node (node (lf 4764803079) (lf 102266258800686) (lf 4764803079) (lf 4764803079)) (lf 63225610002451) (lf 66526963769429) (lf 2105583)) (node (node (lf 1728659) (lf 131955220676686) (lf 1728659) (lf 1728659)) (lf 103366643826858) (lf 12987084341976450662480) (lf 3359031)) (node (lf 1288081174635470874) (lf 1646665) (lf 1071986469458493610) (lf 3359083)) (node (lf 12416524425) (lf 62128917192783) (lf 134156727894194) (lf 117657945423896))) (node (node (node (lf 900812294652502150) (lf 117659958689846) (lf 900812294652502150) (lf 900812294652502150)) (lf 7852171285) (lf 12765570287955625000986) (lf 141304157634800)) (node (node (lf 14429708435) (lf 126458467762266) (lf 14429708435) (lf 14429708435)) (lf 516127) (lf 1892455) (lf 3506497)) (node (lf 319523) (lf 58829979639883) (lf 132507057627309) (lf 3359091)) (node (lf 129205167055019) (lf 63228026200147) (lf 139104664576181) (lf 117658213859356))) (node (node (node (lf 43433863536651) (lf 12483035194) (lf 43433863536651) (lf 43433863536651)) (lf 12282388647) (lf 68725987057755) (lf 3211535)) (node (node (lf 1269787) (lf 16107044965) (lf 1269787) (lf 1269787)) (lf 1630403) (lf 62129454243913) (lf 3539279)) (node (lf 1482925) (lf 7315496973) (lf 1974385) (lf 3391869)) (node (lf 1360121175480811558) (lf 8043744303020015894674) (lf 136905641238745) (lf 119857371365406))) (node (node (node (lf 1187857) (lf 1597541) (lf 1187857) (lf 1187857)) (lf 136901614297257) (lf 1135028616763637916) (lf 3195173)) (node (node (lf 102815008776339) (lf 138554572243056) (lf 102815008776339) (lf 102815008776339)) (lf 47834058006599) (lf 9150666052578913616040) (lf 3408225)) (node (lf 127005875364007) (lf 114912858300615) (lf 9445818464107210014896) (lf 113259361976336)) (node (lf 97318524526737) (lf 52232775721043) (lf 141304224719069) (lf 1597603)))) (node (node (node (node (lf 1122439) (lf 119858445107246) (lf 1122439) (lf 1122439)) (lf 102816485367955) (lf 119311441764505) (lf 8658067569)) (node (node (lf 15944596496403) (lf 14362083414) (lf 15944596496403) (lf 15944596496403)) (lf 103916399665309) (lf 133606435250403) (lf 3506487)) (node (lf 88521357615247) (lf 14027399367) (lf 68727060930667) (lf 3506539)) (node (lf 1400875) (lf 62128917192721) (lf 68727597867123) (lf 128653061865496))) (node (node (node (lf 5033385995) (lf 15369420854) (lf 5033385995) (lf 5033385995)) (lf 12685090997) (lf 121510733439131) (lf 3227907)) (node (node (lf 14429905055) (lf 136354072559706) (lf 14429905055) (lf 14429905055)) (lf 4228309023) (lf 1612345298024710182) (lf 3195205)) (node (lf 1368227) (lf 120410416455883) (lf 9298240007367613317292) (lf 3506547)) (node (lf 1417261) (lf 63228026183699) (lf 9298262528114529304756) (lf 131951865233436))) (node (node (node (lf 87420906365063) (lf 128655343566906) (lf 87420906365063) (lf 87420906365063)) (lf 3825655833) (lf 53332555767837) (lf 3424537)) (node (node (lf 50031738724379) (lf 16912449637) (lf 50031738724379) (lf 50031738724379)) (lf 11953940565911115726914) (lf 108807751488355205353373736) (lf 3424599)) (node (lf 1368103) (lf 15906480331) (lf 1657395039200673872) (lf 3539325)) (node (lf 97318524510351) (lf 5973385299) (lf 141303956185273) (lf 126454441230366))) (node (node (node (lf 114910844690577) (lf 15705071722) (lf 114910844690577) (lf 114910844690577)) (lf 833265998702641304) (lf 6510338127) (lf 3326245)) (node (lf 981871590655615122) (lf 56630151012359) (lf 1630362445917470794) (lf 3514795)) (node (lf 8486322021408760414342) (lf 131405666967695) (lf 9445818463007429755056) (lf 9664503824)) (node (lf 132503030849681) (lf 1540282755513507910) (lf 139104664395965) (lf 14630469667))))) (node (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 1080961228892078224) (lf 118761685926086) (lf 1153060608667254972)) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (lf 1414164371814563866) (lf 6376054863) (lf 3408175)) (node (lf 121506572230797) (lf 127008023060679) (lf 131407546245323) (lf 3457383)) (node (lf 7046766601) (lf 936862535504150670) (lf 1666395641519685682) (lf 86871619387416))) (node (node (node (lf 1630343) (lf 131953073193006) (lf 1630343) (lf 1630343)) (lf 133603213598867) (lf 136903761928345) (lf 1056889)) (node (node (lf 10671562887) (lf 131955757547606) (lf 10671562887) (lf 10671562887)) (lf 139100905971869) (lf 860261) (lf 3506491)) (node (lf 88521357631633) (lf 15638143177) (lf 110016824881924623227781164) (lf 3375473)) (node (lf 58827831894059) (lf 132505178595473) (lf 112434528969722038816768052) (lf 86871887822876))) (node (node (node (lf 1171471) (lf 136351656640566) (lf 1171471) (lf 1171471)) (lf 11437260579666835947558) (lf 120960977617050) (lf 3416479)) (node (node (lf 1261056275853246472) (lf 15704342624) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 21475885118) (lf 1071984270166999238) (lf 3162443)) (node (lf 10773348927599370633250) (lf 1053962173263995074) (lf 16040943847) (lf 3408249)) (node (lf 15906218155) (lf 133605361361107) (lf 66527500640313) (lf 95668115193886))) (node (node (node (lf 113811198713999) (lf 13826023502) (lf 113811198713999) (lf 113811198713999)) (lf 3825541145) (lf 121510733389981) (lf 3359007)) (node (node (lf 85231410240267290920763402) (lf 136354877866086) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1745097) (lf 136904835915945) (lf 3391835)) (node (lf 88858040197222780681601030) (lf 1695823) (lf 132507191877809) (lf 3506559)) (node (lf 131403384971431) (lf 14564368595) (lf 1153058409375531192) (lf 138549069316126)))) (node (node (node (node (lf 1597587) (lf 16644333688) (lf 1597587) (lf 1597587)) (lf 63225878454323) (lf 53332287348761) (lf 1056831)) (node (node (lf 5570453523) (lf 15369617486) (lf 5570453523) (lf 5570453523)) (lf 103916399583387) (lf 106390194929471084095537232) (lf 3522863)) (node (lf 121508719730829) (lf 127008023044231) (lf 129207851638955) (lf 3211625)) (node (lf 12416589993) (lf 1712209) (lf 134706483585203) (lf 102264782405656))) (node (node (node (lf 9740205152083120300038) (lf 12214362166) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1482805) (lf 1794139) (lf 17249050873)) (node (node (lf 14429659271) (lf 14630518874) (lf 14429659271) (lf 14429659271)) (lf 516155) (lf 1908965) (lf 3408193)) (node (lf 88521290481808) (lf 1663051) (lf 139104127639725) (lf 3482023)) (node (lf 90068884532266470469812234) (lf 1080978823225868432) (lf 136905641320661) (lf 102265050841116))) (node (node (node (lf 25840603766799) (lf 113262180548666) (lf 25840603766799) (lf 25840603766799)) (lf 101717107957927) (lf 1810525) (lf 3547567)) (node (node (lf 14563942553) (lf 16912449632) (lf 14563942553) (lf 14563942553)) (lf 614467) (lf 1071983720075411622) (lf 3440975)) (node (lf 1417385) (lf 6241787981) (lf 16040911023) (lf 3187075)) (node (lf 15906218125) (lf 133605092909203) (lf 13872528070709319761976) (lf 13087522846))) (node (node (node (lf 113811198828687) (lf 14631329882) (lf 113811198828687) (lf 113811198828687)) (lf 101717107974297) (lf 1135028616763703500) (lf 3490079)) (node (node (lf 102814874558611) (lf 138554169589866) (lf 102814874558611) (lf 102814874558611)) (lf 1876181) (lf 136904835670185) (lf 3539291)) (node (lf 127005875314855) (lf 12322848423588720623630) (lf 132506789224625) (lf 100065222246416)) (node (lf 1071953480082866318) (lf 16443449557) (lf 1711438235534524524) (lf 12482723875)))) (node (node (node (node (lf 2617368583) (lf 13087653934) (lf 2617368583) (lf 2617368583)) (lf 63225878437907) (lf 66526963769417) (lf 2097390)) (node (node (lf 12013756563) (lf 136353267253326) (lf 12013756563) (lf 12013756563)) (lf 103366643826842) (lf 12987084341976316444752) (lf 3408183)) (node (lf 10551960982613777399822) (lf 5436416071) (lf 1062978719843958954) (lf 3391851)) (node (lf 15637881001) (lf 53331750412305) (lf 134156727763122) (lf 119856968712216))) (node (node (node (lf 5033271307) (lf 119858981978166) (lf 5033271307) (lf 5033271307)) (lf 12416622771) (lf 12765570287955624935450) (lf 3162371)) (node (node (lf 14429905043) (lf 128657491050586) (lf 14429905043) (lf 14429905043)) (lf 4228341807) (lf 57731273482279) (lf 3522881)) (node (lf 352291) (lf 50033081278475) (lf 139104127393965) (lf 3391859)) (node (lf 837765199746654370) (lf 63228026216531) (lf 139104933028053) (lf 119857237147676))) (node (node (node (lf 43433863536647) (lf 12483076154) (lf 43433863536647) (lf 43433863536647)) (lf 101167352135846) (lf 53332555816989) (lf 3522833)) (node (node (lf 32437673631771) (lf 16108003440) (lf 32437673631771) (lf 32437673631771)) (lf 1663171) (lf 66528037642313) (lf 3162451)) (node (lf 1876141) (lf 100344827939109294114947084) (lf 13577380161132188991568) (lf 3416479)) (node (lf 1360121175480811534) (lf 8929188018558074372242) (lf 136905641238713) (lf 10603986974))) (node (node (node (lf 1225023080250851340) (lf 1876163) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 136901614297241) (lf 1135028616360984732) (lf 3227941)) (node (node (lf 120407194820755) (lf 136355683172466) (lf 120407194820755) (lf 120407194820755)) (lf 56630151028807) (lf 1925227) (lf 3440993)) (node (lf 127005338427527) (lf 131405666967755) (lf 8892402629997261095088) (lf 117657408552976)) (node (lf 132503030849709) (lf 12617996333166656897094) (lf 141304224653533) (lf 13825761358)))) (node (node (node (node (lf 1171591) (lf 11677728814) (lf 1171591) (lf 1171591)) (lf 133603213615283) (lf 136903762043081) (lf 8658067553)) (node (node (lf 10182981059645553156114) (lf 14362124374) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 139100906021045) (lf 8634112179769926238370) (lf 3522871)) (node (lf 10805829775) (lf 14564270279) (lf 62129722712109) (lf 3539307)) (node (lf 32438747504683) (lf 132505178595533) (lf 66528306159669) (lf 131951596797976))) (node (node (node (lf 5033517067) (lf 126456051843126) (lf 5033517067) (lf 5033517067)) (lf 16443187381) (lf 121510733373595) (lf 3260675)) (node (node (lf 14429905031) (lf 138553095848026) (lf 14429905031) (lf 14429905031)) (lf 4228243487) (lf 131407277777123) (lf 3260741)) (node (lf 1400995) (lf 129207314784459) (lf 16175194347) (lf 3539315)) (node (lf 7315234859) (lf 102158438002440724053245970) (lf 9298276040562678857908) (lf 136349911810076))) (node (node (node (lf 96216999387271) (lf 131953878499386) (lf 96216999387271) (lf 96216999387271)) (lf 8120639543) (lf 68725987057693) (lf 3522841)) (node (node (lf 50029859659795) (lf 16913309820) (lf 50029859659795) (lf 50029859659795)) (lf 1646787) (lf 136905372803303) (lf 3473751)) (node (lf 30239724216359) (lf 14832771277) (lf 132507192107241) (lf 3359103)) (node (lf 131403519221931) (lf 7852433491) (lf 1153058410180968664) (lf 128653464518686))) (node (node (node (lf 7674566190327676371080) (lf 16107724912) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1116994424494424216) (lf 6510338079) (lf 3211559)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 1630362445917470762) (lf 3539297)) (node (lf 1384489) (lf 131405532717255) (lf 1990771) (lf 128652524994576)) (node (lf 132503030833297) (lf 1540282755446358086) (lf 139104127525053) (lf 14631067738))))) (node (node (node (node (node (lf 1335431) (lf 15704809578) (lf 1335431) (lf 1335431)) (lf 1466419) (lf 1777753) (lf 1139544861982818492)) (node (node (lf 5570207763) (lf 117661569302606) (lf 5570207763) (lf 5570207763)) (lf 11584834533905444192282) (lf 6376054815) (lf 3440943)) (node (lf 121508719730843) (lf 127008023109831) (lf 131407546245291) (lf 3506535)) (node (lf 11879653543) (lf 1071971074416656526) (lf 1666395090623021106) (lf 10939990040))) (node (node (node (lf 13356032135) (lf 133052584837166) (lf 13356032135) (lf 13356032135)) (lf 6863008549520194945170) (lf 1117012018962530504) (lf 8657969249)) (node (node (lf 12282224793) (lf 133055269191766) (lf 12282224793) (lf 12282224793)) (lf 139100905906333) (lf 893029) (lf 3522875)) (node (lf 88521357598865) (lf 14564270217) (lf 139104396091627) (lf 3408241)) (node (lf 58827026554891) (lf 132505178579089) (lf 112434676543674628493180980) (lf 10940022812))) (node (node (node (lf 25839664226315) (lf 138550679928886) (lf 25839664226315) (lf 25839664226315)) (lf 1396149973103861810) (lf 120960977551514) (lf 3449251)) (node (node (lf 1261056277933662228) (lf 16107044960) (lf 1261056277933662228) (lf 1261056277933662228)) (lf 175930450886712) (lf 1071984270166999206) (lf 3391821)) (node (lf 1384611) (lf 1053962173398212802) (lf 16040943823) (lf 3424633)) (node (lf 12685025453) (lf 120410819158163) (lf 13872528070710125199448) (lf 100066161770526))) (node (node (node (lf 96217938911367) (lf 14362001475) (lf 96217938911367) (lf 96217938911367)) (lf 8120639529) (lf 139103053766813) (lf 3408159)) (node (node (lf 85232590831888008332066826) (lf 138553901154406) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1876169) (lf 128108608430249) (lf 3440987)) (node (lf 100617059377319) (lf 44535523139599) (lf 132507057856721) (lf 3539327)) (node (lf 131403384971407) (lf 14832804051) (lf 9445854496202495295672) (lf 11678277678)))) (node (node (node (node (lf 106663500726406) (lf 16912769148) (lf 106663500726406) (lf 106663500726406)) (lf 32439284424723) (lf 66526426882121) (lf 778303)) (node (node (lf 1269907) (lf 126457662455886) (lf 1269907) (lf 1269907)) (lf 102816351084699) (lf 12987084341976450695256) (lf 3162419)) (node (lf 1302559) (lf 7896134315035445444742) (lf 1071986469458690250) (lf 3309929)) (node (lf 11879653513) (lf 53331750412365) (lf 133605898215603) (lf 13087473688))) (node (node (node (lf 110510650499207) (lf 13087719478) (lf 110510650499207) (lf 110510650499207)) (lf 7852171315) (lf 51133398278171) (lf 17249050865)) (node (node (lf 14429905049) (lf 14630559834) (lf 14429905049) (lf 14429905049)) (lf 516151) (lf 1941733) (lf 3440961)) (node (lf 88521156264080) (lf 50033081294923) (lf 139104396091597) (lf 3506545)) (node (lf 102816082665643) (lf 1728595) (lf 136905641320629) (lf 13087506460))) (node (node (node (lf 43432789811215) (lf 117660227125306) (lf 43432789811215) (lf 43432789811215)) (lf 12416639155) (lf 53332555817045) (lf 3383707)) (node (node (lf 12416393353) (lf 15436914790) (lf 12416393353) (lf 12416393353)) (lf 680003) (lf 1908841) (lf 3457359)) (node (lf 1482921) (lf 7315529805) (lf 16040714415) (lf 3219847)) (node (lf 8707709976289488486540) (lf 133605361344659) (lf 141303956283609) (lf 113260301500446))) (node (node (node (lf 783713206245908614) (lf 786499) (lf 783713206245908614) (lf 783713206245908614)) (lf 136901614297269) (lf 995415378645057692) (lf 3522847)) (node (node (lf 120407060603027) (lf 133057014022256) (lf 120407060603027) (lf 120407060603027)) (lf 1026937276964864194) (lf 8855486620552901755048) (lf 3318163)) (node (lf 127004935774343) (lf 12322848423588720590862) (lf 141303419117745) (lf 102264245534736)) (node (lf 1071953480082833550) (lf 16443482325) (lf 1711438235534524508) (lf 12483584058)))) (node (node (node (node (lf 4765048839) (lf 113261375242286) (lf 4765048839) (lf 4765048839)) (lf 92484965266054652776169490) (lf 66526963769369) (lf 2105473)) (node (node (lf 14161240211) (lf 138552290541646) (lf 14161240211) (lf 14161240211)) (lf 103366643761306) (lf 1859683) (lf 3424567)) (node (lf 1288081174635470862) (lf 4899528713) (lf 1071985919098699946) (lf 3441003)) (node (lf 15637749897) (lf 62127843434513) (lf 133605831098546) (lf 10201333784))) (node (node (node (lf 1812062219) (lf 12214599734) (lf 1812062219) (lf 1812062219)) (lf 12685058227) (lf 12765570287405265141786) (lf 3187075)) (node (node (lf 12282224775) (lf 131956025983066) (lf 12282224775) (lf 12282224775)) (lf 4228341791) (lf 1612345848116297798) (lf 3547567)) (node (lf 417827) (lf 58829174300683) (lf 8855504637150434525356) (lf 3424627)) (node (lf 1053937981860438178) (lf 50033618214931) (lf 139104933028021) (lf 10469769244))) (node (node (node (lf 43433863667727) (lf 15369453626) (lf 43433863667727) (lf 43433863667727)) (lf 1515577) (lf 68725718605901) (lf 3178773)) (node (node (lf 50029859676187) (lf 16242221170) (lf 50029859676187) (lf 50029859676187)) (lf 1728707) (lf 108807456308923179341512744) (lf 3359063)) (node (lf 1876149) (lf 14027432139) (lf 1657395039200706664) (lf 3473789)) (node (lf 1360121175480778766) (lf 8929206032956583854226) (lf 136905641107641) (lf 10604027934))) (node (node (node (lf 1225023080250851336) (lf 15436636262) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 136901614280857) (lf 6510338139) (lf 3260709)) (node (node (lf 120409073901723) (lf 138554706460786) (lf 120409073901723) (lf 120409073901723)) (lf 56630687948871) (lf 59930565173291) (lf 3473761)) (node (lf 6715398561535624495238) (lf 114912858300559) (lf 9445818464107209818288) (lf 119856431841296)) (node (lf 97318524493969) (lf 1540282755513507922) (lf 141304224522429) (lf 14362001443)))) (node (node (node (node (lf 11208351879) (lf 15369355310) (lf 11208351879) (lf 11208351879)) (lf 102816619585683) (lf 119311441666201) (lf 1056893)) (node (node (lf 10671562899) (lf 15369683030) (lf 10671562899) (lf 10671562899)) (lf 103916399599773) (lf 8929260084949279064226) (lf 3359035)) (node (lf 10671579279) (lf 15638012103) (lf 68726792478765) (lf 3178861)) (node (lf 58827026571307) (lf 114912858316945) (lf 68727329415221) (lf 133051108442136))) (node (node (node (lf 24740152582155) (lf 128655075131446) (lf 24740152582155) (lf 24740152582155)) (lf 16443220149) (lf 120410684874907) (lf 3293443)) (node (node (lf 819742003801768070) (lf 827488) (lf 819742003801768070) (lf 819742003801768070)) (lf 21475344440) (lf 128108608643271) (lf 3293509)) (node (lf 1466531) (lf 129207314800843) (lf 16175194343) (lf 3309941)) (node (lf 7315234829) (lf 102158438020455122562727954) (lf 2039929) (lf 138548935098396))) (node (node (node (lf 113809185431687) (lf 133053390143546) (lf 113809185431687) (lf 113809185431687)) (lf 66524279136281) (lf 139103053766869) (lf 3244315)) (node (node (lf 50031738740763) (lf 128658296356966) (lf 50031738740763) (lf 50031738740763)) (lf 1679555) (lf 132506789404873) (lf 3490135)) (node (lf 56628003282983) (lf 15906513101) (lf 132507192107217) (lf 3383707)) (node (lf 97318524477583) (lf 5704933397) (lf 1153058410180968632) (lf 131951999451166))) (node (node (node (lf 7674638247921714299016) (lf 16241279043) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1531963) (lf 6376087639) (lf 3244331)) (node (lf 1279072873654468628) (lf 118211393167559) (lf 1630362445917274154) (lf 3359079)) (node (lf 3825541159) (lf 113813078204559) (lf 64329148555315) (lf 131951059927056)) (node (lf 132503030800529) (lf 14564384979) (lf 1153060609204256988) (lf 786467))))) (node (node (node (node (node (lf 1597575) (lf 16107462768) (lf 1597575) (lf 1597575)) (lf 32439284441139) (lf 66526426882133) (lf 9445872510601273245884)) (node (node (lf 3422773267) (lf 119860592590926) (lf 3422773267) (lf 3422773267)) (lf 103916399648939) (lf 6375989279) (lf 3457327)) (node (lf 121508719763613) (lf 118211393151111) (lf 130307900334251) (lf 3539303)) (node (lf 12416524455) (lf 1071971074416623758) (lf 134706483716307) (lf 95667712540696))) (node (node (node (lf 22541666230281) (lf 138550143057966) (lf 22541666230281) (lf 22541666230281)) (lf 8929043885775664726162) (lf 977398781112287384) (lf 1056881)) (node (node (lf 14429708441) (lf 136353804124246) (lf 14429708441) (lf 14429708441)) (lf 851282596235411612) (lf 958565) (lf 3350935)) (node (lf 88521223381137) (lf 15638012041) (lf 132507057873101) (lf 3441009)) (node (lf 58827831861259) (lf 132505178546321) (lf 112434676557187076642734132) (lf 95667980976156))) (node (node (node (lf 25839664226311) (lf 12482797626) (lf 25839664226311) (lf 25839664226311)) (lf 1396149973103861798) (lf 990912328639266970) (lf 3482023)) (node (node (lf 1261056277933662216) (lf 16241279072) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 21475885112) (lf 1044962122311188646) (lf 3359055)) (node (lf 1417379) (lf 1679437) (lf 16040943791) (lf 3449251)) (node (lf 15906250925) (lf 133605361377491) (lf 13872528070710125199416) (lf 102265185058846))) (node (node (node (lf 113810124955783) (lf 14362894422) (lf 113810124955783) (lf 113810124955783)) (lf 8120639513) (lf 139103053717661) (lf 3440927)) (node (node (lf 102815008792731) (lf 131957099724906) (lf 102815008792731) (lf 102815008792731)) (lf 1745101) (lf 136905372803273) (lf 3473755)) (node (lf 96218610196615) (lf 43435743043599) (lf 141303419347153) (lf 86871082516496)) (node (lf 792729753094504590) (lf 16443416787) (lf 2072701) (lf 12214255651)))) (node (node (node (node (lf 1105927) (lf 100067235512366) (lf 1105927) (lf 1105927)) (lf 63225878470707) (lf 66526426882073) (lf 210015311609918)) (node (node (lf 1466515) (lf 128656685744206) (lf 1466515) (lf 1466515)) (lf 846779546229620890) (lf 12987084341976450695248) (lf 3326259)) (node (lf 1288063580369010702) (lf 8486430125394151096454) (lf 1071986469458690218) (lf 3342697)) (node (lf 15637815465) (lf 53331750412361) (lf 134156727894226) (lf 113259898847256))) (node (node (node (lf 92919001391241) (lf 113261912113206) (lf 92919001391241) (lf 92919001391241)) (lf 7852204085) (lf 12765570287955625001034) (lf 17249018097)) (node (node (lf 12282224787) (lf 15369715802) (lf 12282224787) (lf 12282224787)) (lf 516143) (lf 2007269) (lf 3473729)) (node (lf 1335331) (lf 50032947060747) (lf 139104396091565) (lf 3539313)) (node (lf 129205167038635) (lf 50033618231379) (lf 139104664576213) (lf 113260167282716))) (node (node (node (lf 43433863553039) (lf 119859250413626) (lf 43433863553039) (lf 43433863553039)) (lf 12416639143) (lf 53332555817037) (lf 3211529)) (node (node (lf 7969822190145161560200) (lf 15705350250) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 811075) (lf 66528037642343) (lf 3490127)) (node (lf 1876137) (lf 7315628109) (lf 8855513644349823500462) (lf 3375485)) (node (lf 1433647) (lf 8929206034056162730178) (lf 141303956283577) (lf 117658348077086))) (node (node (node (lf 927828394321764486) (lf 1597536) (lf 927828394321764486) (lf 927828394321764486)) (lf 101717107875993) (lf 1135028616763703452) (lf 3178789)) (node (node (lf 120409073885339) (lf 136355548954736) (lf 120409073885339) (lf 120409073885339)) (lf 1630279) (lf 9150634525732254580904) (lf 3375457)) (node (lf 100617059360903) (lf 12322848423038629232654) (lf 9445818464107210014928) (lf 13087408144)) (node (lf 1071952929991475342) (lf 1761367) (lf 1711438235534458972) (lf 1597475)))) (node (node (node (node (lf 9597689991) (lf 117659421818926) (lf 9597689991) (lf 9597689991)) (lf 102816619602099) (lf 136903762043093) (lf 8658067577)) (node (node (lf 14161436819) (lf 119861129461846) (lf 14161436819) (lf 14161436819)) (lf 102816283967642) (lf 63229100089443) (lf 3473719)) (node (lf 10805829787) (lf 7047094345) (lf 1941613) (lf 3457387)) (node (lf 8560118009301034123400) (lf 62128917192777) (lf 2007157) (lf 15369175064))) (node (node (node (lf 2885804043) (lf 12214640694) (lf 2885804043) (lf 2885804043)) (lf 16443154611) (lf 121510733439179) (lf 3195139)) (node (node (lf 14429708423) (lf 133055537627226) (lf 14429708423) (lf 14429708423)) (lf 4228309039) (lf 1612345848116297766) (lf 3178821)) (node (lf 811043) (lf 99739700883462732043010058) (lf 9298226494919463764140) (lf 3473779)) (node (lf 1053944578930204834) (lf 63227757748243) (lf 9150688575524852891828) (lf 128653330300956))) (node (node (node (lf 81605370651179753903570950) (lf 126456320278586) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 3825655849) (lf 68725718605853) (lf 3277077)) (node (node (lf 50029725442067) (lf 16644874360) (lf 50029725442067) (lf 50029725442067)) (lf 1859779) (lf 108807751456828358694338600) (lf 3408215)) (node (lf 1026919682631073954) (lf 14832738507) (lf 1657395039200706640) (lf 3506557)) (node (lf 11142112669538808283150) (lf 1744981) (lf 141303956185305) (lf 15369224222))) (node (node (node (lf 1225023080250834952) (lf 15704342595) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 136901614182553) (lf 6510338135) (lf 3309861)) (node (node (lf 120409073868947) (lf 138555109113976) (lf 120409073868947) (lf 120409073868947)) (lf 47834057990151) (lf 59930564976683) (lf 3490145)) (node (lf 8486285992611741450374) (lf 114912858267791) (lf 9445818464106941382832) (lf 9664462864)) (node (lf 132503030849705) (lf 1540279456911474758) (lf 139104664527069) (lf 14362632278)))) (node (node (node (node (lf 13355835527) (lf 126455514972206) (lf 13355835527) (lf 13355835527)) (lf 133603213631667) (lf 136903762043033) (lf 8658034801)) (node (node (lf 12282175635) (lf 126458199326806) (lf 12282175635) (lf 12282175635)) (lf 139100906021037) (lf 8929278099347788546210) (lf 3391803)) (node (lf 87971601793166) (lf 14564335817) (lf 68727060930605) (lf 3342701)) (node (lf 58827831877675) (lf 132505178595529) (lf 68727597867093) (lf 136349643374616))) (node (node (node (lf 42332338626571) (lf 131953610063926) (lf 42332338626571) (lf 42332338626571)) (lf 9002857885867424759956) (lf 120960977617098) (lf 3326211)) (node (node (lf 963870386017157254) (lf 1876064) (lf 963870386017157254) (lf 963870386017157254)) (lf 175930450886712) (lf 131407143526599) (lf 3342661)) (node (lf 1859747) (lf 981897982156300482) (lf 16175194319) (lf 3252619)) (node (lf 11879686315) (lf 120410953392339) (lf 66528306077785) (lf 10603487262))) (node (node (node (lf 96217938927759) (lf 136351925076026) (lf 96217938927759) (lf 96217938927759)) (lf 3825639449) (lf 121510733455517) (lf 3277083)) (node (node (lf 50031738707987) (lf 131956831289446) (lf 50031738707987) (lf 50031738707987)) (lf 1745091) (lf 132506789404841) (lf 3539287)) (node (lf 56628540203047) (lf 15906611405) (lf 132507192107185) (lf 3408255)) (node (lf 131403519221927) (lf 7852466261) (lf 1153058410180837560) (lf 133051511095326))) (node (node (node (lf 7674638256168252850316) (lf 16241942642) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1414164371814629418) (lf 6376087631) (lf 3309867)) (node (lf 121506840682651) (lf 127007486189767) (lf 1630361895557480490) (lf 3408231)) (node (lf 7046766631) (lf 131405532717199) (lf 1666395641519816786) (lf 136349106503696)) (node (lf 797232803100295312) (lf 14564384967) (lf 1153060609204256956) (lf 1335392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda247cc3c70805 0x12d247dc39108f2 0x12da47ec2c9059e 0xbb209bc131026e) (w 0xc641c248ff863e 0x1bf2480c6110712 0x1d7433149038eba 0x2322482c6a90cc7)) (q (w 0x1aa2483c8c1099e 0x241416149098eba 0x242e06e89058222 0x23bc46284150f35) (w 0xac406e81108f37 0x1f8442f8475121b 0x234149490f9172 0x244e32586b29223))) (q (q (w 0x19243584915858a 0x1d1248bc66b058a 0x246e35689198e8e 0x1c9e3a287470e4d) (w 0xbb248ec4990985 0x1d74340491f883a 0xabc156880e9243 0x24963a386f29247)) (q (w 0x249e24887458e8a 0x1562494c47b0921 0x133c2e2492b899e 0x24be33186ee925b) (w 0x19243b1c7630c1d 0x24ce08a866b1263 0x1d6c30749358562 0x1d0449cc64d126f)))) (q (q (q (w 0x24f63ae87409277 0x1bba49fc2670b91 0x1d743ad49418eba 0x12444a1c60f0dde) (w 0x251e4818740928b 0x1bbc4a4c75d0d39 0x253649d85c89297 0x17244a7c91b0589)) (q (w 0x254e323870292a3 0x24ec49649558972 0x24f649e86909277 0x13c24abc33d087d) (w 0x6c1c349598312 0x25761aa88fe92b7 0x1d74391495f870e 0x193436a83f892c3))) (q (q (w 0x110a4b1c4910dde 0xaac49b4965811a 0x192c33649378c9a 0x259e35482c28cdb) (w 0x25a6307875b0c9a 0x6c40f7496b8556 0x259e490896692db 0x87c148496f83a6)) (q (w 0x1a1c395866892e3 0x25d6046811e92e7 0x20a24bbc3990921 0x225a4bcc2ab055a) (w 0x110a4bdc47508ee 0x11f4455497d81e6 0x44a4bdc97b1132 0x257c1c4497f81ba))))) (q (q (q (q (w 0x11d423d87d092bf 0x22ac24087d29303 0x68c0e949819302 0x204615588109307) (w 0x170c2ac4985855e 0x1bbc39182c50922 0x5cc26445c38d52 0x88c00649878c22)) (q (w 0x1d2c3464989827a 0x262e12d82428d1b 0x1bf24c6c23b0b75 0x263e2a986fd92c2) (w 0xb024b9c9730225 0x264e32689918d52 0x17fa4cac2330449 0x1aa24cbc1c10386))) (q (q (w 0x14942b749999292 0x193435482bc9337 0x26760b884c4857b 0x14324cfc6090585) (w 0x139c2ed49a18a4a 0x269615082929347 0x269e43387f70019 0x26a6407806b105d)) (q (w 0x26ae41687e90019 0x220e40688830019 0xb0a340c68103a9 0x1be437b49ad8556) (w 0x123c4d8c6b1135f 0x1b3639586cc9367 0x1a06354864d0d01 0x1b3a4dac6290fa5)))) (q (q (q (w 0x26de34486cf8df2 0x123a4dcc6450d29 0x1d4c355492f925e 0x26f616189bb8ea2) (w 0x1b824dfc0ed0019 0x270e37789c18eba 0x1a7a4e2c6490d45 0x271437449c78ea6)) (q (w 0x214415088ca938b 0x272e31488509393 0x2736314861d1195 0x213a4e7c6291155) (w 0x26fe42487ed137e 0x1fee43587fb0019 0x26fe4df80ef01d6 0xb0a4e8c9c10e9d))) (q (q (w 0x26cc16149d3855e 0x1ffc437800c9367 0x21243f6800c93ab 0x275e18283808fdb) (w 0x19143b0c7610c1d 0x118419c844493b3 0x247e20c891e93b7 0x1a1a4eec7510bd9)) (q (w 0xa9c2ff46878c8e 0x54c0aa84ad095e 0x275423b89a693bf 0x11e4241889893c3) (w 0x27405389e093c7 0x2224035881a93cb 0x2214035881693cf 0x206a4f3c9e708ee)))))) (q (q (q (q (q (w 0x26b24f4c81708ee 0xb5421f49eb8d52 0x1d7434849ed85a6 0x27c649e824693df) (w 0x27ce12389ef0d51 0x19ac12386490d31 0x12b425785fc8d33 0x27de3a386d893eb)) (q (w 0x1b524fcc3f90cce 0xfe43a086d58eba 0x26e433349fb8b92 0x1564325872e93fb) (w 0x1aa2359c6b313ff 0x192c3454a019272 0x28164fb86ca9407 0x20c4503c25b114d))) (q (q (w 0x282e23082ec9413 0x20d441884091085 0x283e36a86ee941b 0x19aa508c7530ea1) (w 0x1a741404a138c92 0x232234ec6a90c9a 0x285e41a8a1584b6 0x286632486f7091d)) (q (w 0x19ac0ea86490d11 0x22743fb81568c93 0x1a2635b82d88cd7 0x1fde25684af0bfd) (w 0x203646d880d02ad 0x19e250dc6ab0585 0x32320c1430c82 0x6b414a82910126)))) (q (q (q (w 0x287615687c48cf3 0x1f4a50fc5a90bbd 0x1bba510c48508ee 0x28960ea8a239242) (w 0xb0a513c9b10585 0x11dc4264a298d62 0x3c43fd4a2b90a2 0xab44d44a2d81ea)) (q (w 0xab44d54a2f855e 0x1442519c0f11463 0x27cc1634a358362 0x28de156883493e7) (w 0x164251cc9c70d25 0x1d042e44a3b8b52 0x28fe34082c2947b 0x1bbc520c75d0d8d))) (q (q (w 0x29163a986e29487 0xaf434846d78dae 0x16a42ed42bd848e 0x29263668668948f) (w 0x292e30d86171191 0x293630f86251191 0x293e31486231191 0x137e0b484df0991)) (q (w 0x1b6a528c6291131 0xaf441a4a5392a6 0x43e324810e857b 0x1322324c7470d95) (w 0x7ba52ac1710a96 0xabc3e14a5782e2 0xb5c2654a598562 0x245c08a4a5b85a2))))) (q (q (q (q (w 0x1bf42ac49178562 0x1f94409800c94bb 0x218c3f9800c8fcb 0x226423d87ce8fe7) (w 0x11ec3ec48139442 0x125c3ed4a5f9182 0x125c4614a618fbe 0x298e530847b118e)) (q (w 0x29963eb847b117d 0x1ffe3ff847b0f81 0x299e3da80d51155 0x29a625484af0b1d) (w 0x23ba0bbc13902ed 0x293652688c50c42 0x29ae25584af0bb9 0xe2418f83550755))) (q (q (w 0x191c3944a6d870e 0x232c22b88aa94df 0x7242884a718f6a 0xd7429c4a738382) (w 0xb9c1d54a75895a 0x1d743884a7785c6 0x172a53dc74114f3 0xe1a393c5530e4e)) (q (w 0x68c1414a7d8612 0x1d0c32189dc94ff 0xb124eec5990b92 0x57c30686090d02) (w 0xcac1d684488d03 0x2a0e3a387349503 0x2a163068609057d 0x1c42543c75d0e61)))) (q (q (q (w 0x62c0ff49099212 0x2a26033800c83ff 0x2a2e2f689bb0581 0x2a36306860908b6) (w 0x13e4547ca790e9d 0x2a4e54387229523 0x2a5639987530d25 0x124a54bc35b08e5)) (q (w 0x1d042e547458e8a 0x2a6e1c583869533 0x1c9a54ec4ad0a6d 0x1c9e3048519099e) (w 0xa4a4a5c94b0925 0x1d0a54fc2330472 0x1a7416047439422 0x2a8614b884c8d3b))) (q (q (w 0x19bc551c74b0c65 0x694552c1430002 0x10542e44aa7833a 0x2aae03389d49553) (w 0x17b2556c5990fc1 0x1d4c3994aaf8e9e 0x160454387409563 0x190c34982449567)) (q (w 0x1722349c60d0e66 0x160c1f88245127a 0xfc630686090d26 0x1a4e32687310b01) (w 0x1cc630686091321 0x1bfa4c8c60d133d 0x1f8a4cfc7330ea6 0x18244b74aad955a))))))) (q (q (q (q (q (q (w 0x18cc0004ab58c1a 0x1c4427d46338c6a 0x1a4412246358c9a 0x1c463a082050c9a) (w 0x92255bca110e49 0x83c13f8a399472 0x1a1c0e84ab9918e 0x2af607989d49577)) (q (w 0x24f6123893d0b95 0x91c348864d0e61 0x2afe30682590e63 0x6da560c9930d21) (w 0x1d4c3414ac3837e 0x2b1e1f28472958b 0x1e7a560cac10489 0xa0a564c25904b6))) (q (q (w 0x2b2e16089999332 0x20ba566c0790259 0x110a567c83508f2 0x14644624ad181ea) (w 0x2b561cf82ec95a7 0xa16306820f0509 0x1a920ebc15f03ad 0x16642f6464b8c96)) (q (w 0x2b5e12c87908d4b 0x2aa256cc25b1125 0x10543a28aa984ba 0x2b6e03389e08e8b) (w 0x127256ec15f0971 0x1d3a24ec13f0952 0x191c34b4adf9292 0x2b8e14b885095c3)))) (q (q (q (w 0x22121f8c59907e1 0xcf4572c88908ee 0x2a62573c9e312f6 0xe642ac4ae9899e) (w 0x133c2e54aeb8c12 0x2bbe292850e95db 0x1aba363c9610d8d 0x11ec3e649618c8e)) (q (w 0x121c3e94af188f2 0xcf4578caf11112 0x165c2fe4af39302 0x1834304869c95eb) (w 0x1ca64b087288d3b 0x17f234ec20f0d39 0x11ec3ca49618a4a 0x10c0e94af78f06))) (q (q (w 0x20d423d87c495f3 0x2bf612d888095f7 0x10fc505c45d1415 0x2b964f18ae495ff) (w 0x11220ebc60d03ad 0x1f2a580c0f30122 0x1ffc00689d508f6 0x1cce56287328fff)) (q (w 0x2b162bf851715e9 0x1f0a57ac4390529 0x110a3e1c81b08f6 0x11ec3ed4b0381ee) (w 0x1cac38b4b059186 0x2c2627f86a1160f 0x231c42881a3050a 0x180c11e85fc9617))))) (q (q (q (q (w 0x7040e281ea961b 0x2c460c281ea961f 0x1c0a34ec0d10d39 0x1d4c3894ae195c2) (w 0x275423c87f28e27 0x2c561f383d29627 0x2c5e34f860d0505 0x190c35586091359)) (q (w 0x1d1c38a4643962e 0x15fc27c87358e6a 0x2c665378aea962f 0x20b43f48a89159d) (w 0x2a260af82428fd3 0x3c4427847510a1 0xb542244acf81e6 0x1d2c3694b1b85a6))) (q (q (w 0x1b0a58ec6b70da7 0xb6419b86b70e96 0x19c03587e4866f 0x1d2e26685ca8d87) (w 0x2bb258fc0f30fd9 0x14642f74aed8c12 0x2c8e1e384489643 0x1c02592c5190aad)) (q (w 0x15244eb4b278e8e 0x2ca617e838093af 0x74425b84f50aa9 0x15d40c784ee89eb) (w 0x166451e4b2b8ade 0x178c11d85b8947b 0x81414b4b2d8bb6 0x2b1656284f8965f)))) (q (q (q (w 0x178a598c5970bb5 0x1c0c27a4b33899a 0x191432387230d0a 0x1a4434a86970c9a) (w 0x182412e84cf048e 0x9e227ac15f0c1a 0x64c27646458466 0x17ba323c5db0bbe)) (q (w 0x74a348c6091522 0x1ac1c446878d0e 0x27fc34547038a9a 0x1e343c2800c8d17) (w 0x19343a785ee8f0b 0x193439185568f1b 0x455186b68c9b 0x151c24d46b785b2))) (q (q (w 0x297425b49ff8a96 0x16ea52ec4cf02be 0x2972548c5f9047a 0x5140064a5d8c12) (w 0x2a8e24a8590828b 0x17f259ac21f052d 0x192c1404b3787d6 0x126e254849a9673)) (q (w 0x123259dc31b0619 0xb9c2384b3d944e 0x1be4396446f88de 0x2cfe1f6858e88e3) (w 0xe025a0c3c30886 0x106c2ed4b43867a 0x64c2ef4b4589d6 0xd8403e4b478bb6)))))) (q (q (q (q (q (w 0xd5c2214b4986b6 0x87c2ca4b4b8892 0x2d3e3a98664969b 0x1d7a5a8c6291189) (w 0x183c2178b53948a 0x9c13480c696ab 0xcb419986b6804f 0xc8418c84c884d3)) (q (w 0x2d5e0e485fc865b 0x4525acc341087d 0xb024fec24513fa 0x188c4a84b5b8c3a) (w 0x14de1af853692a3 0x1b86217878d0dc1 0x3d4224850b052d 0x1e3628c84f88a17))) (q (q (w 0x10ca371cb4f0dc5 0x14da5a7c33101aa 0x2d762bb856f038e 0x10bc38b872b0dcd) (w 0x5cc006471789fe 0xad406981108e57 0x105449385ca96bf 0x18ac4644927899e)) (q (w 0x5c0184b619196 0x7ba00bc08100fe 0x183a018c54d1622 0x270c246475f8ebe) (w 0x1ce25b1c4311623 0x2d96374857f0df2 0x1ba25b3c61512d1 0x264c3ad49319262)))) (q (q (q (w 0x11c437b49938c1e 0x2da610f859088e3 0x134626883970aa5 0x164a5b5c0e9023d) (w 0x276434a4b6d840a 0x290c1b44695848a 0x165c5b649d98922 0x1b64492848c96db)) (q (w 0x154a492c3f90db3 0x27e40884b6f8722 0x2dc620a848c93f3 0x1d443a986f10919) (w 0x2dd622d8b3c96e7 0x1d445bbc7530ebd 0x2cf25bcc5e90ea3 0x1afc16c4b7b88a2))) (q (q (w 0x12d44a385ca8d7f 0x26ec2f74947899e 0x159e2b3861296fb 0x184a4c7c98f0969) (w 0x1d5c2f74b7f8c5e 0x1d6a5c0c6f70df2 0x122a326c60f0c9a 0x1b724a0c75b1282)) (q (w 0x2ce43b246dd8df2 0x2d6e4898b5a9673 0x100a34dc6b50d35 0x7c1c04b838046) (w 0x6c1c44b85870a 0x18ac3094b87860e 0x2e065c0848c9713 0x100a4a7c94f0b95))))) (q (q (q (q (w 0x10145c5cb83061e 0x2e3e1c8848e971b 0x5da5c8c3910aad 0x2e561298b938042) (w 0x2e4e129814d1725 0x178a5cbc4cf0969 0x2e6627184c5030e 0xc32588cb11085d)) (q (w 0x9626184c5004a 0x256626189590995 0x1a7e1418b770d3d 0x176a5bbc23d0525) (w 0x17b25cdc4db0c5e 0x17f25cec5930b2e 0x2dea5cfc62b0b52 0x1bbc2474b7b88ea))) (q (q (w 0x2e8e2a286129743 0x1d6e3ad875d1741 0x13b23aec4051679 0x3742194ba18312) (w 0x100c0568428974b 0x1af635e82d8974f 0x1bdc37c872d0ab1 0x2ea6240860e8def)) (q (w 0x16ea5d5c4950b1d 0x2eb62c78595046e 0x12d425c817f09b1 0x136629d8b7e82ff) (w 0x184a4a0c9410c1d 0x290c2474baf8c5a 0xe4c0268a4386d6 0x2c7658e82d89763)))) (q (q (q (w 0x184a374c6f90dd1 0x2ce430746f98a76 0x2ece29d8b2a9673 0x1c025dac33f0a19) (w 0x1d6c5d446498c92 0x2d4c218470188a2 0xda23adc0d90c1e 0xc142014b5385ea)) (q (w 0x2ede31686029753 0xb125dcc4db0add 0xb5c24e4bbb84b2 0x126e09f849a893b) (w 0x5d2114c13d0451 0xb541e841758272 0x16de25785b687a3 0x127a2dcc4af0b71))) (q (q (w 0xb44186449f827e 0x89e09e8226861b 0x6ca1eac2d507a9 0x4ec0db41b38276) (w 0x6d609d81b4836f 0xf3a19fc2d3067d 0xb541e943cf85aa 0x5e609c817887a7)) (q (w 0x892187c2d1061d 0x12bc4c64225827a 0x16ee25785ba931b 0x14d21a1c2d30685) (w 0xb4c1a04535895a 0xd1616983448683 0x13b24aec2d312b9 0x12ac27844ed8956)))))))) (q (q (q (q (q (q (q (w 0x14e6256853889e3 0x2652277c4ab09dd 0xb5458a4995827a 0x2b0e09d8ac2962b) (w 0x2cea4ffc13f13fd 0xfb45484b3b85a2 0x2d463138b509523 0x1352496c61f1259)) (q (w 0x129c2d244d58946 0x24a631489288b4b 0x135a0d5c1330355 0x129c2d344d78946) (w 0x168e25385a28b4f 0x58a10ac1350429 0x129429141638262 0xef616683bc8a47))) (q (q (w 0x6a21ddc2cd0775 0xb2417d41a98266 0x279e4f3881285f7 0x2bea554c6211551) (w 0x120448647e98fd2 0x25de3128976921b 0x262a5dec2ab057d 0x4ec395498b855a)) (q (w 0x1d1631087448e57 0x27f2553c133154d 0x11dc4b149fd8572 0x9a6165826892c7) (w 0x27625dfc6291679 0x11d45b149d988f2 0x19e60a3867896c7 0x249a380c47b0e01)))) (q (q (q (w 0x188c2e149278c42 0xaf651b82bc8b87 0x231ec63d0001 0x18dc000463f8c7e) (w 0x18e631c80008c6f 0x50a000c63b0001 0x19c40a1463b8cde 0x19c633981428cdf)) (q (w 0x50a339c6750285 0x1ae416c41438cee 0xb6635d82d88ceb 0x183a1a9c6c506a5) (w 0x1d4c1a9460f8eca 0x19663a3865886a7 0x196a329c6b50ca5 0x1ad4330465b8d6a))) (q (q (w 0x18de3a686368cc3 0x19d2337c74d0cdd 0x1cfc31c46758e9a 0x19c639f86708c73) (w 0x19ca000c7210001 0x1c8416c46738e42 0x18f6376863c85b3 0x1a3a33bc6ed0d79)) (q (w 0x1a9c31f468f8d4e 0x4e609c800c8c7f 0x320a4c1490019 0x4bc006413f827e) (w 0x4ee09d800c825f 0x3209ec13d0019 0x20040064147828e 0x1ad63e0800c8d4f))))) (q (q (q (q (w 0x3235cc8030019 0x201c00646bb9012 0x1b163d2800c8d7b 0x32376c80b0019) (w 0x1da40064721900a 0x160028156801b 0x55a004c00902ad 0xb5c24d41578fe2)) (q (w 0x127e254849e8e7f 0x2a423a3c4a913fd 0xb5c09f474d895e 0x4be3f7812e827f) (w 0x55a353c8710d4d 0x278c4f3415790e6 0x1ad63e586b48ea7 0x1aea35cc8750d71))) (q (q (w 0x21ec35e46bb90fe 0x1b163d686c48d7b 0x1c82376c8810dd9 0x1dbc006472190f2) (w 0xace1598a7e801b 0x2dea3b2c61f1255 0x186c38047698c36 0x1dbe1988b528e03)) (q (w 0x71c0a584ef0aed 0x9344ca47a5953a 0x1f06002813c8f5b 0x15d23f7c33116a9) (w 0x25c2c847f186be 0x244c161480187a2 0x201650885ea9007 0xa4c403c1c10369)))) (q (q (q (w 0x202e04a8809852e 0x912438c939155d 0x14b459548738d36 0x279e1f28b3e9257) (w 0x27fe2c883e70b29 0xdbc53fca490225 0x2abe2a486129523 0xe0259fc53d0c25)) (q (w 0x71c54e4b538686 0x19325aac56f0aee 0x2014392464d8a32 0x20161c585568e4b) (w 0x2e6a4e8c9d10865 0x2bc09f45ab8b56 0xeb45d54b7b816a 0x1ca639482c69757))) (q (q (w 0x2d3a4dec9bd0bdd 0x2441e84bc19262 0x2f1624a85949787 0x1f92392c7250aad) (w 0x164a5e3c009000a 0xb1a5e4c205075a 0x2f2e2e4891b9236 0x1341ca8a7f06d5)) (q (w 0x8141d68bc494ff 0x2a8e1028aa2978b 0x2d7256fcadf0505 0x145c4de4b5d89b6) (w 0x13e24dec4db0ade 0x6141294bcd8e26 0x3441d68442979f 0x2a0c3654bd187ea)))))) (q (q (q (q (q (w 0xdb25eac57f17a7 0xdaa5ebc04905f2 0x1b825e9c58117a6 0x1c125ecc5190662) (w 0xbd425a842f0dd2 0x14fc3094bdb8662 0x2f7e491899297bb 0x2f863ac8913058d)) (q (w 0x2f8e05a80af0fc9 0x1c3a5f2c01d0271 0x2ac42bf463f8c7e 0x2f9e2cc89508e1f) (w 0xfcc27c8b070db5 0xecc19882f5092e 0x24b453d878c97d3 0x1112496c599092e))) (q (q (w 0x26144b44a7b81ea 0x2fb628c855297d7 0x10fa5f7c5b30bf9 0xb125f8c3ad0656) (w 0xbd425a46b38d66 0x2fd611e860297e7 0x1b9211ec23d0b6d 0x2d942174bf79506)) (q (w 0x2fe62cc887096cb 0x8f62fe823d0c05 0xeea40ec81d178d 0xe444a043bb963a) (w 0x13560c084d49283 0x2c76233846905d9 0x2f1e3b189af171d 0x2fee16089130da1)))) (q (q (q (w 0x2cda38fc6410e3d 0x8f611e8b3787d2 0xbbc5fec3ad0805 0xf525ffc8fb085e) (w 0x130a600c4030122 0x1376181853d09ba 0xc642b74c038932 0xc842b84c05863a)) (q (w 0x150c48e4c078aea 0x302624c850c923b 0x302e2d783c10b1d 0x17222d8c5b10b21) (w 0x163a26ac5c509aa 0xcec2864c0d875a 0xe44248433b8a4e 0x18b429d899a8a4f))) (q (q (w 0xd3c1a484f89337 0xd3e18184028693 0x1232607cb730bd9 0x304616089b19362) (w 0x16da48ac9150df5 0x1b541fa4c13846e 0x132c18e84c4982b 0xa5c14f81b4982f)) (q (w 0x16ec4c68b929833 0x30241ab8bb49727 0x30142014c098932 0x44649781109837) (w 0x307618f83231335 0x306a60fc2050489 0x18b429d8525183a 0x2ed42c385fe9837))))) (q (q (q (q (w 0x308617a83f2976b 0x202a2e0c5c10bd9 0x308e1e9880b812e 0x145428681af0a71) (w 0xb8c18c8c00984b 0xb8c1818c00984f 0x30ae19584449853 0x254616c3410889)) (q (w 0x1562617cb5907a6 0x145c4024c31872a 0x30ce10f8252900b 0x118e231845f05d9) (w 0x17b412a85970bb9 0x1bc44898a110582 0x26f41c5848f0df6 0x17f24dec62f09b6))) (q (q (w 0xcac5624c358a5a 0x2b162218445075a 0x2d76317853d16b9 0x184a61bc62f167d) (w 0x139c1764c398a86 0x106c20b82ec9877 0x289e5138928987b 0x30fe261831b0049)) (q (w 0x1086211842105d9 0x108e1f4835b11fd 0x23fe2958a730c05 0x1772620c0ed0885) (w 0x310e31585b504da 0x18ac2da829b0c01 0xa540498226988b 0x150c24e4c478522)))) (q (q (q (w 0x1d84541857e9893 0x313626684c29897 0x178a627c26d0bbd 0x314e2718c5184e2) (w 0x15c462ac18b0bc5 0x18ac292853b09d2 0x13b40a685b898af 0x28661c58a1898b3)) (q (w 0x313a610c3b31841 0x7ec2bc4c4f8b5a 0x27045ff4c5b8a62 0xd6421f4bff9482) (w 0xd6c1764c5d86be 0x318610f829298bf 0x164a5f6c39117d9 0x11b2631c5ad0436))) (q (q (w 0x18ac5cf85ff0542 0x14bc2ff4c658b52 0xbb42968b9e98cf 0x163a1e1c3c31416) (w 0x87c5ca48019002 0x31ae0c784ec98d3 0x31b62a483050985 0x191a4adc30712b5)) (q (w 0xbb2637c2e30b66 0x17825f7ca0b17de 0x155a638c59704aa 0xbf46004c7388e2) (w 0x10145df4c7585c6 0x31e62cc8c0e98ef 0x168a63dc2e308d9 0x110a2d1c6770e7a))))))) (q (q (q (q (q (q (w 0x112263ec5930126 0x2b5263fc3cd01ee 0xe7c594439b8736 0x307459b82ec95ab) (w 0xd643d24b298a4a 0xcac1c447a59656 0x307611182969657 0x1642640c6770e79)) (q (w 0x13345aa4c83840a 0xe141778339096a 0xc241c44b55870e 0x31061e68c40990b) (w 0x2562643c0911751 0x1ce24acc4c30646 0x200c39d4c898dba 0x323617385349917))) (q (q (w 0xfd22e1c9390b85 0xecc1f94c8f8766 0x324e4c482929923 0xa0a574c93915d1) (w 0x1a3c35f4c95938a 0x17dc2ed468f842a 0x1b3e36787188d7f 0x25a264bc69b048d)) (q (w 0x17442fe4c998c52 0x326664c881a9937 0x25da5c0c45b1701 0x303a639c39918e6) (w 0x182c3924c9d88b6 0x277630589dc8e4b 0x182c1cb84d30ab1 0x134e06c8430872f)))) (q (q (q (w 0x171a64fc40b102d 0x4e2650c8c9142e 0x20c2651c0210122 0x20d457d8477016e) (w 0xb0c3548939194b 0x32a630a82af194f 0xac450680b70f89 0x244c4d782c3091a)) (q (w 0x16642f687590eae 0x20d4652884308b6 0x20d23acc6150c5e 0x29e43a785ef08b6) (w 0x132c41d849709f6 0x6c441e849f0a32 0x8c01081ef0332 0x184430a882d12f2))) (q (q (w 0x20fc654880f0af6 0x1d6630a8ca70eb2 0x28c07a8acd023d 0x133c264883a959b) (w 0x1bd45378559099a 0x18544218a0d0922 0x20c441a84770c22 0x1ea422d8844994f)) (q (w 0x1dac41f81230c5a 0x2cf2654c3930722 0x11445df4cab855e 0x1e22656c62b108a) (w 0x210c5068415014e 0x1464288883c995f 0x26aa658c6110a2e 0xcac6584cb3813a))))) (q (q (q (q (w 0x29bc366855706d6 0x6640e94cb18c2a 0x200c241860e996b 0x329c41f48038c2a) (w 0x32de422862b0c5a 0x20bc40782af1005 0x2d9a65cc06700ca 0x32ee41a8477055e)) (q (w 0x26a265ec62b1419 0x1e22401ccbb1006 0x32e441a840b1966 0x210463f8832997f) (w 0x1f9c2cf859904d2 0x167e1958083106e 0x18cc337803d00e5 0x1c24385818104c2))) (q (q (w 0x167c26a85c50b92 0xdac17882f505ee 0x194c520891906da 0x124437d86ef0de6) (w 0x20d431883930aa2 0x20dc3f3882b1086 0x25e424180830c2a 0x6c441e403d8bce)) (q (w 0x1bd428c8cb105e3 0x20d41cc897718e6 0x32fc01e862f107e 0x26a424180430c2a) (w 0x32e44d5880312f2 0x32ec407805f0ed6 0x168413085c8807b 0x18f431981430d12)))) (q (q (q (w 0x6f41a880110306 0xdac1cb85590066 0x2464039807506da 0x1bcc3298a4114de) (w 0x31cc37d86ef0dea 0x20fc41a839912ee 0x18ac3168cbd1086 0x1dac401803d108a)) (q (w 0x26a402f80830906 0x20ac65d880f1356 0x10c30a88370fce 0x210a008ccb907de) (w 0xabc5df403384ce 0xf609187a908b6 0x4600880b11061 0x26aa039c3950aad))) (q (q (w 0xa5a008c01b0022 0x2c44d540758362 0x19d4327802a837b 0xc5c1ed81830696) (w 0x17240638491091a 0x19644d783f50b96 0x1ab435886d51232 0x210c13382c50d52)) (q (w 0x102c23b88371056 0x2dac3d4402b9062 0x21144198bbf08b6 0x102c015862b195a) (w 0x4430a883508ee 0x2dc418800f022e 0x2344d580a30f12 0x60e2298bbe8057)))))) (q (q (q (q (q (w 0x20ba17bc9871075 0xe1c41743518712 0xcac1988350872f 0xe741a143518c22) (w 0xd0e30883870712 0x15643b784cd05ed 0xbde30a8a6f0d9a 0x20d21edc4531069)) (q (w 0x10cc37382f70722 0xd441a1882f07b6 0x1ea4419883f107a 0x39c07a81f90362) (w 0x248c4bc81ed03de 0x8c418802b0c1a 0x18444d580b70042 0x2343b580d10022))) (q (q (w 0xbde20a88428057 0x210a1a1c267058d 0x25e45df43518c5e 0x99c48a897687b7) (w 0xf6e07a83da89ab 0x98c04d80410285 0x1dc06380c304be 0x18f431980290caa)) (q (w 0x20bc1c9833304d2 0xed41d7832b0712 0xf6c4198b630866 0x1bbc329865b1382) (w 0x1f9c415848d0df6 0x3443088615106e 0x11dc011800f0056 0x1e2405b88310816)))) (q (q (q (w 0x45c4ba89ab0146 0x135441f40298022 0x18ac31689791086 0x11443d4884501ce) (w 0x11dc015861508a6 0x1e2405b88310816 0x45c4ba89ab0146 0x25da020c0290022)) (q (w 0x18b4358883f135e 0x20a422d8845135a 0x20cc5b580f50f52 0x11dc20580290082) (w 0x2dc05188310f12 0x185408b89751356 0xa641a802b0022 0xae23b81bd1061))) (q (q (w 0x1854020c9230585 0x11dc4bb86fb1226 0x20c405187890816 0xbc44144077816e) (w 0x18ac42289ad164a 0x29bc03b81ef194e 0x25dc37d86f51226 0x8430886150732)) (q (w 0x1e2420584770046 0x4405b88310146 0xfc290835280ef 0x19cc1de8455065e) (w 0x195c369863305b2 0x2142cc809b0caa 0x172418a823107ba 0x9c06380c507ea))))) (q (q (q (q (w 0x1bcc32d86d51232 0x258c37d86ef0de2 0x9e20584770922 0x9c1c58393072d) (w 0x18bc422884304ce 0x3ec03b883f0c5a 0x1f9c4158071025a 0x47c3088615106e)) (q (w 0x2dc4188023001e 0x4401480a30f12 0x210c4898342804f 0x20fc246862f0df6) (w 0xe1c41783911952 0x8c30886150716 0x11dc05187890816 0xa408f80b71062))) (q (q (w 0x86c002403f8022 0x6b40fa83ad173a 0x20a40f781ed07ea 0x116c4d6880f1082) (w 0x184441c803d0eb2 0x1dac09187a90042 0x1b5437d8913004e 0x12443788a110dde)) (q (w 0x28c3c4840b007e 0x2dc4188477023e 0x32dc30a80110052 0x2dc0118021007e) (w 0x25f44194027906a 0x20d42258451007b 0x1854492803f8122 0x2c4418840b08ee)))) (q (q (q (w 0x1de04e8789106a 0x1ea422584530079 0x1dac3778123091a 0x258c1fc83990daa) (w 0x1dc422862d107e 0x1e2441884770816 0x26ac04e80910162 0x9c014811f0c2a)) (q (w 0x18441c382ef106a 0x18545ce403d8022 0x16641a8883e80ef 0x20f42f785ed0a32) (w 0xecc1c48833067a 0x21044b183f505de 0x20c436a8a1100ee 0x2c401f86ef0de2))) (q (q (w 0x26ac2488091011e 0x9c00886110c2a 0x21601e838b106a 0x2c43c4840b1061) (w 0x2144d5809b813a 0xaa042c835004e 0x20ca015c835004e 0x210424f83b3067a)) (q (w 0x20ec1c485930986 0x249c17784cd0b2e 0x258c1fa85cb0b92 0x20c436a891904ce) (w 0x2c437786f30f12 0x124404e8091011e 0x210c657883f1356 0x214422862b0c5a))))))))) (q (q (q (q (q (q (q (q (w 0x1854416803d0716 0x20d401380110c22 0x142c4bc40118056 0x21041d987631066) (w 0x165c2618593093e 0xfd42e585c9099a 0x26bc17786d51232 0x258c41d86ef0de6)) (q (w 0x99c1c889270922 0x18ac3168843107e 0xac3088615105a 0x23c0488011105e) (w 0x2743c488350136 0x25e2008c0b11062 0x23c5df892300ea 0x26c0088845007e))) (q (q (w 0xa641a802b0052 0x28440148b211079 0x211401f848d0de2 0xac30a809b0022) (w 0x1dc4204029906a 0x210c13382c113ba 0x2844014883f0c5e 0x123437d86f11226)) (q (w 0x1e240088845007e 0x274048808f0136 0x26ac01588350c2a 0x99c6084011804e) (w 0x8bc2f64027882a 0x26644d640298582 0xf631685748057 0xa5a01fc0f50891)))) (q (q (q (w 0x26aa03bc295046a 0xa52042c8390012 0xf8c63e409b81de 0x30e5a983e907d6) (w 0x31621480a10849 0x314061c2e70185 0x31e2298b62818b 0x3132042c0050109)) (q (w 0xf8c2c741bd892a 0x16c0f6422f87d6 0x1ea407684468463 0x3b6228845b1066) (w 0x2caa134c1b10529 0x5e40f742d98086 0x2b0c0f742f18062 0x25421f431583da))) (q (q (w 0x18bc5dc432f888a 0xd0e1f18bc28667 0x13341a8c6d51531 0x3c44d5435387ea) (w 0x143c1ac833e872f 0xcac51a43af8a2a 0x21641c8084876b 0x1d8a1dec2230525)) (q (w 0x253a1edc2b10c52 0xc9c00b43dd899e 0x1642212c081032a 0x17a2223c21b0b5a) (w 0x2eac3c644558b7e 0x142e0b481e889ab 0x148614a80930521 0x44a2cfc1c50ae9))))) (q (q (q (q (w 0x1ffa2d0c0d50902 0x16fe22485ad811a 0x96450b841f0f29 0x17b40cc8ade8bd3) (w 0x97434e464f8a22 0x247c57b8c3d0fc2 0x204c4c08af10672 0x194e23d87cb14ca)) (q (w 0x8f431683dd0fb9 0x1f84202860d0c12 0x1d1429f8a9a847b 0x2ab4496845b0fba) (w 0x2f7232ac7e10fc6 0x246457687dd0c5a 0x8f428b84f90e2a 0x1ffc183801b0caa))) (q (q (w 0x1f1c0778b030f46 0x10142bd84970ca6 0x2c1421e843b0656 0x30f43f0825d15e6) (w 0x2bc419c891f15ee 0x1f2c53288131302 0x21cc3a4423d88f6 0x163c10285971552)) (q (w 0x126c11e87df0b2a 0x10f4579860d0962 0x2bdc61e87e104ba 0x26045788339123e) (w 0x11ec3e58a651026 0x172c3888592847b 0x257c24f84cd07d6 0x8400d84cb0992)))) (q (q (q (w 0x152404683050ffe 0x2bdc12e823d0fb2 0x10f461e891f0fc2 0x18343048af30672) (w 0x2604578881314ca 0x8f6202847b0f96 0x234329cb870ffd 0x195657888130a92)) (q (w 0x1ffa32bc9131321 0x11241f4808d1706 0x1f2c17683bf087e 0x196653288131302) (w 0x8f43ff80bb15f5 0x100c2118443011a 0x1f4c578865906e2 0x1f2c53282ed077e))) (q (q (w 0xe741d089811026 0x16b4220465995e2 0xc1c00d83828cb7 0xc1c02e83828ce7) (w 0x1a2650181d28ceb 0xf2404684491301 0x19d43ff88131302 0x19d632c8af11026)) (q (w 0x176183805d070d 0x204c32c853f0b5a 0x282c221469d95e2 0x1c1c12a8b5a8da7) (w 0x18343d28b550bbe 0x97454646f38a7e 0x1bcc31787e1155a 0xfb43d180b315f6)))))) (q (q (q (q (q (w 0x1f4c221846307d2 0x298c3ef80a115ee 0x126c19c82ed1682 0x1f8c1828a5f15e6) (w 0xe1c17e869d0da6 0x14fc02e87ff0792 0x204c57886750cb2 0x1a7653289810f96)) (q (w 0x1f2c17683e90885 0x5342dd47098672 0x132424f81750b26 0x1d04554470b8986) (w 0x1f7c4f78aad0e23 0x126c0af8595048e 0xb8c191870b14be 0x2bcc3e9860d0e12))) (q (q (w 0x23c04680630f86 0x100c61e87e104ba 0xce40508af70f96 0xdf40598afb14ca) (w 0x1743ff83c90d3a 0x19d440986590a7e 0x14fc5d78af11302 0x5640ea469d95e2)) (q (w 0x1aa43ec89210992 0x18c3e182c507ba 0x183430483870086 0x101434e87dd0cb2) (w 0x204c2018c3d0fc2 0x260457886750672 0x2bb2384c7cb14ca 0x297c3e1815f13e2)))) (q (q (q (w 0x2bc430685490a9a 0x1f7412e87090e8b 0x30f43f084050d3a 0x19d419c88130806) (w 0x1f2c532898115e2 0x2cc05d87fe8e13 0x1c2457d47599026 0x10741918af70eb2)) (q (w 0x204c57882fd0806 0x1c4c5588ac4883b 0xca461e87e08e13 0x1e963e584cd099e) (w 0x57c401c75915f5 0x1c2437f87a5096e 0x153452f87c314c6 0x17401686110a92))) (q (q (w 0xf1c21b87ff0fbe 0xbf420e83c9087a 0xce432c881314ca 0x2bcc5828af11302) (w 0xb634e87dd0cea 0x204c201823d1005 0x8f418385ac847b 0x282c1df841d8886)) (q (w 0x204c532802d05da 0x19d419c87d30f96 0x1a42016caf11302 0x2d0453184430896) (w 0x1ffc17683c9011a 0xc1c17e8a5f0936 0x1f2c4098a65060a 0x2bc44c083390656))))) (q (q (q (q (w 0x1f7401687e30a32 0x19d45798b050d3a 0x24b42ca87de9007 0x101461e808f0fc2) (w 0x20e63e583c90806 0x1f7c1e38b411759 0x1f8c3f08415125a 0x1c5459384b690e7)) (q (w 0x2bec3d2878d02be 0x1d6400c8a6305da 0x30f420188f9077e 0x2bdc2a687c310e6) (w 0x20e43ff80ab00ba 0x204c53284b10936 0xcac32c87d30f96 0x2c1457889810672))) (q (q (w 0x1a743ee867515e6 0x20e6401802d0fc6 0x30c06283230e15 0x1d640478959093e) (w 0x18c1e48c87187a 0x152402e83870ffe 0x2604578881314ca 0x20e421e823c80bb)) (q (w 0xb4401805d14be 0x19d457983390d3a 0x1f2c4c08af10cb2 0xe64393402d8fa6) (w 0x16545f387de80bb 0x101424d87e30c1a 0x204c2018c3d0fc2 0x1ffc04787cb14ca)))) (q (q (q (w 0x2bec12e83870036 0x1f8448f8af70eb2 0x29944098403187a 0x18e578853f0f96) (w 0x2bc44098b870cb5 0x8f422140c39302 0x14fc03184230186 0x2bec12e805d0fba)) (q (w 0x1f4c4c08af10eb2 0x2c143f1802d0ece 0x30f43f084050962 0x204c201891f15ee) (w 0x1b202ec7cb14ca 0x10fc21183830ce6 0x30a031c4030a9a 0x30e1c0806d8846))) (q (q (w 0x100c02e833900c6 0x2604578881314ca 0x260202ec02d0f96 0x2bc402e83070b7e) (w 0x146434840639026 0x19663f187dd018b 0x1f84556825d1515 0x2bec32c86f30c5e)) (q (w 0xfb43ef8a630eb2 0x182422583e913ce 0x126c58287e30c1a 0xdf41b8832b0962) (w 0xce417680a115ee 0x1ffc3e58a6505fa 0x174183898100c6 0x1ffc4b28af11026))))))) (q (q (q (q (q (q (w 0x204c02e83071302 0x3164323405d95e2 0x2a4c2a94063965a 0x1f8455684cf0afe) (w 0x1a43ff43718c12 0x196e4cf857e8cb3 0x24fa33ac3070ffd 0x1ffa348ca870e82)) (q (w 0x2bc429f881312b6 0x1f2c5788a650736 0x260402e83bf0792 0x31c42bf439b9026) (w 0x1c8c4898a87150a 0x30f41908b250e5e 0x1a761cc860905da 0xe24379c01b0ffd))) (q (q (w 0x1c9e57886110e17 0x1c9c031c3fd00c5 0x299434e82e10672 0x1d9c3e987cb15e2) (w 0xf241d687e3005a 0x26041e387df077e 0x18a34ec7dd1026 0xb8419c83810c22)) (q (w 0xf1c2588af114ca 0x18e4c08813077e 0x1f0c0ae819d0c81 0xbec1c086c10a9a) (w 0x15fc00a832b0b3a 0x2a1c25b878d09f6 0x154c391890314f2 0xd8c5108609131e)))) (q (q (q (w 0xe643ea87bf15e2 0x14643e9802d0ece 0x1e9400c87fe85f7 0x18c176831105f6) (w 0x12c43e58a650d3a 0xe641b883bf0792 0x14643e9802d0ece 0xe6c3ee8b050fc6)) (q (w 0x26041e387df14c6 0x100402e83ad1026 0x204a02ec81300ba 0xbb2031caf10cea) (w 0x2d0c1ae8a7515aa 0x143428a81c300c6 0xf241e383bf093a 0x2bc42a2881314ca))) (q (q (w 0x100a0e1caf31302 0x255c2a28b430846 0x70c5c385be85f7 0x204c02e854515e6) (w 0x12c43e5898115e2 0xbec17e8afe80bb 0xf24031870a8387 0x29942a28af30386)) (q (w 0x18e4c08af11026 0x2bc20e1c237044d 0x204c4c083c90e16 0x15fc54a824686e3) (w 0x176c2f1859704aa 0x2bac37e84b68703 0x13d43f08381099a 0xff457b8afb02be))))) (q (q (q (q (w 0x1f0c3ff80ab0176 0x184429f854d0fba 0x1f4c578860d06e2 0xeb4582802d0ece) (w 0xf1c53187df0792 0x17403188131302 0xdc640984010f96 0x1f84133841507b9)) (q (w 0x1824316862b0fba 0x1aac4c8439b8c1a 0x2ac57b839b0e12 0xdc421e84370ffe) (w 0xf241e387df14c6 0x2c144c087d31026 0x18e3e5805d00c6 0x2bc4409841d087d))) (q (q (w 0x2f7457843719302 0x18c1b887d2883b 0x1e9458c86f489eb 0x101421183250926) (w 0x282c23082fd0806 0x1f741cc84f50896 0x204c5328609083a 0x1f4c3e5898115e2)) (q (w 0x18c02e802d0ece 0x96c0568afa80c7 0x1cbc57b8913150a 0x1f841cc87650736) (w 0x18c316862b0fba 0xb43b387d31026 0x17c4309402d80ba 0x127c09f808f0b26)))) (q (q (q (w 0xc8c4af8c6d0036 0xbec1b88a0b08ba 0x1f4c3e58a651752 0xb43ec83050a92) (w 0x1764c0881315e2 0x1f6418285490e15 0x1741e48af1005a 0x305a031c9811026)) (q (w 0xce424f82ed1946 0xf1c1df806315e6 0x1f2c4c08a6500ba 0x2bc401687d90a92) (w 0x328c201405d9026 0x1d2412e8c9680c7 0x2bdc3ac85c515f6 0x30f448f87e1155a))) (q (q (w 0x13340ac8063080a 0x1f7c24f84c30996 0x1f2c532860d0c12 0xb43ec83050a92) (w 0xce4579805d1026 0x1c4202ecaf11302 0x91c2c989ef0b2e 0x13243ff8159011e)) (q (w 0x257c12e83230036 0x2bdc1f48afb05da 0x247c22187590fc2 0xf1c47c823d187a) (w 0x2994306833900ba 0x15243e987cb1302 0x2bc401687d9060a 0xf24220405d9026)))))) (q (q (q (q (q (w 0x18c00e84230ffe 0x275c3e5898114ca 0x152440983050712 0x1f6402e865515e2) (w 0xf243ff423d805a 0x132c24f82fb0036 0xe243e58a65047a 0x2c8c5788549060a)) (q (w 0x17401687d90caa 0x24f2016c8131302 0x130c26584cd02b2 0x13243a0874a80bb) (w 0x4f4122802113de 0x127c2c98205011e 0x2bdc464825d00ba 0x182420c83eb082e))) (q (q (w 0x2bec20282fb0c1a 0xc142a48ba90eb2 0x2604016847b10de 0x8f6578881314ca) (w 0x9742e4815913e1 0x30f419188c90992 0x164c19c859705da 0x101430686091646)) (q (w 0x23c046875915f6 0x6c3ff80a115ee 0x15245d4823d12be 0xb423d886f060a) (w 0x2bc44098a651302 0xce403689d6864b 0x127c261832305da 0x2ea417d823d064a)))) (q (q (q (w 0x204c5328549060a 0x11ec437898115e2 0x30c201406d805a 0xb423d886f1026) (w 0x1f0a061ca6515e2 0x13fc0af819903d2 0x1d0434d8a79048e 0x6240c785cb0e92)) (q (w 0x1824266832309de 0x23242028a5f0c1a 0x232a11ec02d08f6 0x14d430288c5125a) (w 0x7b40d6828b0ada 0x184c00d838703de 0x214458184430ffe 0x9140af820f0f86))) (q (q (w 0x1b452f860d048e 0xcac20282fb160a 0x2bec61e88c904ba 0xce448f8af70eb2) (w 0x29944c08af10186 0xfa4016847b10de 0xc96409840307d6 0x1664465862d166d)) (q (w 0x2bb42e48517118a 0x27bc583874109f2 0xb423d86090d2e 0x5641924371880a) (w 0x2c143068371048e 0x30f4464825d0656 0x247c57b875915f6 0x231c20180c30672))))) (q (q (q (q (w 0x11ec43782fb14c6 0x204c5788981005a 0xc960368a5f14ca 0x16642b7862d1195) (w 0x2bb42e48517118a 0x27bc583874109f2 0x23121b8c6090d2e 0x232c54e8573125a)) (q (w 0xa5c2fa81c103b2 0x214458182930c26 0x9140af820f0f86 0x2340478371048e) (w 0x257c4ae801b0ffe 0x231c531823d064a 0x2c140368a5f0c1a 0x974195840505f6))) (q (q (w 0x1d6457d8c3d1192 0x30c19c891f15ee 0x204c201898115e2 0xb423d886f14ca) (w 0x23c00d813c8187 0x8bc2ca895f03b3 0xbec201849b0186 0x2604578881314ca)) (q (w 0x1b4016847b10de 0x126c2cb864e8187 0x24c42885950b26 0x232c22587ff01ee) (w 0x317457f843f01a2 0x183430483391696 0xb423d886f14ca 0x30c17e830700da)))) (q (q (q (w 0x8f64c0881315e2 0xc1c57985ad1645 0x204c57880c31302 0x27fc04787fe85f7) (w 0x8f417682fb0936 0xb423d886f14ca 0x30c17e830700da 0x1f0a11ec81315e2)) (q (w 0x21440698b0b05e2 0x297c5318b0515e2 0xbee57d802d08f6 0xc961238ae10971) (w 0x1c6a17dc29705f5 0xdc60cc84ff0cae 0x1124195837d05f6 0x117c3da808d0eb2))) (q (q (w 0x298c582802d08f6 0x23c0368a5f047a 0x2bc406183070ffe 0x26044b288131302) (w 0x204c06183070ffe 0x2bcc2df406d95e2 0x30c183898100da 0x16fa036caf11026)) (q (w 0x1b41768339060e 0x299440980c305fa 0x2604016847b10de 0x244c542406d95e2) (w 0x19cc2118b828187 0x299421d808d0ffe 0x21bc4c08af11026 0x1d1211ec02d08f6)))))))) (q (q (q (q (q (q (q (w 0xbee4648af704ba 0x2bec2028c3d123e 0x11241bd87590806 0x26044098a651696) (w 0x1b429f88c510de 0xc1e016847b15e2 0x30f417d423d847a 0x2bec5c180ab080a)) (q (w 0x10fc3ac87ff0672 0x2314183808d047a 0x204c532806d0a7e 0x11ec437898115e2) (w 0x1a2c0ea406d805a 0x204a11ec60d0c12 0x2bc217dc06d07fa 0x204c03683c90ca6))) (q (q (w 0xe0446443079302 0x1d6457d815f14ba 0xeb4306838b0642 0x260403683c7118e) (w 0x204c3e1802d08f6 0xe06379838286f7 0xf2457882fd06f6 0xdee409898100da)) (q (w 0xf2457884010701 0xe06409898100da 0x1d6457d815f021d 0xe041ce87770096) (w 0x344531837b05da 0x11144628a5f0f86 0x14fc2a4854d0a8a 0x299430683070c22)))) (q (q (q (w 0xb423d886f15e2 0x204c03683bf078e 0x1a02087c2fb1302 0xdcc309430784b2) (w 0x2d821bdc10f15e2 0x2c1c122878d04ba 0x161439d87370d36 0xcac46383ad0c1a)) (q (w 0x1ffc0558af7160a 0x23143ac8afb0792 0xcb452f8a63073e 0xbb417e806306e6) (w 0x2bc453283bf0672 0xb423d886f05f6 0x204c4c0806d078e 0x9761bd810f15e6))) (q (q (w 0x83c4288371052d 0x297c531825d040a 0xf1c4638373065a 0x2bcc582843d0656) (w 0xbf43ac8afb00c6 0x1b41df833905da 0xb423d886f14ca 0x260408782fb1026)) (q (w 0x1e34465425d95e2 0x12dc37f87130e12 0x297c3e18a6302be 0x15242a684cd118a) (w 0x256c19486110a7e 0x1d6400c8afb04ba 0x2c1417687ff05fa 0xcac5798339087a))))) (q (q (q (q (w 0x2bc453282fb021e 0x231c1df83c910de 0x204c4c0806d078e 0x2b8a087c02d08f6) (w 0x16140cc81a3040a 0xbee2a6861284bb 0x1b408784370701 0x1bcc48043299302)) (q (w 0xd6c1768af1086e 0x21bc53283bf021e 0xf24194802d08f6 0xdc6409898100da) (w 0xca457883790c26 0x15fc061873a86e7 0x178c2ed82550b2e 0xeb43048559120e))) (q (q (w 0xc84211838b118e 0x298c1b8839f118a 0x152452f83c70a8a 0xbf421b83730712) (w 0x43c194835b05da 0x29944c0806d077e 0x204c016847b10de 0x9740e940c395e2)) (q (w 0x1cbc3918a03150e 0x297c5828a630186 0xdcc1c485490a8a 0xeb430687c30096) (w 0x10dc21c83c7118e 0xbb41d0877705fa 0x1b41df810f06b6 0x21bc53289811026)))) (q (q (q (w 0xb423d8af10652 0x153432c83888187 0xd6c17682fd0186 0xefc08784370652) (w 0x11ec437806d0792 0x204c5788981005a 0xd541d4402d94ca 0x30e0588b1280db)) (q (w 0x1ac0e7875300ca 0x664015410f805a 0x182412c8ac084bb 0x8d415442fd8c1a) (w 0xca610282fc8553 0x2c41b8c0b713a9 0xde60168ae506e7 0xdee04e80a313a9))) (q (q (w 0x4b428c81f91189 0x17d408384fd1196 0xe0622484430656 0x15b427e8ad31391) (w 0x1c0c1c3832b159a 0xe0404889d50046 0x230c123815903da 0x1d44f78a790332)) (q (w 0x81435482970526 0x182412c82fd0582 0x3d41bd87950c1a 0x43c1bc88510c26) (w 0x94414b4381805a 0x2bc05a89d48737 0x184c1c08011073b 0x2c44ea4381805a)))))) (q (q (q (q (q (w 0x25ec1b9802c8743 0x25ea1c0c38106e7 0x47c07a8acf06e2 0x4f21b8c851005a) (w 0xe041b843c9811e 0xf9462f4381821e 0xc64200c449088a 0x1c0c57383148833)) (q (w 0xb405b80230042 0x29dc2b68612883b 0x2ae221ec38700f2 0x66422183ed0b26) (w 0x23c306843d03d6 0x20d4046811f0122 0x2b9c18a8159015e 0x9f420e89d50162))) (q (q (w 0xb408783790702 0x5e40a581b6887b 0x232a0bcc31505e2 0x112c2c985f1018a) (w 0x125424f86130886 0xc841cf88c50986 0x22fc1c3843d05da 0x234048808f10de)) (q (w 0x5e446183390656 0x275405780b115ce 0xde41c0827d083a 0x27aa0dbc02d021e) (w 0x231c107824913de 0xbfc26082ed1682 0xc540ac8179036e 0x18343048ae70672)))) (q (q (q (w 0x20d4058886f117e 0x10744ea808d015e 0xb41bc838104fa 0x2340488449021e) (w 0xde4087841d13aa 0x8920dbc38104fa 0x9262ca858f046e 0x6dc4bd83a10059)) (q (w 0xde41c0827d083a 0x9644f9410f821e 0xbc655f8794836f 0xb405880b71625) (w 0x2b921bccae5062b 0xb4087854d0186 0x163c11b85948187 0x8942ca4237878e))) (q (q (w 0x30a11bc3c7046e 0x43c2a68ae5016e 0x2d44d340c3805a 0xe0605c810f815e) (w 0xe8601680c308ee 0x18343048ac913e5 0x22842be84fe878f 0x6640d8832b0bda)) (q (w 0x2c0c14b84490896 0x1aac4268a791422 0xbf4160820f0d52 0x17221ec60d0c12) (w 0x127c0bc841505fe 0x18ac19e8293114e 0x184c22484430bea 0x2b5c21e88a90da6))))) (q (q (q (q (w 0x20c42a6860d0c12 0x23c433889d0742 0x269c04e87910122 0x2294016837900d6) (w 0x2a2a02ec0c308ee 0x17c422588a915ae 0x164c30984430b2e 0x23c048809d00ba)) (q (w 0x18343048831134e 0xde42a680c308ee 0x7ba02ec3a1005a 0x1c0a0bcc13b0272) (w 0x5e221ec2d105a6 0x1534035805d0162 0x1760168379087a 0x91c27f84b30ab1))) (q (q (w 0x227c4f78a7914de 0x2a1419686a90d5e 0x15b445183ab15ae 0x1e40cc86131142) (w 0xcac19e83390716 0x1c0c1c381ed03de 0x8c01080a3194a 0x47c1d0805d016e)) (q (w 0x30c23b860d0c12 0xde42a6802d00d6 0x3cc20e817880bb 0x1534035805d01ea) (w 0x1760168379087a 0x1e605b80b10ff5 0x11d402e8477112e 0xb202ec02d0186)))) (q (q (q (w 0x5d203cc97b00f2 0x30e26184cb0312 0x5d60af860d0e61 0x230a1d0c1a31185) (w 0x183414181a31746 0xdca1d5c05d1036 0x2afa03cc07908ea 0x17a441a437382be)) (q (w 0x74c16c84fe883b 0xb14354892114f2 0x183430484cb092a 0xb662a4805d1036) (w 0xc141bb8975017d 0x4741c440bf8612 0xb64461833d0802 0x22fc03c802d017e))) (q (q (w 0x3042a4832d10de 0x27540338c84817f 0xb419e840101e6 0xb662a4886f117e) (w 0xb21bbc09d13a9 0x96405f437b86f6 0x57c460837b0f2a 0x17440d81590482)) (q (w 0x2bc555811e817f 0x2d455e4441805a 0x110603c802d0882 0x3d4200837506e1) (w 0xb6446181a310a2 0x1e401680bf065a 0x15240ac886f117e 0x110441a815f1182))))))) (q (q (q (q (q (w 0x214205fc05d1036 0x112414b833d0742 0x1aa449081d30332 0x2443ca8259058a) (w 0x1834304809d011e 0x10c220883500f2 0x206c016806713aa 0xf1417642d980ba)) (q (w 0x111422482ff06be 0x230c19e8b430a22 0x21bc45f81990346 0x125427f43718a92) (w 0xb416c811e86eb 0x2af40338a7c85b3 0x23042a480bf05b2 0x206c03c802d02be))) (q (q (w 0x2fe220883500ba 0x1a841d0c1a31575 0x18442a283ab1186 0xeae02e881b0c1a) (w 0xbc601680a305e1 0x126412b81751181 0x231c19e85150286 0x81c10788c30c7a)) (q (w 0x68c0cd81a1041a 0x25240e882810332 0x182416186a91242 0x1ff445e886d0c1a) (w 0x50e1d5805d1036 0x1e401682f11579 0xb6405f8441106a 0x28e414240bf86f2)))) (q (q (q (w 0x68c4b7419b841e 0x1e1418387e88343 0x278435c80a70172 0xb403380430d86) (w 0xb42a4837f1602 0x6c3f9420d80f2 0x83416cc8850162 0xb405f847708f2)) (q (w 0x11dc16c802c841b 0x1e1216cc0bf08f2 0x2782178c7910162 0xc1e01680b9015e) (w 0x1a0435c83050995 0x1b0c4f0813f0272 0xeae01680670086 0x74c0cc81a31541))) (q (q (w 0xb1445086a91242 0x2443a98449067a 0x182412c83ab0162 0x10c05f84770c1a) (w 0x1e408e8b1b0792 0xb6403383070022 0x836016820d0c26 0x11dc10689e505e1)) (q (w 0xb416c8067017e 0xcf40d088a0841b 0x28ac0d18aca8343 0x183430480d101ea) (w 0xb408f82d9805a 0xcf4450805d102e 0x11dc57280790712 0x2282183c20d017e))))) (q (q (q (q (w 0xc1c2a2811f05b2 0x2b941068079005a 0x2fc23b805d102e 0x2fc23b8ad685b3) (w 0xb4051802305b2 0xe2420c838485b3 0x2d416c8830860f 0x2fc23b802d134e)) (q (w 0xeae1b986b885b3 0x4e409f89ab0996 0xf1418283aa878b 0x26ac23b80a705e2) (w 0x1aea1d5c0b70172 0x1fb411b81a30336 0x1ae406880f502be 0x15142a4811f0e42))) (q (q (w 0x1f944d5813f0756 0x66e05b80b90c1a 0x68c43f894b0509 0xe2c3f682370e42) (w 0x3d422584050a8a 0x100c1c4838301a2 0xb441698b1b13da 0x26ac09f819b05aa)) (q (w 0x2dc05c86090fca 0x17401682d906f2 0x2fe10680bf00f2 0x83405f80f3023d) (w 0x144203cc079005a 0x57455240bf8ace 0xd7c236415d82c2 0x15fa0b0c6010bfe)))) (q (q (q (w 0x68c321419b892e 0x1e408b802c841b 0xa1628b8510846f 0x4b216cc199165d) (w 0xdcc3f2437981f6 0xb405b80b100ba 0x2dc05383ef05e2 0x2dc4d542f1805a)) (q (w 0xb405c82f10162 0xdce107824285e3 0x1524182813f0185 0x41c1948292860b) (w 0x2dc18286b88653 0xb405c805d0162 0x128455242f185e2 0x125c58442cf859e))) (q (q (w 0xbc61788314860b 0x2ac427f8a810b09 0x125c0eb86830e26 0x7400f84ca83af) (w 0xeae0cc896e862b 0xa5a1e2c60912cd 0x1744f443ab8756 0x18240d0441985e2)) (q (w 0x119422241a18c1a 0x1514142444181d2 0x68c53788a10aae 0x26b44b786af0332) (w 0x18343048a2b0342 0x11dc178897b15ca 0xd0c3990832 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,1026919682631073927),(4,1026919682631073939),(6,80274013601808),(8,141299459285046),(11,515043509127709532471063355532),(18,589329584920792352575284904130),(19,38690090776634818378055705),(20,114859759356126423664803893),(21,576494841123651610),(22,1294431),(24,932341341543014542),(25,1116992766971658265),(30,9335137999664952508592),(31,986403780672577695),(32,175934075682944),(46,1433695),(49,972895730301157543),(54,941365585442832528),(57,13577380161132188786705),(58,1058448728716075162),(59,102816485294234),(60,1310815),(66,819754099772031030),(77,986391685037899933),(95,8892402629445961728170),(97,71939609680754869359984774),(98,37783101309056862642733130),(99,38689205305894383349112858),(118,4462650108677336520463327725068342),(135,117660026396758),(136,316941969976585266139402330138),(151,9798991907),(155,196819561537571),(156,106663836270726),(157,106664104706182),(158,106664641577094),(159,15234908294),(161,4442360239393704788145978411794438),(162,106663970488454),(163,106664238923910),(164,106664775794822),(171,107214464712872),(174,17115838850114959986196219847254360074),(176,77380587606835734288760988),(177,10846928735012546469894),(186,463922992180027439),(187,1035923583082487942),(188,8781523973630522933382),(191,7302553858654636807934968194465862),(193,3579091738698310991901),(205,13651113095330943262802),(208,6862697755510535495694),(212,10994520702001000833034),(213,10994736881380184383498),(217,102266259734699),(218,128654538801323),(219,576494840855183385),(222,1071983718195601507),(225,1103514961828012178),(235,298112943394403008346163708705078174367758),(236,13020586127),(255,833263249520951440),(262,481937390890770458),(266,11289668611578937106450),(274,837769598330101906),(275,1089971177462849682),(276,1089973376486105234),(279,133605831155925),(280,8781442908838572466311),(283,1269855),(286,34155991754766553991921678),(292,8966135548799832473746),(302,770185909185765402),(308,1058449279075868826),(340,1135011021960085660),(345,1414189110826229786),(350,100062001037350),(359,245127845437653925773738852358),(364,102814672379947),(376,1761375),(379,9150404769024406110233),(381,17181565103),(382,52230493716505),(386,11621966739224950030378),(387,589328375552165305186285469838),(390,963883583378350214),(391,1035941177416278150),(394,1071983720074961031),(402,31133455732201210855743526),(404,547226020586763806964074340377),(406,1071983718934585510),(407,120960977551507),(409,9187564047075276284112),(411,2028463814962558657141726528421898),(413,8892402629447102718157),(415,119860593524939),(416,128656686547147),(417,119861331804371),(418,128657491869899),(420,1630361895557636173),(423,1040450275608510665),(424,12655042961844489355320),(425,576918748397750328823617568824),(440,38385900741038269482062781359736610859),(441,93695994050526330485137446),(442,1630427866859126826),(443,87421443162208),(444,88520887762973),(445,10268442719),(448,12282224726),(459,6899902026121131114550),(461,842273747042099354),(462,12282224736),(464,15680214381902067785766),(469,56523849801498870038257678),(471,8781708649257623994538),(474,8781713157802973061195),(477,2312442308819152052944432278290450),(478,1094478076094660755),(481,5132066197314572635808930431828162),(482,20334764094),(483,1116976276847386662),(484,13020586118),(487,1089990970954121427),(488,981902380739747986),(489,1089988771796639890),(490,1089990970819895442),(493,235301998673951),(494,38690090848697359949873208),(504,309521584070567438007627341874),(512,68916852333301533960061082),(524,778286),(526,977399328853983289),(528,9187505488733100589209),(529,1026942225639678146),(530,70427603630808318149271692),(542,113812541137055),(544,1139531115805270173),(547,1121529913046163637),(554,940873120095347690419899826265),(561,8412710713539151020189),(567,138553297944732),(568,3023201),(589,128658297348290),(590,16242229475),(591,133056612294850),(616,111225898279994892151955529),(617,104575551798932480008347677),(618,896342341883292443312474710090),(619,13282196222757367775272),(620,16712081643),(622,1085494518957662409),(623,8892402627246200053929),(630,1080992019110232232),(632,1117024664621220008),(645,8781690607368437842089),(656,103366643761299),(657,13429788193594314162220),(659,106390195001530327535124559),(666,1080994218401956012),(667,9298226494919463903404),(668,1135039063399170220),(719,77380144857966262831521965),(720,10551947471814895312910),(721,2434178864865468816033824912195636),(722,13724936101522781667380),(723,13724936103172250435636),(725,9187573055923462799573),(728,1139544311555596466),(731,1117027414004367540),(732,1135041812513849524),(733,1135043461982617780),(736,114852675792889121291837497),(737,38690090848694061817790526),(775,237503102304318),(793,14351864145614343323654),(794,1860046026913366058),(795,14499438098204019736582),(796,14647012050793696149510),(797,14315123789751604543522),(798,14942159955973048975366),(799,13318846477486608433158),(802,833265998635532440),(803,633900564749477809754446954696),(804,2941263),(805,3547451),(806,38690238422652149052342334),(813,1616856045618741330),(816,3547421),(817,3383583),(821,963869287847886934),(822,3547423),(823,14499591230488700059682),(824,14647165183078376472610),(827,14942313105852063088706),(828,7158183480145334345862),(832,3800457151938784780302),(835,1914063929647382542),(836,1950092726666346510),(838,3186995),(839,16617053857906804222975521130776256530),(840,13688060629973029552153),(841,1860050425496748082),(842,4722789855323237048370),(844,1292567181674340390),(845,3547447),(847,4722789855323438268442),(850,14020102025499160502364),(851,9798991973),(857,4722875446807511941176),(858,86871217586206),(859,2028448957264014187361744988487686),(860,126453636186214),(861,133050705952882),(862,131951194325104),(863,77380587629364179128525016),(865,932332543839166510),(866,85771705958428),(867,3023183),(870,3481935),(871,2974031),(873,76472970792326687394119834),(874,3383639),(875,2842967),(876,12655042948649678766168),(878,3514711),(880,316950432973840416405763801162),(881,2842911),(884,3514715),(886,136349240836216),(891,1589841044790116432),(892,17181843691),(896,4612122917624391122975),(903,1878064824006230098),(905,3416427),(907,264948790558054204299589271594),(911,13466573562360965169186),(912,128652659441770),(914,4612208498113818263615),(916,24764219448),(917,8523269556600267137170),(921,3039535),(922,3039595),(927,15705358563),(929,3121529),(931,131406874820783),(934,136355885326525),(936,209465555796030),(941,316941063208429076372567580701),(942,8006463442074871758910),(943,228707009282110),(944,230906032537662),(945,235304079048766),(948,563003285842886718),(951,826976288808761382545797021775),(962,83572682702872),(966,13356005721448725102666),(973,1117024659184681049),(982,102266997989522),(992,68915929865480813025755282),(1010,95667310608430),(1014,102264380375098),(1015,316944992291134308760995618878),(1016,77380144857958016494444720),(1017,113259496652878),(1019,140754468774076),(1021,119856566419546),(1024,9003105606939157643476),(1026,1657454969027035249),(1027,128655545450667),(1028,1053945129088696474),(1029,1053958323832209555),(1030,1135006073687965820),(1032,102266258841646),(1038,810743601982406702),(1080,4722929496601049923646),(1089,138548264091772),(1149,12322934001327489499206),(1150,196819561537603),(1151,77380587579823482910359725),(1152,1157538917245329550),(1153,3383655),(1154,576512433510932506),(1155,1117019159009239136),(1156,2974017),(1157,4722789871266558337055),(1158,157236270161951),(1159,86447346669393529881428065),(1160,103366643826835),(1161,3547457),(1162,194072392745016),(1163,576512433108279310),(1164,3449209),(1165,25301090360),(1166,1094503917638443206),(1167,8412692696941886718105),(1168,3383599),(1169,12215238719),(1171,299615645461932319830211756057),(1172,1585320401054597151),(1173,42540427928838137853405614699615723720),(1175,10589007612394208985168),(1176,190773858123838),(1177,576512433510932494),(1178,70375052664846),(1179,227057741840443),(1180,227057741840446),(1181,316949224343254281396377288766),(1184,316946805790553202896428195902),(1185,194072393007166),(1186,4722803383716452892734),(1187,316949224232528778208664404024),(1188,3383611),(1190,38690090862203211029659704),(1192,544999332492329016),(1193,3481959),(1194,1914086473058533414),(1200,9445872510601608913116),(1201,4722803380417850900550),(1204,8590704702),(1205,8590704699),(1206,8781708627814261244046),(1207,576494840318345230),(1208,1094478076094898346),(1209,11179150281119902154766),(1210,87971601735822),(1212,12483739711),(1213,14631485535),(1215,86441664500193498298048526),(1217,11142315339769518088206),(1218,12483674175),(1219,9482671416007141482631),(1220,1094481374629748870),(1221,1396182408629731366),(1222,1135043461982617785),(1225,70375052918840),(1226,837771247731761298),(1227,1153060609203740843),(1229,1139543212648366288),(1230,8781695141208057634991),(1232,9335137999664885547210),(1233,9445854496203099275465),(1234,1139513522008596634),(1235,117657543163990),(1237,100065357119542),(1238,21475885115),(1239,3514721),(1240,11843386209406458495064),(1241,4722803383716721328190),(1242,10604257310),(1243,2744623),(1244,3449143),(1245,3121473),(1246,41377110018849265485556407881297526846),(1247,707150362641645626),(1248,3383643),(1249,2892123),(1250,2842939),(1251,3416379),(1253,12483305530),(1254,2064513),(1255,14630789210),(1256,14056842373115293548570),(1257,21475885103),(1258,9798991968),(1260,38689205292379186219532358),(1261,1139531116141191322),(1262,37783396492987540009639992),(1263,1153060608197214364),(1265,14362075215),(1267,133605831188693),(1270,14765744323),(1271,3383607),(1273,576494840922431526),(1274,140754468774108),(1275,3449175),(1276,28413003779752413135888410),(1277,316949224343168704756650131512),(1278,3468240117676453912590),(1279,133605831123122),(1280,176480206962750),(1281,3547439),(1282,2810191),(1283,1117010361103884343),(1284,1117010367546572857),(1285,9335079443522806939842),(1286,1117010367546597430),(1287,2892119),(1288,3416445),(1289,3514655),(1290,136345884762167),(1291,136351656443961),(1292,15828247737940170227804),(1293,27918336062),(1294,100066161844254),(1295,9445872513350522044600),(1297,2892079),(1298,1589804756476674062),(1299,4722803380417380991007),(1300,28723642430),(1301,117660227199034),(1302,842260551895662682),(1303,819742552953045055),(1304,100065357119551),(1305,6899902026121131114559),(1306,8781713157803979792559),(1307,12214599743),(1309,1139547611231699122),(1310,124524082349806156232982584),(1311,576494840318312462),(1312,3383631),(1313,316941969976585266140543533070),(1314,3416411),(1315,9445872513350522175704),(1316,2744607),(1317,16644055165),(1318,16644964481),(1319,2031745),(1320,14362353750),(1321,2941271),(1322,1044962120432017583),(1323,8781690611216728539278),(1324,11678236735),(1325,130857387450534),(1328,8929278060856559296542),(1331,981870487116439579),(1332,16309330130),(1333,140754200338616),(1334,72544330804451768110547086),(1335,3481969),(1336,1135026963334561885),(1337,1071985917487980717),(1340,3383659),(1341,990912328102273183),(1343,279802861550175750018283290641),(1345,3449203),(1347,3383667),(1348,93695551328666912121307183),(1349,4722929496600915460152),(1351,3121515),(1352,232756606401022289577106423822),(1353,3039601),(1355,1135028616361025692),(1359,102816753819802),(1361,134156726853683),(1363,2170465435547780508135207559380998),(1366,9298275992726473170974),(1367,17181761743),(1368,3416435),(1369,1697920838911410226),(1370,52229956780046),(1371,3121521),(1374,986375739971518560),(1376,576494840922431538),(1379,1135028616293875868),(1380,136349642858551),(1384,990912328639144095),(1387,963853888912826423),(1388,1117005962520502327),(1389,7896138796091527258207),(1390,13208332681418425950255),(1394,14362984543),(1395,129206979223647),(1396,316949224232528776009641082936),(1399,9335137999664885547178),(1402,8154447284909110681770),(1404,1360165706708410410),(1406,136352528539703),(1407,76472970792326687528386754),(1409,990912328639144083),(1411,3481963),(1414,1153060608667254965),(1415,1071960626908471438),(1416,316941969976585272188461531210),(1418,1103514963975757970),(1419,35063092006408789468790858),(1421,14698438810),(1422,9335079443521531822237),(1423,8080511661237051899962),(1424,14020102025498623565916),(1426,13577380167729594327120),(1427,3449191),(1428,633901773564594440842977575106),(1432,1153058409375531125),(1433,1153058408301527145),(1434,1094477526070542490),(1435,1153060608667230421),(1436,4722789855323438333978),(1437,977398780709625990),(1438,4722803383716721393726),(1439,17181843687),(1442,9445854496201354322089),(1443,1153058410180837545),(1444,8154384215269987958920),(1445,120410617782426),(1446,1094498968359362743),(1447,856686849419560108616812060701),(1448,1966209),(1451,9445872510600199250093),(1452,70730278001252019864174786),(1454,623997044324487282064988283088),(1455,1288081174434144285),(1456,141295566651488),(1457,38689205310399632647012378),(1458,287236849347507371761057022026),(1459,17247748158),(1460,1099011914909311159),(1462,133604756594739),(1463,111225898279994892219064399),(1464,106390195037559124554121241),(1465,14056995498251604688984),(1466,38690238350587407786033181),(1467,1103484725191131290),(1468,38690238436163497690366014),(1469,15235211423),(1470,1445725857519599708),(1471,16712081646),(1472,38690238400128653357416477),(1473,118761685926023),(1474,1071971074416656519),(1476,16980582638),(1477,69521204589670402503540930),(1478,69521167673662057521627225),(1479,106390195001530327535157327),(1480,13577380161132188934223),(1481,623996742240588306150480822446),(1482,8486331036855090659496),(1483,13208413754460270772294),(1484,77380440005868694613459113),(1485,1121530463808970968),(1487,1139547611231781084),(1488,8855486620552901755047),(1489,17181794511),(1490,104575551798932479471476767),(1491,74961333870937287085834423),(1494,76171477315282266889027794),(1495,16980517102),(1496,316941969976585265590451822609),(1497,5192910949640801730603416551030984),(1498,2854839791547371921672816589348388262546784444),(1499,1139543212715376828),(1501,1441222253663936537),(1502,175930450862136),(1503,436900847076180030),(1504,2596413376848972257368425701302301),(1506,133597307232307),(1507,38689795628729639025369150),(1508,134156726722611),(1509,576527280542253112),(1510,1878060425422848074),(1511,828762948696940713),(1512,103371275130783227987025947),(1513,2353044269854780335416785989156878),(1514,1508769654561849426),(1515,100949106390483070995275783),(1516,2596457948433337590067969590444111),(1517,17780534069267299817583672046115242063),(1519,819750798283751480),(1520,25569525816),(1521,100616992186414),(1522,106663836270735),(1523,4612231017210124419128),(1524,2332744531810993868252225357930575),(1525,102266259374174),(1526,911162559152462534475478999119),(1527,5192923331459046192104177575461058),(1528,120960976576587),(1529,13208337187768711700559),(1530,9445872511151029059765),(1531,3039579),(1532,38690238458685344117915710),(1533,184176788095032),(1534,118761685827667),(1535,68625776815219043325679982822327705674),(1536,8929206035155875692742),(1537,8966203116541158547657),(1538,9445818464107209760967),(1539,9445818464107209760944),(1540,4929214864481350121460823431430338),(1541,1139544311555875029),(1542,134156727894099),(1543,38690238436157450376413272),(1545,1117027414004367539),(1546,1860038329056813138),(1547,1071983720075436198),(1548,76473192018134937227346074),(1549,9335137998014275797193),(1550,1094477525197996179),(1551,1396214294936748087),(1552,846785747288966696202599587919),(1553,73148646126798443791212718),(1554,623994324130717185556325417147),(1555,8929206035155875668169),(1556,8929264583050610270409),(1557,120960977158219),(1558,8634067138824441004186),(1559,4908922546521090517159659309727938),(1560,13577380161131920351249),(1561,1094477526137757862),(1562,9445872510601608790221),(1563,16712081639),(1564,17181794535),(1565,75264524651118265860980930),(1566,9187505488733838868674),(1567,589329584920792354225089265858),(1568,1094495670428213395),(1569,1139547610493149365),(1570,1139547609687875765),(1571,8929070911221921120426),(1572,133056947904739),(1573,38689906390261073732845630),(1575,9445854495651665469621),(1576,9445854489604351516841),(1577,9445854489054595702953),(1578,9445854489604351467689),(1579,9335174030111171870889),(1581,77380144830929271703052433),(1584,1094478076094898330),(1585,1121529911972421813),(1586,626472924476854018960980017339),(1587,9445872510601608528045),(1588,73450729886136926427529384),(1589,1080992019110232241),(1591,633901773859764865120717177045),(1594,8929206035155875651785),(1595,977334451762331710),(1596,316950433453550340663367401560),(1597,995415378108162204),(1599,1094495119531794579),(1600,13761721485134651785282),(1601,134156727894067),(1604,3039575),(1605,24898437182),(1606,1080994218402029740),(1607,12618090912057635045463),(1608,103367400751576146292432966),(1609,8965991421517195591814),(1610,1562783159517790234),(1612,95663820357678),(1613,77380587629363629439811801),(1614,38690238436157450376380445),(1615,7895990143215137570841),(1616,113648177448561211071070304),(1617,14161559719),(1618,100064618602550),(1621,4722803383716721393711),(1623,9150404803109803728950),(1625,819742553624592438),(1626,1360181099871199246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908857,get4 s1908857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b5c31584211665 0x1a04503823d04aa 0xbc4433889d02be 0xb64122423d8832) (w 0x1aa449089ef03a6 0x184c3158a09058a 0x20c411e889f0a92 0x183430489db021e)) (q (w 0xb407a841915ca 0x132a11ec2f112f6 0xa5c2a483c90046 0x57c0cc8495113e) (w 0x7540e9878d02b2 0x1cbc3918a0314f2 0xcac19e88a1164a 0xca454b428590ce))) (q (q (w 0x28c01187910706 0x111404883e5134e 0x183430482850892 0x3d420c8ae500f2) (w 0xbc4454897b005a 0x8f408782f11062 0x11dc178802d0342 0x306414941a18732)) (q (w 0x1e408d81a0847b 0x20141c241a1805a 0x22842a28ae70a22 0x1abc0cc81a314de) (w 0x183430489ad12de 0xa1620c82f115ca 0xb661c289010801 0x2b942a28ae71746)))) (q (q (q (w 0x3d4433889d0653 0x1086178897b005a 0x8144908cb5052d 0x18245dd82fd0d52) (w 0x43c418445f8c1a 0x213407a845f0927 0x1840928791050a 0x1e401681a10ee6)) (q (w 0x1064178897b15ca 0x28c4d341a188ee 0x23c142c2fd0f22 0x20c44038293040a) (w 0x124a22fc0f5021e 0xa5c102808f050a 0x108402e80f508be 0xb40d0804308ee))) (q (q (w 0x2e12142c2f112f6 0x15145738511100a 0xa0c0cc81a31142 0x1aa4357894914de) (w 0x34407989a7135a 0x25ec572860d0c12 0x106423b82851456 0x25ea22fc2f1005a)) (q (w 0xb3a194c2f10652 0xd404382070a36 0x13f427f801302b6 0x29e40e8828304fe) (w 0x26b435489211292 0xc1c195810f1062 0x25ec572860d0c12 0xca445081a30fea))))) (q (q (q (q (w 0x219c0d0804308be 0x11dc1428a2b113a 0xb3e178802d0832 0x15c072807106f1) (w 0x405286510cbe 0x21c41880018c6e 0x9fc009815f006a 0x24844a481d10506)) (q (w 0x183430489ad0d52 0x278c03c802d021a 0x1fd420c897b0856 0x152444f82f110ca) (w 0xca445081a3059e 0x10c1428a2b08be 0x11dc44e88670342 0x15e20c82f115ca))) (q (q (w 0xe2416c83091579 0xbc44bd8ae5005a 0x396308886f117e 0xbbc2c983ad07ed) (w 0x133446385490992 0x81410788c10b2e 0xf744a885cb02b2 0x30420783c705fa)) (q (w 0xbc444c8ae50c1a 0x1ab448c86a90daa 0x28544648609135a 0x30ac27f41a180ae) (w 0x230c5058abd0346 0x125424c82ff0612 0x106401684c50992 0x2b942a4886f117e)))) (q (q (q (w 0x91a142c2f112f6 0xc241bb42478c1a 0x152412381590992 0xf742e588c1099a) (w 0x27bc1788ae50c1a 0x26b435689190d52 0x1e5450a88c90c12 0x68602b802d0342)) (q (w 0x15642d2834d1901 0xa142668ca10aaa 0x231c30986310bce 0x56410782070a92) (w 0x5d415e82451182 0x28540d08407081a 0x1064572860d1192 0x226445e886d0aa2))) (q (q (w 0x1aa453c89ef05e2 0x1abc53786ad1232 0x182402b8835135a 0x3940cc8af882eb) (w 0x14644618ae70a22 0x1064178860d0a2e 0xdcc2d140e580ae 0x135c0a0825702b6)) (q (w 0xd2c18b86770e1a 0x17ac2ab855507c2 0x183425880e50bde 0x248445e886d0832) (w 0x1aac50886a913de 0x18244d686af14de 0x50a072c05716c2 0xca40688abd001e)))))) (q (q (q (q (q (w 0x7540d180431186 0x2b94016860d03a2 0x22fc20c82f112f6 0x26b4354892110de) (w 0x184a0a0c60900ae 0x57c460854901ca 0x10641788ae50282 0x20d40ba85bd00ae)) (q (w 0x21c00040e580ae 0x74414180350026 0x43430681d304fe 0xbc44bd842b13c6) (w 0x3943fe886d0832 0x1aa44a48921005a 0x182403c8057135a 0xe2c08d83848003))) (q (q (w 0x2b9c28885170aae 0x6640d188c30a8a 0x26b43578a6f0002 0xbc457280790c12) (w 0x601680570832 0x39612980b50791 0xe6a0a0c7430bd5 0xf140ac81d10332)) (q (w 0x25ec07a886f01ca 0x15c17880011456 0x50e306802d0832 0x25bc02183290369) (w 0xa4c14b81990382 0x18343048143049a 0x21bc45f841900ba 0x28ac01680f500ae)))) (q (q (q (w 0x50e178897b0002 0x127c0eb80c31181 0xcf41bf837d1186 0x25c0cc88c70892) (w 0xa4c14a82051312 0x3d4437841900ba 0x20d44bd80011456 0x19c4ea80430286)) (q (w 0x15c178802d15ca 0x232c24b80c482eb 0x184c06185f51182 0xdf422588c3093e) (w 0x110c195833d06fe 0x262404b88c70892 0x28ac07a886f00ba 0x27540a1897b0002))) (q (q (w 0xbc40168ae500ce 0x10c1d5817500ae 0x3d420c860d0c12 0x25ec0008a2b005a) (w 0x201c14b40c585e2 0xbf43ca417581ea 0x8141e480a30343 0x20d402e817503af)) (q (w 0x22fc43783290286 0x28ac07a80c500ae 0xbc44bd802d0002 0x3140eb8292818b) (w 0x28ac07a8143106a 0xb402b886f0002 0x2312000c2f112f6 0x417888a308ee))))) (q (q (q (q (w 0x28c0d08ca48003 0x21bc10283c9016a 0x57c4604057805a 0x15a426480c5836e) (w 0x18240108023070e 0x429f84190c1a 0x4b20a1c2f115ca 0x1e41cf83a308c6)) (q (w 0x4178897b15ca 0x3120d0c86f117e 0x1824096846305fe 0x25ec57280790c1a) (w 0x21bc45f841905e2 0x164c46340c58f2a 0x48c23983ed17ce 0x110c0d08387018a))) (q (q (w 0x103c0a189d50122 0x232c03c860d0f2a 0xce401688c9175e 0x22fc437830700ae) (w 0x11dc50b883512f6 0x2b9429f86130c5e 0xdec1ce800105e2 0x1cfa02bc477005a)) (q (w 0x28ac0d0833d06e2 0x307462084490b1e 0x165c2cc88c7079a 0x24640e985c90332) (w 0xb1435486ad1242 0x1e540968267081e 0x232c03c860d0c12 0x18bc464897b175e)))) (q (q (q (w 0x2754021853f0c26 0xb402b806100ce 0xbc4572800108ee 0x285c1f840c58832) (w 0x81410e88c7106a 0x18bc4648297183a 0x66403389d50c26 0x14fc5d788cb12de)) (q (w 0xb402b80430c12 0xbc4572800108ee 0x2b1a0a1c4190c1a 0x1444222844906be) (w 0x28ac0d188c315ce 0x4844b781990286 0x182402b8043018a 0x106403c802d0c1a))) (q (q (w 0x14fc4bd8baf08ee 0x15e1788ae50002 0x14fc57380bf0709 0x2fe1788ae50002) (w 0x28ac068820d0831 0xb4178897b01ea 0x230c12e80be818b 0x46407a8a2b018a)) (q (w 0x182423b805701a2 0x25ec03c802d0c1a 0x2442c9405785e2 0xf242cb88a5017f) (w 0x8c5458be7134e 0xe1c133841508b6 0x48c1d187910f62 0x22a44338061024a))))))) (q (q (q (q (q (q (w 0x184c31788a7175e 0x81c31d40618a7e 0x1474418863302b6 0x9fc27e810f010e) (w 0x252453c832b03a2 0x11c35483071242 0xb0c0158043008a 0x68c0308773156a)) (q (w 0x1fd444e860d0c12 0x22a4433889b10ca 0xa4a015c53f175e 0x27bc122820502ea) (w 0x20c450482c50d52 0x1163068609021e 0x2b9c2108c7f15b5 0x184c317805d008a))) (q (q (w 0x25ec00082370a7e 0xbc402b802d15ca 0x19c1e689a6808b 0x228457383290892) (w 0xb40228a2b0056 0x10644bd8ae500f2 0x219c44e88990002 0xae11b82f100ae)) (q (w 0x254409082670f21 0x1a9422d84890f62 0x284401588a50b32 0x22a445382c30d56) (w 0x184c31780571132 0xb43068609175e 0x2b94000853f00f2 0x13342ed400185e2)))) (q (q (q (w 0x35c04c80fc8057 0x1162d48b68805b 0x892023c4e70add 0xd5c11a8513050e) (w 0x15e29485fd0bfe 0x17fc21b82870a25 0x17ec57a405d8bfa 0x19e281861280c3)) (q (w 0x180403cc2890889 0x1414309406180c2 0x265402e806700c2 0x30f419188010bba) (w 0x25c02b82d505da 0x18ac2d485910b1e 0x1746324061845e 0x1840aa84ad044a))) (q (q (w 0x163c04b8057045e 0x15e31585a90b22 0x1f04295829f0bfd 0x176c4ca82330956) (w 0x15c31585df168e 0x16442c782d5012e 0x1543b340578b52 0x12c3b8405d809e)) (q (w 0x24ca02ec05d0f9a 0x2a2464c406180aa 0x266312852680cf 0x23c2062c18b0bb9) (w 0x264a06bc61d0c4e 0x18945b740fd8c52 0x6a431e867e821f 0x215400287ec8243))))) (q (q (q (q (w 0x56e07a82968287 0x5d609d813903d1 0x2d8a0d0c157000a 0x15345ac41a98812) (w 0x7ac5f281e8836f 0x81e1d98b6283af 0x75a0a1c0090285 0x240d0420d8a42)) (q (w 0x6840d6820c8343 0x2872112c7cb0fae 0x93c0f442378562 0x8940d081c1048b) (w 0x1f1c137826b14b2 0x18443eb82370556 0x240e28678848f 0xed41b542578006))) (q (q (w 0x1aa428c8a410fb6 0x183430582c70e4a 0xf5212ec599072a 0x19e2142c43907ca) (w 0xaac3e387cb0152 0x1ad215eca59046e 0xaf2167c7d7000a 0x91c12b82cf038a)) (q (w 0x8dc137826b14b2 0x1f5c3e582ab0f8e 0x1f5c00482ce848f 0x115c5f08b2084af) (w 0x1f34021825c857b 0xfb42db425d80d2 0x1f8c167c6030bfe 0x87c0f787df04ba)))) (q (q (q (w 0x95433c829102de 0x1d9c3ee87e10f96 0x7140e381f103e6 0x97612b87c7037e) (w 0x182c19889d11641 0x97412242d98c1a 0x9163e38257035a 0x2ab412ecab30b8d)) (q (w 0x81410f87df14c2 0x171a178c7e10c16 0x1f7a0a0c60b0282 0x5042cb8aad0b22) (w 0x1f6c3f1851905e2 0xa420a0c7e1099e 0x1f740a0829f049a 0x152c2a087470fb2))) (q (q (w 0x95c0d682450a8e 0x9543e387cb048e 0x9cc1358a590556 0x2632122c23704de) (w 0x17b2123c59113fe 0x9ae22b859713a2 0x7a2122c2b10489 0xcc4521426f8a82)) (q (w 0xbc6306860b0726 0x2f4a17ecc170619 0x143c28884950656 0x8e414842ff8c1a) (w 0x62c0c381e8860f 0x182c1d981a88613 0xc5e4aa86e68353 0xca602182f1145d)))))) (q (q (q (q (q (w 0x14d219cc29f188d 0x17fc0da835f0a82 0xcf630889970c02 0x91405280a31965) (w 0x8cc18340a3855a 0xe4c1cc8890848b 0x114422987bc860f 0x31e30580c68697)) (q (w 0xdc645c84150f25 0xdaa1b9c399124d 0x14942b843779482 0xdee198836886f3) (w 0xdf608f80b71465 0x36032805f0019 0xdfe2248b4b0681 0x20f21c2c2ad0ed5))) (q (q (w 0x2c45184387855a 0xab400843998172 0xe621cec6130737 0x1945184399816e) (w 0xdf6058837d073f 0x2d8a1d1c547075d 0xab441943ab88a2 0xed6157881c875f)) (q (w 0x13221e2c0f50529 0x89c14943c78a86 0x116c45d4227953e 0x160a1a5c34b0f66) (w 0x1cfa1eec6e51506 0xa4a1f0c53b0a7a 0x17fa0ecc11f03b2 0x1b6464743f18b52)))) (q (q (q (w 0x101e0df829487ef 0x18d2206c35f0a69 0x2c842ca874f14c2 0x6643ed849b0a32) (w 0x244047829700ea 0x10663ec87cb011a 0x1086491839f023d 0x6c41d1443781ce)) (q (w 0x117e156883a8747 0x1ea2231c2ad0109 0x151c4b64473855a 0x1226008861288ef) (w 0x1b9c36688fb146d 0x20bc17a83310866 0x152c2a6883f08be 0xe1c30684890a82))) (q (q (w 0x3d4419802108ee 0xe5c068837d1062 0x114c51b437d9246 0x3d4419837d072f) (w 0x248c1cf8473055a 0x14521bec421086e 0xab4422439f8362 0x112c15680ec8843)) (q (w 0xdf4078811e81db 0x3b60768a36886f 0x3b451b8329075d 0xe1c048837f068a) (w 0xdf407882970362 0x10dc02f838500d6 0x269421040ed9246 0x3b61be80f101da))))) (q (q (q (q (w 0xdfa194c39708e5 0xab442043458122 0xca41788a36872f 0x6c41c38345075e) (w 0x10c1be80f1052e 0x17c1c28a2f00d6 0x23c0768923086e 0xd2c53840ed86fa)) (q (w 0xca628c87da85e3 0xdf62ff840d0c01 0x8da05ecb830179 0x840f640ed81da) (w 0x7cc12b440d8036 0x282c236443783ee 0x12261f68b1d06b6 0x151c0a581510449))) (q (q (w 0x1f42249c1c9038e 0x1f8c07b859304d6 0x3440eb80950f46 0xa5c0e2829d053e) (w 0x9ae3e5821f0522 0x17742ef83231741 0x128630c85548937 0x26a259c2e70751)) (q (w 0x2fd44b0409b8542 0x122430144d78a4a 0x14f42b844898bfe 0x14ec47f44ef89b6) (w 0x16d414d85fe89eb 0x18a41568b3c89fb 0x62c2bc45038002 0x3f612c80fc8a0b)))) (q (q (q (w 0x147616180011401 0x150430945278c52 0x18b42938a590a6b 0x8e42ee45278fa6) (w 0x10ca2a9c5b50c0e 0xcf430945678662 0x18b42ff85250522 0x15b61d382ec8ad3)) (q (w 0x110a2b4c29b0ad1 0x192425a457381de 0x167632d84b48afb 0xf546008003061d) (w 0x16960d184fa861f 0x24722d6c4510fa1 0x13122dfc3230636 0x26dc0ea45e989c6))) (q (q (w 0x18d6346863a8c13 0x292c465862111ed 0x1e1420786ec8c6f 0x102420787948c77) (w 0x1e7c20588c88c83 0x10543c846418c82 0x2f543b746439132 0x192624b860d0766)) (q (w 0x19063208643114d 0x2e2a321c0b30d69 0x1652327c403063a 0x23c11446518e7e) (w 0x151c309465384a6 0xeb437484d28cab 0x323c64485848caf 0x6240f646598766)))))))) (q (q (q (q (q (q (q (w 0xaac5df4189831e 0x197e17a89628cb7 0x10d2339c2ad105d 0x18341988497062e) (w 0x12ac21385da862f 0x109e17284af05d6 0xa4a339c54d0ce5 0xab441846758792)) (q (w 0x19fe2a586128cef 0x1a06225844305e1 0x1d1a24fc2d7093d 0xb54651468b85ae) (w 0xd0e1fe83428d1b 0x14da142c0950509 0x14ec19d43fd895a 0x14de2a38a348677))) (q (q (w 0x13f2199c53d0665 0x18ac1f844fd8c56 0x1a761d28c5a87e3 0x137a350c4811749) (w 0x186459244df8a7a 0x1abe29d8bae8d57 0x1a92360c0090f81 0x186459046a58c2e)) (q (w 0x1bce23e8c8e8db3 0xde2285c54b0a15 0x18ac2a943798a76 0x1bd623f8b4e8aa7) (w 0x309a37ec47f0edd 0x12044bf4703863e 0x1c2623f8c208903 0xf6a242c4850229)))) (q (q (q (w 0x18945c743db88f6 0x1c3631482c08e17 0x2eb2388c9ed16b1 0xb341dd472794d2) (w 0x1cbe1758c6e8777 0x168a398c62b17dd 0x18945f645a3894e 0xf0e16a83c28e87)) (q (w 0x10020c1c2ab0305 0x4cc09044019636 0x1d161568bba8243 0x6da24dca6b0935) (w 0x187c49d41b78a8e 0x1d1e31289408c3f 0x9a3a4c48714fd 0x187401440278c42))) (q (q (w 0x1d2e157896e8053 0xaf20aec13102b9 0xab407e42bd8c4e 0x1d4e4f68c2e81fb) (w 0x2623acc48317b5 0x14f44de409988f2 0x1dae19f850c8ecb 0xde2360c1570d81)) (q (w 0x18b426b43798c5a 0x134631284d089af 0x324215ac2b50901 0x106c63a448188fa) (w 0xae615c84848edf 0x1cba242c4790e15 0x18b4594470b8c56 0x60e23a81828e5f))))) (q (q (q (q (w 0x1d1a3a2c6270e89 0x11fc3f7474788f2 0x1e462a18c088ee7 0x2fa23cfc61d12d5) (w 0xb545da47a58906 0x1d9631487648f53 0x16420a1c8550285 0x295a2ddc9ff0b76)) (q (w 0xecc06347b18a96 0x18343058b80818f 0x22541c987808f7b 0x6a622881a88f03) (w 0x5da3e0c4ad0ed5 0x32720bbc2290006 0x13c2114c60d0c16 0xfe23e1c4c5182e))) (q (q (w 0xbd4267835186a2 0x197a3e5c60d0c16 0x143a32fc3910c16 0x19ec0b141b38366) (w 0x3940b7813882c7 0x2bc05a817881cb 0x1ddc1ca88888cf7 0x1a603486b48fd3)) (q (w 0x1bb23f7c4cf0fc1 0x1fd646b80050012 0x19ea17ec2fd0995 0x22a23fec43d00d6) (w 0x13fa3ffc8a50b32 0x6a444148038662 0xaec35a41a98d76 0x87c12348058fca)))) (q (q (q (w 0x31a40c28c32900f 0x79c12582909027 0x14004813e902f 0x85c360481d8952) (w 0x20e600481389063 0x133c2c08a930aa9 0xbfa2aac60b092e 0x1d9c3ef87cd072a)) (q (w 0x21ce33f873e85ff 0x221629080f90529 0x1f3c3ec8a6117e5 0x227620787ca9137) (w 0x227e0d885470419 0x1ad2450c16f14b1 0xa52451c09f0152 0x1aaa47cc831053a))) (q (q (w 0x7aa47dc6d9156e 0x23e414b48ff83f2 0x1444624851291f3 0x24860108c329203) (w 0x1ad2060c0c104f5 0x24b63d889258036 0x143c195826b093a 0x183430584930a6e)) (q (w 0x151c15587c70362 0x20c413682528927 0x127a49dc7d704ae 0xbbc19584cb0a6e) (w 0x71c021836d06d6 0x152c0d681e903de 0xe443e9493d8c1a 0x17741368436927f)))))) (q (q (q (q (q (w 0x1f7431784db0aee 0xe2c52c854b127e 0x132400f8678927f 0x152c52d81ad0f62) (w 0x1b1c49e467982e2 0x1d9c305893f1862 0x7a40e2897103e2 0x1f1c0d681710a96)) (q (w 0x23414746c78556 0x1f3449fc069043a 0x1f7433c84cd0d8e 0x1ec40f48437038a) (w 0x95c0d6854b02e2 0xaac3e3827104da 0x7bc0e2893e9283 0x24fe0d6854d03d2))) (q (q (w 0xe5430587290d55 0x252e5c487e28e53 0x7bc4a7c01b00dd 0x29624a8c1ad127e) (w 0x24fc3e64955886e 0x1b1e15587c70d8e 0x2544308824d0bbd 0x6b40e281f10522)) (q (w 0x1ad24abc2ab0f8e 0xa5c00d8959811a 0x18442ef824d12b7 0xc8c4ab81e903ce) (w 0x29640d686c709da 0x1f7415587c7099a 0x256c3e344ed8296 0x93411b46c78556)))) (q (q (q (w 0x26bc24587d292af 0x178c2c084050e72 0x17fc3f0844b0b2e 0x1f8c26684cf0c06) (w 0x183430586ab0ab2 0x256e3ed84970fba 0x17fc55684ed0bb9 0x1c8c54385810b2e)) (q (w 0x125c1ca895712b6 0x1f6c3ec87cd040a 0x151c2a5854d0522 0x25543ee81c70c22) (w 0x1f7c0f8876702a2 0x7140d6823712e2 0x25424aec2ab0f8e 0x48404186b502de))) (q (q (w 0x2f5c3c684fb066a 0x6e430687c914c2 0xabc52c839500e2 0x7140df823712e2) (w 0x29e452082ab0f8e 0x25543ee87e30a32 0x24f2038c7db02a2 0x12143e9412182e2)) (q (w 0x16042cb86050896 0x29840388291040a 0x2a1c4d781210fb2 0x71c391872d1482) (w 0x5444aa87dd072a 0x8dc4b887df14b2 0xaac3e381c5037e 0x16042cb85fe8243))))) (q (q (q (q (w 0xa443f082050c56 0x29840388559099e 0x1f7c1ca860b0242 0x8dc52c81ad12e2) (w 0x71c54382ab0f8e 0x6b44b8849d0a1e 0xaac3e3823714b2 0x2572038c1c70962)) (q (w 0x1c652c807103be 0x56424d87ef096d 0x165c49281e7102e 0x148453082050b02) (w 0x154430885470522 0x1f1c4b887df0962 0x2a1c03882250556 0x8dc0a581511206))) (q (q (w 0xaac3e38a59035a 0x8144ab895a80e3 0x145c2a881e50d8e 0x1143ef86110aae) (w 0x151c3ed86ab0fc6 0x1f8452c868b046e 0x182c1ca8559099e 0x1282090c2ab0f8e)) (q (w 0x133c27d8a790e46 0x77e3ed851914c2 0x64c0a2821d04a5 0x7962628a5b062a) (w 0x27ea0efc1df0fc1 0x1f8452a840f05de 0x1cfc12b82710326 0x164c2ca8a9f0b2e)))) (q (q (q (w 0x2cc048808d0f9e 0x182c10f840d0d6a 0x6b40d882370c1a 0x95415587c714b2) (w 0xd4219ac0a30f06 0x2cc3f087cf081e 0x133435a82ef1276 0x131418a84cb03ca)) (q (w 0xaac3e3860d0c16 0x796051878304aa 0x103435a808d153d 0xaac3e381ad04ae) (w 0x18b42b8435194b2 0x145c55684cf0fba 0x1d0427d85c90b96 0x182c36d86d5160e))) (q (q (w 0x27743f1449b8fc2 0x184c221844b0bea 0x126c37987d10526 0x24404687cf081e) (w 0x1f6c0cc821d0166 0x1f7c051878304aa 0x127c0f287d914c2 0x6c411b81ad03da)) (q (w 0xcd452c82ab0f8e 0x7961a881930fc2 0xcd652c840d0d69 0x2ab426785690fb9) (w 0x1f1c30585c90b96 0x8ec3f082550556 0x126e127823686a3 0x79624d81e50669))))))) (q (q (q (q (q (q (w 0x79419ac2711275 0x29640d682370936 0x1f1a0f2c2ab0f8e 0x97219ac2ab066a) (w 0x91c0ef425d8c16 0x6b40f18831066a 0xaac3e387d70332 0x1f7434585470bce)) (q (w 0x29642a587d90a82 0x91e5f085ea83bf 0x91a24dc6c703cd 0x1f7428c82550c16) (w 0x29642a387db0a82 0x16c3948766848f 0x92c4ae81e70d6a 0xaac3e382910a42))) (q (q (w 0x1f6c2a087dd04aa 0x29642a687cd0a8e 0x10143de87d28943 0x146412584ed0bb6) (w 0x115c16c44ed8fba 0x1f4407b86b485b3 0x3440b782d985b2 0x1e8c27682970936)) (q (w 0x165c250829d038a 0x9140a08257048e 0x1f6c3ec87cd03be 0x1a2c2a5854d0fba) (w 0x1f1c30885410a8e 0x179c52c82550556 0x1f1c06882d88283 0xa743d182970556)))) (q (q (q (w 0xa5a0efc2ab0f8e 0x1a415e87d101ee 0x29640d681df0f9a 0xaac3e3829d0f46) (w 0xcac135849c83bf 0x18343058a730a1e 0x7140f481710392 0x91e15587c7035a)) (q (w 0x1f6c0ef8b7f0fb9 0x7a400e824b048e 0x9ec0d681c5161e 0xaac3e3823904ae) (w 0x50452c80a304aa 0x19e42e98940803b 0x25420efc2ab0f8e 0x89414881f10496))) (q (q (w 0xaac3e38151035a 0x91e00e814114b2 0x2ec3e7840f1795 0x1f7c556808d0d6a) (w 0x954305873f100e 0x1f842f380a30f06 0x296415587c70362 0x1d041d68c1484d7)) (q (w 0x133424f85cb0b26 0x1f3c52a84cb081e 0x23435a80bb0046 0xa4c0d8826b02e2) (w 0x1f1c306860b0522 0x28c3c182550556 0x1bca135c7e114b2 0x8ec13542bd881e))))) (q (q (q (q (w 0x91c418825704da 0x1f1c3eb8141003a 0x7c44a7401d8556 0x24fc10b822503de) (w 0x29643eb8831035a 0x95a0a0c2ab0f8e 0x1c8a112c239053e 0x16c3b3812100e2)) (q (w 0x25743ee88170d6a 0x1f343ec81410a82 0x9ec49f81ad03be 0x85c10e824b1062) (w 0x89452c80a30fae 0xaac3e3801d0fc6 0x1f6448d835080b7 0x182c3ef849f0996))) (q (q (w 0x95c3f0840f04aa 0x2952090c0a30f06 0x164c39f83ad06a6 0x1f3c20781210b62) (w 0x2ec01187e1067a 0x95c35a83350476 0x6b40d8808d049e 0x89402d82910526)) (q (w 0x182c52c801d0fc6 0x95415587c70c1a 0x7a200ec0a30f06 0x29640c5818703ca) (w 0x22743e7405b803a 0x103c17a89468243 0x2ec32141418c16 0x1f743ec87cd0242)))) (q (q (q (w 0x16c2a0854b0a9a 0x741388a590fc2 0x76051878304aa 0xdf41678c8d0b6d) (w 0x1a2c18584c880b7 0x7411b41218e7e 0x61e21d8884803b 0x3e20efc0070d69)) (q (w 0x77c3eb8b1d1416 0xaac3e382950a42 0x1bbc530869281f3 0x3ec0c3848d1202) (w 0x1f7c14a860d0c16 0xa44102823712e2 0x61e22582ab0f8e 0x1e8c23282070fa1))) (q (q (w 0x1f3c2cb85f7030e 0x1014191841b0bba 0x1f7c315801d0c16 0xa54068823712e2) (w 0x3e422582ab0f8e 0x5bc4ae895083cb 0x1ad40e68a5903e2 0x8dc15587c70206)) (q (w 0x102c0548782839b 0x61c35a84030f9e 0x17dc41881cd0f46 0x177c275831d0b2e) (w 0x1f5c3ec81e50bc6 0x25c414285210c56 0xaac3e382950522 0x2a607c801d046e)))))) (q (q (q (q (q (w 0x178c18d8a5514b1 0x3e4054818789c2 0x1f4c3158237003a 0x153408787cc8153) (w 0x1cdc52c8a6f03ae 0x29840c780f98b02 0x14b429488310fba 0xaac3e387d70a66)) (q (w 0x77c10287df046e 0x3e20e6c4cd0a2e 0x20c40e3852b14c2 0xbb427384eb0fba) (w 0x178c26687d3039a 0x25c43ef801d0fae 0x77c1488205046e 0x18042d985970a42))) (q (q (w 0x1f1c05486030a2e 0x3e63ec862b0556 0x77c52c81b70c25 0x1f4415587c70a42) (w 0x106c3e78b15018e 0x25c43ef852105c2 0x180414a80d1046e 0x1e8c31584050152)) (q (w 0xcda0dbc2ab0f8e 0xec1c8845308b2 0x13e427d8491091a 0x29bc58389af09a2) (w 0x29842c087370e72 0x14b429487dd0fb6 0x1f5c0db82ed068e 0x183430587d50f92)))) (q (q (q (w 0x77c14882050fbe 0x18042d985970a42 0x18ac05486030a2e 0x1f1c11b89710fb2) (w 0x3e420287a30556 0xbd41fd403b8fa6 0xe0c36e83b30f9a 0x2ec01187390f9e)) (q (w 0xd7453085810036 0x8dc30683590a52 0xc7c2f140f98fbe 0xc041c141b78642) (w 0x1f40388766839b 0x43c0e381cb0e46 0xc9c3ee88310fa6 0x178c26684e709d6))) (q (q (w 0xbb40db801b0a2e 0x26c3e886b501f2 0x180c2cb87d90076 0x1f5c4b88291040a) (w 0x18042d9852103be 0x18ac15587c70152 0x160a038c01d046e 0x1f3c1d987091912)) (q (w 0x1f5c0388405187a 0x1ad407c81df0fbe 0xec04d87d10a42 0x180c30085970fb2) (w 0xa44102862b0152 0x8dc15587c712e2 0xecc1ee843480e3 0x1dbc0e687cf0656))))) (q (q (q (q (w 0x6c0db80710f9a 0x1f4435a80f905da 0x1f5c3ec803b0136 0x25c43ef801d0c1a) (w 0x3441488205046e 0x180c29081df052a 0x2a430085b30b2e 0xee15587c70c56)) (q (w 0x743eb818705d9 0xffc1864071846e 0x314c0b584c70046 0x14a4418849f09c6) (w 0x2abc03882e10a66 0x180430185b30076 0xa4429081df0152 0x1f1c11b87d712e2))) (q (q (w 0x19fa01dc62b0556 0x79a038ca590c56 0x178c04dc18f124a 0x594129808f0c56) (w 0xa6c14f825714b2 0x8dc15587c70076 0x23c04d40a9803a 0x95c52c816504a6)) (q (w 0x1f1c01d829b053e 0x26e00e82370556 0x594129808f0d69 0xa6c14f825714b2) (w 0x8dc00e82ab0f8e 0x110c3e840f98076 0x1f3c58a8a610cb2 0x183400d80bb08ee)))) (q (q (q (w 0xaac3e38c330fbe 0x8dc1298205011e 0x17742fc80f9003a 0x1f6405484050136) (w 0x594129828900e2 0xa6c14f8a5904ae 0xaac3e3862b0076 0x16e201dc237003a)) (q (w 0x7ba038c21f042e 0x26e3088a5902de 0xfac038802104a5 0x1ad400d809b0bba) (w 0x8dc00e82ab0f8e 0x2554635409b8076 0x85c52c87b103ce 0x1f1c00d88a104a6))) (q (q (w 0xc8c11b801d0556 0x10dc137409b8136 0x26e04d86b48153 0x79c49d895d03dd) (w 0xaac3e3801b02de 0xca207cc6b5046e 0xb9c29c872505fe 0x1d9c2cb85b9072a)) (q (w 0x63c0fa87cd0bc2 0x7bc0f4804300d2 0x52c04d803b0fc6 0x81415587c71866) (w 0x2a43ee801d04a6 0x3e40a6823702ca 0x1cdc4a9889a80d3 0x29841f385810c9e))))))))) (q (q (q (q (q (q (q (q (w 0x1f3426685970b72 0x151c2f185df0fb2 0x1a4308854b0a9a 0x30cc12987df040a) (w 0x1f1c07c814d02ca 0xec11b801d0556 0xee52c809b03be 0x1a610e808d052d)) (q (w 0x8dc15587c70076 0x1f1c03482368077 0x8435a40698556 0x7411b825300d2) (w 0x1f3453081408137 0xc423b87cf04ce 0x228c00d80bb0f06 0xec3f087d90d6a))) (q (q (w 0x59415587c700d2 0x8dc034892d046e 0x20c40b280a90fba 0x85c10f87d7053e) (w 0xaac3e3809b046e 0x3e603489248063 0x1f643ed85190aa9 0x1f7407c87b108ee)) (q (w 0x85c10287e10152 0x1f7c0188aad0fc6 0x1f1c11b809b043e 0x1f4a054c03b0556) (w 0x2a1c3a786a508b6 0x124c3d18a610b02 0x5c441888f90fb2 0x1f8c55680a902ca)))) (q (q (q (w 0xec3f087d70062 0x1f7c144820500d2 0x1f1c11b809b043e 0x832018ca590556) (w 0x77c15587c7086e 0x1a452c85410062 0x1f1c10b82908153 0x2a401882370556)) (q (w 0x1f8426787dd0153 0x71c16740f98076 0x6c0f7405b80b6 0x151c41881650d6a) (w 0x1a411b87d70926 0x50652c82ab0f8e 0x146c00a866f02c5 0x254c2aa84b7172e))) (q (q (w 0x97439b826104ca 0x5043ed8a610b02 0x1f7404d8205055e 0x1f543df80f90152) (w 0x1f7c01d87e10482 0x1f1c11b803112e2 0x24b411b40158556 0x543ec8a5900d2)) (q (w 0x16c12881e6802b 0x85c0348611124a 0x296414881410aa2 0x25c43ef8015155a) (w 0xaac3e3803b046e 0x9440f740158062 0x1a452c8015124a 0x1f1c11b80310522))))) (q (q (q (q (w 0x15040eb40158556 0x543ee895514b2 0x77c0188291042e 0x8dc15587c700d2) (w 0x94c0108958802b 0x7415587c7051a 0x2962018c015046e 0x74129803b83c6)) (q (w 0x1f4202dc015046e 0xecc034c32b0892 0x1c4c1fd84ff075a 0x12d438286ff0dba) (w 0x1f3c0cb82f5099a 0x1f3405d801914c2 0x19d441887db0fb2 0x6c40ed854b0a9a))) (q (q (w 0x77c01d8a59035a 0x87c10e82870fbe 0x18343eb803100b6 0x8dc00e82ab0f8e) (w 0x20c201dc0150332 0x5bc00d82530312 0x26e10e829280b7 0x743eb805b0d6a)) (q (w 0x29640d6803b046e 0xc400a82ab0f8e 0x1f1c04d823680b7 0x252a04dc0310556) (w 0x1cdc58384fb0a32 0x2a601d80150332 0x17843e88a6d06fd 0x16142cb83ad0766)))) (q (q (q (w 0xec00e80a90b02 0xaac3e381b10fb6 0xc63ee8031002a 0x1f8413383730fa5) (w 0x1f3c3ee87670062 0x2ec011895503ea 0x7b410282171062 0x1ad40b7801b04a6)) (q (w 0x26743ec8a610136 0x1f5c451878300b6 0xec11b801d0c1a 0x6c424f87df035a) (w 0x5415587c714b2 0x740b782528063 0xc41438a59046e 0x16e15587c7002a))) (q (q (w 0x29e415e806909fd 0x28f400a81990daa 0x1f6c3058267081e 0xa2c3ef8a590362) (w 0x5415587c70062 0x1f74340841880d3 0x184c03487e10c5e 0x1ad4145803b0c16)) (q (w 0x6c453084b100b6 0xa6434688a30f06 0x59412b829b0fc6 0x8dc00e828704a6) (w 0xc400a8a59035a 0x94a01dc2ab0f8e 0xec3ec806982e2 0x16c35a80b30f9e)))))) (q (q (q (q (q (w 0x8dc00e8031050e 0xaac3e3801514b2 0x5c434686508063 0x6c4018821f1866) (w 0x7415587c714b2 0x2fe200ac015046e 0xc2440e401d8c2e 0x9c440e4031848a)) (q (w 0x2ddc5b4403b84da 0x26e13c85de80b7 0x2a605780b50f09 0x143cb80090f09) (w 0x202c2c940f98f2e 0x53631586008283 0x4ea0b1c62b16ae 0x1fca0b7c009000a))) (q (q (w 0x61e4458009000a 0x65e446815f105d 0x1eca0dbc8111931 0x44c15a81cb81a6) (w 0x169439a8580839b 0x77e10781db892e 0x78e2c0873303a1 0x7962c08a830ccd)) (q (w 0xa040d180d30f6d 0x73433289c704fe 0x79e2d485dc81a7 0x7c644483311155) (w 0x1a5a0e5c0dd0395 0x57c10782430742 0x14ec577420d856e 0x90e31089b2844b)))) (q (q (q (w 0x442880270f15 0x275422987fa848f 0x144ea424b8d8a 0x18844a2425d8012) (w 0x36406e87a284c3 0x97645f825c84cb 0x233400480050d71 0x210c0af88e284d7)) (q (w 0xa2e2438a9084f7 0x2a8a15ec2ab1671 0x171c4c584b70b2e 0xb3e48c89b9164e) (w 0x74216cc21b0b61 0x6c08f42ff8332 0x2fe1e480be8603 0x4ea184c62f09dd))) (q (q (w 0x293a050c0a10156 0x39218dc9cd0b6a 0x15408a431d815e 0xca634386688643) (w 0xcd60008a171325 0x176a19bc2b10029 0x8021a8c4af0956 0x63410043538316)) (q (w 0x264a03fc07f00f6 0xb7c393418d84b6 0x164a100c2d705aa 0x14240da4359843e) (w 0x17c47f437d8d16 0xf7617a836c8743 0xf9e30c83950c99 0x7b21ffcc950865))))) (q (q (q (q (w 0x244c386416782ce 0x10de0008b668833 0x320a01bc0370355 0xdc0ea41ab8b2e) (w 0x6243e1403783a2 0x1154245443b898a 0x94c00f83c888ab 0x132c3e181930312)) (q (w 0x7e308899d02e2 0x8520c4c0890775 0xe0419b41938c6a 0x10de21b8677042b) (w 0x17a222cc0a50c81 0x11ec4c9446582d2 0x16544ff83d08923 0x126e1c989b28927))) (q (q (w 0x2132250c6ef0909 0x21344d686a9126e 0x131600088990c52 0x90a264c6230319) (w 0x114c26944d18722 0x13b62d4860089d7 0x13be31482ab178d 0x122a28dc2ab1679)) (q (w 0x18a44b5448b8826 0x14a624c80568a43 0xf6292853b0079 0x1442299c3e10c25) (w 0x30ea0e3c1bf038e 0x14c62ba85770a62 0x14c429cc3a50ad9 0x15560d1827e8a63)))) (q (q (q (w 0x8ee11d82390bfd 0x112c2abc4050cb5 0x15a619d87308ab3 0x269a2b6c3910b85) (w 0xc8c6354575813e 0x2c722bbca1f03ce 0x287c0f384ed0646 0x16c638f85228b4b)) (q (w 0x25a22dbc62712d5 0x322c2c145c3939a 0x1726344860e8b8f 0x2b722e5c4510bd9) (w 0xac424845e985ea 0x7240e283088923 0x17ae3c089b28393 0xc1c3b883910ef9))) (q (q (w 0x17d619b8b3c860f 0x21c2306c40918f1 0xcc3c4463588a2 0xabc3c340339592) (w 0x5be0ab816e8c83 0x972321c5a91001 0x1b02328c29f0536 0xfd2337c1fb03fa)) (q (w 0x2cf448286dd085a 0x4e412943f58ec6 0x19d6157881a885b 0x121233cc2af0fc9) (w 0x43a340cb9108e2 0x1212087c48508e2 0x1f8a238c3910dee 0x245424245ad8b5a))))))) (q (q (q (q (q (q (w 0x18ce319871c8d0f 0x1a26360816f052d 0x178a349c3930e01 0x1dcc43b469783fe) (w 0x1682352c2cd10d2 0x18241ee46ab8cda 0x3643d7460982be 0xe2c49446c7910e)) (q (w 0x129c25185c48db7 0x129e2968c9a8947 0x178a2e2cc0700d9 0x6643a546f789b6) (w 0xb5c16884c28dff 0x1c763ff86348e0b 0x220a248c6290921 0x10b238fc7ed0f3e))) (q (q (w 0xa941f8442d827a 0xb2c14547258a56 0x197407142cb8592 0x1eda071c0890c72) (w 0xe3c24546398662 0x197600586b88917 0x95e14e829904ad 0x1ca644785191121)) (q (w 0x28fa396cad9105d 0x2435e4733855e 0x11444594735800a 0x38431e473991d6) (w 0xa7c36040e181be 0x1d0622986f48c7b 0x1aae3a086ab0dd5 0x1d0619880d50e91)))) (q (q (q (w 0x1686229892f0b41 0x1d2643082b50fc5 0x1d2e42580550f8d 0xfd22d0c3910b41) (w 0x143fd43f58816 0x234c39a40098012 0x1e3c20a88928e6b 0x168602a85a08edf)) (q (w 0x217a004c8af0011 0x1e6a3b8c78b082a 0x1234247876f0722 0x225439485ee8f0f) (w 0x229c3ff85ec8bdf 0x27dc5e8479b9152 0x28ea3dec761120a 0x8bc40047cf8d82))) (q (q (w 0x14ec29281b2845f 0x1d263a488ba8367 0x4fa3ebc35b08d5 0x1f7e05987d98176) (w 0x1fbe377839306ed 0x55e0ab80051071 0x23bc45c85a10f75 0x5dc32945a19126)) (q (w 0x24343d94177972a 0x14645bc47b396be 0x20064b981d28fff 0x20463c5840b1099) (w 0x1fea40bc24710bd 0x2bc35d838107ee 0x19ce33989229063 0x24920f3c62b03cd))))) (q (q (q (q (w 0x2940544839823a 0x13b631584ec8153 0xa02426c62b143d 0xaac14142818556) (w 0x9fe155827e8507 0x319a434c2ab1305 0x152c4ce48718c5a 0xe862a083a090ef)) (q (w 0xdea1eec48307b9 0x11d4275437b88fe 0x13ae3158c388907 0x16a442c08f1221) (w 0x189c162405b842e 0xc63458030911f 0x15da05fc003017d 0xabc16245778c56))) (q (q (w 0x122e310848a858b 0x7323fec54d0ff9 0xaac1ff41cd8556 0x506111814087ff) (w 0x13222d2c62b0b49 0x12942d844c9856e 0x44623d8110894b 0x14c20c6c2ad0319)) (q (w 0x186c31a447b82a6 0x16c631486868a63 0x1a7a030c48700c1 0x11d41fb44878556) (w 0x1156310845487ef 0x20e2069c2ab01a5 0xabc4474635811a 0x2fe00580be8d3f)))) (q (q (q (w 0x172a23cc4790915 0x11fc2b3448b8c36 0x1556155855488ff 0x1962238c62508e1) (w 0x188c0c6447d88fa 0x159e30c864c831b 0x14c223dc1fb08f5 0x189c340447588ea)) (q (w 0x16c615785b08a63 0x1822030c2bb00c1 0xb8c25942b7856e 0x2d4057813a8577) (w 0xf941738c2c8967 0x21922e5c37f07a6 0x1206164887d0902 0x6c259813d052d))) (q (q (w 0x3d458d811f015e 0x269c10386ba8c13 0x81e0688a2d0496 0x15e2125c4970d71) (w 0xb542c74619899a 0x213c22b87aa8c37 0x1936178801c8c4b 0x22a2287c5470a1d)) (q (w 0x2e9a32cc8cb0812 0x5da340c2d105be 0x134a329c653030a 0x25244e082811792) (w 0xd3e1a782ec9073 0x2e52432c9e70e4d 0x270c23f487d979e 0x114e06c8453090a)))))) (q (q (q (q (q (w 0x5ba44cc0d908fd 0xb54340489b835a 0xbc459e468185b6 0x2276133878485e3) (w 0x228652c80af0cf1 0x16ea103c0e7040d 0x2e419b405b80b6 0x208e15788229147)) (q (w 0x80409f88070859 0x11445b9848a914f 0x238e5f18a58919b 0x10f40bc48f9855e) (w 0x341c887f30a9a 0x227435c8373124e 0x5405280af0f0a 0x2e422c41798562))) (q (q (w 0x5e60bc88f886e7 0xac400a80af0d79 0x7620bcc96902f2 0x1bfc14b41d981ce) (w 0xa4c10e813a88b3 0x2b42ba46ff852a 0xdc22bac08d0f0a 0x2b43c18771121a)) (q (w 0x1e0e2a683888ee3 0x1e121e0c3c10b25 0x87414b4785815a 0x4ec14b489d8362) (w 0x5140a480c091ff 0x3063408785085a 0x25a415880af0fc1 0x24120bcc1790dda)))) (q (q (q (w 0x3c4376442d8556 0xabc50082c48d03 0x240e0f980089203 0x114449c874f0f35) (w 0x193445d479b8cb2 0x244605980c08c9b 0x1614189859b0d1d 0xecc1f980831896)) (q (w 0x23d44728883092e 0x113422787391152 0x9843b484810946 0x24643b186dd167a) (w 0x1e6a130c7611506 0x25a2130c2610812 0x20c400a43139142 0x2bc441444d8562))) (q (q (w 0xac400a844d08a2 0x2ebc158801506e6 0x11360bc83130a82 0x4f21b9c373066d) (w 0x6c414b851505a6 0x2ebc130444f913a 0x9f424e844f089a 0x5e418985410482)) (q (w 0x18b402d43139222 0x15040d886130e7e 0x1f8a02dc21f052e 0x102446687a107ea) (w 0x10dc04f80af0b2e 0x1abc30988a7017e 0x24440da88a10a76 0xa4c14b81c100b6))))) (q (q (q (q (w 0x16e0bc8313043e 0x27e15880af0029 0x16e02d87fb12d2 0x1f8a05fc0b90ee1) (w 0x1abc43080b91216 0x105405f43138ed2 0x5e43b18a130626 0xfd649582ec8627)) (q (w 0x16ea226c5991199 0x4ec0a4813d044a 0x11344304481827e 0x1fb2226c2ab10ba) (w 0x25a404fc2ab013e 0x220a02dc05b0947 0x25ac42745158ed2 0x7dc0b281e88b37))) (q (q (w 0x7040d941658a82 0x1a442bf41b3844a 0x15cc05283ad0c82 0x8a460787a70896) (w 0x209c40f84970b32 0x5415788251042 0x46c33d41c18562 0x5430481c10a82)) (q (w 0x16c58d81790562 0x24433c41c192d2 0x1664607844b0886 0x25a41578825104e) (w 0x5e40e0853b089e 0x25a20e0c05b093a 0x19e20e0c1c106e6 0x25a4357823d043a)))) (q (q (q (w 0x2eba112c1790382 0x70411282298a82 0x10543c241c182f2 0x89620484c50166) (w 0x1fb20e0c1c10945 0x229c38f43738556 0x16c0e08443079a 0xf343a683588947)) (q (w 0xf3610f88a70526 0x7041e682251679 0x896251844b00b6 0x89402d83cd013d) (w 0x8f202dc1c10946 0x2fac316821f0df2 0x8a40bc81c100b6 0x268202dc17900b6))) (q (q (w 0x2fc262409f8a76 0x269a05fc409082a 0xcda0d4c7fb0352 0x6a606881a901e2) (w 0x98445b89bf0c99 0x17d20e0c27d0352 0x30407880eb0696 0x70602d82410382)) (q (w 0x1054204857500b5 0x113442741c18382 0x704112c9690556 0x102420a85748383) (w 0x720e0c05b0382 0x1aec441845b0562 0x3d407b86c50d6a 0x2c7c19b401d81de)))))))) (q (q (q (q (q (q (q (w 0x2dd4362423d8556 0x90607980e91106 0x7411ec23d12d1 0xeaa00ec05b0382) (w 0x1aec44189a70766 0x3ac17841c18ff6 0x225a0e0c0d10382 0x70432c84090e3a)) (q (w 0x6a602d89110352 0x220c4d3845b0c19 0x3dc36280c10d76 0x3be02d81a901de) (w 0x8920d4c3130b35 0x228c0d441c181de 0x3bc0e08409098a 0x16c077823d003a))) (q (q (w 0x1d8c36e86f2803b 0x1aec4d38207066e 0x23402d87fb0182 0x3044d340ef80b6) (w 0x23407784090353 0xcdc48240ef80b6 0x3bc07a80f70d6a 0x121a077c05b01a2)) (q (w 0x1c843f681c18346 0x25a41148984840f 0x8f611c82a6844b 0x5e400e80ef0449) (w 0x25406083d0803b 0x16c10f8b4d13fe 0x81a077c73f003a 0x2340db820781a2)))) (q (q (q (w 0x2341b98514844b 0x10241128541175e 0x16c0bc859b098a 0x228c4b440ef81de) (w 0x2542ca40ef81de 0x10243de40938126 0x10e452c81a90d6a 0x1cfc02d8b4d01ea)) (q (w 0x16a04ac01d01de 0x24c04a81b7040e 0x25602d801d0e7e 0x9043f6842d0d69) (w 0x34421b840906e6 0x24c45385410c26 0x254114805b0e7e 0x3040bc80ef003a))) (q (q (w 0x7402d873f0126 0x80404684808127 0x24c0bc805b0d5e 0x11fc3e6401d803a) (w 0x16e3e885ad0fb6 0x572046c9e708d5 0x201c49040938416 0x7bc0c5889a812b)) (q (w 0x16bc1e040ef83da 0x8841e5859482bb 0x8062a7861282f3 0x81e16a82d10805) (w 0x82e25584ad0add 0x16ea110c3e30e21 0x52609f813d0292 0x1642112c6c70505))))) (q (q (q (q (w 0x9062ef8b470c8a 0x5540a7827914d5 0xac626d8c3e84c3 0xb5c16a800b0491) (w 0xc4e292876a85e3 0x23ac44a847f1175 0xdce000879e8697 0x1f443e687730fb5)) (q (w 0x406e84308757 0xf361d687728783 0xf4648686e30781 0x102641a818d1191) (w 0x124220ac2bb0fad 0x126c3ba442d8e5a 0x22e40138792886f 0x36c1dd40279156))) (q (q (w 0x113630e88ba8873 0x4198826507fd 0x121e06c83fe88b7 0x116a24dc4050a35) (w 0x12a43e0445b8346 0xb84171846a8947 0x13fc5e2842e8a2b 0x252419881a30aaa)) (q (w 0x146e0008a791382 0xe4c02787ef091d 0x2dc09d45558002 0x22541e68b8a8ae7) (w 0x3f405387a08aeb 0xdcc46580b9108a 0x1b8c23f459b8002 0x124450885c08b5b)))) (q (q (q (w 0x16be000875f167a 0x1e4424c835f0119 0xe3c01485a2811b 0x244c50883df071a) (w 0x1d7c23a87691366 0x1a82014c0010c1e 0x112c21b436586ca 0x10de1ad87f087bf)) (q (w 0x219223ac9c50505 0x16ac3eb45a3892a 0xd7c5d945ab96ba 0x71c21b45c186b6) (w 0xd943a445f586ae 0x1d7c4d9866d148a 0x22ec13e82ab0c1e 0x31421b2c0010fc6))) (q (q (w 0x27341b2460989d2 0x166c44a88cb0896 0x29a41a7436586e6 0xdce0008bd8869f) (w 0xeaa0d5c1ab0bd9 0xe3c1dd43c18782 0x6f21ecc3d9071a 0xdec27c874305de)) (q (w 0x1d545208a7914de 0x1b6428c83910e9e 0xd4432341bd8662 0x176c25e858e86f7) (w 0x45ff459b8806 0x17ba250c4a10bdb 0x16bc3e6460d8ea2 0x244c12c870c8c8b)))))) (q (q (q (q (q (w 0x2cf445546478df6 0x196660687728c9b 0x2cf2347c001177d 0xcc43c646918002) (w 0x2c405c82488d8f 0x1c36000896a8dc7 0x1c7644383d10f99 0x99423f87b30fb5)) (q (w 0x1d8c509875f148a 0x2cfa38fc0010556 0x2dc43cc47398c5a 0x1dcc4d788c311d2) (w 0x2cf23a4c0010ec6 0x1d4600088ab06e2 0x2efa3aac73906c9 0x112c44480a70ede))) (q (q (w 0x1dc600082ab0ed7 0x9a3bac44b0e91 0x293c22587750002 0xeb43b88027814e) (w 0xaac3aa873f0dc6 0x1484444475584fa 0x22643da47718002 0x26bc3c388c30eeb)) (q (w 0xaac3af8763148a 0x121a3c2ca4f0002 0x230c3da81f10346 0x29c3c244878002) (w 0x13bc45a47858ee2 0x1dc43c284ef9156 0x120c3d747718002 0x1dc2241c889110e)))) (q (q (q (w 0x1daa3b8c7550896 0x1214473476b8002 0x1d8c3b989af1186 0xeb452780010896) (w 0x1dac2348467069e 0x29c3a8476b8556 0x293c155844b0ed6 0x1dae1b287710eaa)) (q (w 0x9c00085b71121 0x1b8c1d687550556 0x9e13e876b0e7e 0x293c15589050f99) (w 0x1c7a132c00104ca 0x22ca132c265149e 0x6dc0e582650382 0xfd41d685410756))) (q (q (w 0x11b4170835b1716 0x277c39c873f1816 0xd94155844b0c5a 0x40138a4f04fa) (w 0x99427788868383 0x4013844b0382 0x7c435087d28383 0x23c2ca42659186)) (q (w 0xaac1e042498492 0x92405f890e8783 0x1ce439f83c1075a 0x29145098265167a) (w 0xaac225875f0ec6 0xd940138a4f04fa 0x2b441940bf8002 0x244c1b88bbd04b6))))) (q (q (q (q (w 0xaac225860f167a 0x2fc45580011172 0x1cfc12440bf949e 0xf041d6834f015a) (w 0x29144d782650f0e 0x9f4155875f0ec6 0x119c234844b0002 0x7040138a4f06ca)) (q (w 0x134445a4027817e 0x9c44388b91156 0x4155844b017e 0xaac4988264804f) (w 0x429040bf8002 0x1c343578a4c8383 0x301a013c02706ca 0x92631685250a76))) (q (q (w 0x12641af8c0b08d9 0xb8463d42658f22 0x1f341c887dc869f 0xaac3ad87b486e3) (w 0x223c46243c18002 0x81451d873f09b6 0x1bac354864b0502 0x1ed406c847f1072)) (q (w 0xaac46188ab1112 0x9e2277c0010b52 0x5740b08239014e 0x2d1c42680b9132a) (w 0x576058862b0b52 0x148613c80bb028d 0x1e8c3ed84530fb9 0x72c088445387a2)))) (q (q (q (w 0xc1c22987d1139e 0x334064871d0102 0x8e415381c50a42 0x11b40b0835b06c2) (w 0x166c1d683cb07ca 0x13bc5a382ab09b6 0x16a42ed884d04aa 0x9c0ae844b0c56)) (q (w 0x1f6a064c27d06ca 0x34c3e887cd08b6 0x6dc0e2801700ba 0x9cc29a82a70252) (w 0x2654119835b06c2 0xf2c2368161040a 0x2e2c1bd8c0b0b22 0x213422580c90e7e))) (q (q (w 0x57431585a9168e 0x9f41b28027069e 0xf2c3d640c98002 0x138439f864f0b22) (w 0x213413e80c9163a 0x18ac2d485db06a2 0x8ea064c365004e 0x15c13c86130a02)) (q (w 0x1aca066c62b0172 0x34e46286270fd2 0x1f4a066c0a70199 0x3340e088ab07a2) (w 0x324275864f075a 0x176c5a3884d0896 0xd94013862b0b52 0x305c01080c2804f))))))) (q (w 0x30e2a184990606 0x128c3d48c1b05d9 0x126a064c5250a76 0x6dc24380cd949e) (w 0xd94013827d0452 0x1702088c0010896 0x7061a7862d04ca 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95),(2,1026919682631073927),(4,981883686357368922),(6,788217355763310608),(8,141299459285046),(10,10603716638),(11,515043509127709532471063355532),(14,614087779472288341232139903070),(15,636376142448979179459323551919),(18,589329584920792352575284904130),(19,601705660287981833731079422011),(20,21270183530899177818696920776617508926),(21,1153058410180837481),(22,10478165015062468829203),(24,8375664084311025746090),(25,136351656902713),(27,747805852612919974604900237350),(29,1121521114201645228),(30,1139543212648169648),(31,986403780672577695),(32,175934075682944),(34,9335174031210079281335),(35,77380440019383342457290953),(43,9335174031210683580598),(45,7018337715373481954044633355108378),(46,927828394320977935),(48,70374046162975),(49,972895730301157543),(51,767575416430541658444316205106),(52,1040432681274720431),(54,941365585442832528),(56,9298262511619103187123),(57,13577380161132188786705),(58,1058448728716075162),(59,102816485294234),(60,8117553791813956362419),(63,594274089419844137426158207116),(66,819754099772031030),(70,623995230714383414939600142530),(73,156547004622481810268906287430199360503818),(74,76171477315281164759916679),(76,1585329197751664719),(77,633900564749369696971889377432),(79,1139543212648317130),(80,118210520506521),(81,12416393279),(84,12282224664),(94,65289927304997658451706002),(95,4746623651377128762797742571085883),(96,1117010917369987206),(97,73450914551753090765602990),(98,9445854496202494976169),(99,284755528844466903999616098330),(100,2854839791547432766420609420379576537879953596),(102,9150562395011699933243),(105,72543149884011646206591032),(107,16913399937),(112,122407096840672632358789126),(113,1683603422718953213516427619811334),(114,7158165463547801493650),(118,102816552321087),(119,589328374371474593181169139854),(124,810742502202212376),(126,53332622630937),(135,4169450606599229636687),(136,2765623199126184425840152382368090530066948155),(144,70730720759141332610760839),(151,9798991907),(155,196819561537571),(156,106663836270726),(157,106664104706182),(158,106664641577094),(159,15234908294),(160,9003105611335123452051),(161,837768498281513018),(162,106663970488454),(163,106664238923910),(164,9298276039460884988038),(166,1139547611298758844),(171,1026919682631073959),(173,986391134678106271),(174,5132066197313724031536143562694812),(176,77380587606835734288760988),(177,1139547611298758829),(178,1085468127255675049),(179,8781442908838773768327),(183,1026919682631098536),(186,8781523974182224937094),(187,599232499111769452597506064552),(188,1094498968694874259),(191,7302553858654636807934968194465862),(193,436899197540065309),(195,927840490828922958),(196,282280555275775397087943393307),(198,8120942647),(201,2028384577732141402395546015252498),(203,8486430115490425069607),(205,13651113095330943262802),(208,71939498793112749145948328),(212,1116993322700816470),(213,114856918998893487358443571),(217,76473450479738993235148974),(218,128654538801323),(219,102266259095598),(222,4827785451750348715642761887047759),(224,23112760263494028598821348240715344801046482927772),(225,1103514961828012178),(227,1071985917487882413),(228,1121528813870096557),(230,86446239585475346231975950),(235,8781523974182225133714),(236,7158183480144327598237),(237,287236849716500806075570077743),(239,287236849716500806075570118703),(241,287236849347363233480283865126),(242,1292596872448065586),(243,1139547611231748280),(248,981897975645864011),(255,833263249520951440),(256,9445813958308156522670),(259,14497276099),(261,1153054011731779792),(262,34760565381055563587575855),(266,12281626687),(272,70730278001255868624650444),(274,94908720547991817959202858),(275,73146948904731627220058258),(276,16980517039),(279,9003105606939157668054),(280,8781442908838572466311),(283,12215107647),(285,1153060608666968245),(286,851282596570955932),(288,633900564749491318353500225688),(289,4464548966684787605566),(290,102816753819818),(291,6862873409089941520442),(292,1139543212648112304),(293,8486159873126987292771),(299,6973711525362110013470),(302,98967590600800),(304,1153058409173926040),(306,42041764574133293921150175010570649756),(308,1058449279075868826),(309,1035926881885814886),(311,1085464278964977830),(317,9150620988537844391975),(319,172627285393450),(320,172627285393434),(321,172627285327898),(322,133055739748507),(325,23879015370797896071069710),(340,1135011021960085660),(344,5050916750347811169620683816288450),(345,1414189110826229786),(346,1288079525166702606),(347,255044061059643080644877475854),(348,1288077325875011598),(349,117112015798416),(350,576512433309761562),(354,175930450837551),(357,2914887338908084027406),(359,8539496120686536751460354921783334),(364,1139544311555645621),(376,133603750527158),(379,9150404769024406110233),(381,17181565103),(382,71939609680763667063554182),(383,1360181099871199270),(384,87971601793159),(386,11621966739224950030378),(388,1121528814205984944),(390,963883583378350214),(391,4908912642396202648349303235002568),(393,626470506440742849764356899020),(394,1071983720074961031),(395,19109822912278910582534009236425588762),(397,16443154561),(398,873799495061987487),(400,10551960991961706782751),(402,31133455732201210855743526),(404,1292567181070254094),(406,1071983718934585510),(407,120960977551507),(409,1121528814205984976),(410,1116992771736731710),(411,1294399),(412,76473487157030168680571050),(413,1085496717980950733),(414,9335151511013456052395),(415,119860593524939),(416,128656686547147),(417,14631510227),(418,1053962723153625235),(420,1630361895557636173),(421,856730678146176996341057290266),(423,121510666248348),(424,140754200338648),(425,1080965627274182828),(428,1099011913835569335),(434,9298154428528460415035),(440,8855364983771751915550),(441,316950433158366403938015133775),(442,1630427866859126826),(443,15237433987234829778958),(444,1139543212648366256),(445,77380440032895240448442568),(446,131406874640555),(447,1053962723422486682),(448,12282224726),(450,100065222320144),(451,128655075131455),(459,133053121708095),(460,14429708351),(461,141299459285055),(462,130854098821183),(463,8781708649256550097071),(464,1085463728873529489),(465,8670987648019868377263),(469,4746623651377128762795542876504094),(471,119858981978175),(474,810743601982406719),(477,282280555275775397087943393298),(478,1094478076094660755),(480,47152829763849555328778299),(481,626472924476876542457144828104),(482,986391685037899935),(483,1058473471284658342),(484,13020586118),(486,63775559833090302382039102),(487,1089990970954121427),(489,1089988771796639890),(490,1089990970819895442),(492,2312442312143882537840047381143570),(493,28723388447),(494,12322888959833724805134),(495,4482952307790199899002565428895806),(496,16175194339),(499,37783101309054662545489937),(504,1139547611231781052),(506,348491185593042025295098795621451233296578),(507,38689869415704834284912727),(510,1135037413930541228),(511,28413151371721600143802394),(512,8412701700842472407194),(515,846779546162536602),(516,136351656443998),(518,130853696299143),(522,9298154428528057761936),(524,238050777481272),(526,977399328853983289),(528,138550679928895),(529,1026942225639678146),(530,70427603630808318149271692),(531,1153058409174188184),(534,9150512902145244250143),(539,9445818464106203160752),(540,18943527406226498510409414831570673691),(541,614090803816416128956676489358),(542,113812541137055),(544,1139531115805270173),(547,1121529913046163637),(550,138553095888986),(551,589330491430513965380091986054),(554,63145469517485573163278127267844948048),(556,6899884008972029911054),(559,126456051843135),(561,819754099772031039),(562,9187550532427431927977),(567,138553297944732),(568,508963939007823951),(569,100066027626524),(570,190769227186202),(571,1058448728514674830),(572,12987052816778924777545),(573,633900564638788328215048200337),(574,4243192539750364536882),(575,12765628834750780792858),(576,74962367019223547506737286),(577,104580127104908851625443387),(578,1585329197751697487),(579,4746623651377054831704060566396975),(580,633901773380095464461989068988),(581,1711436585662947419),(584,6510018591),(585,8966135553199758000274),(590,16242229475),(591,16242262243),(592,534855080903489625480418156618),(593,8781708650906891436236),(594,307042983687456028022492430370),(595,633901773859769370369075126477),(601,106664910217375),(610,14362820694),(612,66526762164271),(616,36574175444404037969633342),(617,104575551798932480008347677),(618,896342341883292443312474710090),(619,1139543212648267957),(620,16712081643),(622,1085494518957662409),(623,1085494517078286505),(630,1139547611231649980),(632,1117024664621220008),(634,77380587593334281792471213),(638,1139547610761617589),(641,53332488683575),(642,77380144848956864553492649),(645,1040428282691272873),(647,1062978719843737770),(650,138553297944777),(653,1022611918641283308761683288111),(654,1048638),(657,13429788193594314162220),(659,139104395444254),(660,9335174031210683621558),(664,508966138031079503),(665,17181843683),(666,17181843631),(667,1062978718233223343),(668,8892357580805304238225),(681,9335174027362191507637),(682,38689205310393034637434897),(683,977334451762331707),(684,995414821170823227),(691,4612194984015461744702),(692,42041886283447707976425676387663806658),(694,38690090848694061817782334),(697,968380583989469330),(698,23021215667699244184118477774906198497608768118846),(699,76473745663680668939780273),(702,1508763056686776390),(717,633900564749491321102279565522),(718,35063091988392191936053318),(719,77380144857966262831521965),(720,2765619111915682818268645997089399288101199903),(721,9298276039462697451619),(722,626472924476817976968210743453),(723,13724936103172250435636),(725,41875732788927864769848763642302644440),(726,10588913034053053702170),(727,38690238458675448378802207),(728,4169401060405050540079),(732,1135041812513849524),(733,9298276039463032750258),(735,1094503917571219657),(737,16912203838),(738,5192893617573557253461809953112208),(739,4722888963653842223154),(740,4722789855322632962062),(741,73148646149317541103878290),(756,108202661326189092844003375),(757,5111677294942458954617172114767934),(758,8377170021389043374715695199281226),(759,940910601039015841513018720334),(762,77380144857965713948254381),(772,9445854494552153841833),(774,5111761502068839011893269483864126),(775,237503102304318),(780,9445818463005818880105),(781,134156727894211),(783,36574286196931022201487422),(786,8043618171438351753274),(793,13466420430076284846086),(794,10403045406),(795,16913465473),(796,8633778838071021232156),(797,9150269687976640061527),(798,76472970657206052846985384),(799,13318846477486608433158),(800,95667712679960),(801,76473745663672971553325268),(802,4178567606094896746175450267107390),(803,1589823998936932377),(804,2353044272575195520487022754652223),(805,3547451),(806,65891179958869108214923326),(807,70428415467721786926940354),(808,1139514622124294240),(809,599232499111769452597506089134),(810,17181794479),(811,129665079103057033033113629),(812,4949509650459131934901892075348030),(813,436900847076180027),(814,126456924520550),(815,34155954870290006558761023),(816,3547421),(817,3383583),(821,963869287847886934),(822,3547423),(823,8892357563211104788625),(824,14647165183078376472610),(825,131403853971519),(826,11677728831),(827,117659958689855),(828,95667310608447),(829,8781523978030515740814),(831,17181761711),(832,9150427321111833264248),(835,38689795628728538641186872),(836,8412557569709464420506),(837,16040878255),(838,1728679),(839,53332488683582),(840,576514084792107070),(841,37782510941178462323597329),(842,4722789855323237048370),(843,633900564306647836453678448784),(844,1292567181674340390),(845,3547447),(846,9445818460806594273425),(847,175929444204591),(850,70730203804383279225266238),(851,9798991973),(853,264948488215860273458540945422),(855,16980517099),(858,86871217586206),(859,2028448957264014187361744988487686),(860,126453636186214),(861,133050705952882),(862,131951194325104),(863,77380587629364179128525016),(864,1026919683100868776),(865,932332543839166510),(866,85771705958428),(867,109412398870107956041179215),(870,3481935),(871,2974031),(873,76472970792326687394119834),(874,3383639),(875,2842967),(876,1711436585461702748),(877,1585381974309797919),(878,3514711),(880,316950432973840416405763801162),(884,3514715),(886,136349240836216),(889,1540294300586934359),(890,104576031414278396255133725),(891,9445854494553160745144),(892,17181843691),(894,100949254004974105169363023),(895,7158183480145871061126),(896,4612122917624391122975),(897,1089990971021205705),(898,130857454854339),(900,103367400792108542938767439),(901,9335174029561080512725),(903,1878064824006230098),(904,8634067138824709456076),(905,3416427),(907,264948790558054204299589271594),(912,128652659441770),(914,9335174031210683146397),(915,9298276039463033012434),(916,8855491110951476633678),(917,8523269556600267137170),(918,1117005969499996217),(919,76473450479740094625972418),(920,626472924218563573681246240962),(921,70371898605582),(922,1080962878159519856),(924,16980517095),(927,15705358563),(928,279806791001833873330267201553),(929,111225787599529900205940815),(930,175929444196377),(931,4169401060405654708286),(932,5030616983587903749327548393840702),(933,7600896314764337471503),(934,136355885326525),(936,74961444281140664475533374),(937,599233709292125307270466224332),(940,2170475350252355925755882562535503),(942,8006463442074871758910),(943,228707009282110),(944,230906032537662),(945,235304079048766),(946,616566985867709923647397003326),(948,563003285842886718),(951,9150512885652569923662),(953,38689574245281106435366974),(954,856701659240483748689721548859),(960,9298086833846011830353),(961,932356186829086862),(963,7140022271288023457899419850752092),(966,13356005721448725102666),(968,601710194387062244390360170690),(978,284758853980834210783664201807),(984,1040432130981970062),(993,74962256325246109491724454),(997,299615645461891783585207672888),(999,626472924476817994559859818664),(1004,124808999657618),(1007,15235473591),(1010,95667310608430),(1012,927820695659610193),(1014,102264380375098),(1017,113259496652878),(1018,1116991675178483832),(1019,140754468774076),(1021,119856566419546),(1022,113811735830687),(1023,316950433269073898224575283262),(1024,28412044368901199901179918),(1025,13355924648408021327914),(1026,783713206380052543),(1028,1053945129088696474),(1029,1053958323832209555),(1030,1135006073687965820),(1032,7896044216647773003834),(1033,73450729886136926427553966),(1035,9150422813659686748218),(1038,124806650757288),(1041,131953073193023),(1052,8377239354493023094520142769659930),(1062,1139547611231617208),(1074,9298276039463033086162),(1076,1360145915297783822),(1080,1139544862318100653),(1081,140753193689263),(1083,1044962122311065775),(1086,8486331036855090684078),(1089,138548264091772),(1090,12617998483),(1102,8670811988390866796691),(1103,8670843516337842946223),(1105,14429904959),(1107,76171477315259724014436486),(1137,100616991399982),(1148,12282347583),(1149,563012083009683536),(1150,196819561537603),(1151,7158178971596495143046),(1152,70375052869679),(1153,72845824222942796591726682),(1154,576512433510932506),(1155,1117019159009239136),(1156,2974017),(1161,3547457),(1163,576512433108279310),(1166,1094503917638443206),(1167,8412692696941886718105),(1168,1094477526137757831),(1169,12215238719),(1177,576512433510932494),(1178,70375052664846),(1180,227057741840446),(1185,194072393007166),(1186,4722803383716452892734),(1190,38690090862203211029659704),(1193,3481959),(1208,1094478076094898346),(1210,87971601735822),(1212,12483739711),(1218,12483674175),(1219,9482671416007141482631),(1220,1094481374629748870),(1221,1396182408629731366),(1225,70375052918840),(1226,837771247731761298),(1229,1139543212648366288),(1233,9445854496203099275465),(1237,100065357119542),(1238,21475885115),(1239,3514721),(1240,11843386209406458495064),(1241,4722803383716721328190),(1242,10604257310),(1244,3449143),(1245,3121473),(1248,3383643),(1253,12483305530),(1254,2064513),(1255,14630789210),(1257,21475885103),(1258,9798991968),(1260,38689205292379186219532358),(1263,1153060608197214364),(1267,133605831188693),(1270,14765744323),(1273,576494840922431526),(1274,140754468774108),(1275,3449175),(1276,28413003779752413135888410),(1278,3468240117676453912590),(1281,3547439),(1282,2810191),(1285,9335079443522806939842),(1286,1117010367546597430),(1287,2892119),(1288,3416445),(1291,136351656443961),(1292,15828247737940170227804),(1293,27918336062),(1297,2892079),(1298,1589804756476674062),(1299,4722803380417380991007),(1300,28723642430),(1302,842260551895662682),(1307,12214599743),(1309,1139547611231699122),(1312,3383631),(1314,3416411),(1315,9445872513350522175704),(1316,2744607),(1318,16644964481),(1319,2031745),(1320,14362353750),(1321,2941271),(1324,11678236735),(1325,130857387450534),(1331,981870487116439579),(1332,16309330130),(1333,140754200338616),(1337,1071985917487980717),(1340,3383659),(1341,990912328102273183),(1345,3449203),(1351,3121515),(1359,102816753819802),(1363,2170465435547780508135207559380998),(1368,3416435),(1376,576494840922431538),(1380,136349642858551),(1384,990912328639144095),(1396,316949224232528776009641082936),(1406,136352528539703),(1407,76472970792326687528386754),(1409,990912328639144083),(1411,3481963),(1414,1153060608667254965),(1416,316941969976585272188461531210),(1418,1103514963975757970),(1419,35063092006408789468790858),(1421,14698438810),(1422,9335079443521531822237),(1427,3449191),(1432,1153058409375531125),(1433,1153058408301527145),(1434,1094477526070542490),(1435,1153060608667230421),(1437,977398780709625990),(1438,4722803383716721393726),(1439,17181843687),(1442,9445854496201354322089),(1443,1153058410180837545),(1444,8154384215269987958920),(1446,1094498968359362743),(1448,1966209),(1454,623997044324487282064988283088),(1458,287236849347507371761057022026),(1460,1099011914909311159),(1462,133604756594739),(1469,15235211423),(1470,1445725857519599708),(1473,118761685926023),(1477,69521204589670402503540930),(1478,69521167673662057521627225),(1481,623996742240588306150480822446),(1484,77380440005868694613459113),(1485,1121530463808970968),(1487,1139547611231781084),(1491,74961333870937287085834423),(1495,16980517102),(1496,316941969976585265590451822609),(1499,1139543212715376828),(1503,436900847076180030),(1504,2596413376848972257368425701302301),(1507,38689795628729639025369150),(1510,1878060425422848074),(1514,1508769654561849426),(1519,819750798283751480),(1521,100616992186414),(1528,120960976576587),(1531,3039579),(1533,184176788095032),(1534,118761685827667),(1536,8929206035155875692742),(1537,8966203116541158547657),(1538,9445818464107209760967),(1539,9445818464107209760944),(1541,1139544311555875029),(1545,1117027414004367539),(1549,9335137998014275797193),(1551,1396214294936748087),(1553,73148646126798443791212718),(1554,623994324130717185556325417147),(1556,8929264583050610270409),(1561,1094477526137757862),(1562,9445872510601608790221),(1563,16712081639),(1566,9187505488733838868674),(1569,1139547610493149365),(1570,1139547609687875765),(1571,8929070911221921120426),(1575,9445854495651665469621),(1578,9445854489604351467689),(1579,9335174030111171870889),(1584,1094478076094898330),(1585,1121529911972421813),(1586,626472924476854018960980017339),(1588,73450729886136926427529384),(1595,977334451762331710),(1604,3039575),(1609,8965991421517195591814),(1612,95663820357678),(1615,7895990143215137570841),(1621,4722803383716721393711),(1623,9150404803109803728950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b40e081110c99 0xaac22589df149e 0x9c1f4840504fa 0x44600083650c5a) (w 0x6dc2c781a306e9 0x1c4c29a83ad0b2e 0xaac3af8773129a 0x230c0f8888904fa)) (q (w 0x247c3ca82670002 0x101422588bf1192 0x293c234862d004e 0x20ba0e5c3650222) (w 0xf3446743078a06 0x3321bac88b14d2 0x9c0e580010896 0x14ec251872e819b))) (q (q (w 0x22bc48f87508397 0x293c0e580cd079b 0xaac225811108d2 0x2222066c02706ca) (w 0x1d7c52288c30eea 0x44600082ab0896 0x4420c1c1830f6d 0x1014155844b0d22)) (q (w 0x44601380cd149a 0xeb430f8b6d0579 0x23141e088c101b2 0x293415588c90f6a) (w 0x44413286910002 0x293420282ab0896 0x4460138365019a 0x112c088865b1155)))) (q (q (q (w 0x4460008027080a 0x2e410286951069 0x25341d685970b26 0xaac22580bf0ee6) (w 0x99c00088c31112 0x230205fc8c90f2a 0x99c05f85bf15d2 0x231458e891f0f2a)) (q (w 0x101415588bf1192 0x11a40668a4d004e 0x2fe00083650222 0x112c0e5c0010eb9) (w 0x33452680270556 0x44423483cd017e 0xaac22580cd149a 0x28ea05fc02706ca))) (q (q (w 0x6dc140820510e6 0xffc37581a30c96 0x1ed40f880d908fe 0x9f431588891186) (w 0x146c11240cd8002 0x68c37d86ef0c96 0x4314848c8223 0x4460888182844b)) (q (w 0x134c21786390905 0x19fc39f858f075a 0x1bbc4e08111036e 0x33413e8405044a) (w 0x9c05f862b0b52 0x336000844b06ca 0x9c06685591155 0x106437540cd8002))))) (q (q (q (q (w 0xeb412a8331085e 0x222c5348a6b119e 0x33458e88bf115e 0xd9431582ab0896) (w 0x401380bf0836 0x164c32b86a2819b 0x9740cc82350506 0x14ec274851114e6)) (q (w 0x406c85a91336 0x4445a889ac8223 0x1ed406c88390d52 0xaac5df80010b52) (w 0x22aa088c001080a 0xd7c1ab81110aae 0xfa40b0846d06b6 0xd94066862b0b52))) (q (q (w 0x401380bf0896 0x2c745df88be819b 0x101405f841b019a 0xaac2258365004e) (w 0xb7c23540278002 0x16a45d340bf85ba 0xb7c178858f017e 0xb5c16d82d505a2)) (q (w 0x102013c27d004e 0x4491860f1226 0x3364c287728083 0x4465b4821f1725) (w 0x13520c1c0010c19 0x1ffc3b987130b2e 0x1b62140c3310ebe 0xa0215ec6c7151e)))) (q (q (q (w 0x12fc43242818002 0x15d447542f18806 0x13c1bb86a886cb 0xf064dd89d286ef) (w 0xf3609d82950fd9 0x1db442883310aa9 0x44258859036e 0x2c405b83cc87a3)) (q (w 0x11ac1748b5c879b 0xffe28a83e90852 0x3fc08380270799 0x1a4c42843cd88de) (w 0x106642587c70eda 0x114e10d81ad0d81 0x205a047c08f0179 0x28414a445b866e))) (q (q (w 0x120c19b84188907 0x324c22d412b8256 0x4ac09381f9081a 0x41c29e80270896) (w 0x4ae1e6846f01fe 0x106631783510b55 0x86c18584df0009 0xa541498c93035a)) (q (w 0x9c09588af109e 0x11bc20c80ff020e 0x21442d7885e8257 0x1dbc183445b8f8e) (w 0x26cc3e943079112 0x172464c44838002 0xf4414a81990002 0x41c013844b00ba)))))) (q (q (q (q (q (w 0x326423789cd01fe 0xf4600083cd14b2 0x23c18383ad0e91 0x49c22d8293043e) (w 0x41c013844b07a2 0x11bc20c89cd01fe 0x49e09583cd14b2 0x3184419825b1201)) (q (w 0x3264093884f1172 0x9c20c812b14b2 0x11bc4e680ff020e 0xffa093c001079a) (w 0xfa4235835b0196 0x137c40640cb824e 0xa4c18581ad0436 0x209a093cc93052a))) (q (q (w 0x21843f1812700c2 0x27341e680cb112a 0x11bc013810701fe 0xd402480e28197) (w 0x27041b5842f08fe 0xe4c24786ef1482 0x15ca01ac0010662 0x1db41d0805f12ea)) (q (w 0x1fac07d810d006a 0x45d84049908e 0xeec06d847e81c7 0x104420986e9071a) (w 0x1da41ed89b30ee6 0x10dc61e41278002 0x49c42f862f0b56 0xcdc071876d03f2)))) (q (q (q (w 0x112c1f780490f8e 0x21544e6853d0af6 0xcc4428886110a6 0x11bc065884b10b2) (w 0xc040a44049804e 0x14d407380b10c5e 0x52632288928257 0x1f243df80350ecd)) (q (w 0x1de4093421b8fb6 0x86c349877b0efe 0x8dc1f784090292 0x114c14941278002) (w 0x112c0934149852a 0x4ac4e680fb0af6 0x9c23780cb0092 0x2ec05988a68727))) (q (q (w 0x23dc3c082428743 0xe8411b83931196 0x32c024812b0896 0x2d721c9c00108de) (w 0x10541c9862f0416 0x10440c4420b8a7a 0x1f843ea83ab00b6 0x16c2d7802880b7)) (q (w 0x1a941c6838f148a 0x15ec3b489b30ebe 0x112c4e68237066a 0x5cc11841898002) (w 0x1dcc20884388463 0x23ac3f188f70696 0xe341c78a4511b2 0x2cf44d9875f0312))))) (q (q (q (q (w 0x273411b83350af6 0x5d20c4c0010896 0xf2c2c9417581d6 0xcd628582870276) (w 0x1fd412b85af04b9 0x8dc3a68335101a 0xa644e6844b0742 0x95e0ba8c93053a)) (q (w 0x324c14e83fd0612 0x82c0fc823102ea 0x32c024812b0a7a 0x27341ef404988de) (w 0x5d600088871156 0x7e4118876504ad 0x22ac095833702ea 0x112c02488bb109e))) (q (q (w 0x32c29e846f004e 0x49c2f540498002 0x205a0bac001139a 0x16b408941f9814e) (w 0x7e422d420b8002 0x187402489850896 0x10620fcc02710c2 0x21540fc8b5d0846)) (q (w 0x262440441f9804e 0x95e07383010463 0x1f32180c0010811 0x16a19ac301085a) (w 0xe3c59e875f148a 0x16e0008483071a 0x12321a5c4110775 0x1bbc217836b07b2)))) (q (q (q (w 0x19a43318a450d9a 0x16a1c7c0010cca 0x15ec1f7833500c2 0x95c52c8c990602) (w 0x1240fc89cd0196 0x16e000844b08de 0x25c463080eb0275 0xa740da82968197)) (q (w 0x2ec0658257820a 0x124237805b043e 0xd6c1ff404983f2 0x10641f4841f08d6) (w 0x228c4bc40498092 0x112c42588590ee6 0x1940fb816680b7 0x4ac0838c930292))) (q (q (w 0x16ba095c54101ce 0x225444987cd066e 0x6220b3c6371112 0x16c095816707de) (w 0x9c237846b05d2 0x1cfc4f38727075a 0x59e22580490c6e 0x16c0b380950181)) (q (w 0x18dc39383ad0796 0x12439f89e7004e 0x212c066885880b7 0x29c3a48306812b) (w 0x1cfc08889230183 0x18419a40cd8c6e 0x1c9c1d686370756 0x452c8c990e7e))))))) (q (q (q (q (q (q (w 0x44439383ad019a 0xeb402d80950e7e 0x9c22586370e4e 0x16e024873f13ce) (w 0x25602d862f0a69 0x222441780fd0f1d 0x1dcc46140cd8002 0x1dcc01488ea82cf)) (q (w 0x16f42bd81670d4a 0x10744804029939a 0x2e2c2028b3d0002 0x44e68029075a) (w 0x112c4918c99019a 0x29c0248515012a 0xa605c800100b6 0x26e420e820500cd))) (q (q (w 0xeb43b08b8b0b2a 0x1cfc460883502ce 0x42e1405b8002 0xa604a802914b2) (w 0x22aa04ac62f0c11 0x4ac3e883370b5e 0x113445d88af0896 0x6ac4c540cd9172)) (q (w 0x1d840af8a111372 0x44415788330ebe 0x112c45c80cd1032 0x22c442788bb13ce) (w 0x240a066c001089a 0x15042b7843709d2 0x4ae1af835b0c5e 0x3f600080fd0f25)))) (q (q (q (w 0x3f405380610fa1 0xa440df857881fb 0x24634829d0ba6 0x2d345b48343012a) (w 0x206407e8833043e 0x22ac1ad835f0256 0x334317844708d6 0xa4443884f089a)) (q (w 0x9c024873f13ce 0x11543a1400988de 0x29e44d787230e9e 0x41c885190e32) (w 0xa42d186c68053 0x217c1b983ad10a2 0x212c42c886110b6 0x4fa014c6370896))) (q (q (w 0x1d340654049816e 0x4fa066c0bb16d2 0x626649812b81d6 0x18dc09381751195) (w 0x18c433f4127846e 0x52c0df801682eb 0x3fc1be80a1024e 0x112c149829101ce)) (q (w 0xd6c1b0825701f6 0xbc41f2858d08d6 0x5d4318857b0c26 0x11bc00480290a2a) (w 0xa044624017804e 0x2cf4093c8cb1186 0xfa421480a7066a 0x112c4918017080a))))) (q (q (q (q (w 0x2428a81750c6e 0x30200bc7df0002 0xe4447340c18c6e 0x49c4d987730357) (w 0x44918637066a 0xeb406689230182 0x5d400b89e70e4e 0x11bc013844b0052)) (q (w 0x6f442840178012 0x212c42c886110b6 0x2c402440298a96 0x20bc15681828093) (w 0x33622580c1939a 0x232c46182bd1189 0x20c1c78114824f 0x7d40f6813f0086))) (q (q (w 0x23443ee80e30efa 0x15ec1f784a10002 0x165c07785e08107 0x284408a848b0086) (w 0x121437d86f10cda 0xcc447587db11ce 0x49c00084a90106 0x130425e829d103a)) (q (w 0x318c5c184030312 0x12542a589cd0896 0x8fc40e40838092 0x4040d685d909c6) (w 0xa4c148830b130e 0x4062c3858d0312 0x1cac2718121027d 0xa6414e829702de)))) (q (q (q (w 0xf2c2c68101020a 0x8dc04141018952 0x19fc0808049019a 0x261a024c44b0052) (w 0x88c09f80838616 0x1242e685d70b26 0x112c014867f0202 0x5c42e78c328093)) (q (w 0x19fc080804906b2 0x34a024c44b0052 0x5cc26540cd883a 0xa42069c54b0616) (w 0x324c4c480eb0276 0x1a242a584648203 0x34c0808105053a 0x279c223846b05d2))) (q (q (w 0x9c22580290092 0xa623780170012 0x216c428839111f5 0x126425885910c2) (w 0x1245c18885027d 0x34e22580270012 0x20bc3c789b10e89 0x48600088891122)) (q (w 0x107436389090d3d 0x5d646588c3118a 0x3ae09f80eb0779 0xdbc1b683310355) (w 0x1b1c3ee41838002 0x29e419087e30fb6 0x123437d86ef0cda 0x2dc64c812102ea)))))) (q (q (q (q (q (w 0x107c07580bb1246 0x1244e680d3080a 0x11bc00b8029092a 0x422580270012) (w 0x3ae095829281a7 0x20bc3c78b7d0e89 0x273444a87291122 0x44c10d87d28257)) (q (w 0x1ec375805d0cda 0x112c06880ff0862 0xa4c0bac00101f6 0x6c05580190256) (w 0x32644e6844b016e 0x3ac05d80011246 0x1634235835b06c2 0x12406983ad07ca))) (q (q (w 0x9c004846f0052 0xf042f740d38896 0x60a075c9cd102a 0x1784177825517f6) (w 0xa5c2c685890806 0x273408f8043036a 0x2022095c495024e 0xf2c09f408f811e)) (q (w 0x112c0138049011e 0xbc02e8458811f 0x9dc2f080cf0b12 0x248c64c812b011e) (w 0x12407584e3139a 0xbe000844b004e 0x87c01d816b04a5 0x9c024802f011f)))) (q (q (q (w 0x4655402f8896 0x4ae2028caa819f 0x107c09080cf024d 0x4144e6802f080a) (w 0x248c64c81070212 0xa7414c881d011e 0x11bc24a804901a6 0x5c22580270012)) (q (w 0x86a017c0010052 0x1fc08f805d126a 0x16345c1801b0846 0xbc0758809024e) (w 0x207404789231932 0xa64085829d020e 0x12a402480d3020a 0x3ec013844b092a))) (q (q (w 0x11bc00b89cd0012 0x32a017c0010052 0x112c075407f8176 0x33e0738c92811f) (w 0x34e22581010091 0x1844149858b0481 0x2ac00c84cb02ea 0x2e0c00d8063075a)) (q (w 0x3264069830b016e 0xd841ad89cd1246 0x42258049011e 0x66225804900fe) (w 0x131a03fc989052d 0xc2c002806309c6 0x64082829d0462 0x112c024844705d2))))) (q (q (q (q (w 0x1f4c02a89168033 0x18e3488001083a 0x10144918c990242 0x33c000841f0196) (w 0x2dc031408f939a 0x2ec4918c990242 0x10144e6844b011e 0x2d32031c001083e)) (q (w 0x5b4263408f8686 0x8c4185800509c6 0x640318105053a 0x11ac1748049088e) (w 0x5c014802f13ce 0x2423780270896 0x5e266810e800b 0x146400cc5311155))) (q (q (w 0x221c45d88b3116a 0x16004844b000a 0x2312014c44b0091 0x1d8c14089af091a) (w 0x2c447f402f8002 0x12607380b71312 0x101411b80d7005d 0x18e34888c2805f)) (q (w 0xbc47887471195 0x8dc06b840500c6 0x18e11b8772805f 0x18c47383910e01) (w 0xd941d681670756 0x12411b802f1716 0xa406080d70a2a 0x11bc0048005004e)))) (q (q (q (w 0x41447f402f8896 0x5e410f80bb0196 0x24014802f0e7e 0x16002802708de) (w 0x1464443844b0031 0x1445988b51176 0x29c12340058012 0x26013885f0896)) (q (w 0x96c00484910f8d 0x214442f882912f2 0x16bc3e34009804e 0x214400480b9066e) (w 0x218442f86170896 0x40c64009804e 0xd7c1ab85368033 0xf941f48b8a8053))) (q (q (w 0xa4024c46b005f 0x240028515011a 0x30600084c880c7 0xca065c25b059d) (w 0xf2c24082bf0156 0x449c86a91716 0x21143b48834819f 0x6459e88c881a7)) (q (w 0x112c067840501a6 0x248c28a80010c6e 0x33e002808d00c6 0x20d43c482f7177d) (w 0x34e00080331582 0xa5c14c85090b75 0x142439340d78526 0x4142188291075a)))))))) (q (q (q (q (q (q (q (w 0x422580d701a2 0x1634050851281af 0x45ef40a19716 0x96c3a388ee81d7) (w 0x1014075841d0e5a 0x248c10280d30142 0x121441a40a18896 0x35a069c82f107e)) (q (w 0x1d7c52286130142 0x18dc3b189af01a6 0x112c318802f1246 0x11ac1af83570002) (w 0x1454004846f005e 0x18c0678005011a 0xba4175846a8143 0xbc3ef8110819f))) (q (q (w 0x34e002808d0a2a 0x35e1f283ed06b1 0x2403180d30141 0x18e242885a8013) (w 0xd7c29d82ff0a21 0x6dc0af806306ae 0x2144425844b0caa 0x18a050c00110ae)) (q (w 0x280c37780a10c5e 0x21444bc860f1272 0x9c225884b1052 0x234017846b0012) (w 0x44e68515000a 0x4ec083888480c7 0x28607380b7023e 0xdea020c9cd0081)))) (q (q (q (w 0x16c2075cb8b0b0e 0xa4020410784b2 0x234017846b00c6 0x26a020c0050a2a) (w 0xf941f68c63168e 0x30f41f6837a80c7 0x26e067851508d6 0x33e00284d90011)) (q (w 0x1212084c53b0be9 0x1d2c0cc81d31446 0x112c07580b90a26 0x216c32a81b71096) (w 0x10143a3410b8002 0x112c32a89850216 0xd7c1ab884b10b6 0x9c42880cf0136))) (q (q (w 0x1404685150012 0xec409409b8082 0x14ec21b81090a1a 0xee014835706be) (w 0x2cc05d813b0a25 0x41459a40cf81d6 0x33c047850912e2 0xd7c28a846f0c26)) (q (w 0x35c235803b06ae 0x14004808d0082 0x1f7c02040098136 0xd5c308835f0a1a) (w 0x234004802f08d6 0x2062004c515000a 0x124427802901fa 0x113428a808d1156))))) (q (q (q (q (w 0x20cc0138887000a 0x19f401b40418012 0x30cc3388a0302b2 0x98c12f86fb0a3e) (w 0x16c4242853104aa 0x18bc01d4037855e 0x2b43c98037116a 0x22b4279844b01a6)) (q (w 0x23445588bb0ff2 0x11ac0148819110e 0x9c427804101ae 0xd2a002c009000a) (w 0x224247848d071a 0x1bbc374847908fe 0x217c3b989390ec6 0x2144429844b07de))) (q (q (w 0x272c4bc884b10b2 0x1cfc32c40098002 0x1d2c355403790b2 0x1e2a01dc84b0f8e) (w 0x101420f848d0c8e 0x10600088510896 0x216c2d8867f036d 0x1044268b9b04aa)) (q (w 0x25e442888290896 0x42d4862b1396 0x272c00485a9006e 0x142bd844b12f2) (w 0x26013884b109e 0x216c01bc4cf08e1 0x215422581c10093 0x215c428885f1096)))) (q (q (q (w 0x226013800504ca 0x224046c02f08d9 0x24002834f04ca 0x247400b885a8113) (w 0x1e441818c030a2e 0x215458e884b0896 0x12200bc005004e 0x215c42f884b0d5e)) (q (w 0x22400b80050896 0x5e01388510012 0x7143588a190079 0xfc411d82a70582) (w 0x21341bd82550a4a 0x2144225834f0082 0x44e585a90c56 0x145c087885a807b))) (q (q (w 0x176c11d84cd09ce 0x30f45a2881d109a 0xf42348b1d0e4a 0x20a442a844b12f2) (w 0x15c2d4862b10a2 0x212c00480170a52 0xdd2004c005004e 0x5e45788d70c46)) (q (w 0x1d8201ec0011201 0x1a6419040418002 0x1a6c60f40498002 0x1dcc1d6860f0b2a) (w 0x1f82044c0010896 0x43dd88e91782 0x3540008904811f 0x26e44387af0f9a)))))) (q (q (q (q (q (w 0xc1a056c7390009 0x2f1c46440cf814e 0x112c00c800111de 0x2b422580cf149e) (w 0x230c5e087d28033 0x1ee2069c0010f6a 0x29141c883710dea 0x356000875f1366)) (q (w 0x34c06a868711cd 0x23e527808f04b6 0x22d4455825b0d0d 0x26c0478a4f1172) (w 0x293c22580ad0032 0x1ce4268883e8033 0x644178843106a 0x6600080050896))) (q (q (w 0x4449818d105d 0x2cf41d68b8c811f 0x27ca056c0010ee6 0x3264069c25b02be) (w 0x2b446e88e90002 0x293c225805b0896 0x22e406988b080b7 0x150464c808f00b6)) (q (w 0x18b400b834f07ea 0x1cfc605846d06b6 0x64527844b000a 0x2b441e405b8002) (w 0x23c02d8833106a 0x64225834f149e 0x293c067809a80b7 0xeb45c68ae8811f)))) (q (q (q (w 0x230450b88c502ce 0x26e0008a4f1192 0x23a446e803711cd 0x26e527809b015a) (w 0x22c445a80371155 0x23c1a7809b1172 0x66225801900b6 0x16e41a8bc7107d)) (q (w 0x10a2047c39b046d 0x121437785ed014e 0xab441f409b8662 0x14d401786730136) (w 0x8dc047867f0c26 0xe1c51b83af1246 0x66225834f0032 0x1ab2047c2650009))) (q (q (w 0x20bc0cb869f0196 0x1cb4448888d099e 0x34c46f409b9126 0x32a056ca4f11de) (w 0x230448386ad02be 0x32e12d85b10d3e 0x2b2405385a10fc1 0x2b406588c90b62)) (q (w 0x4527809b0896 0x20ec01b883e815b 0x2b44218037906a 0xba40e080ad8136) (w 0xbc32a846d1932 0x6404780050896 0x33e000834f149e 0x18b4527844b0159))))) (q (q (q (q (w 0xbc23680291932 0x14067808f069e 0x2b600080090032 0x2b449180290119) (w 0x2400c808f069e 0x426488928033 0x426488c88053 0x1dcc0e58bfc811b)) (q (w 0x96c2d888b511ce 0x33e5e388ee815b 0xa459f808d015a 0x2c741818a4f0896) (w 0x1400c82a10fee 0x4004867f1932 0x1ce42b6883e8053 0xa44178843106a))) (q (q (w 0xa60008005149e 0x2b6000818d1125 0x22645580891185 0x96c64c8a4f0079) (w 0x15e201ec5350002 0x165432785f70cde 0xe2c202877f0b1e 0x26cc59e8555075a)) (q (w 0x23a446483310ee6 0x3264056803d1172 0x1fdc527844b0a6a 0x1cfc16c80190542) (w 0x400480050052 0x2b60558100807b 0x250c3c340d3860e 0x293c2258ac90112)))) (q (q (q (w 0x34c05680010e7e 0xa84225803d0113 0xa400280190012 0xeec06d87c48053) (w 0xe342088caf08fe 0x1d7c1218b3d148a 0x20dc41a883d0ee6 0xa4419882f1086)) (q (w 0x293c2bd844b07de 0xa843fb8b1d0622 0x400280190012 0x262400d80a08053) (w 0xa8407382950526 0x1f740af8048807b 0x112c12d80cb11be 0x121402a8a248093))) (q (q (w 0x23bc464827b0fc2 0x2b40248036815b 0x30c04d803d006f 0xa406486551932) (w 0x293c23384690896 0x2415087f7163a 0xa600080050032 0x3fc081807b0405)) (q (w 0x10340a481ef037e 0xcb427283270036 0x184408081730106 0x30406788928037) (w 0x2c7400d8c99011a 0x293c150844b002e 0x1431685f30f22 0x16c41740178002))))))) (q (q (q (q (q (q (w 0x293c004844b002e 0x14014862d0032 0x18b404440178002 0x1415080170052) (w 0x6e22580090032 0x6c41987731079 0x1cfc2c783ad01a6 0x293c00482a10896)) (q (w 0x1401485f10032 0x46c050401b802e 0x326404d803703b2 0x6c19f85110a6e) (w 0xa84234844b002e 0x184400c8a4f0012 0x1401485f30c5a 0x2dc08040178002))) (q (q (w 0x641508017046e 0x15da00bc009000a 0x1d043e940198316 0x1ed446188c50eee) (w 0xd0c1bd401b9156 0x14d433f873f0b1e 0x5c1a785a90c56 0xd0c1204029800a)) (q (w 0x16a41f080378b1e 0x1400b862b0c26 0x1261f48062807b 0x64403e80590289) (w 0x12ec40e81e706a6 0x2224314812080b7 0x2d441bb82c480c7 0x23143bb87e903e2)))) (q (q (q (w 0x1014031868f1186 0x16c0f385db04aa 0x32642d4862b0976 0xf401b80010a9e) (w 0xa422586130282 0x16a40b0829f0536 0x124236836106b6 0x1400b80090c56)) (q (w 0x13a428281e6806f 0xccc39f8a3b0d82 0x1a3c00d403d8c56 0xd4c0c880630102) (w 0x138c5a381e7080a 0x6e09485a90c56 0x1cd40c3810701f1 0xa7c14d8651010a))) (q (q (w 0x16c00d820080b7 0xd6c1b08037007a 0x11b42fd829b053e 0x112c130804902c2) (w 0x5c2d4862b0012 0x40148c99000a 0x28ec31e81608037 0x18ac004873f005e)) (q (w 0xd3c00280170b52 0xa7c40e87ce8053 0xa42cd83e502c2 0xd444268b4704ea) (w 0x18ac004801b083e 0x6e00280170b52 0x6e00d8399046d 0x42028bbf0199))))) (q (q (q (q (w 0x46402c807e8053 0xa401bc0811692 0xd6c22584cd032a 0x2d44399403d86c2) (w 0x2efc41a88c102be 0x164a02cc0430093 0x16408f405b8686 0x3264096805b0512)) (q (w 0xdc00084051246 0x142401e81e70322 0x112c26c86130032 0xd841ad86551246) (w 0x20745a3841f08da 0xbc0b0829b053e 0x15c004808f069e 0x142d4862b0036))) (q (q (w 0x13a42b74037802e 0x1094014403d8a76 0x1740244029899a 0xa40f381910102) (w 0xdc094803d0032 0x20745a38405083e 0xa6c14f835b06c2 0xbc0b0846d0bf6)) (q (w 0x19544918c99069e 0x16a431580090896 0x5c00d8057011e 0x4f200cc001000a) (w 0x28ec12082230156 0x30f42ed84e10e7e 0x18ac2d482a10fee 0x141c122881c8037)))) (q (q (q (w 0x2d1400d80570a56 0x2c742d484690b4a 0x319431582a10fee 0x5c00c846908ce) (w 0x6a2004c0050012 0x2cc00483ef0176 0x4ac0ae40178012 0x19fc0db89850076)) (q (w 0x1400b862b0896 0x21443d589cb109e 0xb0200cc001004e 0x21340ae8255066e) (w 0x2c4437584051226 0x1cfc2c783ad085e 0xcc42d4844b0032 0x2144425884f10b2))) (q (q (w 0x9c00280171396 0x93451d40198002 0x21342ed84e10e7e 0x642348b1d187a) (w 0x5c2d4862b0012 0x660138855000a 0x99437c8c7706f5 0x16a42258851069e)) (q (w 0x6432a8985004e 0x400280170c56 0x2d1462781428037 0x11a43928b1d187a) (w 0x6c42a85a90c56 0x5c00480270032 0x1f640224019800a 0x642d483590796)))))) (q (q (q (q (q (w 0x160028009002e 0x2bf415686231581 0x1c0058b4d1356 0xb5c16a8595040a) (w 0x2fc2c785a91102 0x1416b82d51092 0x408a4005804e 0x2600083f2800f)) (q (w 0x44a005c0010919 0x421940178002 0x6e000842e8033 0xfea013c00107f1) (w 0x421a40298002 0xde000836a805f 0xda201dc00106d9 0x41b740458002))) (q (q (w 0x15e00089328093 0x1b8202cc00113f9 0x4307405b8002 0x1ee0008b6480c7) (w 0x1c5a03ec0011931 0x44a2407f8002 0x19e00080668103 0x732041c00109a5)) (q (w 0x41f340858002 0x23600085668113 0x2002047c001056d 0x400e409b8002) (w 0x2860008992803b 0xc82055c00113f1 0xb5c30d40018002 0x2e7c2d4852d05da)))) (q (q (q (w 0x185430940ad93ea 0x2fe36e80268167 0x2b2060c615167d 0x122061c5a91346) (w 0xa2064c2f50afa 0x13400340cb875a 0x33e3878664819b 0x1b62069c62f0ded)) (q (w 0xe4451340d58896 0xee524803a81af 0x12e0258329000d 0x2e6a06dc52f0b3d) (w 0x18ac60940eb8b66 0xd1207cc6030c0a 0x2fdc01740fd81ee 0x8b40c940ff8b0a))) (q (q (w 0x40615585850afe 0x40e1ee8a050e11 0x1cc2082c1710995 0xba083c3a7074a) (w 0x3224014410b8766 0x44624b8758821f 0x5a089c6330a45 0x33208ac6d10cda)) (q (w 0xee305804d0076 0x2ca026c62904b9 0xc6c02641198a7e 0x4645a8411f8bb6) (w 0x231c10688348233 0x48631488c11186 0x5540a781530099 0x4a631488c2824f))))) (q (q (q (q (w 0x132095c62910dd 0x185427e85ff053e 0x11d40414141939a 0x231c3da83b301b2) (w 0x13a40a040838c52 0x50e31488c081b3 0x2d1c2ef823902dd 0x57611c804c8293)) (q (w 0x5864e6861501b6 0x231a0b3c31b0bb5 0x13ec24b816b8c52 0x272c09481a30286) (w 0x5d6314883482db 0x180c58680db0099 0x5720bcc9cd0c2a 0x18045a385df02c6))) (q (q (w 0x60e00b89b482bb 0x484138826d0099 0x11a43148486830f 0x293c08c89cd187a) (w 0x112c4e7812b024e 0x46431488888313 0xee410980fe8317 0x69c0cf811281ff)) (q (w 0x63631488bc8227 0x18fa06fc0df01fd 0x4c09882cd076e 0x744004817f00a2) (w 0x280c4fb8b2710d2 0x68c0b6871b0e2a 0x154452785bd0c16 0x125c13e818d16a2)))) (q (q (q (w 0x50c17a812902d6 0x16a411740138316 0x27344e787a502d6 0x29440c58a4f080a) (w 0x16a42fb875280a3 0x134138899481ff 0x28ec2c78233012e 0x132098ca4f139a)) (q (w 0x4c40c3416d84e2 0x293c30a85dd04aa 0x1f41f0853b0a7a 0x272c3058b510a82) (w 0x9140b68c4682ff 0x14bc3a985fb067a 0x293c5a8853b01fe 0x5d20b6c9cd0232))) (q (q (w 0x2436f869b00ce 0x163c5b48205075a 0x5fc12a816d1476 0x182c29780ff0bba) (w 0x101408c89cd0c2a 0x15041f0853b149e 0x14f40a18a5105ea 0x502033c18b16a2)) (q (w 0x3165278615018a 0xa544da80d10155 0x182c0a581b5078a 0x294417a85410a76) (w 0x62c5a8853d0286 0x3440f280168157 0x26d402e8141840a 0x6fc1e28291052a))))))))) (q (q (q (q (q (q (q (q (w 0x17e4055804d03f6 0x16a40b58753092e 0x273427e80c50b2e 0x50c52784050232) (w 0x1f429d81290a7a 0x19c3058b510a82 0x5b60e2817e8157 0x272c00985a907e2)) (q (w 0x14403385790156 0xc44191841b14a2 0x273430a82e105c6 0x50c1f08a4f080a) (w 0x1f429d81290a7a 0x182c5a880b30a82 0x58c2ad817e8027 0x273430a8a0b0bfa))) (q (q (w 0x4ac0938b51149e 0x30f40c48c3480cf 0x273430a806700a2 0xf840958127149e) (w 0x14ec094853d0286 0x182c5a8854100fa 0x21f40ba40679396 0x77c0ed8579040a)) (q (w 0x1754176816b0a5a 0x165c2d985a90ba2 0x273430a89cb00ce 0x50c0958127149e) (w 0x1f429d81290a7a 0x182c5a880b30a82 0xbcc35b40678026 0x75425c81a500a6)))) (q (q (q (w 0xec45018b2703a2 0x13e458b871b0e2a 0x2ae24b860b0662 0x17404d800f154d) (w 0x5ec0fe89b5028a 0x194406880f501ee 0x273c50586031012 0x824314886d0156)) (q (w 0x46430a81350422 0x6340c5812b024e 0x14b41a3853b0252 0x14f40a1815f139a) (w 0x182c5a8854100fa 0x12e41b384f8801f 0x280c4a98b0703aa 0x3c2c0873b0e6e))) (q (q (w 0x62c43e817502be 0x125c305854100fa 0x14ec094853d0286 0x1e407c400f96a2) (w 0xcac19889cf1416 0x160439b8b0709f2 0x125c2bc800f040a 0x1754176816b0a5a)) (q (w 0x165c2d985a90ba2 0x49c52789cd0c2a 0x14f40a1818b0256 0x2d44059853b0252) (w 0x312007c0670026 0x1765a885610abe 0x293c30a80d90af1 0xfa4110407996a2))))) (q (q (q (q (w 0x14b461e82ed00a2 0x19c007805d00f2 0x293c08c89cd0026 0x50c1f0812b024e) (w 0x2cc29d81290a7a 0x190c041400f96a2 0x273c0d1818914a2 0x112c23484611396)) (q (w 0xc8c2fe807905da 0x49c52785790ba2 0x14ec09483e10256 0x182c5a8854100fa) (w 0x18540078517166e 0x17fa009c9cd0166 0x273430a805d02da 0x78a02ecb510ac2))) (q (q (w 0x19e305815f041e 0x68c033865302e9 0x125c305807d1396 0x1dda033c14302d6) (w 0x13e02780798c52 0x160439d8a0303a6 0x2d4430582050cde 0x2bfa041c18b024e)) (q (w 0x273c1d68a510836 0x200c2bf85e90656 0x1c4c5588b2709fe 0x57c0e886830d0a) (w 0x49c041887d02ea 0x150403e818b0256 0x17542da85970c16 0x1742d4816b092e)))) (q (q (q (w 0x273400785170026 0x4a429e8143149e 0x20e5a880b30a76 0x14c61e808f14a1) (w 0x12945538347069a 0x1604166808b0412 0x4ac09385e70afe 0x125c0c6818b0aa2)) (q (w 0x674099814302d6 0x5ec0ba860b00fa 0x20c0cc8339009a 0x165c2d485d500ce) (w 0x14f42a0853b0252 0x4c02e85b516a2 0x293c059800f0a2e 0x13c0ea4053939a))) (q (q (w 0x7f4029873b1406 0x5d419c815f009a 0x182c03e81430316 0x16d42d485d500ce) (w 0x1742cb89cd149e 0x4a4009800f0a2e 0x2d4429e85410a76 0x14e04181990166)) (q (w 0x26d2027c04f0315 0xbd452880b90002 0x19b4366804f0092 0x19bc2c0873b0e6e) (w 0x13dc029887d040a 0x17540b584970106 0x1742cb85b50b52 0x1f400785170026)))))) (q (q (q (q (q (w 0x14ec2a081430252 0x273430580b30a7a 0x62c0938b51149e 0x2d442b180b28003) (w 0x40c4e7400f8002 0x2e7c083814302d6 0x2d4452789cd0612 0xe2c0c5812b024e)) (q (w 0x14e15881428027 0x1c4c27c849500a2 0x273c19880370d92 0x4a41c5818b0232) (w 0x145c4e683a50e5e 0x105c52880130aba 0x108c0078a4f0a72 0x2d4420281270256))) (q (q (w 0xf8c39787110002 0x4644e68539074a 0x4ac000842316a2 0x182c0c14013824e) (w 0x29ec15989ca80a3 0x1cec336864b00a2 0x3442cb84970afe 0x10042fe8129075a)) (q (w 0x1b4093833b087e 0x2b40b583a906ba 0x18545a881190576 0x4a202eca4f139a) (w 0x27340d982830346 0x19e4e581cf16a2 0x68c01b86cf09fd 0x6cc09484970662)))) (q (q (q (w 0x62c5a889cd1396 0x2e4028406d839e 0xa5c10480d102ea 0x6640ce84a5040a) (w 0x13fc27c85810266 0x1b2433687131562 0x125c19880370da2 0x17440bd83790252)) (q (w 0xa7c2fe804d0b2e 0x2944301806d0536 0x127402e89cf0206 0xd740b583090286) (w 0xaec1d480ad068e 0x179c30a800f0026 0x293c2028119139a 0xe2c0c58b510aa2))) (q (q (w 0xc7c093812b0846 0x1e94029400f8002 0x62c20285170aba 0x273c094841714a2) (w 0x108c1d2872f0e22 0xfac2c7816b0232 0x4095853907c6 0x2734527812716a2)) (q (w 0x429c8615166e 0x2d444e6812b024e 0x4c060873e8027 0x13c009c3a50e5e) (w 0x45a889cd001e 0x2732007c1270256 0x4093812b0026 0x154c026401396a2))))) (q (q (q (q (w 0x27342b581f303ee 0x15c2028cb51149e 0xea41ae8051094e 0x3c03e85410026) (w 0x4ac0008423063e 0x182c5278b51024e 0x608c89cd0c2a 0x3e26d853d0e09)) (q (w 0xecc37e849717a9 0x125c0af83248027 0x5d4094814304b2 0x14e314860b0f2a) (w 0x100c05382ef0172 0x182c29a807d0002 0x184c29e89cd0d5e 0xeb45288b510c2a))) (q (q (w 0x81c433406d8766 0x2e6c32785da8107 0x2e2c24483328117 0x81c04585f906a2) (w 0x306c6148052811f 0x14d403e808f00a7 0xbbc2bd89cd0c16 0x29c30a81190806)) (q (w 0x2732047c0010172 0x100c177857b00a6 0x14e305807d0002 0xc240e4853903fd) (w 0x14c5c5833301a6 0xd440538535176e 0x464103808b0b66 0x405c89cd0c2a)))) (q (q (q (w 0x14cc2c74053811e 0x273430a816b0b52 0x2d440368a4f0137 0xc14033406d875a) (w 0x68c0618bb702d6 0x4a40a182e70a5a 0x1abc29e83e10e22 0x408c8615175e)) (q (w 0x110c068843f0656 0x1712055c9cb139a 0xa9c06d81c508f6 0x17f45868bb70b66) (w 0x4ac08c89cd0c2a 0x14b42928710815b 0x1504055807c818b 0x2b4407480c5015a))) (q (q (w 0x464305843f0886 0x2d40a340ab939a 0x1341a0844901e6 0x16d412a8121012a) (w 0x15042ed85e300fa 0x464305853d0a76 0x282c2738a4708c2 0x409581270156)) (q (w 0x2b64e58615139a 0x185418d823b0bc9 0x315206cc001139a 0x2d4427380010c2a) (w 0x2b6056861281b7 0x1b452789cf0c2a 0xdfa074cb51075a 0x3d414f83c5035e))))))) (q (q (q (q (q (q (w 0xdfc06d824881e7 0x3a407a80f3009a 0x282c273811901b2 0x273c09581270156) (w 0x2d441d6806d149e 0x282c27386bf139a 0x49c09589cf0156 0x18541d6806d149e)) (q (w 0x1b65a88001139a 0x185452780ad16a1 0x2d42056c44901ea 0x11841a086150df2) (w 0x27345a88a4f0156 0xd02055c0ad0232 0x4644e685250a5a 0x53411e85e4815b))) (q (q (w 0xbb450585b314f6 0x49c52780010c2a 0x36e4e684410256 0x185452780010bb5) (w 0x5d40ef807c81d3 0x2544e585350286 0x3fc0268a7b09ba 0x3a42cb85b50bee)) (q (w 0x127c05680db05c6 0x18543058a4702d6 0x145c52780010232 0x1494094852d0a5e) (w 0x156c30940db939a 0x36e5a8861501b6 0x13fc04380390125 0x2c1c033827f096e)))) (q (q (q (w 0x1cec39b864b12a6 0x16742bf81a30592 0x125c0dc89cb00fa 0x4a4026829f0a6a) (w 0x2c345db816b0b2e 0x12740a18c350676 0x136c3988a0b0786 0x182c26684e709d2)) (q (w 0x4ac0938a4f0c2a 0x17201cc9cd031a 0x15c42a0807d009e 0x71424e81430af2) (w 0x118434e8bb70392 0x4523860b05c2 0x19e30a89cd149e 0x178c05380b904f1))) (q (q (w 0x2edc0e282490ea6 0x18540008a470232 0x1cc4171814b01b2 0x4ac52789cd00ce) (w 0x17e42ed4087824e 0x24405c83d28127 0x178c03e82550242 0x182c29e853b0a82)) (q (w 0x27345278001148e 0xb8c30980a78c2a 0x4ac09380670e62 0x272c30a89cd149e) (w 0x29c62a8c0681e7 0x4ac0938a0b08ba 0x4079804d1396 0x293c4e680d90c2a))))) (q (q (q (q (w 0xdc027807c81ef 0x15c41c5853900a2 0xcac05386cd0ade 0xa9c2c184410e6e) (w 0x17f45db85970b66 0x2540ba820f01ee 0x182c4e580f3009a 0x5ac06c812b024e)) (q (w 0x2ac06d8039148e 0x293c0008b5100da 0x2022027c615139a 0x14ec2a0880b0386) (w 0x21c02680950166 0x18540008a470bfa 0x1b4055803901b2 0x293c4e680db16a2))) (q (q (w 0x4f2043c04f01ea 0x17e411382930176 0x176c2f1880b1846 0x2ebc523853b0a82) (w 0x13c07a808708ba 0x185405580db0072 0x1b45a88001139a 0x122201cc12b149e)) (q (w 0x272a027c56f180a 0x13c29d80a71012 0x176c60085f90a6a 0xa141e783d5012e) (w 0x291c095812707ca 0x18544e68a4f0002 0x202c05389ca809f 0x15042fe85b307aa)))) (q (q (q (w 0x293c0008a470a76 0x21e0278615139a 0x16cc0e285390d2d 0x273400085fd176e) (w 0x15bc2b880510c2a 0x2d4430a804f010e 0xe40958127149e 0x14618783ce809f)) (q (w 0x2e7c043c5fd0b66 0x408c89cd0c2a 0x13c26d84e70072 0x58204bca4f16a2) (w 0x141f8864307c2 0xbb41ad8051109a 0x13a426d809707ca 0x4644e6804f09ce))) (q (q (w 0x49c5278b510002 0x2132002c0390256 0x293c00089cd0262 0xbc17c80e0809f) (w 0x1cf425a813711fa 0x1c642d38b270dd2 0x125c27c8b170e2a 0x31144e5804f02d6)) (q (w 0xf5c2d983e50456 0xbb402681430e7e 0x133427384e909b6 0x49c5a889cd0bce) (w 0xcc452785bd0256 0x2cc458b40518252 0x291c0b58331092e 0x18544e68a4f0002)))))) (q (q (q (q (q (w 0xbb418183ce812f 0x50c075853d0986 0x144523849f012e 0x14bc29685250252) (w 0x273430a80050a2e 0x293c0368b510002 0xe44e7812b024e 0x1460608b50800b)) (q (w 0xd541ab803d02f1 0x185429d850d0626 0xf65278119139a 0xbd40e286190b39) (w 0x2c345288597009a 0x18540298bb70bfa 0x4a424b806d139a 0x50c2bd849d007a))) (q (q (w 0x293c002809b00a2 0x4a053cb510072 0x14c2fe8a510b2e 0x1854053838b0027) (w 0x4a40a189cf139a 0x15ec028849d007a 0xe452780050136 0x1854009405396a2)) (q (w 0x4a40a189cf139a 0x15ec028849d007a 0xe452780050136 0x31542bc401396a2) (w 0x14c27480130716 0x2d4452780010c2a 0x165c01581108027 0x112c047807b14a2)))) (q (q (q (w 0x4a419884970026 0x1b40008615007a 0x14424e8143139e 0x293c002809b0af6) (w 0x2942009cb510072 0x2c9c25a82f50116 0x13e426685970e2a 0xcc424b8097162e)) (q (w 0x4c28b85250252 0x1404d80510286 0x293c0958039139e 0x408c89cd0c2a) (w 0xda002c06d16a2 0x1b4c19580d1022a 0x1c140124013887e 0x154114807c804b))) (q (q (w 0x2d443058005136a 0x1afc2bc402b939a 0x7ec0fe811e8073 0x117417684e70072) (w 0x293c095812708c2 0x18544e6800116a2 0x139c34b803880a3 0x49c230845d05da)) (q (w 0x45a88a4f0256 0x14e0288615139a 0x12e30581a30095 0x272c14881410529) (w 0x6fc43885970096 0x50c24b80530126 0xac305807d186e 0x4a40b58005136a))))) (q (q (q (q (w 0x139c01c8a471336 0x49c230845d05da 0x45a88a4f0256 0x273402880790c2a) (w 0x150435f80468097 0x117417684e70096 0x2d44095812708c2 0x273430a8a4f0002)) (q (w 0xee17a803a808f 0x100c1d680cf0199 0x50c24b803b14a2 0x182c12483090252) (w 0x291c0b58005136a 0x176c2cb8319139a 0x18541c583a700f2 0x45278b5109ce))) (q (q (w 0xec2b18bae8077 0x139c02385db0bee 0x1174093812b05da 0x2d44000861508c2) (w 0x1d4a023c9cd149e 0xb8417180c30d5e 0x11c4e681190c2a 0x12e5a88001149e)) (q (w 0x16cc297806705d9 0x27b462185db009a 0x18544e6804713ea 0x2d440008a4f012a) (w 0x1274083805c80a3 0x14426d85650286 0x1f402580130786 0x293c5a8860b0a6a)))) (q (q (q (w 0x11c4fa89ed0056 0x144da8615139a 0x16a458a40138716 0x50c197843f1736) (w 0x1b3401b83dd0656 0x4c0ba82b90cd2 0x293c5a880010716 0x26d402389cd0056)) (q (w 0x3fa009c3ef000a 0x136c199899b0a5a 0x12201bcb9b01d6 0x27dc366802917e2) (w 0x14e15c86670cd2 0x1b4c19580d10515 0x15a202ac9ed087e 0x34400b405d8a4a))) (q (q (w 0xcac38384450cda 0x4a424b80c9096a 0xf0c0b5849d00ba 0x12c02884cd00aa) (w 0x50c17a805302ea 0x182c1f78013006e 0x293c5a880010232 0x11c4fa89ed0056)) (q (w 0x144da8615139a 0x13414f81768027 0x30d45db8b0d0ba6 0xefc1e182ed0a5a) (w 0x46402884db0c9e 0x25402389f513da 0x293c5a885350002 0x15e201bc9cd0c2a)))))))) (q (q (q (w 0x14bc5db81c50076 0xdc2738c43009a 0x2d440008615012a 0x294402389cd149e) (w 0x19b400340378026 0x27c094403b8e76 0x125461b8143092e 0x293c5a889cd0afe)) (q (w 0x273430a815c8097 0x125c09440518002 0x30dc026814318ae 0x2d4400089cd053e) (w 0x2c0c05e4053949e 0x1342bf8277075a 0x83c4e5829f00a6 0xdc0ba825500b2))) (q (q (w 0xac00289b50076 0x16d42cb860b0002 0x294402885a902d6 0x293c4e680470026) (w 0xeb40cd8128806f 0x193c0a1849d00ba 0x4642f180d309ce 0x18544fa89ed16a2)) (w 0xac00289b50076 0x5ac2cb860b0002 0x4c52880510b52 0x4e52789cd008e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1777793),(2,10671366223),(3,157234323775502),(4,1540279456911474758),(5,1585337444088905816),(6,788217355763310608),(7,136905372786883),(8,141299459285046),(9,120408872329295),(10,10603716638),(11,1288063580369010702),(12,1558296054712582170),(13,1558296054712647754),(14,74961887142613322904313953),(15,636376142448979179459323551919),(18,71939646596776410226475208),(19,188022394642502),(20,188022327492678),(21,8657690639),(22,10478165015062468829203),(23,1558295504352788506),(24,8375664084311025746090),(25,136351656902713),(26,1427393349677757698625255076527183845795266577),(27,986392234659160143),(28,5192923331459230677560413497458864),(29,203963567955982),(30,8892393622247847968897),(31,986403780672577695),(32,28186771518),(34,1504246261309063238),(35,121510732767311),(36,1504245711217672206),(37,13651500412596082597970),(38,98967590600833),(39,9003105606937009815681),(40,136905574023297),(43,70372905181198),(44,252231819058208782),(45,38690238400125904376971338),(48,70374046162975),(49,28992077886),(52,1040432681274720431),(56,9298262511619103187123),(57,13577380161132188786705),(58,1058448728716075162),(59,102816485294234),(61,35063091961364546388115530),(62,11677450286),(63,32342381650910976496189482),(64,576514084523606078),(65,14497112150),(66,10552519480646496935950),(67,2854839792544374048148407017251928050551603400),(68,4612194984014454964241),(70,563012083009585214),(74,1121528812863414441),(76,1585329197751664719),(80,8590442552),(81,12416393279),(84,12282224664),(86,132507057610881),(95,235851150450758),(98,76473450488742895968469198),(99,284755528844466903999616098330),(100,31435871780660140250316814),(101,188030649032774),(106,1711489362825191531),(107,38689795628726339617931295),(111,4243192539749424783379),(113,38689205310393034637303825),(114,7158165463547801493650),(116,16376463489),(118,102816552321087),(119,589328374371474593181169139854),(126,1053962723153895571),(128,503637012723911955489638223225871143288850),(130,8781690634857772146863),(132,9445818462456935719085),(133,12765664862997775466522),(135,203965246095430),(137,168798665395774055638519414805783537401862),(140,1695873),(147,1876097),(148,15704531050),(149,1597569),(151,9798991907),(155,196819561537571),(156,106663836270726),(157,106664104706182),(158,106664641577094),(159,15234908294),(161,15436095590),(162,106663970488454),(164,633900564749423758859719508139),(171,1026919682631073959),(173,986391134678106271),(178,1085468127255675049),(179,9445854489604351500417),(181,16241401970),(183,1026919682631098536),(186,12214870070),(197,1056846),(208,71939498793112749145948328),(227,1071985917487882413),(235,8781523974182225133714),(261,264946977058585755172072538126),(266,12281626687),(274,193520556802136),(276,16980517039),(293,8486159873126987292771),(308,1058449279075868826),(309,1035926881885814886),(311,1085464278964977830),(325,23879015370797896071069710),(340,1135011021960085660),(346,1288079525166702606),(348,1288077325875011598),(357,2914887338908084027406),(381,17181565103),(382,71939609680763667063554182),(390,963883583378350214),(394,1071983720074961031),(395,19109822912278910582534009236425588762),(397,16443154561),(398,873799495061987487),(411,1294399),(420,1630361895557636173),(444,1139543212648366256),(447,1053962723422486682),(448,12282224726),(450,100065222320144),(451,128655075131455),(459,133053121708095),(460,14429708351),(462,130854098821183),(463,8781708649256550097071),(465,8670987648019868377263),(471,119858981978175),(474,810743601982406719),(482,986391685037899935),(483,1058473471284658342),(484,13020586118),(494,12322888959833724805134),(504,1139547611231781052),(507,38689869415704834284912727),(515,846779546162536602),(528,138550679928895),(531,1153058409174188184),(541,614090803816416128956676489358),(542,113812541137055),(551,589330491430513965380091986054),(559,126456051843135),(561,819754099772031039),(569,100066027626524),(571,1058448728514674830),(574,4243192539750364536882),(578,1585329197751697487),(585,8966135553199758000274),(590,16242229475),(591,16242262243),(601,106664910217375),(610,14362820694),(619,1139543212648267957),(620,16712081643),(630,1139547611231649980),(632,1117024664621220008),(634,77380587593334281792471213),(647,1062978719843737770),(654,1048638),(659,139104395444254),(666,17181843631),(732,1135041812513849524),(739,4722888963653842223154),(741,73148646149317541103878290),(786,8043618171438351753274),(794,10403045406),(797,9150269687976640061527),(800,95667712679960),(801,76473745663672971553325268),(804,2353044272575195520487022754652223),(808,1139514622124294240),(810,17181794479),(814,126456924520550),(815,34155954870290006558761023),(816,3547421),(821,963869287847886934),(826,11677728831),(827,117659958689855),(828,95667310608447),(829,8781523978030515740814),(831,17181761711),(832,9150427321111833264248),(837,16040878255),(838,1728679),(851,9798991973),(858,86871217586206),(860,126453636186214),(861,133050705952882),(862,131951194325104),(864,1026919683100868776),(865,932332543839166510),(866,85771705958428),(870,3481935),(871,2974031),(874,3383639),(875,2842967),(876,1711436585461702748),(877,1585381974309797919),(886,136349240836216),(889,1540294300586934359),(892,17181843691),(895,7158183480145871061126),(897,1089990971021205705),(898,130857454854339),(901,9335174029561080512725),(905,3416427),(912,128652659441770),(924,16980517095),(927,15705358563),(937,599233709292125307270466224332),(961,932356186829086862),(966,13356005721448725102666),(984,1040432130981970062),(993,74962256325246109491724454),(997,299615645461891783585207672888),(1010,95667310608430),(1014,102264380375098),(1017,113259496652878),(1021,119856566419546),(1022,113811735830687),(1025,13355924648408021327914),(1026,783713206380052543),(1030,1135006073687965820),(1032,7896044216647773003834),(1038,124806650757288),(1041,131953073193023),(1062,1139547611231617208),(1083,1044962122311065775),(1089,138548264091772),(1090,12617998483),(1102,8670811988390866796691),(1103,8670843516337842946223),(1137,100616991399982),(1148,12282347583),(1161,3547457),(1168,1094477526137757831),(1169,12215238719),(1193,3481959),(1212,12483739711),(1229,1139543212648366288),(1237,100065357119542),(1239,3514721),(1242,10604257310),(1253,12483305530),(1254,2064513),(1255,14630789210),(1258,9798991968),(1260,38689205292379186219532358),(1275,3449175),(1286,1117010367546597430),(1287,2892119),(1288,3416445),(1293,27918336062),(1300,28723642430),(1302,842260551895662682),(1307,12214599743),(1312,3383631),(1314,3416411),(1315,9445872513350522175704),(1316,2744607),(1319,2031745),(1320,14362353750),(1321,2941271),(1325,130857387450534),(1331,981870487116439579),(1333,140754200338616),(1337,1071985917487980717),(1340,3383659),(1345,3449203),(1359,102816753819802),(1368,3416435),(1421,14698438810),(1422,9335079443521531822237),(1427,3449191),(1433,1153058408301527145),(1437,977398780709625990),(1443,1153058410180837545),(1446,1094498968359362743),(1448,1966209),(1460,1099011914909311159),(1469,15235211423),(1477,69521204589670402503540930),(1484,77380440005868694613459113),(1487,1139547611231781084),(1499,1139543212715376828),(1510,1878060425422848074),(1521,100616992186414),(1536,8929206035155875692742),(1538,9445818464107209760967),(1554,623994324130717185556325417147),(1561,1094477526137757862),(1563,16712081639),(1569,1139547610493149365),(1570,1139547609687875765),(1579,9335174030111171870889),(1615,7895990143215137570841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1908857 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3141d680ad0095 0x5ac0098037176e 0xec02885970b52 0x293c5a881190c16) (w 0x26d44e680470056 0xa945db4013800a 0xae40ba40378a5e 0x149c00080950056)) (q (w 0x293c5a889cd000a 0x273c19881288077 0xf74024838b1336 0xbd401d86690d9a) (w 0x13a4009802b139a 0x127a01dca4f16a2 0x291c29e8b9918ae 0xec0a1404789d2))) (q (q (w 0x2d44527804714a2 0xee30a89cd0002 0xcc40038a490091 0x300417789cf0252) (w 0xec62b8b470b66 0x149c009802b0c16 0x2d442748a47000a 0x18544e68a4f0002)) (q (w 0xee01b804c800f 0x145c33284971799 0x181c19882b502d6 0xa8c09489cb09da) (w 0x13418d84d7188a 0x185426d80370286 0xac5278b51139a 0x273c00289b5000e)))) (q (q (q (w 0x18540b340378026 0x273401b803b0002 0xde0038a4f16a2 0x13fc1a481370225) (w 0x2c9c17c80df09f2 0x82c14584970e26 0x5ac33286670596 0xcc4027808501ba)) (q (w 0x3114094873f1396 0x182c0a8831b09ae 0xac2a889cd0bce 0x4c4e78005136a) (w 0x136c0a184cd006e 0x2e2a01dca4f16a2 0x125c0648a51010e 0x127401e81290662))) (q (q (w 0x1342978b9f02d6 0x139c26d81430076 0x4644e68615099a 0xac5278b510002) (w 0x4c4e7812b000e 0x11e3148a668077 0x12e1d98c0114a1 0x273c14582ef005e)) (q (w 0x401d8a4702d6 0x291430a89cd149e 0xdc02380170cca 0x144da802b0026) (w 0x13d4094402f8c16 0x16cc017832b0662 0x44e686150bb6 0x4c4e78a4f16a2))))) (q (q (q (q (w 0x83c02c402f8076 0x17940ba89cb04aa 0x13418d8c43188a 0xec523816b005e) (w 0x293c00089cd0c2a 0x144da80070056 0x14445398148805f 0x14ec00c85ff0656)) (q (w 0x19940948a450a4a 0x2c7402380170416 0x185430580e909ce 0x293c5a88001139a) (w 0x26d409581270056 0x112c00989cf000a 0x82c0944017805e 0x2c7417680470212))) (q (q (w 0xac5a886150c16 0x144da812b024e 0x16cc2258013139e 0x5c2da804d005e) (w 0x6600389cd149e 0x1254195804b00f5 0xde401e8c05038e 0x273c00086150a76)) (q (w 0x16cc2cb844b0026 0x16d4026802f0bee 0x5c2d4816b000e 0x293c00c84e7139a) (w 0x101c01c403796a2 0x1ec1d98a510e06 0x185461b8143092e 0x1342fc85970002)))) (q (q (q (w 0x139c0b580070b6a 0x5c2d48b510032 0x3441988a4f139a 0x4a410580dd1396) (w 0xbc225860b006e 0x273c00289b50056 0x284000c18b0026 0x1e1d98028800b)) (q (w 0x12009c0010a39 0x1f2002c255066e 0xab400940179246 0xa619b80128033) (w 0xcdc015c0011435 0xde19880e2805f 0xe600086770a39 0x7ac0eb80f100dd))) (q (q (w 0xa7414c81a08077 0xaac0768828807b 0x1d401083c8808f 0x2fc514402188ee) (w 0x2d435e404b85ea 0xcdc02b404d815e 0x160268004809f 0x2c9c2028b330969)) (q (w 0xbd424b80410096 0x21ec18e80288097 0x7cc3604005800a 0x85c0b2826f009b) (w 0x14e2a3839e80a3 0x874000804f0d69 0x102c4ea404f8086 0x27dc58d87fb0de6)))))) (q (q (q (q (q (w 0x1aec09e804100ab 0x1b2a020c21f043a 0x152c52d405580aa 0xe5402a83dd0cba) (w 0x343f985350d7a 0x94415786790d86 0x10c10f86bb027a 0x8741c080a9023a)) (q (w 0x1fec205847c80ab 0x1ae424b8b1b13aa 0x4f4128820514b6 0x15e10f821d0d76) (w 0x184400080550081 0x2a408e80570083 0x10405440558702 0x3092020c381023a))) (q (q (w 0x136402086130c56 0xb4c09f80550e42 0x13c10e813d05ba 0x13e12587208083) (w 0x13a02ac6550a96 0x18443185490a8a 0x18ac30980550fca 0x8142cb80710b02)) (q (w 0x4f416f821f0d76 0x13e10e80010d6a 0x10141c186db13a9 0x13c03085df10c6) (w 0x9340008a29135e 0x1ad402082d305a2 0x87409e87e5100a 0xe2403087f2809f)))) (q (q (q (w 0xbc558804e80b3 0xbc3088058805f 0xb4c16887e50002 0x87435a8041027a) (w 0x220c1c8808c805f 0x18ac19b86bd13aa 0x35c4ea404f8c5e 0xcdc0258083080a)) (q (w 0x1ae435e86b50002 0x13c309854b0a82 0x11dc3c187210fe6 0x1aec128824d005e) (w 0x4f416982d1043e 0x202017c041043a 0x21bc1c8840b0cf2 0x8741c080a9027a))) (q (q (w 0x12a027c001005e 0x1ae439080010cf2 0x21ec317800f0df2 0xe0409e824d009e) (w 0xbc10f821d0d76 0x2ac433c8a1a8097 0x13e10283b30b0a 0x13c4358a2d0891)) (q (w 0x1ae439084970002 0x218c1c485490a8a 0xb5410f86bb0096 0x87409e82d305a2) (w 0x12e01783810082 0x1fec1d9810f0b09 0x15435c82f5007e 0xb5410286130a96))))) (q (q (q (q (w 0x1fcc1c0813d05a6 0x87c10e86bb0ffa 0x7bc1468056809f 0xe04054804f0c22) (w 0x12c23b8721005e 0xbe10e804104a2 0xa601780b50051 0x327a003c2f5000d)) (q (w 0xbe3208675055e 0x1065358273084d 0x21ea025c1b10a1d 0x2f8c407400f801e) (w 0x13e15782ad002a 0x54417801105f5 0x19ec02ac04f055a 0x153400a806b087a))) (q (q (w 0x2bc3f9404f809e 0x5402a804f016a 0x540868336802b 0x4fc16a8b4c802b) (w 0xa4129404f8276 0x76310801c80ab 0x5202bc6490029 0x197c00a40598f96)) (q (w 0x1862a3844e80bb 0x282033c3170029 0x16f400e406d8c52 0xd601b8034803b) (w 0xde40186cf0091 0x22024c1f70099 0x2604c8a0f05ea 0xaa026c0150a39)))) (q (q (q (w 0x5f425b402b948a 0x4026406f8302 0x244249404d86c6 0x9a2038c21f169a) (w 0x10ea03cc0750552 0x1b1203dc31502e6 0x41203ec0b5015e 0x8c17e40818a96)) (q (w 0x152c0b880810047 0x248c008867e8107 0x8a042c2ad066e 0x152c0b880810172) (w 0x2f8c011c01506c6 0xcdc5bd82af066e 0xd441e4081810a 0x28dc1c2865508a2))) (q (q (w 0x443f3882b0246 0x8e24f8022806b 0x227423b80650279 0x2d43f6408580ea) (w 0x25e41558337015e 0x1aec20583f6810f 0xe044ea807108a2 0x2bc05a8b7b0152)) (q (w 0x22e19b860b0856 0x182c155803501d9 0x21c07d82ad002a 0x2e40454035866e) (w 0xd619b8087006a 0xb4080806f058d 0x244c33089531506 0x6ec37586e70dca))))))) (q (q (q (q (q (q (w 0x182c03f801b00b6 0xcc424b8457055a 0x1c8435d83b3002a 0x4bc35383a300e2) (w 0x1ae45bd83810152 0x20400a83630856 0xcdc05a80af0172 0x6e01a833700fa)) (q (w 0x28da016c535107d 0x1b643ab89af090a 0x8441e802d002a 0x11cc22b81170236) (w 0x6c0768011105a 0x6e01a82ad066e 0x2c37786d5004d 0x182c21580350c4a))) (q (q (w 0x20442b84c505ea 0x2e41558811002a 0x214400d8979066e 0x25e405282ab0036) (w 0x5a005c3370036 0x2e00582af11c6 0x1bfa00bcbe3002d 0xab442080b510fe)) (q (w 0x99c20780588037 0xab425988408043 0x217443f8297066e 0x6c19b40278556) (w 0x1aea016c2ab10ba 0x843ce403580ca 0x29401488e111e6 0x87445280350f62)))) (q (q (q (w 0x209414388410172 0x2174157802d055a 0xa619b80270556 0x3c442080b50d75) (w 0xaac42e8337055a 0x19ea014c029005b 0x150401380f1006a 0xabc15688251082)) (q (w 0xcdc155885d10fe 0x7aa013c02911da 0xd4024801b050e 0x217446a821d042e) (w 0xb401383370556 0xe5c01488ed0a82 0x6c15788248037 0xb0a013c0630037))) (q (q (w 0x401389130036 0x63c0c283c68037 0xcac06a8444804f 0xb4c02940298f1a) (w 0x1c1443a402d85ae 0xab40578842806b 0x147419b80650dda 0x15ec2dc40538002)) (q (w 0x16e2bd849e80b3 0x1272031c21f0035 0x2d3400d406f8af6 0x1fe00089d880fb) (w 0x6a040c57b0ea5 0x2da400d408b9242 0x23e619801a811b 0x6a048c3f10035))))) (q (q (q (q (w 0x15ec2e54093909a 0x25e321801a812b 0x171a027c04f0035 0x403940998002) (w 0x8e2bd80228003 0x108200dc0710035 0x2112038c3af0016 0x26aa039c8330016)) (q (w 0x2dc00c80b10172 0x26e2a5843a8033 0x26203fc39100fd 0x12ac01240998766) (w 0x13c401a402585ca 0x11dc02d403585b6 0x28609f82fc813f 0x7ba012c4a90049))) (q (q (w 0x392053c06502e6 0x6c4042803101e2 0x296c315801f00b6 0x152c39c81710c26) (w 0x29c36180a0803f 0x2162a581b108ee 0x16c3e1807b0289 0x1ee2a58a5b010a)) (q (w 0x152c04d806b05f9 0x16c1e4807480d7 0x1ec00180f100d6 0x184c315822914b6) (w 0x1942001c0170a96 0x274442803300da 0xce00882ad0c56 0x5cc01980350271)))) (q (q (q (w 0x184c315800302d2 0x7c2a584b10452 0xcc43f94003802e 0x3c4516810b0e42) (w 0xae015801f81a2 0x2543fd85990131 0xbf2019c02b1106 0x178201ac1b100b6)) (q (w 0xc3431882e300b2 0x1240c780271676 0xc403a8077103a 0x16c09f865501e2) (w 0x194026802505fa 0xd4001854b03d2 0x9e032804d0a96 0xa3c10282190065))) (q (q (w 0xb444f40318056 0x1c84044800e8067 0x220c00687f30272 0xc414780530432) (w 0xf1403880330056 0xe40ee81e100ca 0xac03b400d82e2 0x8d40ad80710072)) (q (w 0xb401d8078801f 0x55c006803d001e 0x5c40f081dd004a 0x19402f802702d2) (w 0xe001804d0a96 0x362a5839d0025 0x340b8809f0105 0x3600b804d0006)))))) (q (q (q (q (q (w 0x1e5c469840b0011 0x9ac00a80a50452 0xecc45f84ab10ee 0x19ac25484af011a) (w 0x54c15588550172 0x2c46d814f02aa 0x28440144009915e 0x1bc440688d314f2)) (q (w 0x894315862f0dde 0x1e5c46b840b0082 0x204052801d0896 0x22fc00480f5016a) (w 0x541b182eb05d2 0x233c24b80b90cd6 0x12bc04684ad0096 0x21dc13582ab10aa))) (q (q (w 0x53c0a984a90956 0x118c1da833702aa 0x4c0a98155029e 0x3ba005c16f0013) (w 0x24028400f8012 0x1600288228013 0x2bc0b880850045 0x21c157833711f2)) (q (w 0x22c03487e4802f 0xcdc00b8063015e 0xcdc05c8087055e 0x12e45298006802f) (w 0xdfc17a849710d6 0x1ae4072872100fa 0x541b1868d0702 0x56419b80b5015e)))) (q (q (q (w 0x21c47c80750e7e 0x21e200ec01704a2 0x1f417a83b300ce 0xe0435c80e50746) (w 0x3d45168b7b0d1a 0xd8c0ac801d01a2 0x23e40578017002a 0x7619b80b5010e)) (q (w 0x1ae400480210009 0xa3434083810152 0x2d447c80af002e 0x94c0438055066e) (w 0x11f44354009803a 0xb5443c837f092e 0xe0435c80610c76 0x2bc00a83630792))) (q (q (w 0xcdc05280b511f2 0x21c047806f00aa 0x741298205002e 0x1b5c00f40098012) (w 0x28b423b801b000e 0x2d4127863516f6 0xe64086801506c6 0xcdc04380f50012)) (q (w 0xabc063881a800f 0xcdc1cc802e802f 0x5e00b80090146 0xcdc157800717c5) (w 0x206400b87a6800f 0x39c07a80d1055e 0x1ae200bc337010e 0x541b1813f0106))))) (q (q (q (q (w 0xcdc04380f10732 0x1c19b8017016a 0x1c5bd801a800f 0xcdc04380f50732) (w 0xcda003c3370702 0x2bc0274017816a 0x6e0438017066e 0xdfc3fd8331006d)) (q (w 0x1ae416a849705ea 0x541b1813b0e42 0x2bc0cc8215000e 0xe6415780430006) (w 0x6c40d68017066e 0x21a001c01b010e 0x760038009153e 0x1ae413880210dd9))) (q (q (w 0x150400280af0152 0x3400e800f0016 0x5c0d6801b0006 0x241cc8087055e) (w 0xe47c8215066e 0xc1268297010d 0x241278009000e 0x28dc205805c8007)) (q (w 0x14d441f80190072 0x44309854b08be 0xc4918337055a 0xcac065803e800b) (w 0x1c8c52086d5008a 0x14d441f83950002 0x184c2a5845f05ea 0x6401c82ad0022)))) (q (q (q (w 0xc04383371246 0x143c44001802a 0xc0238337024a 0x27404a4005855a) (w 0xd8c2028a0d0126 0x211400a801901ea 0x141c280010a32 0xe1c0438535107e)) (q (w 0xcdc49180110caa 0x17400182ad0146 0x117c29a883f146e 0xab400886130a96) (w 0xcdc49180190072 0xa8409640078006 0x8404a88430122 0x2114003878901fa))) (q (q (w 0xe1400085170a32 0x20fc2a5845f000a 0x195429a8613070e 0x4400a836301ea) (w 0x6401c82ad008e 0xc04383371246 0x641568a0c8003 0x28da002c3370006)) (q (w 0xcc422f82f500fe 0x184c1c3883f0a96 0x4400a86550452 0xcdc49180190072) (w 0xc00080731066 0x160028007855a 0x1e242cb80a30bbd 0x28dc1c8840b00ae)))))))) (q (w 0x152c22f870b012e 0x184c1c3883f0d16 0x4400a86550452 0xcdc49180190072) (w 0xc00080731066 0x1c2028005055a 0x26 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h69 h75 h95 h111 h112 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4003,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1230 u96 96),(R u75 Z2211 75),(R Z3226 u125 125)⟩,⟨⟨Z405,Z4100,Z405,Z405⟩,(R (R Z1470 u30 30) u61 61),(R u63 Z2398 63),Z3536⟩,⟨Z704,Z1779,Z2727,Z3787⟩,⟨(R u18 Z985 18),(R Z2005 u111 111),(R (R Z2934 u59 59) u61 61),Z3917⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4029,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1277,Z2265,(R u63 Z3270 63)⟩,⟨⟨(R u75 Z542 75),Z4119,(R u75 Z542 75),(R u75 Z542 75)⟩,Z1536,(R u34 (R u18 Z2551 18) 34),Z3594⟩,⟨Z804,(R u98 Z1837 98),Z2773,Z3823⟩,⟨Z1037,Z2044,Z2981,Z3939⟩⟩,⟨⟨⟨Z261,Z4047,Z261,Z261⟩,Z1341,(R Z2324 u111 111),Z3328⟩,⟨⟨Z565,(R Z4135 u112 112),Z565,Z565⟩,(R u32 (R (R Z1629 u16 16) u30 30) 32),Z2636,Z3651⟩,⟨(R u18 Z891 18),(R Z1901 u69 69),(R u127 Z2841 127),Z3858⟩,⟨(R u82 Z1107 82),Z2093,Z3087,Z3962⟩⟩,⟨⟨⟨Z335,Z4064,Z335,Z335⟩,(R u32 Z1407 32),Z2363,Z3458⟩,⟨⟨Z638,Z4155,Z638,Z638⟩,(R u98 Z1735 98),Z2681,Z3733⟩,⟨Z936,(R u98 Z1949 98),Z2892,Z3883⟩,⟨Z1167,(R u34 Z2134 34),(R Z3121 u123 123),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1239,Z2229,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z424 1),(R Z4105 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1479,Z2436,Z3542⟩,⟨Z716,Z1791,Z2739,Z3793⟩,⟨(R u82 Z1000 82),(R Z2010 u111 111),Z2947,Z3923⟩⟩,⟨⟨⟨Z159,Z4034,Z159,Z159⟩,Z1286,(R Z2275 u112 112),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u75 Z546 75),Z4123,(R u75 Z546 75),(R u75 Z546 75)⟩,(R Z1552 u96 96),(R u98 (R u82 Z2577 82) 98),Z3614⟩,⟨(R (R Z826 u96 96) u112 112),Z1850,Z2787,Z3829⟩,⟨Z1044,(R Z2059 u112 112),Z2992,Z3944⟩⟩,⟨⟨⟨Z307,Z4052,Z307,Z307⟩,(R (R Z1367 u11 11) u59 59),(R (R Z2328 u111 111) u125 125),Z3337⟩,⟨⟨(R u75 Z597 75),(R Z4139 u112 112),(R u75 Z597 75),(R u75 Z597 75)⟩,(R u34 (R u1 Z1663 1) 34),(R Z2645 u123 123),Z3682⟩,⟨(R u82 Z903 82),(R u34 Z1910 34),(R u127 Z2849 127),Z3864⟩,⟨(R u82 Z1120 82),Z2103,(R Z3094 u59 59),Z3967⟩⟩,⟨⟨⟨Z345,Z4083,Z345,Z345⟩,Z1414,Z2375,Z3464⟩,⟨⟨Z648,Z4160,Z648,Z648⟩,(R u98 Z1740 98),Z2691,Z3739⟩,⟨Z950,(R Z1979 u55 55),Z2902,Z3899⟩,⟨(R Z1177 u95 95),(R u98 Z2154 98),(R Z3198 u61 61),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4018,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1251,Z2235,(R u127 Z3250 127)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4110,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R (R Z1495 u95 95) u125 125),(R Z2460 u16 16),Z3572⟩,⟨(R (R Z747 u11 11) u16 16),Z1799,(R Z2750 u125 125),Z3801⟩,⟨(R u82 Z1010 82),Z2019,(R (R Z2960 u123 123) u125 125),Z3929⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4039,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1308 18),(R Z2299 u61 61),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u75 Z551 75),Z4127,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u63 (R u32 Z1563 32) 63),Z2594,Z3618⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z2795,Z3833⟩,⟨Z1064,Z2070,Z2998,Z3950⟩⟩,⟨⟨⟨Z316,(R Z4056 u112 112),Z316,Z316⟩,(R u75 Z1381 75),Z2332,Z3384⟩,⟨⟨Z618,Z4145,Z618,Z618⟩,(R u98 (R u65 Z1689 65) 98),Z2653,Z3688⟩,⟨(R u82 Z910 82),(R u34 Z1924 34),Z2859,Z3874⟩,⟨(R (R Z1151 u24 24) u55 55),Z2112,Z3111,Z3971⟩⟩,⟨⟨⟨Z353,Z4089,Z353,Z353⟩,Z1429,(R Z2379 u112 112),Z3489⟩,⟨⟨Z656,Z4164,Z656,Z656⟩,Z1751,Z2699,Z3759⟩,⟨Z961,Z1985,Z2907,Z3906⟩,⟨Z1211,Z2171,Z3215,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4024,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1267,Z2253,(R u63 Z3266 63)⟩,⟨⟨Z460,(R Z4115 u112 112),Z460,Z460⟩,Z1532,Z2525,Z3578⟩,⟨Z752,(R u98 Z1826 98),Z2755,Z3808⟩,⟨Z1023,Z2031,Z2966,Z3935⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4043,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1325 82),Z2309,Z3321⟩,⟨⟨(R u75 Z557 75),Z4131,(R u75 Z557 75),(R u75 Z557 75)⟩,(R u63 Z1572 63),(R (R Z2620 u55 55) u59 59),Z3633⟩,⟨(R u82 (R u65 Z859 65) 82),Z1880,Z2805,Z3840⟩,⟨Z1076,Z2083,Z3016,Z3957⟩⟩,⟨⟨⟨Z331,Z4060,Z331,Z331⟩,(R u32 Z1400 32),Z2342,Z3434⟩,⟨⟨Z628,Z4151,Z628,Z628⟩,(R u34 (R Z1729 u2 2) 34),Z2673,Z3719⟩,⟨Z917,(R u98 Z1937 98),(R (R Z2884 u24 24) u55 55),Z3879⟩,⟨Z1158,(R u34 Z2119 34),Z3115,Z3975⟩⟩,⟨⟨⟨Z399,Z4094,Z399,Z399⟩,(R Z1441 u96 96),(R u63 Z2390 63),Z3496⟩,⟨(R Z666 u69 69),Z1765,(R (R Z2721 u55 55) u61 61),Z3763⟩,⟨Z967,Z1994,Z2911,Z3910⟩,⟨Z1218,(R (R Z2195 u11 11) u59 59),Z3222,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1234 u96 96),(R (R Z2217 u111 111) u123 123),(R Z3227 u125 125)⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,(R (R Z1471 u30 30) u61 61),(R u63 Z2399 63),Z3538⟩,⟨Z706,Z1780,Z2729,Z3789⟩,⟨(R u18 Z986 18),(R Z2006 u111 111),(R (R Z2935 u59 59) u61 61),Z3919⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4030,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1280,Z2269,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u75 Z543 75),Z4120,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1545,(R u34 (R u18 Z2557 18) 34),Z3595⟩,⟨Z805,(R u98 Z1839 98),Z2779,Z3826⟩,⟨Z1038,Z2047,Z2989,Z3940⟩⟩,⟨⟨⟨Z300,Z4048,Z300,Z300⟩,(R Z1363 u59 59),(R (R Z2325 u111 111) u125 125),Z3331⟩,⟨⟨(R (R Z587 u11 11) u16 16),(R Z4136 u112 112),(R (R Z587 u11 11) u16 16),(R (R Z587 u11 11) u16 16)⟩,(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),(R Z2641 u123 123),Z3661⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1903 u69 69),(R u127 Z2843 127),Z3859⟩,⟨(R u82 Z1109 82),Z2096,Z3091,Z3963⟩⟩,⟨⟨⟨Z336,Z4080,Z336,Z336⟩,(R u32 Z1411 32),Z2364,Z3460⟩,⟨⟨Z639,Z4156,Z639,Z639⟩,(R u98 Z1736 98),Z2682,Z3735⟩,⟨Z938,Z1958,Z2895,Z3885⟩,⟨Z1168,(R u98 Z2145 98),(R Z3122 u123 123),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1242,Z2230,(R u63 Z3236 63)⟩,⟨⟨(R u1 Z426 1),Z4107,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1481,Z2456,Z3543⟩,⟨Z717,Z1792,Z2745,Z3794⟩,⟨(R u82 Z1007 82),Z2011,Z2948,Z3924⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4036,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1288,Z2276,(R u127 Z3291 127)⟩,⟨⟨(R u75 Z547 75),(R Z4124 u112 112),(R u75 Z547 75),(R u75 Z547 75)⟩,(R u63 (R u32 Z1557 32) 63),(R u98 (R u82 Z2583 82) 98),Z3615⟩,⟨(R (R Z828 u96 96) u112 112),Z1852,Z2788,Z3830⟩,⟨Z1048,(R Z2063 u112 112),Z2994,Z3945⟩⟩,⟨⟨⟨Z308,Z4053,Z308,Z308⟩,Z1369,Z2329,Z3339⟩,⟨⟨(R u75 Z598 75),(R Z4140 u112 112),(R u75 Z598 75),(R u75 Z598 75)⟩,(R u34 (R u1 Z1666 1) 34),(R Z2646 u123 123),Z3683⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),(R u127 Z2850 127),Z3866⟩,⟨(R u82 Z1121 82),Z2106,(R Z3096 u59 59),Z3968⟩⟩,⟨⟨⟨Z346,Z4084,Z346,Z346⟩,Z1423,(R Z2376 u112 112),Z3465⟩,⟨⟨Z650,Z4161,Z650,Z650⟩,(R u98 Z1742 98),Z2693,Z3741⟩,⟨Z952,(R Z1982 u55 55),Z2904,Z3901⟩,⟨(R Z1179 u95 95),(R u98 Z2157 98),(R (R Z3199 u30 30) u61 61),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4021,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1254,Z2240,(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127)⟩,⟨⟨(R u65 Z449 65),Z4112,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1496 u95 95) u125 125),(R Z2461 u16 16),Z3574⟩,⟨(R Z748 u16 16),(R u34 Z1800 34),(R Z2751 u125 125),Z3803⟩,⟨(R u82 Z1011 82),Z2020,(R (R Z2961 u123 123) u125 125),Z3930⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4040,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1316 82),(R Z2300 u61 61),Z3317⟩,⟨⟨(R u75 Z554 75),Z4128,(R u75 Z554 75),(R u75 Z554 75)⟩,(R u63 Z1568 63),Z2598,Z3619⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,Z2799,Z3835⟩,⟨(R Z1070 u69 69),Z2076,Z3003,Z3951⟩⟩,⟨⟨⟨Z319,Z4057,Z319,Z319⟩,(R (R Z1389 u95 95) u123 123),Z2333,Z3399⟩,⟨⟨Z621,Z4146,Z621,Z621⟩,(R u98 (R u65 Z1692 65) 98),Z2664,Z3697⟩,⟨(R u82 Z912 82),Z1929,(R Z2880 u55 55),Z3875⟩,⟨(R (R Z1153 u24 24) u55 55),Z2114,Z3112,(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R (R Z377 u16 16) u24 24),Z4090,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1430,(R Z2381 u112 112),Z3491⟩,⟨⟨Z657,Z4165,Z657,Z657⟩,Z1752,Z2700,Z3760⟩,⟨Z962,Z1987,Z2908,Z3907⟩,⟨Z1212,(R Z2191 u59 59),Z3217,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R Z4025 u112 112),(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1268,Z2257,(R u63 Z3267 63)⟩,⟨⟨(R Z484 u2 2),Z4116,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1533,Z2537,Z3579⟩,⟨(R u75 Z755 75),(R u98 Z1827 98),Z2757,Z3809⟩,⟨Z1025,Z2040,Z2969,Z3936⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4044,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1329 82),Z2311,Z3323⟩,⟨⟨(R u75 Z558 75),Z4132,(R u75 Z558 75),(R u75 Z558 75)⟩,(R u63 Z1573 63),Z2621,Z3637⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,(R u127 Z2834 127),Z3841⟩,⟨(R u18 Z1083 18),Z2088,Z3017,Z3959⟩⟩,⟨⟨⟨Z332,Z4061,Z332,Z332⟩,(R u32 Z1401 32),Z2345,Z3439⟩,⟨⟨Z631,Z4152,Z631,Z631⟩,(R u98 Z1730 98),Z2678,Z3721⟩,⟨Z922,(R u98 Z1942 98),Z2886,Z3880⟩,⟨Z1159,(R u34 Z2125 34),(R Z3118 u123 123),Z3976⟩⟩,⟨⟨⟨Z401,Z4096,Z401,Z401⟩,(R Z1446 u96 96),(R u63 Z2392 63),Z3500⟩,⟨Z671,Z1768,(R (R Z2722 u55 55) u61 61),Z3764⟩,⟨Z970,Z1996,Z2912,Z3913⟩,⟨Z1224,(R (R Z2196 u11 11) u59 59),Z3223,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1235,Z2223,(R Z3228 u125 125)⟩,⟨⟨(R u1 Z415 1),Z4103,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1473 u61 61),(R u63 Z2401 63),Z3539⟩,⟨Z707,Z1789,Z2730,Z3791⟩,⟨(R u82 Z997 82),(R Z2008 u111 111),(R (R Z2938 u59 59) u61 61),Z3921⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4031,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1282,(R Z2270 u112 112),(R u63 Z3272 63)⟩,⟨⟨(R u75 Z544 75),Z4121,(R u75 Z544 75),(R u75 Z544 75)⟩,Z1546,(R u34 (R u18 Z2560 18) 34),Z3596⟩,⟨Z808,(R u98 Z1840 98),Z2781,Z3827⟩,⟨Z1039,Z2053,Z2990,Z3942⟩⟩,⟨⟨⟨Z303,Z4049,Z303,Z303⟩,(R (R Z1364 u11 11) u59 59),(R (R Z2326 u111 111) u125 125),Z3333⟩,⟨⟨(R (R Z588 u11 11) u16 16),(R Z4137 u112 112),(R (R Z588 u11 11) u16 16),(R (R Z588 u11 11) u16 16)⟩,(R u32 (R (R Z1631 u16 16) u24 24) 32),(R Z2642 u123 123),Z3672⟩,⟨(R u82 Z901 82),(R Z1904 u69 69),(R u127 Z2846 127),Z3860⟩,⟨(R u82 Z1113 82),Z2097,(R Z3092 u59 59),Z3964⟩⟩,⟨⟨⟨Z343,Z4081,Z343,Z343⟩,(R u32 Z1412 32),Z2365,Z3462⟩,⟨⟨Z640,Z4157,Z640,Z640⟩,(R u98 Z1737 98),Z2683,Z3737⟩,⟨Z948,Z1962,Z2897,Z3886⟩,⟨Z1171,(R u98 Z2148 98),Z3123,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4016,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1247,Z2231,(R u63 Z3246 63)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4108,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1490,(R Z2458 u16 16),Z3553⟩,⟨Z724,Z1794,(R Z2747 u125 125),Z3799⟩,⟨(R u82 Z1008 82),Z2013,Z2958,Z3927⟩⟩,⟨⟨⟨Z174,Z4037,Z174,Z174⟩,(R u18 Z1297 18),Z2283,(R u127 Z3292 127)⟩,⟨⟨(R u75 Z548 75),Z4125,(R u75 Z548 75),(R u75 Z548 75)⟩,(R u63 (R u32 Z1560 32) 63),(R u98 (R u82 Z2586 82) 98),Z3616⟩,⟨(R (R Z829 u96 96) u112 112),Z1854,Z2793,Z3831⟩,⟨Z1051,Z2064,Z2995,Z3948⟩⟩,⟨⟨⟨Z309,Z4054,Z309,Z309⟩,(R u75 Z1370 75),Z2330,Z3341⟩,⟨⟨(R u75 Z599 75),Z4142,(R u75 Z599 75),(R u75 Z599 75)⟩,(R u34 (R u1 Z1668 1) 34),Z2647,Z3684⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),(R u127 Z2852 127),Z3868⟩,⟨Z1126,Z2109,Z3109,Z3969⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z4085 u112 112),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1424,(R Z2377 u112 112),Z3467⟩,⟨⟨Z651,Z4162,Z651,Z651⟩,(R u98 (R Z1745 u66 66) 98),Z2696,Z3756⟩,⟨Z953,(R Z1983 u55 55),Z2905,Z3902⟩,⟨(R Z1180 u95 95),(R u98 Z2160 98),(R (R Z3200 u30 30) u61 61),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4022,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1256,Z2242,Z3264⟩,⟨⟨(R u65 Z450 65),Z4113,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1497 u95 95) u125 125),Z2488,Z3575⟩,⟨(R (R Z749 u11 11) u16 16),(R u34 Z1803 34),(R Z2752 u125 125),Z3805⟩,⟨(R u82 Z1012 82),Z2021,(R (R Z2964 u123 123) u125 125),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4041 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1319 82),(R Z2302 u61 61),Z3318⟩,⟨⟨(R u75 Z555 75),Z4129,(R u75 Z555 75),(R u75 Z555 75)⟩,(R u63 Z1569 63),(R (R Z2615 u55 55) u59 59),Z3620⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,Z2802,Z3837⟩,⟨(R Z1072 u69 69),Z2077,Z3004,(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z320,Z4058,Z320,Z320⟩,Z1394,Z2337,Z3412⟩,⟨⟨Z622,Z4148,Z622,Z622⟩,(R u98 (R u65 Z1694 65) 98),Z2670,Z3716⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),(R (R Z2881 u24 24) u55 55),Z3877⟩,⟨(R (R Z1154 u24 24) u55 55),Z2115,Z3113,Z3973⟩⟩,⟨⟨⟨(R (R Z378 u16 16) u24 24),Z4092,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1436,(R u63 Z2385 63),Z3493⟩,⟨⟨Z660,Z4166,Z660,Z660⟩,Z1763,Z2707,Z3761⟩,⟨Z964,Z1988,Z2909,Z3908⟩,⟨Z1214,(R (R Z2193 u11 11) u59 59),Z3219,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4027,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1273,Z2258,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u75 Z539 75),Z4117,(R u75 Z539 75),(R u75 Z539 75)⟩,Z1534,Z2538,Z3589⟩,⟨(R u75 Z761 75),(R u98 Z1828 98),Z2762,Z3810⟩,⟨Z1027,Z2041,Z2972,Z3937⟩⟩,⟨⟨⟨Z250,Z4045,Z250,Z250⟩,(R u82 Z1332 82),Z2320,Z3325⟩,⟨⟨(R u75 Z559 75),(R Z4133 u112 112),(R u75 Z559 75),(R u75 Z559 75)⟩,(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),Z2623,Z3639⟩,⟨(R u82 (R u65 Z864 65) 82),Z1892,(R u127 Z2837 127),Z3848⟩,⟨(R u18 Z1095 18),Z2089,Z3071,Z3960⟩⟩,⟨⟨⟨Z333,Z4062,Z333,Z333⟩,Z1404,Z2361,Z3445⟩,⟨⟨Z634,Z4153,Z634,Z634⟩,(R u98 Z1731 98),Z2679,Z3722⟩,⟨Z924,(R u98 Z1943 98),Z2888,Z3881⟩,⟨Z1161,(R u34 Z2126 34),(R Z3119 u123 123),Z3977⟩⟩,⟨⟨⟨Z402,Z4097,Z402,Z402⟩,Z1447,(R u63 Z2394 63),Z3521⟩,⟨(R (R Z694 u16 16) u30 30),Z1777,(R (R Z2724 u55 55) u61 61),Z3784⟩,⟨(R u18 Z972 18),Z1997,Z2921,Z3914⟩,⟨Z1227,(R u75 Z2200 75),(R Z3224 u125 125),(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1236,Z2226,Z3229⟩,⟨⟨(R u1 Z423 1),Z4104,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1478,(R u63 Z2402 63),Z3540⟩,⟨Z713,Z1790,Z2733,Z3792⟩,⟨(R u82 Z998 82),(R Z2009 u111 111),Z2946,Z3922⟩⟩,⟨⟨⟨Z158,Z4033,Z158,Z158⟩,Z1285,(R Z2271 u112 112),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u75 Z545 75),Z4122,(R u75 Z545 75),(R u75 Z545 75)⟩,(R Z1547 u96 96),(R u34 (R u18 Z2561 18) 34),Z3613⟩,⟨Z814,(R u98 Z1841 98),Z2782,Z3828⟩,⟨Z1043,Z2056,Z2991,Z3943⟩⟩,⟨⟨⟨Z306,Z4051,Z306,Z306⟩,(R (R Z1366 u11 11) u59 59),(R Z2327 u125 125),Z3335⟩,⟨⟨(R (R Z590 u11 11) u16 16),(R Z4138 u112 112),(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),(R Z2644 u123 123),Z3680⟩,⟨(R u82 Z902 82),Z1905,(R u127 Z2847 127),Z3861⟩,⟨(R u82 Z1115 82),Z2102,(R Z3093 u59 59),Z3965⟩⟩,⟨⟨⟨Z344,Z4082,Z344,Z344⟩,(R u32 Z1413 32),Z2374,Z3463⟩,⟨⟨Z647,Z4158,Z647,Z647⟩,(R u98 Z1739 98),Z2690,Z3738⟩,⟨Z949,Z1971,Z2899,Z3897⟩,⟨(R Z1176 u95 95),(R u98 Z2151 98),Z3177,Z3983⟩⟩⟩,⟨⟨⟨⟨Z88,Z4017,Z88,Z88⟩,Z1248,Z2233,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4109,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R Z1494 u95 95),(R Z2459 u16 16),Z3561⟩,⟨(R (R Z745 u11 11) u16 16),Z1795,(R Z2748 u125 125),Z3800⟩,⟨(R u82 Z1009 82),Z2016,(R (R Z2959 u123 123) u125 125),Z3928⟩⟩,⟨⟨⟨Z184,Z4038,Z184,Z184⟩,(R u18 Z1303 18),(R Z2297 u61 61),(R u127 Z3295 127)⟩,⟨⟨(R u75 Z550 75),Z4126,(R u75 Z550 75),(R u75 Z550 75)⟩,(R u63 (R u32 Z1562 32) 63),(R u98 (R u82 Z2587 82) 98),Z3617⟩,⟨Z830,Z1861,Z2794,Z3832⟩,⟨Z1058,Z2065,Z2997,Z3949⟩⟩,⟨⟨⟨Z310,Z4055,Z310,Z310⟩,(R u75 Z1375 75),Z2331,Z3352⟩,⟨⟨Z617,Z4144,Z617,Z617⟩,(R u34 (R u1 Z1669 1) 34),Z2652,Z3686⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),Z2855,Z3873⟩,⟨Z1129,Z2111,Z3110,Z3970⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z4086 u112 112),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1428,(R Z2378 u112 112),Z3488⟩,⟨⟨Z654,Z4163,Z654,Z654⟩,Z1746,Z2697,Z3758⟩,⟨Z960,(R Z1984 u55 55),Z2906,Z3905⟩,⟨(R Z1181 u95 95),Z2170,(R (R Z3201 u30 30) u61 61),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4023,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1262,Z2252,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z452 65),Z4114,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1499 u95 95) u125 125),Z2499,Z3577⟩,⟨(R u75 Z751 75),(R u34 Z1811 34),Z2753,Z3806⟩,⟨Z1021,Z2028,Z2965,Z3933⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4042,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1323 82),Z2307,Z3319⟩,⟨⟨(R u75 Z556 75),Z4130,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u63 Z1571 63),(R (R Z2616 u55 55) u59 59),Z3632⟩,⟨(R u18 (R u1 Z840 1) 18),Z1874,Z2804,Z3839⟩,⟨(R Z1074 u69 69),Z2080,Z3015,Z3956⟩⟩,⟨⟨⟨Z322,Z4059,Z322,Z322⟩,(R u32 Z1399 32),Z2339,Z3417⟩,⟨⟨Z625,Z4150,Z625,Z625⟩,(R u98 (R u65 Z1695 65) 98),Z2671,Z3718⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),(R (R Z2883 u24 24) u55 55),Z3878⟩,⟨(R Z1155 u55 55),Z2117,Z3114,Z3974⟩⟩,⟨⟨⟨(R (R Z379 u16 16) u24 24),Z4093,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z1440,(R u63 Z2388 63),Z3495⟩,⟨⟨Z663,Z4167,Z663,Z663⟩,Z1764,Z2710,Z3762⟩,⟨Z966,Z1991,Z2910,(R Z3909 u112 112)⟩,⟨Z1215,(R (R Z2194 u11 11) u59 59),Z3220,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1274,Z2259,(R u63 Z3269 63)⟩,⟨⟨(R u75 Z541 75),Z4118,(R u75 Z541 75),(R u75 Z541 75)⟩,Z1535,Z2539,Z3591⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1836 98),Z2768,Z3817⟩,⟨Z1032,Z2043,Z2977,Z3938⟩⟩,⟨⟨⟨Z251,Z4046,Z251,Z251⟩,Z1337,(R (R Z2323 u111 111) u125 125),Z3327⟩,⟨⟨(R u75 Z562 75),(R Z4134 u112 112),(R u75 Z562 75),(R u75 Z562 75)⟩,(R u32 (R (R Z1628 u24 24) u30 30) 32),Z2632,Z3641⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1900 u69 69),(R u127 Z2840 127),Z3854⟩,⟨(R u82 Z1103 82),Z2091,Z3085,Z3961⟩⟩,⟨⟨⟨Z334,Z4063,Z334,Z334⟩,(R u32 Z1406 32),Z2362,Z3446⟩,⟨⟨Z637,Z4154,Z637,Z637⟩,(R u98 Z1732 98),Z2680,Z3724⟩,⟨Z935,(R u98 Z1948 98),Z2889,Z3882⟩,⟨Z1162,(R u34 Z2131 34),(R Z3120 u123 123),Z3978⟩⟩,⟨⟨⟨Z403,Z4098,Z403,Z403⟩,(R (R Z1469 u30 30) u61 61),(R u63 Z2396 63),Z3524⟩,⟨Z701,Z1778,(R (R Z2726 u55 55) u61 61),Z3786⟩,⟨(R u18 Z974 18),Z2000,(R (R Z2933 u59 59) u61 61),Z3916⟩,⟨(R Z1229 u96 96),(R u75 Z2205 75),(R Z3225 u125 125),(R Z4000 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
