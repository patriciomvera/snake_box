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
private def s1908857 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 136353804124246) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 136901614297269) (lf 6376054815) (lf 3227941)) (node (lf 14362591384) (lf 118211393167559) (lf 58830516477995) (lf 3490145)) (node (lf 1482921) (lf 1071971074416623758) (lf 9445818464107210014928) (lf 113259361976336)) (node (lf 131403384971431) (lf 14564384967) (lf 141304224719037) (lf 16643981347))) (node (node (node (lf 1400987) (lf 16241279072) (lf 1400987) (lf 1400987)) (lf 103366643826858) (lf 893029) (lf 3473719)) (node (lf 50031738740763) (lf 15638077641) (lf 68727060930667) (lf 3539307)) (node (lf 100067236446375) (lf 114912858284177) (lf 1099011914909499570) (lf 113259898847256)) (node (lf 1080961229026295952) (lf 119311441666201) (lf 778303) (lf 113261912113206))) (node (node (node (lf 43433863536647) (lf 131957099724906) (lf 43433863536647) (lf 43433863536647)) (lf 516127) (lf 131407143526599) (lf 3227973)) (node (lf 121506840682651) (lf 15772377291) (lf 9298226494919463764140) (lf 3506547)) (node (lf 8560118009301034123400) (lf 102157552558725185994768402) (lf 136905641074869) (lf 117658213859356)) (node (lf 133053390684339) (lf 990912328639266970) (lf 17249050865) (lf 12483035194))) (node (node (lf 6493974569610265067656) (lf 11953940565911115726914) (lf 136905372803303) (lf 3408215)) (node (lf 10671579279) (lf 14832738445) (lf 1657395039200706640) (lf 3473789)) (node (lf 1417261) (lf 14832804051) (lf 136905641238713) (lf 117658348077086)) (node (lf 101717107957927) (lf 139103053766813) (lf 3383707) (lf 119860592590926)))) (node (node (node (node (lf 1122313) (lf 15369715802) (lf 1122313) (lf 1122313)) (lf 136901614280857) (lf 106390194929471084095537232) (lf 3162411)) (node (lf 12416393365) (lf 117661570236615) (lf 1630361895557480490) (lf 3408231)) (node (lf 1876149) (lf 62127843434573) (lf 9445818463007429755056) (lf 9664503824)) (node (lf 1071953480082833550) (lf 66526426882133) (lf 139104664527069) (lf 117659421818926))) (node (node (node (lf 10537279629) (lf 15705350250) (lf 10537279629) (lf 10537279629)) (lf 103916399665309) (lf 1941733) (lf 3473723)) (node (lf 10671595675) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 3285391)) (node (lf 7046766631) (lf 941365585509941392) (lf 68727329415253) (lf 15369175064)) (node (lf 63225610018867) (lf 977398781112287384) (lf 2105473) (lf 12214640694))) (node (node (node (lf 11745239183) (lf 136355548954736) (lf 11745239183) (lf 11745239183)) (lf 4228309023) (lf 1071984270166999206) (lf 3342663)) (node (lf 121508719730837) (lf 6241755211) (lf 16175194319) (lf 3375481)) (node (lf 58827831894059) (lf 133605361361107) (lf 2039929) (lf 126454307012636)) (node (lf 12416622771) (lf 120410617757850) (lf 3187075) (lf 128655343566906))) (node (node (lf 7674638256168252833928) (lf 1745101) (lf 136904835915945) (lf 3539287)) (node (lf 88521357598865) (lf 43435743043599) (lf 132507192107185) (lf 3383707)) (node (lf 12685025453) (lf 14564368533) (lf 1153058410180968664) (lf 15369224222)) (node (lf 101167352135846) (lf 995415378645057692) (lf 3522841) (lf 128656685744206)))) (node (node (node (node (lf 109962438312073) (lf 133055537627226) (lf 109962438312073) (lf 109962438312073)) (lf 1531963) (lf 12987084341976316444752) (lf 3408175)) (node (lf 14563877001) (lf 5436416071) (lf 130307900334251) (lf 3539303)) (node (lf 56628003282983) (lf 53331750412305) (lf 1666395641519685682) (lf 133050571571216)) (node (lf 97318524493969) (lf 66526426882073) (lf 1153060609204256988) (lf 126455514972206))) (node (node (node (lf 13758734477) (lf 16644874360) (lf 13758734477) (lf 13758734477)) (lf 139100906021021) (lf 57731273482279) (lf 3375425)) (node (lf 14698127515) (lf 120410416455883) (lf 132507057873069) (lf 3457393)) (node (lf 11342766217) (lf 1728595) (lf 112434676557187076642734132) (lf 133051108442136)) (node (lf 63225610002451) (lf 12765570287955625001034) (lf 1056893) (lf 131953610063926))) (node (node (lf 113811198713999) (lf 175930450886712) (lf 1908841) (lf 3359055)) (node (lf 1302559) (lf 7315628109) (lf 16040943791) (lf 3506553)) (node (lf 11745468587) (lf 133055269994707) (lf 13872528070710125199448) (lf 136349911810076)) (node (lf 12416622741) (lf 53332555816989) (lf 3293443) (lf 138550948364346))) (node (node (lf 10109185075051814354963) (lf 1630279) (lf 132506789159081) (lf 3473755)) (node (lf 319523) (lf 12322848423038629232654) (lf 132507057856721) (lf 3506559)) (node (lf 15906218125) (lf 1761367) (lf 1153058409375531192) (lf 133051511095326)) (node (lf 8120639543) (lf 6510338139) (lf 3359007) (lf 138552290541646)))) (node (node (node (node (lf 1663117) (lf 1876064) (lf 1663117) (lf 1663117)) (lf 11584834533905444192282) (lf 128658297356515) (lf 3522863)) (node (lf 50029859676187) (lf 14564270279) (lf 1071986469458493610) (lf 3391851)) (node (lf 100617059377319) (lf 62128917192721) (lf 133605898215603) (lf 86871619387416)) (node (lf 132503030800529) (lf 66526963769369) (lf 1139544861982818492) (lf 136351119769646))) (node (node (node (lf 43431850270727) (lf 131956831289446) (lf 43431850270727) (lf 43431850270727)) (lf 1135011022027194524) (lf 1612345298024710182) (lf 3506497)) (node (lf 120409073901723) (lf 15772262603) (lf 139104396091565) (lf 3359091)) (node (lf 15637815465) (lf 63228026216531) (lf 139104664576213) (lf 95667980976156)) (node (lf 133603213615283) (lf 121510733439179) (lf 8657969249) (lf 12482797626))) (node (node (lf 113811198828687) (lf 581699) (lf 66527500755017) (lf 3490127)) (node (lf 1288081174635470862) (lf 14832771277) (lf 8855513644349823500462) (lf 3375485)) (node (lf 129205167055019) (lf 7852433491) (lf 141303956283625) (lf 100066161770526)) (node (lf 11437260579666835947558) (lf 139103053766869) (lf 3449251) (lf 15704342595))) (node (node (lf 14429708441) (lf 47834057990151) (lf 9150666052578913616040) (lf 3375457)) (node (lf 434217) (lf 113813078204559) (lf 141303419314385) (lf 86871082516496)) (node (lf 1360121175480811558) (lf 1540282755513507910) (lf 1711438235534524524) (lf 12482723875)) (node (lf 3825541145) (lf 6376087639) (lf 3490079) (lf 126458199326806))))) (node (node (node (node (node (lf 2617368583) (lf 138552827412566) (lf 2617368583) (lf 2617368583)) (lf 101717107875993) (lf 6375989279) (lf 3309861)) (node (lf 14362787992) (lf 127007486189767) (lf 1630362445917470794) (lf 3514795)) (node (lf 1876137) (lf 1071970524325265550) (lf 9445818464107210014896) (lf 117657408552976)) (node (lf 792729753094504590) (lf 14430134471) (lf 141304224653533) (lf 100067235512366))) (node (node (node (lf 1663131) (lf 16643981408) (lf 1663131) (lf 1663131)) (lf 103366643826842) (lf 958565) (lf 3522871)) (node (lf 50031738707987) (lf 15638143177) (lf 62129722712141) (lf 3178861)) (node (lf 126455515512999) (lf 132505178595473) (lf 133605831098546) (lf 117657945423896)) (node (lf 1080961228892078224) (lf 136903762043033) (lf 210015311609918) (lf 117659958689846))) (node (node (node (lf 43433863667727) (lf 136355146301546) (lf 43433863667727) (lf 43433863667727)) (lf 4228341807) (lf 131407143526567) (lf 3293509)) (node (lf 121508719730843) (lf 1053962173398221003) (lf 9298240007367613317292) (lf 3539315)) (node (lf 1400875) (lf 102158438002440724053245970) (lf 9150688575524852891828) (lf 119857237147676)) (node (lf 1482805) (lf 120960977617050) (lf 17249018097) (lf 12483076154))) (node (node (lf 7674566190327676371080) (lf 1679561) (lf 132506789404873) (lf 3424599)) (node (lf 87971601793166) (lf 8707854109071898132620) (lf 1657395039200673872) (lf 3506557)) (node (lf 11879686315) (lf 16443416787) (lf 136905641107641) (lf 119857371365406)) (node (lf 12416639155) (lf 139103053717661) (lf 3211535) (lf 13825212494)))) (node (node (node (node (lf 92919001391241) (lf 126458467762266) (lf 92919001391241) (lf 92919001391241)) (lf 136901614182553) (lf 12987084341976450695256) (lf 3244331)) (node (lf 12416458905) (lf 126457663258823) (lf 131407546245347) (lf 3424615)) (node (lf 125356406571176) (lf 53331750412361) (lf 1990771) (lf 126453501706256)) (node (lf 1071952929991475342) (lf 66526963769431) (lf 139104664527037) (lf 119858445107246))) (node (node (node (lf 11611021453) (lf 16108003440) (lf 11611021453) (lf 11611021453)) (lf 139100906021045) (lf 2007269) (lf 3506491)) (node (lf 102815008792731) (lf 1663051) (lf 110016824881924623227781164) (lf 3375473)) (node (lf 7046766601) (lf 1080978823360118928) (lf 68727329415221) (lf 126454038577176)) (node (lf 63225878454323) (lf 1117012018828214424) (lf 8658067577) (lf 15369420854))) (node (node (node (lf 13892722831) (lf 138554572243056) (lf 13892722831) (lf 13892722831)) (lf 4228243487) (lf 1044962122311188646) (lf 3162443)) (node (lf 121508719730829) (lf 7315497035) (lf 16175194287) (lf 3408249)) (node (lf 10994520702001000833058) (lf 133605361377491) (lf 66528306077785) (lf 128653330300956)) (node (lf 12685058227) (lf 1810525) (lf 3195139) (lf 131953878499386))) (node (node (lf 3422773267) (lf 1876173) (lf 128108608430249) (lf 3359067)) (node (lf 88521223381137) (lf 12322848423588720623686) (lf 132507192074449) (lf 3408255)) (node (lf 15906250925) (lf 16443482325) (lf 1153058410180968632) (lf 126454441230366)) (node (lf 1515577) (lf 1135028616763703452) (lf 3244315) (lf 131955220676686)))) (node (node (node (node (lf 1171597) (lf 136354072559706) (lf 1171597) (lf 1171597)) (lf 1414164371814629418) (lf 1859683) (lf 3440943)) (node (lf 7969822190145161560200) (lf 5973352521) (lf 131407411962027) (lf 3309929)) (node (lf 56628540203047) (lf 62127843434513) (lf 1666395090623021106) (lf 136349106503696)) (node (lf 132503030849705) (lf 66526963769429) (lf 1153060609204256956) (lf 128654538260526))) (node (node (node (lf 918828892453732493) (lf 16912449637) (lf 918828892453732493) (lf 918828892453732493)) (lf 139100905971869) (lf 1612345848116297798) (lf 3408193)) (node (lf 120409073885339) (lf 13893214411) (lf 139104127639757) (lf 3482023)) (node (lf 15637749927) (lf 50033618231379) (lf 139104933028083) (lf 136349643374616)) (node (lf 63225878437907) (lf 12765570287955625000986) (lf 8658034801) (lf 133053121708086))) (node (node (lf 11745353871) (lf 21475885118) (lf 66528037642343) (lf 3408207)) (node (lf 1288063580369010702) (lf 14027432139) (lf 16040911055) (lf 3539321)) (node (lf 12550774955) (lf 133055538430163) (lf 13872528070710125199416) (lf 138548935098396)) (node (lf 16443187381) (lf 68725718605853) (lf 3326211) (lf 14362001475))) (node (node (lf 46731190509587) (lf 56630151028807) (lf 136904835670185) (lf 3490139)) (node (lf 352291) (lf 114912858300615) (lf 141303419347153) (lf 3539327)) (node (lf 8707709976289488486540) (lf 48934106587207) (lf 9445854496202495295672) (lf 136350046027806)) (node (lf 66524279136281) (lf 6510338135) (lf 3408159) (lf 119861129461846)))) (node (node (node (node (lf 1269903) (lf 15435874400) (lf 1269903) (lf 1269903)) (lf 103916399648939) (lf 133056343867619) (lf 3359031)) (node (lf 32437539397651) (lf 15638012103) (lf 1062978719843958954) (lf 3441003)) (node (lf 127005338443943) (lf 132505178595533) (lf 134156727894226) (lf 95667712540696)) (node (lf 797232803100295312) (lf 136903762043093) (lf 9445872510601273245884) (lf 138550143057966))) (node (node (node (lf 25840603766799) (lf 133056342933606) (lf 25840603766799) (lf 25840603766799)) (lf 516155) (lf 131407277777123) (lf 3522881)) (node (lf 14698373275) (lf 129207314800843) (lf 132507057627309) (lf 3391859)) (node (lf 12416524425) (lf 50033618214931) (lf 139104664576181) (lf 100066027552796)) (node (lf 133603213631667) (lf 121510733439131) (lf 1056881) (lf 113262180548666))) (node (node (lf 927837191354318991) (lf 614467) (lf 66527500754985) (lf 3539279)) (node (lf 10805829787) (lf 15906513101) (lf 1974385) (lf 3391869)) (node (lf 15772016811) (lf 7852466261) (lf 141303956283609) (lf 102265185058846)) (node (lf 1396149973103861810) (lf 121510733455517) (lf 3482023) (lf 16643981379))) (node (node (lf 14429905049) (lf 56630151012359) (lf 1925227) (lf 3408225)) (node (lf 434221) (lf 1071971074416656582) (lf 141303419314353) (lf 95667175669776)) (node (lf 1360121175480811534) (lf 1540282755446358086) (lf 1711438235534524508) (lf 14362001443)) (node (lf 8120639529) (lf 6376087631) (lf 3522847) (lf 128657222615126))))) (node (node (node (node (node (lf 4764852231) (lf 14630518874) (lf 4764852231) (lf 4764852231)) (lf 136901614297257) (lf 53332690018385) (lf 3326245)) (node (lf 1253401) (lf 127008023060679) (lf 1630362445917470762) (lf 3539297)) (node (lf 1482925) (lf 1712209) (lf 9445818464107209818288) (lf 119856431841296)) (node (lf 1071953480082866342) (lf 118761685926086) (lf 141304224653501) (lf 102266258800686))) (node (node (node (lf 1663147) (lf 16912449632) (lf 1663147) (lf 1663147)) (lf 103366643761306) (lf 1876195) (lf 3359035)) (node (lf 10404224882845128286226) (lf 14564270217) (lf 62129722712109) (lf 3309933)) (node (lf 126456052383911) (lf 132505178579089) (lf 2007157) (lf 119856968712216)) (node (lf 1466419) (lf 136903762026649) (lf 2105583) (lf 119858981978166))) (node (node (node (lf 9961593097067841052678) (lf 138554169589866) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 4228341791) (lf 127008828350631) (lf 3342661)) (node (lf 121506840682637) (lf 1679437) (lf 16175194347) (lf 3309941)) (node (lf 58827026571307) (lf 120410953392339) (lf 9298262528114529304756) (lf 10469769244)) (node (lf 7852171315) (lf 120960977551514) (lf 141304157634800) (lf 15369453626))) (node (node (lf 7674638247921714299016) (lf 1745097) (lf 132506789404841) (lf 3473751)) (node (lf 88521357631641) (lf 1695823) (lf 132507192107241) (lf 3539325)) (node (lf 12684992683) (lf 14832836821) (lf 141303956185305) (lf 10603986974)) (node (lf 12416639143) (lf 139103053652125) (lf 3490065) (lf 15369617486)))) (node (node (node (node (lf 110512261177481) (lf 128657491050586) (lf 110512261177481) (lf 110512261177481)) (lf 833265998702641304) (lf 12987084341976450695248) (lf 3309867)) (node (lf 14563942553) (lf 126458200129735) (lf 131407546245323) (lf 3457383)) (node (lf 1368103) (lf 62127843434569) (lf 1666395641519816786) (lf 128652524994576)) (node (lf 97318524526737) (lf 53332287348761) (lf 139104664395965) (lf 11677728814))) (node (node (node (lf 13758505101) (lf 16242221170) (lf 13758505101) (lf 13758505101)) (lf 103916399599773) (lf 1892455) (lf 3522875)) (node (lf 120407194837147) (lf 58829979639883) (lf 139104396091627) (lf 3408241)) (node (lf 11879653543) (lf 1080978823360086160) (lf 112434528969722038816768052) (lf 128653061865496)) (node (lf 63225475784723) (lf 1794139) (lf 8658067569) (lf 126456051843126))) (node (node (node (lf 96217938927759) (lf 136355683172466) (lf 96217938927759) (lf 96217938927759)) (lf 21475344440) (lf 1071984270166769830) (lf 3195211)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 16040943847) (lf 3424633)) (node (lf 10994736881380184383522) (lf 1089990970954121427) (lf 66528305946681) (lf 131951865233436)) (node (lf 16443154611) (lf 53332555817037) (lf 3227907) (lf 133053390143546))) (node (node (lf 5570256915) (lf 1876181) (lf 136905372803273) (lf 3391835)) (node (lf 88521290514584) (lf 12322848423588720623630) (lf 132507192074417) (lf 3441023)) (node (lf 12684992653) (lf 16443416725) (lf 1153058410180837560) (lf 128653464518686)) (node (lf 3825655849) (lf 1135028616763637916) (lf 3277083) (lf 133054732320846)))) (node (node (node (node (lf 1269901) (lf 138553095848026) (lf 1269901) (lf 1269901)) (lf 1414164371814629402) (lf 63229100089443) (lf 3457327)) (node (lf 1269787) (lf 7047094345) (lf 1071986469458690250) (lf 3342697)) (node (lf 56628003266567) (lf 62128917192781) (lf 134706483716307) (lf 138548129792016)) (node (lf 132503030849681) (lf 53332287332377) (lf 1153060609204125884) (lf 131953073193006))) (node (node (node (lf 1171471) (lf 16913309820) (lf 1171471) (lf 1171471)) (lf 139100905906333) (lf 1612345848116297766) (lf 3440961)) (node (lf 12550660251) (lf 129207314784459) (lf 139104127639725) (lf 3506545)) (node (lf 12416589993) (lf 63227757764691) (lf 136905641320661) (lf 138548666662936)) (node (lf 102816619602099) (lf 12765570287955624935450) (lf 8658034785) (lf 136351656640566))) (node (node (lf 13892837519) (lf 175930450886712) (lf 62129454243913) (lf 3440975)) (node (lf 1288081174635470874) (lf 14832738507) (lf 16040911023) (lf 3187075)) (node (lf 129205167038635) (lf 133055538446547) (lf 13872528070710125068344) (lf 10603487262)) (node (lf 16443220149) (lf 53332555767837) (lf 3350935) (lf 14630469699))) (node (node (lf 98966516727957) (lf 56630687899719) (lf 8855486620552901755048) (lf 3539291)) (node (lf 417827) (lf 131405666967751) (lf 141303419347121) (lf 83572547584016)) (node (lf 1433647) (lf 12617996333166656897094) (lf 2072701) (lf 138549069316126)) (node (lf 3825639449) (lf 6510338127) (lf 3440927) (lf 14362083414)))) (node (node (node (node (lf 1400975) (lf 15704342624) (lf 1400975) (lf 1400975)) (lf 103916399648923) (lf 133056612303075) (lf 3408183)) (node (lf 50031738724379) (lf 13490512009) (lf 1071985919098699946) (lf 3457387)) (node (lf 127005875314855) (lf 114912858316945) (lf 134156727894194) (lf 100065759117336)) (node (lf 1080961229026328744) (lf 119311441764505) (lf 1056863) (lf 102266795671606))) (node (node (node (lf 43432789811215) (lf 136354877866086) (lf 43432789811215) (lf 43432789811215)) (lf 516151) (lf 128108608643271) (lf 3547567)) (node (lf 981886983952629915) (lf 14698537163) (lf 139104127393965) (lf 3424627)) (node (lf 15637881001) (lf 63227757748243) (lf 139104933028053) (lf 102265050841116)) (node (lf 102266796671155) (lf 121510733373595) (lf 1056865) (lf 117660227125306))) (node (node (lf 1187857) (lf 680003) (lf 108807751456828358694338600) (lf 3162451)) (node (lf 88521357615247) (lf 14027432077) (lf 13577380161132188991568) (lf 3416479)) (node (lf 15772115115) (lf 7852499029) (lf 141303956283577) (lf 10603749406)) (node (lf 1396149973103861798) (lf 139103053766861) (lf 3514795) (lf 16912449603))) (node (node (lf 14429905055) (lf 56630687883271) (lf 59930565173291) (lf 3440993)) (node (lf 10773348927599370633250) (lf 936862535504150670) (lf 132506789224625) (lf 100065222246416)) (node (lf 1360121175480778766) (lf 119311441748167) (lf 1711438235534458972) (lf 14630469667)) (node (lf 8120639513) (lf 6376087583) (lf 3178789) (lf 131955757547606))))) (node (node (node (node (node (lf 4765048839) (lf 14630559834) (lf 4765048839) (lf 4765048839)) (lf 136901614297241) (lf 53332555800657) (lf 3211559)) (node (lf 1261056277933662216) (lf 127008023109831) (lf 1630362445917274154) (lf 3359079)) (node (lf 1876141) (lf 53331750412365) (lf 9445818464106941382832) (lf 9664462864)) (node (lf 1071953480082866318) (lf 1777753) (lf 141304224522429) (lf 113261375242286))) (node (node (node (lf 909820593553129612) (lf 15436914790) (lf 909820593553129612) (lf 909820593553129612)) (lf 102816283967642) (lf 1908965) (lf 3391803)) (node (lf 10404368998033204142098) (lf 15638012041) (lf 68727060930605) (lf 3342701)) (node (lf 1384489) (lf 132505178546321) (lf 68727597867123) (lf 10201333784)) (node (lf 32439284441139) (lf 136903761928345) (lf 2097390) (lf 12214599734))) (node (node (node (lf 10671497359) (lf 133057014022256) (lf 10671497359) (lf 10671497359)) (lf 4228309039) (lf 1071984270166999238) (lf 3211591)) (node (lf 121508719763613) (lf 5436448843) (lf 16175194343) (lf 3252619)) (node (lf 58827831877675) (lf 133605092925651) (lf 9298276040562678857908) (lf 15369207836)) (node (lf 7852204085) (lf 990912328639266970) (lf 3162371) (lf 126456320278586))) (node (node (lf 7674638256168252850316) (lf 1876169) (lf 136904835915977) (lf 3490135)) (node (lf 88521357631633) (lf 44535523139599) (lf 132507192107217) (lf 3359103)) (node (lf 15906218155) (lf 16443449557) (lf 141303956185273) (lf 10604027934)) (node (lf 12282388647) (lf 1135028616763703500) (lf 3490067) (lf 126457662455886)))) (node (node (node (node (lf 109961364504713) (lf 131956025983066) (lf 109961364504713) (lf 109961364504713)) (lf 1116994424494424216) (lf 12987084341976450662480) (lf 3359023)) (node (lf 12416393353) (lf 1646665) (lf 131407546245291) (lf 3506535)) (node (lf 30239724216359) (lf 62128917192783) (lf 1666395641519816754) (lf 131951059927056)) (node (lf 132503030849709) (lf 66526426882121) (lf 139104127525053) (lf 15369355310))) (node (node (node (lf 11611119757) (lf 16643981413) (lf 11611119757) (lf 11611119757)) (lf 139100906021037) (lf 57731273482311) (lf 3350935)) (node (lf 12550643867) (lf 12175256455500821782594) (lf 132507057873101) (lf 3441009)) (node (lf 12416524455) (lf 1080978823225868432) (lf 112434676543674628493180980) (lf 131951596797976)) (node (lf 63225878470707) (lf 51133398278171) (lf 8658067553) (lf 128655075131446))) (node (node (node (lf 113810124972175) (lf 138555109113976) (lf 113810124972175) (lf 113810124972175)) (lf 175930450886712) (lf 1071983720075411622) (lf 3244363)) (node (lf 8117414155484147122316) (lf 7315529805) (lf 16040943823) (lf 3449251)) (node (lf 102816082665643) (lf 119861130461395) (lf 66527500640313) (lf 133051376877596)) (node (lf 12685090997) (lf 68725987057755) (lf 3260675) (lf 136351925076026))) (node (node (lf 5570453523) (lf 125358554317000) (lf 136905372803241) (lf 3440987)) (node (lf 88521156264080) (lf 12322848423588720590862) (lf 132507191877809) (lf 3473791)) (node (lf 15906349229) (lf 9003002018649834406036) (lf 1121530463204868280) (lf 131951999451166)) (node (lf 3825655833) (lf 1135028616360984732) (lf 3326235) (lf 136353267253326)))) (node (node (node (node (lf 1400973) (lf 827488) (lf 1400973) (lf 1400973)) (lf 1414164371814563866) (lf 133606435250403) (lf 3506479)) (node (lf 32437673631771) (lf 14027399367) (lf 1071986469458690218) (lf 3359083)) (node (lf 88858040197222780681601030) (lf 62128917192777) (lf 134706483716275) (lf 85772107743256)) (node (lf 132503030833297) (lf 66526963769417) (lf 1153060608667254972) (lf 133052584837166))) (node (node (node (lf 25839664226311) (lf 128658296356966) (lf 25839664226311) (lf 25839664226311)) (lf 851282596235411612) (lf 1612345848116068390) (lf 3473729)) (node (lf 14698143899) (lf 14698520779) (lf 139104396091597) (lf 3539313)) (node (lf 11879653513) (lf 63228026200147) (lf 136905641320629) (lf 86871887822876)) (node (lf 133602945179827) (lf 12765570287405265141786) (lf 1056889) (lf 138550679928886))) (node (node (lf 13892968591) (lf 21475885112) (lf 62129454243881) (lf 3457359)) (node (lf 10551960982613777399822) (lf 15906480331) (lf 16040714415) (lf 3219847)) (node (lf 12550791339) (lf 1744981) (lf 13872528070709319761976) (lf 95668115193886)) (node (lf 1499191) (lf 68725987057693) (lf 3416479) (lf 786499))) (node (node (lf 12282224793) (lf 56630687948871) (lf 9150634525732254580904) (lf 3318163)) (node (lf 811043) (lf 131405666967695) (lf 132507057660081) (lf 85771570872336)) (node (lf 25841409253391) (lf 1540282755513507922) (lf 14020102025498824900700) (lf 12214255651)) (node (lf 8120639541) (lf 6510338079) (lf 3473695) (lf 15369683030)))) (node (node (node (node (lf 1663119) (lf 16107044960) (lf 1663119) (lf 1663119)) (lf 846779546229620890) (lf 860261) (lf 3424567)) (node (lf 50029859659795) (lf 14564335817) (lf 1941613) (lf 3506539)) (node (lf 127005875364007) (lf 132505178595529) (lf 134156727763122) (lf 102264782405656)) (node (lf 1080961229026328720) (lf 136903762043081) (lf 1056831) (lf 12214362166))) (node (node (node (lf 43433863553039) (lf 138553901154406) (lf 43433863553039) (lf 43433863553039)) (lf 516143) (lf 128108608413863) (lf 3178821)) (node (lf 1286173) (lf 15772278987) (lf 8855504637150434525356) (lf 3473779)) (node (lf 15637749897) (lf 63228026183699) (lf 139104933028021) (lf 113260167282716)) (node (lf 133053122248883) (lf 120960977617098) (lf 17249050873) (lf 119859250413626))) (node (node (lf 1225023080250851336) (lf 811075) (lf 108807751488355205353373736) (lf 3359063)) (node (lf 10805829775) (lf 15906611405) (lf 1657395039200706664) (lf 3441021)) (node (lf 1053944579064430763) (lf 14564368595) (lf 136905641238745) (lf 113260301500446)) (node (lf 1396149973036711974) (lf 121510733389981) (lf 3547567) (lf 117661569302606))) (node (node (lf 12215107736) (lf 98530627489893313900199942) (lf 59930564976683) (lf 3473761)) (node (lf 1417385) (lf 1071971074416656526) (lf 141303419117745) (lf 102264245534736)) (node (lf 11142112669538808283150) (lf 14564384979) (lf 141304224719069) (lf 786467)) (node (lf 101717107974297) (lf 6376054863) (lf 3195173) (lf 133055269191766))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbaa428c34b0709 0x10ca429c30f07ea 0x10d212fc25904be 0x9ba07bc0f101ee) (w 0xc1417f4855853e 0xc0c14b82fe90af 0x1ba434348598b4a 0x17c637485f090b7)) (q (w 0x1b3c309485d8c62 0x206c229882290bf 0x218e1cc872a90c3 0x94a432c6e90c61) (w 0x28442ec0d510ba 0x207c1cc872e90cf 0x28406a48699092 0x1f3c1f8886b8482))) (q (q (w 0xbfa436c8130ee6 0x18ea437c051063a 0x21ce12a88718bbe 0x218e41e88631035) (w 0x17e412a85dd0c71 0x21de36786cc90eb 0x1b3c35748798c6a 0x105c22346af8d9a)) (q (w 0x21f61d0826e90f7 0x1e0a43fc6e90c1d 0x19f2440c23f047a 0x1b3636688838d9e) (w 0x221e2aa8885881e 0x1542444c45309c5 0x17c433c488b88a6 0x223e37885a2911b)))) (q (q (q (w 0x3642fc88918bba 0x168a44ac2411127 0x22662f088978dce 0x7f42aa489b8d92) (w 0x227e3748678913b 0x168c33c86e90dcd 0x1b22451c40f1143 0x222c21988a590b6)) (q (w 0x1ba431248a788a6 0x20e418c870a8c4b 0x22ae44d85549153 0x1a3243cc87904a9) (w 0x226c44548ad8bb6 0x22c615d83be915f 0x22ce18082d310a9 0x1b9c45ac6e90d55))) (q (q (w 0x178432f8378916f 0x22ee20788b98cf2 0x225e2f0823b112d 0x94a2fdc5df0bf5) (w 0x1b9c2f088bd8c62 0x230611d88bf8b46 0x62a2f2c6830bc9 0x21fc45e48c382b2)) (q (w 0x1f02463c17b118b 0x21fc35548c9844a 0x23360dd82209197 0x233e30a86b30bed) (w 0x103a468c2710601 0x8f43ce48d38632 0xfcc3f948d58476 0xfe440248d787e2))))) (q (q (q (q (w 0x35a46bc8d70fea 0x6840b948d98142 0x7402b804b0026 0x22ce459830291b7) (w 0xf1246dc8db0215 0x237e18188dd8036 0x1d8a470c5a5057a 0x1d92471c3f107ee)) (q (w 0x238e471880507fa 0x1d6c472c14902f5 0x8ec3c248e78eae 0x138a475c23f11d3) (w 0x1aac12a840f0a9e 0x762476c6310cf2 0x10fc23b48ef83e2 0x74c2a3443f8536))) (q (q (w 0x1a1e45a868691e3 0x1abc26f48f389ba 0x16ac25084530aae 0xa2c18d826e8d5f) (w 0x18c412848f5852e 0x6f247cc5e111ef 0x59c2c948fb8392 0x189431848fd82ca)) (q (w 0x2406256850091ff 0x9362f086310499 0x1252481c11f0891 0x1b7433d4905895a) (w 0x11b42b449078db6 0x242e02987829213 0x5f2486c5e10db1 0x8ec129460f8c1e)))) (q (q (q (w 0x1a042ee8639121f 0x1a02489c40d1223 0x245e31c89158d06 0x1acc32b4919881a) (w 0x18c42f0860e8caf 0x178432882ee8c1f 0x16f43b2491b8cf2 0x19663418658923b)) (q (w 0x176430f491f8c2e 0x2236446840c9243 0x248e36d86dd0c65 0x1ba4335492584a6) (w 0x18aa494c679124f 0x1b74313492b8bba 0x24ae4958672925b 0x2092497c5bd0f81))) (q (q (w 0x2012498c5bd0b62 0x249c36c49338b7a 0x24de11f8252926b 0x191248cc91904a5) (w 0x24e630282610baa 0x168a49dc28705f5 0x24f62ec86ed8dda 0x24fe1ee82b10789)) (q (w 0x15ea1cec39d10f9 0x176c30a487d8db6 0x10ac11b85928c2b 0x250608381090852) (w 0x1fd24a1c0550fc5 0x9a4a2c3f507fe 0x1e324a3c7e3057a 0x186a4a4c78907e6)))))) (q (q (q (q (q (w 0x21c4487494b8dd2 0x7744a58630929b 0x10a42158590929f 0x254e367866292a3) (w 0x197a4aac3790bea 0x24842fa465f8dd2 0x138c2ef86b692af 0x2264318463b8c76)) (q (w 0x18662ef861892b3 0x254c32a495b82fa 0x257e0f8880092bb 0x1ed24b0c3dd04dd) (w 0x258e3d387a30716 0x10324b2c65f0cf1 0x1b7436d48b99172 0x17e62ee85f892cf))) (q (q (w 0x208a4b4c1330215 0x25b63d3896b83e2 0x17762ee86810819 0x9824b7c7f70215) (w 0x10ac2c949718c7e 0x20d408549738852 0x25de319825292eb 0x175607e85d50c09)) (q (w 0x55c302c0570315 0x78400d818a92f3 0x25ee0a782250442 0x1d624bec2bd0789) (w 0x14c071497f847a 0x260e299856c9303 0x261620083f30ec9 0x15c4215853712d1)))) (q (q (q (w 0x10ac28e49698ada 0xe0c1814987884a 0x8411049898792 0x21fc33c498b8446) (w 0x263e48b8252931b 0x1ef24c8c63904a5 0x1e324c9c7c107e6 0x14c3c3499582ae)) (q (w 0x56424c499780aa 0x253e4a782569333 0x1cc24cdc23d0f4d 0x18724cec71f0376) (w 0x241c208499f925a 0x2686299851c920f 0x19424d1c60f04a5 0x269e33c89a58dd2))) (q (q (w 0x19844d4c6dd0cd9 0x774126861a9357 0x26b62998568849b 0x208a4d7c6570bed) (w 0x208a4d8c5af0b56 0x208a4d9c5b30b72 0x1fd24dac5bd0b6e 0x9343d349b78b7a)) (q (w 0x217e42f861e849b 0x26e63ab82450f09 0x26e412582430eb5 0x26ee36786549373) (w 0x26f63c384030ead 0x11324dfc2bd077d 0x62a4e0c11f09aa 0xa3401289c3823e))))) (q (q (q (q (w 0x15c26b830105fe 0x20ec19c880a938b 0x27260dd875a938f 0x25e626b89790eb5) (w 0x272e120823f0ead 0x21d6120887501b1 0x1d824e6c68709c5 0x273e4c287f507ee)) (q (w 0x274640d83f70ed5 0x274e3b884150ed9 0x20844eac4151039 0x20624ebc9d307ee) (w 0x20124ecc76907ee 0x146a4edc7450132 0x61a4eec4250856 0x278602b89df82ae))) (q (q (w 0x92c0be88cf01b1 0x1bc634186f0919f 0x26cc40f85b51091 0x109c215856a9367) (w 0x27962ed86b093c7 0x279e3c4838b0f31 0x1d1441283d31009 0x5940b7849893d3)) (q (w 0x10a416d84c293d7 0x27be374869693db 0x52410b49f18d92 0x1b2c2eb887c93e7) (w 0x183c12a487d8aaa 0x183e08985a10b3a 0x1af2465c8cb09bd 0x7403049f58d9e)))) (q (q (q (w 0x167412749f7802e 0x1ba435c49f98b42 0x1a5e432869693f7 0x66a432c5df0d85) (w 0x248c128419b826a 0x1b624ffc57b13fb 0x27ec3554a0193de 0x1aec36e861c9407)) (q (w 0x15ec48686b8940b 0x1ae62ce81af0a1e 0x88a486c6c90aad 0x1b2a503c1c9039e) (w 0xfec40246cb92ce 0x1b542e34a098fc6 0x3f400085fd1417 0x1dca507c145141b))) (q (q (w 0x1b642bd4a118a4e 0x1aea50ac5e11427 0x27ec3644a178dba 0x167447b4a198a1e) (w 0x1b7434448f78b42 0x28443ba4a1b8d76 0x16842ce88c69423 0x17242e38000943b)) (q (w 0x172614b828c8b8f 0x1ab250fc3990821 0x18540bc4a2192ce 0x186c2f088f69447) (w 0x7bc512c1dd11ef 0x172417f4a278b42 0x23e430d45c98606 0x28ae36e86109453))))))) (q (q (q (q (q (q (w 0x76a516c9250af5 0x4344a74a299452 0x7bc0f88732945f 0x23fe47f82169463) (w 0x28ce3e781490f31 0x28d641083f50fd9 0x28de3d383f50f41 0x28e641183f50fdd)) (q (w 0x28ee3f883f51049 0x1f8251ec0b90785 0x282650483f107ea 0x15ea51fc11303b9) (w 0xf5c2bd4a418796 0x291618f826e9487 0x18b2523c11302fd 0x149c2bd45df8bbe))) (q (q (w 0x290e2ce8a428c5b 0x10e2524c1f10fdd 0x109420d4a4b8226 0x293631286d88837) (w 0x176c3104a4f842a 0x294e11387c094a3 0x295e0d28a55835e 0x296601080230939)) (q (w 0x296e00e801f0939 0x29763f183f30fbd 0x297e4a288d70576 0x298620886cd0aad) (w 0x138a531c4531219 0x299e2ce8a658632 0x125a534c4530aad 0x22d43284a6b895a)))) (q (q (q (w 0xfd41fb875e8ca3 0x1f8c2018764916b 0x238c15d88b5916a 0x29be292859094db) (w 0x28e2538c4ad0b21 0xfdc3934a7383e2 0xd40bd4a758e32 0x29e631b825294ef)) (q (w 0x1d6253dc6b10bb6 0x258253ec7a707ee 0x29fe1df896187b2 0x5ea52ec94514b9) (w 0x16842ce878d1196 0x291e2d08a469197 0x3f432e86d50bf9 0x1aee51586ba9503))) (q (q (w 0x1d5a541c3bb0449 0x1db2542c78d07ee 0x84a543c81d07ee 0x1acc34e499f933e) (w 0x1642545c6291513 0x61a546c59703aa 0x61a547c16502d2 0x29443464a91825a)) (q (w 0x2a4e36e869894a3 0x2a2e10b8a8b0909 0x138254ac36306a1 0x168410b4a97893e) (w 0x243a54dc6271533 0x2a6c2eb86330b3a 0x1af4367869a8baf 0x2a6e28684830d7b))))) (q (q (q (q (w 0x2a7628686bd0911 0x299a54fc5df0425 0x25841e24aa193ca 0x5ec51586989547) (w 0x28da34cc5a10912 0xfd43e04a2b80aa 0x44c0ec4aa58f76 0x1efc1f887c0954f)) (q (w 0x206c1f8880a9553 0x20741f8880c9557 0x206c1fa87e6955b 0x18fc36a865c955f) (w 0xc642298a608cbb 0x192e36a864a94c3 0x2ac613082af0c7e 0x15f2534c59d14d1))) (q (q (w 0xd2c1e44ab38942 0x2ade25084e0956b 0xc0a367c6cf0d15 0x24ea55cc4d3050e) (w 0x135c17f493b89a6 0x21942894abb80b2 0x21960ef84150c46 0x137a55ec28105f5)) (q (w 0x11f60bc843508fa 0x1404282813908ed 0xd9c152826e88ef 0x217e42f8178957f) (w 0x1512560c0ff041d 0x2b0e2b4857103a6 0x67a562c3910aa9 0x2a2a0cfc1a101fe)))) (q (q (q (w 0x69411341a18b42 0x2b1e29285689517 0x11442b84ac988a2 0x184c346847c9597) (w 0x17842ec85db0d56 0x77430d861f0c42 0x16842ce81f308a6 0x724106447d8226)) (q (w 0x15b409e84748bb3 0x56c0c545db8ad2 0x185630a817a8d1b 0x2b3626b80590605) (w 0x2b3e2f086d90af9 0x18fa568c6ab09c1 0x18fe13080011416 0x282e26a84d10831))) (q (q (w 0x114c08989cd0869 0x16340ea8546939b 0x27362ce89cc95a7 0x16942b4842b1585) (w 0x2b5e02380e295ab 0x14720d0c1490341 0x6ec1134ad98826 0x2b7649c80fc95b7)) (q (w 0x85256fc3670b21 0x44c3cb4ae18bbe 0x76c0ee81af1076 0x95431885e10c36) (w 0x77a2f0c5a10b3a 0x217e08985a110be 0x2b8e2c681d50471 0x9ba20cc4250831)))))) (q (q (q (q (q (w 0x2072006c103001a 0x1e32572c7e907ea 0xa22573c78707ea 0x263c2054ae98532) (w 0xfac13483ec931f 0xfb634186b487d7 0xbea575c36b0a35 0xe7c2b44aed8576)) (q (w 0x4f42b64aef88e6 0xb840324af18ad2 0xb541e14af385b2 0x6ec2914af58792) (w 0x2be6222841a95ef 0x207a57dc6dd0be5 0x149c4554afd8b7a 0x2c064d486ea95ff))) (q (q (w 0x1132581c5a30762 0x1642582c2a1052e 0x8c1df4b0782de 0x255c06c4b098786) (w 0x16c4128495783b6 0x130616f84c09617 0xec4567cacf0cd5 0x2c3e2508482961b)) (q (w 0x19b214ec29d0021 0xccc31f466d95f6 0x7f412a4afb8676 0xab404c83b49623) (w 0x14040b584c09627 0x1acc3384b158a0e 0x19c624483b10d3a 0x754110469d855a)))) (q (q (q (w 0x25c06a4b17839a 0x22142ab4b19848a 0x208a442c4530732 0x1a258dc8250b7e) (w 0xf3c1da4b1d8022 0x2a46548818a963f 0x6c17f4b2189ae 0x1bac2d14b238046)) (q (w 0x2c96494840a8dd7 0x16a41294b278766 0x143434186c09653 0x16a445f4b2b8ce6) (w 0x22464488672965b 0x23e62d188f90dcd 0x14721f6c3ed0d01 0xc5c26e4b2f8376))) (q (q (w 0xd6c49c4b3188aa 0x69428f493981fa 0x76c49e861e9667 0xbaa49ec1a50c3f) (w 0x168a59ac40f134e 0x149459946ef8dde 0x198c441840a9667 0x220e18784dc8cc7)) (q (w 0x35259bc3d1131d 0x57456d495592aa 0x47423284489673 0x2cf61cc840a9677) (w 0x15e259fc3cb131d 0x1bc43334b418db2 0x19ec20546f18b46 0x263a5a1c6db0dba))))) (q (q (q (q (w 0x8c439c4b4587ae 0x2d1e1e783d10f36 0x1b6c36ec6dd0dd5 0x263a5a4c5770db7) (w 0x19141304b4b879e 0x186e44f861a8c8b 0x10ca279c4f30b4d 0x170c2d348f391e6)) (q (w 0x1a0c371857c969b 0x227c2044b4f8d02 0x1a0c333489f8dce 0x2b8657086f28ccf) (w 0x168c10c85df0de5 0x854526857c8433 0x188e31e862296a3 0x10225a7cb4f0815))) (q (q (w 0x155a5a9c4dd07da 0xa2c1c2487990f2 0x10325abc38716ab 0xc3c2704b59861e) (w 0x2d7609181e896b7 0x26e412481bb0f05 0x7a4080812296bf 0x2d8e367843296c3)) (q (w 0x103a5b2c9290819 0x1ac635886b30cfe 0x10ca359c8b70b45 0x254c1bb48b788a6) (w 0x4bc2b84b678cfa 0x11225b4c4690892 0x9825b5c469023a 0x2c941d846418c82)))) (q (q (q (w 0x13745108576964b 0x2dbe144844696db 0x189e10b86dd0c4d 0x15a236ec1d50445) (w 0x16425b8c4610b86 0x2d2a5b9c5bf0a66 0x19e42064b4b87e2 0x2dde26785a696eb)) (q (w 0x1b9e37386e916e9 0x11d2374c387131d 0x2841da4b798266 0xe1403d83aa96f7) (w 0x190e321826096fb 0x1a0434186b509c5 0x2dfe1fe85a28d03 0x151a5c0c4130a35))) (q (q (w 0x2e0e28d8523039a 0x117a5c2c6cd0aa1 0x4a621984390252 0x168a22fc4c51699) (w 0x17042d3489f913e 0xbb44d3840c969b 0x22e25c3c311007a 0x98245cc2770b6a)) (q (w 0x1a0c33942618cba 0x19ce26285a68cbb 0xf225c4c365077d 0x2b842d14b8b8176) (w 0x2e36262847695c3 0x12523abcb5f0ead 0x22025afc497004a 0x2e464e58b8f80fa)))))))) (q (q (q (q (q (q (q (w 0x2dfa345c9bb0d15 0x138a373c3cf0dce 0x2c041d949bb860a 0xbaa580c09d0b46) (w 0xa1c1c24b7f84ee 0x2e562e085969727 0x19aa5cbc4610a01 0xf406b466b942a)) (q (w 0x2e660f78254942b 0x15122a1c42b0a85 0x109c21f45458856 0x23c621588f0887f) (w 0x12fa2a3c42b0a8d 0x109c23a44bf8852 0x11e6213847888eb 0x2afa261c4290985))) (q (q (w 0xdac5694abf8856 0x2bf62dd8afc95a7 0x14ba445c5b31115 0x96c157452f8846) (w 0x536079814c855f 0x14c222ec41f08b9 0x108c29645318846 0x45e07881168a5b)) (q (w 0x12a2255c4210955 0x9741a044a98842 0xd0e12e83428683 0x9fa0a5c0f30295) (w 0x135c4f0427f84b2 0x28ae5158a7c93c3 0x21ba435c3fd10d5 0x14c346486f89ae)))) (q (q (q (w 0x2c7e1f88b1e8d1b 0x93a469c5b911a5 0x16cc453424f8476 0x23be11e88ee914f) (w 0x283a473c9b911cd 0x9244ab49b981e6 0x22ee1f988ba92af 0x2cd2507c5bd131d)) (q (w 0x97457d4b3587ea 0x2d4e2dc8b5295f7 0x22fa593c3f1164d 0xfdc3734b9b8b62) (w 0x22162da88848dcf 0x932476c5b711d9 0xe2c45c424d9336 0x29862dc8a609173))) (q (q (w 0x22e8c5d10001 0x172c00045d38ba6 0x17362e680008b97 0x1c2000c5cf0001) (w 0x17f407e40718bce 0x179e2ff80fc8b9f 0x3f22fec60101f9 0x1bcc2d140fd8c06)) (q (w 0x1c634180708b47 0x18222f4c63d0bd1 0x1b5c32645ff8daa 0x172e36b85ca8c03) (w 0x17322f3c6d70bcd 0x1b1c2fe45cd8d8e 0x180e36386408bfb 0x1742000c6a90001))))) (q (q (q (q (w 0x19dc32145d18cee 0x17be31785ee8c13 0x10722e9c62f0ba5 0x4cc21f441d884a) (w 0x18be2128a0a887f 0x1a3231ec42b15a5 0x90c4f9464189a2 0x190e2d988888487)) (q (w 0x1b9a326c5af1695 0xffc45c46778b5e 0x1a361568b7e8d07 0x137a354c1e311f5) (w 0xab458146c793ca 0x1b5e26482fe8dab 0x94a373c2df0a09 0x259c2bc46f390e2))) (q (q (w 0x22e60b282389113 0x284a4f9c27105f9 0x7bc0ed4a0b9132 0x2b4e31181da9427) (w 0x2baa23bc4b708ed 0xd8c2914aeb86c2 0x26bc06b4b038a3a 0x169a5bfc2f11697)) (q (w 0x131c2d34b9d89a6 0xc0400f82fa973f 0x2e8e05582229743 0x1382444c8890d59) (w 0x24d41da4ba5860a 0x2ea629a8b70974f 0x2e02359c6b309b9 0x26945684b818662)))) (q (q (q (w 0x2496492857c95a3 0x148a5d5c8911625 0x22242704bad8826 0x694198851e9113) (w 0xc4c5a582ec975f 0xcc45d64b4b807a 0x69456c4bad834a 0x2ec62308b1495b3)) (q (w 0x1184280849f1249 0x2ece5498482924b 0xf0a5dac12d03d1 0x27d432a4bb78662) (w 0xbb25dcc50d0cab 0xeca32ac50f0caa 0x248c5854935926a 0x12841568b0c9777))) (q (q (w 0xec432e868e961b 0x2ef615682770866 0x23e25dfc4c90b4d 0x19ac1d84bc19102) (w 0x21c412b466b855a 0xd8c2ca4bc38dca 0x149c1e98a2c978b 0x12740b384c2945b)) (q (w 0x2e4c179841b092a 0xf4c43e4bc7870a 0x174c34a487d8a4e 0x1a5650b850c8ba7) (w 0x12a625486090d49 0xdd42418a890cc9 0xce41568277082a 0x222c4f88b0e8ccb)))))) (q (q (q (q (q (w 0xf12352c527082a 0x23ac45f49f18172 0x2f2e25084dc9793 0x16425e6c1eb04a1) (w 0xaac1df4bcf8a7a 0x14942b64bd18662 0x18ee31d825497a7 0xeca5eac2770865)) (q (w 0x7542cb4bd787a6 0x19be4fa866e97b3 0x42a595cb2b0761 0x9841a14bdb8f1e) (w 0xd0e187889e84c3 0x227e1f183e504dd 0x2f76447891516b1 0x2f7e12888710cb5))) (q (q (w 0x2b7a353c5d50d4d 0x12842bb4adf86ca 0x2f8e198838497c3 0x2f9642983b104e2) (w 0x111a5f3c3530709 0x118e14284c708c6 0x118a5f4c2c50c11 0xa5c2804beb882e)) (q (w 0xa842814bed8536 0x133443d4bef8a0a 0x155c0e3852e90f7 0x2fce18788a297e3) (w 0x2fd629c83470a35 0x14725f8cbf10aa1 0xcc428d453b8a76 0x1434037834097ef)))) (q (q (q (w 0xad424a43418a1e 0xc3c20742b5895e 0x17042628900895f 0xb4416484829203) (w 0x2fee05883ee97f3 0x15ea5fec2850709 0x245c2054bff9686 0x1a12600c251122f)) (q (w 0x149c5f0487390e6 0x300e16083c497c3 0xf1e05d82c1078d 0x1122602c1cd0a85) (w 0x102a603c44f0536 0x23c45b04b6796ce 0x105c5af4b618a8e 0x8940e581be9813))) (q (q (w 0x2fb41c24c0b844e 0x303e44680d4981b 0x304614f82a31201 0x3032609c1a503b5) (w 0x170426284ad1822 0x30560578224981b 0x12842bc4c1782ba 0x306e13b83749833)) (q (w 0x2c2c2a6c54d0af5 0x99414b8be6983b 0x9941428be6983f 0x308e15583c49843) (w 0x138a612c3511611 0x127c5d24c278626 0x30a60dd81e8974b 0x9ba5e6cbcd0ad9))))) (q (q (q (q (w 0x15aa1efc3df07b6 0x9442bd81eb0a4a 0x1a1433d887112ce 0x11844928305081a) (w 0x12dc2c849258b86 0x170c2638bb09857 0x30b62e18b9e9763 0x9ba617c4cd0b4d)) (q (w 0x2dba618c39f0736 0x9ba619c4470532 0x2b0a1d2c3a7074a 0xb6442a43a786d6) (w 0x11b4561485586ca 0x165a61ac5c304ca 0x15aa61bc4b513d6 0x30e62df853f0402))) (q (q (w 0x16fc29f822b0b29 0x30f60df82209877 0x2b0a61fc4cd0835 0x52a620c2650542) (w 0x111a2e7c5cf0bfe 0x2b2426e45ff88a2 0x259c33f89e50aee 0x8042b64ac98cf6)) (q (w 0x31160ea85449887 0x15c25e9cbd30af5 0x31262348c47840a 0x140c625c1350ae1) (w 0x16fc25684c508de 0x11d40808544989b 0x177618285dc989f 0x314620589290769)))) (q (q (q (w 0x1bc460dc3391835 0x310e29b8c428de3 0x2d4e18784a116a5 0x314e25d81970a11) (w 0x2f964d2892717c9 0x315616f82d7077d 0x30c262bc3dd16e5 0x9ba62ac34b18aa)) (q (w 0x6ec1114c5985b2 0x31761878bca98b7 0x317e29b81b90a3d 0x31566188c5518ad) (w 0x2dcc2c9823107d1 0x164a62bc5330b7e 0x12dc5b94c618972 0xd244b08c6384de))) (q (q (w 0x31961a7851a8693 0x11d2633c1bb16b9 0xa1c2234c698272 0x14f42ed4c6b89a6) (w 0xd8c4584c6d84ca 0x2f3c1374c6f86d6 0x7ac2b74bcf92c2 0xfb42704c718a4a)) (q (w 0x31d600e82fe98e7 0x31de26782bf093a 0x2ffa63cc387141d 0x197c1ba4c7b8a4e) (w 0x1b36366840a98fb 0x14b263fc26507d1 0xbfa296c6090d8a 0xc6c5224c81857e))))))) (q (q (q (q (q (q (w 0x2af618f8abc948b 0x12b46088adf04dd 0xc0c01180e29823 0x226e44d85569907) (w 0x1472642c6090d89 0x2e142074c87834a 0x322633386c0970b 0x15c2379c6f30d85)) (q (w 0x12fa645c4690416 0x22644764c8d84d2 0xc6434088d291db 0x324619c8376991f) (w 0x298a649c33906e9 0x26ac1bd4a639132 0x24ac10b49ab8762 0x325e1c88798992b))) (q (q (w 0x32662c888550ad1 0x1a7a64dc5890ad1 0x16ec45f4c9d8cb2 0x32862ef8216993f) (w 0x1642651c5bd117d 0x328c3c64ca58abe 0x1b0c0d78ad2994f 0x6fc111850d0f0a)) (q (w 0xa5c1c280db0662 0x2d3a569c7830f2e 0xd9c2a24b4f87ae 0x234a655c56b1953) (w 0x2ffa639c31918e6 0x167c4444cad87ae 0x259c2cf862c9113 0x2741d94caf8cf6)))) (q (q (q (w 0x32ce1c687889963 0x32d6411896d0aa5 0x1cec46a8b370f49 0x16f405480b5016e) (w 0x72c096810a966f 0x89c0c58187151e 0x220446a8157044a 0xf5c3db4cb78b4a)) (q (w 0x1ec407385c10e76 0x228c188830f0dfa 0xaf40718cb70f42 0x1eac1e583c5003e) (w 0x263a65ccb370b7a 0x32e459b87ab196e 0x8fc4c74cbb8b7a 0x32e465d890b197b))) (q (q (w 0x242c65b4cb98b7a 0x234a65dc7ab047e 0x11c37e8cbf9142 0x1edc2e087b10b7a) (w 0x1e9459b8cbb0c9a 0x39c37e4cc19972 0x19e41e888d30e76 0x33040718899131e)) (q (w 0x19343db85c10f62 0x2cdc65c87a51976 0xaf44c44b378b7a 0x1e943d180b71313) (w 0x28ac51b83f107e6 0x13d40c34cb98b4a 0x32e459b4cbb8932 0x33060ab8224966f))))) (q (q (q (q (w 0x330e1cc80790e39 0x170c662c7b512c6 0x2c8c3d0830f0f62 0x2cdc488840d060a) (w 0x1cec3ce87a507a2 0x16f405480b5016e 0x5ea39dccb90b4a 0x21c459449118286)) (q (w 0xf3c1e287a49653 0x2ca42d14cc78796 0xfcc11f8b2c9993 0x16a42d14ccb8f4e) (w 0x332e665890a999b 0x1382667c1fd0f69 0x331c2064cd18626 0x8fc2d48b290d0a))) (q (q (w 0x1ed46618b369653 0x1e8c59487b70b7e 0x6c00f8a2b1996 0x1e9c02a87a10622) (w 0x89a594c0470dfa 0x2ca44854b3782b2 0x244e1e789129653 0x283a39dc73b0f4d)) (q (w 0x7f412b4cc387a2 0x332e4408252998f 0x3202669c871198d 0x5741134c818b4a) (w 0x32dc65c8cc899ab 0x2ca439d85a90f56 0x15c17f473b8f4e 0x7f46004b298b4a)))) (q (q (q (w 0x71c2bd4c018732 0x23fc48741c784a2 0x32de2e0850491ff 0x89a65cc0b90791) (w 0x335e1128cc98396 0x2c9a66cc7ab0215 0x104c2ff4b2787a2 0xd9c1af851a8bff)) (q (w 0x3376118822499b7 0x337e59081250315 0xc025cbc5c3172d 0xd7c1a74ce180b2) (w 0x243632f890c99c7 0xbb2672c3111669 0x32145f849a7934e 0x9042de888e97e3))) (q (q (w 0x19c09b829c99cf 0x114c43c429d80c6 0x155c452843690f3 0x2c72452c1fd08a6) (w 0x33a6034813f054e 0x14de0dc85370a39 0x2c3a675c54b0aed 0x46c0c24b819702)) (q (w 0x33be0b4850499db 0x33c604c83fd01ad 0x144c0e3806b1371 0x27ec4b3817b01a6) (w 0x1ab443886190bf6 0x275c55b86b70d56 0x44408a849d150e 0x1e34410841b0662)))))) (q (q (q (q (q (w 0x15c1e58ab50792 0x1f5c470801d0036 0x1d9421685a9102e 0xc1401a88e3139e) (w 0x34e45a85a505f6 0x238c1c1801b0791 0xbe645a82f9139e 0x7bc4b683a30e4d)) (q (w 0xa1c00d83028d5b 0x33ce45a89cf09a6 0x1dd267ac9e5156d 0x1b0c55b850d14de) (w 0x1684650859d0d6e 0x15f40d28a4e94df 0x2f1c527c49f0a3e 0xbd61c282f50932))) (q (q (w 0x2acc5e3ccf50dc1 0x1d6c17a8a871943 0x2543ba80bb0042 0xf2c1b2836b12c2) (w 0x16842ce83bf0792 0x9bc1a2876f060a 0x27644e788b511c6 0xc8c47188b5057a)) (q (w 0xbd645a831d0642 0xdac2ed85a51645 0x238c4ec83bf0792 0x33d64e788b51276) (w 0x2844453840511e5 0x1dcc229859d082a 0x1dc457583be880b 0x11ec2508419080a)))) (q (q (q (w 0x12c17f48a78aea 0x238c4538a87099e 0x22d449d89d10eca 0x9c43b789cf05ea) (w 0xbd44e7838519ea 0x9bc4718a7f0eea 0x238c1378b8913b2 0xefc47148a793b2)) (q (w 0x90c5268ab29713 0x167405d875b149b 0x2c8a67ac09511c6 0xf2467a8a87099e) (w 0x21bc5428b890796 0x276453f8775114e 0x22d417a876f11c6 0xa0402582fc90df))) (q (q (w 0xbd445a89cf10de 0x1d6c24f81a090df 0x2541dd80bb05c6 0x1a6c2288b628343) (w 0x1284202848515aa 0x9c49f81430eea 0x2a1c4eb802d0342 0x135c267826f150a)) (q (w 0xbfc138828106fa 0x1d944ec804b05fa 0xbd445a893b13a2 0xd2c3b883450ede) (w 0xb64e788e310de 0x238a0d0c61902f5 0x185431444058792 0x18a62d081490486))))) (q (q (q (q (w 0x22d402586d70059 0x25841e1402d85ea 0xaa461887728097 0xb217ac45108a6) (w 0xb647188b5057a 0xc0c42a801b0781 0x2fea36bc2bd05f6 0xaf41df83c906ca)) (q (w 0x273c1c288e3116a 0x229e00d82fc90df 0xe141df83c910aa 0x276443782b116c7) (w 0x21be47188b5139e 0x1a42483c9071565 0x2e26219894d929a 0x290c2928bcd1421))) (q (q (w 0x1a44344887112ce 0x2f363ba85a10b3a 0x29d21d3c3a70ad1 0x1ec48a8305143e) (w 0x1dbc53e86e3162a 0x284422986b91486 0x10cc22883a70ee6 0x1dd42ce8381179a)) (q (w 0xf7c39b83cb04e2 0x238c4e788b50502 0x275c3b8876513b2 0x1b942ef82428d73) (w 0x28440c38a43150a 0x1dc435c85c309fe 0x1d6c137832f15d6 0x2ec010801b05b2)))) (q (q (q (w 0x1cdc20280951646 0x1d9447189d907be 0x10645438775005a 0x22d44378281085a) (w 0x238c45a89bf139e 0x2a141e58cf4880b 0x135c1df83c90ede 0x1dd447184050992)) (q (w 0x238c15e88b5150e 0x313c2ed4405916a 0x280c26e46b99586 0x1dcc50884530a1a) (w 0x14a456e486f8b3a 0x121428681470a56 0x1432294c9ef13f6 0xbe417f4a1f9436))) (q (q (w 0xacc21688f51487 0x10141a2828104de 0x13244ec88e3139e 0x1b2444e48f5916a) (w 0xaf417d489d93f6 0x22d426488e31587 0x22d44ec88f5148a 0x273c4718405068a)) (q (w 0x27e4638850c91eb 0x1adc355887113f6 0x9bc61882a1156e 0x22d256ec3190b3a) (w 0x1ae2470c8e311c2 0xb644708b1586fe 0x1d944ec8add04c6 0xcc43ba802d0df2))))))))) (q (q (q (q (q (q (q (q (w 0x238c1a58771068a 0x2c52470c76f139e 0x98c15882fb0b4a 0xd2c21688b513b2) (w 0x2b7647189cf068a 0x2a1408881450ba9 0x9fc17d864909ae 0x143400382ab0a56)) (q (w 0x27ec21a8b0f090a 0x1374355885b13de 0xb944c2859d11e6 0xc643b38755116a) (w 0x12843b2802d0df2 0x114456a8ac2962b 0x9bc618828f162a 0x22d44ec88e115ba))) (q (q (w 0xc644378345085a 0x12843b2802d0df2 0x23d43b78a870eea 0x238c1a5877113ae) (w 0xe0c2028331139e 0x31da202c9cf080a 0x2764140826f05b6 0x22d42678495139e)) (q (w 0x2af4137486f94da 0x21bc57682db13da 0x106c24a849d02ce 0x273c4ec834b068a) (w 0x29b447188b5099e 0x2bb442a838482cf 0x106a470c8b1099e 0x127424c875b149e)))) (q (q (q (w 0x9bc63780210176 0x133c2d0859d05b2 0x29b41e480950796 0x22c44e788e10502) (w 0x2c8c4ec88e3116a 0x133c53681670792 0x238c45a8775080a 0xa0453f4405885a)) (q (w 0x7418148f591c2 0xd1420d849d10de 0x133c53688f50696 0x238c45a89cf13b2) (w 0x10142c185a691eb 0x16842ce8a7a8b07 0x1dcc2df8c98949f 0x293e1828a4f0c86))) (q (q (w 0x293e527858d0449 0x12940e2812b1271 0x17c2088a670946 0x1aac242850d0a26) (w 0x2a4c50b85e5122a 0x17e308861710fe 0x293c3ad88e70292 0xc7c150876f0b06)) (q (w 0xf1413783cb051e 0x15c00d8a85127e 0xc0c1828035003a 0x22d44ec859d05f6) (w 0x1d943b3875d0eaa 0xcc4543802d0df2 0xd2c4eb8771068a 0x101447a89cf11c6))))) (q (q (q (q (w 0x17c473412b885a 0x1d9c3ae87550b3a 0x17e3ad81490632 0x1cc04d81b300e1) (w 0xabc32785cd0c06 0x14942868a9d0d82 0x114c25187731932 0x1d542ce8a6709c2)) (q (w 0x52418c87670eba 0x7142fe864e80e3 0x44425184a5055e 0x1214244850d0a26) (w 0x18644f789fb02f2 0x1ce2d086b70d56 0xbf403982a100e1 0x52402f8035006e))) (q (q (w 0x1d9c3aa82e50eb6 0x78c0df4037851e 0x15c42c6853f0446 0x114c3b98c310ad2) (w 0x2a2c289405f88a2 0x1cc4fd814300e3 0x1d5402f8a670d56 0x138202fc7710ece)) (q (w 0x52404dc49f00e6 0x1cdc02f875b006e 0xeec4b083dd07c2 0xeb4172859d0796) (w 0x1dc419887670eaa 0x29ba01bc3190696 0x2ec3ad81490136 0x167401b83c5012a)))) (q (q (q (w 0x1d9c3aa83ad05ca 0xc641a587710662 0x143450281dc806f 0x15a42b8852503d6) (w 0x1dbc01b8a8480bf 0x4ac2d284c909ae 0x1be43b288b513b2 0xd2c4eb8a87005a)) (q (w 0x101447a89cf11c6 0xde4e78383085a 0x1dcc0fe839910f1 0x16742e085bf0ede) (w 0xaf401b409b8b42 0x22d201bc8e3116a 0x22d2095c8e3137e 0xdc0954583977e))) (q (q (w 0xbd4550867e8257 0xe1c42a82a50822 0x25841ee8281070a 0x1dbc18c812b0796) (w 0x273c4ec859d0b06 0x1be43b288e3116a 0xde01b8405005a 0x27e40f8807b14f9)) (q (w 0x26c35b8a7510e2 0x1dbc3b983190c86 0x273c01b85c10b7e 0x101401686f90eca) (w 0xde36b8b92805b 0x26e14384d313b2 0x273c45a802d0ed6 0x1aac54b412b91c6)))))) (q (q (q (q (q (w 0x107417ac87f0932 0x10163b78c6b02fa 0x2af41508a85021a 0x9bc00e8057160a) (w 0x33cc1828035127e 0x16842ce893b0606 0x1dac14384d313b2 0xd141a588b5005a)) (q (w 0xaf447189cf0256 0x238a095c8b511c6 0xfba2c1c8b5057a 0xf141a282df07be) (w 0x113c20e88e10932 0x24ec09589d9160a 0x744718cf3156a 0x273c14385830606))) (q (q (w 0x22d4016876b09a6 0xbd617a817c8257 0x9bc55e82a10809 0x24ec18283c505b2) (w 0x134c1438303006a 0x27642d0859d156a 0x2a1400e88e319e6 0xa1c2c1830300ae)) (q (w 0xb43b584d3139e 0x4ae095810d116a 0xa1c0958345006d 0x2764016876b09a6) (w 0xb647188b5139e 0x238c45a809b139d 0x276436b8384806f 0x26e47188b5139e)))) (q (q (q (w 0x2bd41df82d91645 0x238c45a812b8562 0x1f0424f8b508563 0x69401080bb0932) (w 0x20941e5851f012a 0x23d44588c6f156a 0xdc2d0859d14da 0xa04158826f11c6)) (q (w 0x27644e788b50136 0x26fa1efc02d07ee 0x9bc1ef841915d6 0xdc47189d90562) (w 0x273c45a809b0502 0x77452884388563 0x101601d8a1c87bf 0x26fa2c1ca1b0a1d))) (q (q (w 0x61a2f2c56f06d6 0x4cc5bc812309fa 0x6c0108b2303d2 0x6bc53e8a410782) (w 0x20842ce850f034a 0xa0415e8a7f104a 0x276447189cf116a 0x259c50b802d07ee)) (q (w 0x275c22884330d12 0x274404d82710562 0xc145e54603806e 0xbe42e182ff103e) (w 0x1aac30185250ada 0x1794228843310b6 0x275c54382710b3a 0x209401b89d10562))))) (q (q (q (q (w 0x26c14082bd14fe 0xfdc4ec88e3116a 0xbe64e7839b005a 0x50c0a481871509) (w 0xf041ed87448bcb 0x2a62301c095012e 0x1792321c6910bbe 0x2a1402b82ff09fa)) (q (w 0x10cc2ed86430292 0x27444ec84510ace 0x149445a88e3057a 0xf2c5dd8ab28bcb) (w 0x16742e189bf103e 0x209447188b50b42 0x15e2321c02d07ee 0x193e2ce84a1178e))) (q (q (w 0x1b5e2d0859d13f9 0x63c54281490809 0x127c28181350216 0xc8c38386d70af2) (w 0x2c8c182864f103e 0xe9c29285410782 0x2094158859d0ad2 0xbe40f586430736)) (q (w 0x26c14082bd14fe 0xb41fb89cf116a 0x101654389d911c6 0x2c40e8808900e9) (w 0x259c52083c106de 0x15842f284330d12 0xbe4301840508a2 0x275c54382710b3a)))) (q (q (q (w 0x209401b89d10562 0x26c14082bd14fe 0xfdc4ec88e3116a 0x1d64e7839b005a) (w 0x51c0d5845b1501 0x85c10a84330682 0x1b642ef885b13f6 0x16842ce8a410dca)) (q (w 0x205c47183ad130a 0xd5c01683f70efe 0x4340c541d18a4e 0x216c1218439150a) (w 0xbe637286d90bbe 0xabc0a4803b0d31 0x25c40c5864b150a 0x10cc21c8459021a))) (q (q (w 0x238c1d688b505ca 0xb41fb88170fae 0x15ec2bc82d1129a 0x207c191870705f2) (w 0x8459183050c9e 0x149c0e883c10036 0x1f0430180751046 0xaf453f88251716)) (q (w 0x27642ce8a8713ae 0x9c401b89d111c6 0x273c45a809b0502 0xb41fb82b11042) (w 0x841e4407586ae 0x238c03a8a6d093a 0xde01b82b10836 0xa0401b812b04dd))))))) (q (q (q (q (q (q (w 0x238c4ec89cf0136 0x21c44fc4037916a 0x26e05d88e280eb 0x22d447182bd0791) (w 0x27641c08b628257 0x238c1de88b5139e 0x293441241d18256 0x7441c2828112c2)) (q (w 0x16741e5809b0f82 0x207c47189cf13b2 0x2a1401683f70992 0xdc2678a8709ae) (w 0x26fc0958095116a 0x1b1a01bc8e3116a 0x237c471409b8b3a 0x14a445e412b916a))) (q (q (w 0x1284479845708aa 0x205c3eb85a10b3a 0xd2c41083310efe 0xfdc4e788e3006e) (w 0x7464e882c5005a 0x169c2df88611711 0x2ec3e081d1104a 0x21bc54389d7078a)) (q (w 0x9c414389d10836 0xc1418d881f0256 0x9bc1a588b50b3a 0x238c4e78037068a) (w 0x4ae01683f713b2 0x22d409588dd05fd 0xa0446f412b91c6 0x238c4e788b50256)))) (q (q (q (w 0x74602f88228257 0xec31480bb0f81 0x238c19082b18e0e 0x254542802d07ee) (w 0x22d414088a7116a 0xe0c45342d1939e 0xf144e78037116a 0xc7415842f991c6)) (q (w 0x254168826f05f2 0x133c1e28a85150e 0x22d44ec812b09ae 0xdc1a2802d07ee) (w 0x22d415e88e3139e 0x302c3e0412b91c6 0x22d426b8a850292 0x273c1a5802d07ee))) (q (q (w 0x238c01b812b0776 0x256c34842b18286 0x15c54281130872 0xbec17f8271006a) (w 0x22d449d89d10b42 0x238c01b812b0772 0x30c42b442d1939e 0x10d4292845110c2)) (q (w 0x184c50b86cf0a1a 0xbf401a8a470c22 0x276449f89610502 0xeec1a588210662) (w 0xb41fb84c9103e 0xb4426b8a850226 0xee445a893b13a2 0x273c47180370256))))) (q (q (q (q (w 0x10e401a89f285f3 0x1a6c30c86cf02fe 0x209425084850d42 0x75c2d082b105f2) (w 0xb41fb84c9103e 0xb4426b8a850226 0xee445a893b13a2 0x273c47180370256)) (q (w 0xac4267881c8563 0xb41fb88b505a2 0x59e47a81668563 0x8142c4858d11b5) (w 0x30c461c85710ad2 0xeec49f845110c2 0x4ac4ec88e3006e 0xfdc40f89cf116a))) (q (q (w 0x69452942d1805a 0xbe628981430292 0x1a2430c8a1702fe 0xcc42d084350d22) (w 0x2a1c09583bb1042 0xb41fb816713ae 0x273c47180370696 0x23943e0417f93a2)) (q (w 0x144c0d2801d044e 0x1a443448619142e 0xeec41083310b42 0x59c4eb8a870256) (w 0x273c47180370696 0xb41fb803513a2 0xc6e45a84d7150a 0x172c0d686f30a25)))) (q (q (q (w 0x16842ce81450baa 0xcc43bf88170fae 0x59c4eb8a871042 0x238c4e780370696) (w 0x454088802d07ee 0xb2c15741ad93a2 0x18040d688cb0d32 0x10cc13f86470c92)) (q (w 0xb440bf81150636 0x135c01a881f150a 0xa0417d82fd0992 0x26144ec8961051e) (w 0x29f454383ad05ca 0xfdc0b389d70562 0x24ec4e8834b005a 0xdc09583b9116a))) (q (q (w 0x1f020bfc9cf11c6 0x50c0a486bf00e2 0x208419888cb0136 0x275c543812b0776) (w 0xd2c01683f702ce 0x27444e788e3006e 0xe9a038c035150a 0x1c4228886106fe)) (q (w 0x2094250834b13b2 0x24ec0b38a8702fe 0x238c09583b9116a 0xb41fb8037139e) (w 0x6b4264881e835b 0xb41fb88b50b4e 0x2f8404d86e0835b 0x207c41188610942)))))) (q (q (q (q (q (w 0xa041be84c90d72 0x16740d682fd05fe 0xf2c410834513b2 0x24ec1a58167150e) (w 0xdc09583b9116a 0x5fc41289cf11c6 0x169a04dc02d07ee 0x22d404d817f89ae)) (q (w 0x169452182fa8137 0x4ac1dc88b50136 0x256a04dc8e3006e 0x2c6c55b86b701a6) (w 0xc142d0859d08a6 0xec18f881f0502 0x21641908707150a 0xb6413788b50772))) (q (q (w 0x26c4ec83450256 0x2a1c4e889cf11c6 0xb41fb803702ce 0x5242c388c881a7) (w 0x138c2508073104a 0x59c54380d300e2 0xeb4172859d13a2 0x2084198877f102e)) (q (w 0x2a1418283bb0696 0x216400e831f103e 0xb6413788b50772 0xfdc4ec83450256) (w 0x238c01b809b005a 0x43417a4071939e 0xc142238b05083a 0x275c03840738542)))) (q (q (q (w 0x7403989d102ce 0x16842ce85a510b2 0x207c14083b90696 0x1c1c542803b063e) (w 0x4ac16c826f0642 0x238c4e78037068a 0xfdc45a809b13b2 0xbdc2d38071805a)) (q (w 0x1b0a039c09b116a 0x7ac292850d00ea 0x138c43085710ad2 0xc1441083310b3a) (w 0xc7c40f82a110aa 0xd2c26789d700e2 0x1cc18184d313a2 0xb6413782810772))) (q (q (w 0xdc1a2812b0136 0xb41fb89d911c6 0x5ea038c8b5139e 0x1aac30c89fb05f2) (w 0x2a1c4eb80710d6e 0xc0c26984cf13a2 0x1684542803b00e6 0xeec1a588210662)) (q (w 0xc8438382810772 0xd1409582d904de 0x276447189cf006e 0xb41fb88b50136) (w 0x135c02b8302805b 0xb641378281005a 0xd1409583b90136 0x273c45a88e3006e))))) (q (q (q (q (w 0xb4c194402d93b2 0x1c6029802c806f 0x2822039c14311fd 0x28a203ac02d016e) (w 0x26e2d0859d03de 0x5a4069c1cb0471 0x1f404d8a368257 0xb452e80790e4e)) (q (w 0x28ec0f789fe82cf 0xf0c292857f0796 0x6bc410834b0a3e 0x16742d38167034a) (w 0x282403e8a370b42 0x297403a80790e4e 0x69404d4167805a 0x265413fc227035b))) (q (q (w 0x1c9c0b387c10503 0x1d403e8079146e 0x59e016817514ba 0x216416e84ff065d) (w 0xaf44f089471576 0xb940ba80e9132a 0x5d414042af8172 0x169c05c82af0e4e)) (q (w 0xb403881670f82 0xabe0f382268503 0x1cec4ca82b18316 0x1c40ba80b90502) (w 0xa0601685a70f82 0x1e9c4ca827f0e4d 0x5d406d807d00f2 0x1f0414088d7005a)))) (q (q (q (w 0x7bc517818a8503 0xb405a80e28597 0xa0603882810f82 0xf241e2836118b1) (w 0x2aec169c29705a3 0xb415e80b7159a 0x6f216ec1671032 0xbd6291851b039a)) (q (w 0x208217bc20701dd 0x76c0d281af0a46 0x7bc12a86311296 0x2b3414383830832) (w 0x16740c58641004a 0x1e9c03c87270b42 0xb7446b802d00fa 0x1c603881670502))) (q (q (w 0x1c9a0b3c1ef129d 0x1f43d38079144e 0x43416e88d7005a 0x2dc071407180e2) (w 0xb765048281805a 0x208217cc02d00a6 0x76c0d2852314aa 0x954318894b05f7)) (q (w 0xe0c1e4802503de 0x1c9c31785a10b3a 0x2dc03e8a3700f2 0x135c52e802d1412) (w 0x1874509431b80e2 0x168452b8513142e 0x1f451b80790e4e 0x2b9420a8a5d005a)))))))) (q (q (q (q (q (q (q (w 0x135c26a8aaf09a2 0x2a7c361431d80e2 0x55c3e081af0a26 0xcc420a831d0286) (w 0x16844288385146a 0x134457284d5155e 0x282405b807d146e 0x1c426b8a5d005a)) (q (w 0x188c17d431b8636 0x28e44b58a690da6 0xf2457a80251862 0x28dc18d838706fe) (w 0x20642d080b700fa 0x207c26a8aaf0c5e 0x135c52e8a090996 0x148a038c02d00e2))) (q (q (w 0x73429142fb8696 0x148a18dc34b0a36 0xc6e1a5831b037a 0xb403c809b0e41) (w 0x1c41fa83f30fbe 0xcbe0ab8c0a863b 0xcbc3dd81af0639 0x1c41fa802d016e)) (q (w 0xc7651a81d71412 0x5a40638ae30a35 0x62c0c182250c5e 0x2ad41e1801f02ae) (w 0x62a1a0c34b0172 0x7c012831b0c5e 0xc741a081d7156a 0xfd43ef8a0905f2)))) (q (q (q (w 0xbe6016807107e6 0x289a18ec4cb030d 0x1e439082f9021a 0xb41f987df00ea) (w 0x298203ac07107ea 0x1f451b42f98732 0xfd43ef802d00ea 0xb4203ac07107e6)) (q (w 0x28c44a743418fee 0xf221b7c5a10b3a 0xd0415e8acd0706 0xaf45668abb052e) (w 0xb403a807107e6 0x20421a0c02d016e 0x26c0d281af0a46 0x1efc3d280790e4a))) (q (q (w 0xe0c0ad841902ae 0x1f466f8025159a 0xb403a84d700b2 0xfcc1f883410fe6) (w 0x94165437d80e2 0x16741be8287159a 0x1c9426b80590b42 0x1fcc03e87a500f2)) (q (w 0x1c41f8834107e6 0x1c92038c02d00ea 0x320a03ac079144e 0x134c01682cb80aa) (w 0xd0646b8a09050e 0x111c22781330241 0x44c2d08a2486fb 0xb40898074874f))))) (q (q (q (q (w 0x2aac038878b11ae 0x1f401640758682 0x1d43d243c191ae 0x44c51340758782) (w 0x1f439387a70783 0x1e3446b802d00f2 0x2aac038807507e2 0x1ab43d340758682)) (q (w 0xb944a180e28683 0x1d401680b7005a 0x11562098488880b 0x76a22bc1491445) (w 0x3840164459933e 0x28d452b809a88b7 0x1c9c00f801d156a 0x116c03e8079146e))) (q (q (w 0xb42028a5d05ba 0x52446342dd80ea 0x116e02a802c880b 0x6940d782270f75) (w 0x7455a809b146a 0x1e45158721003e 0xfd422d87df00fa 0xb403a82dd07e6)) (q (w 0x1fea070c02d01c2 0xbfa16ec2bb080a 0x1d2169c30305a6 0x126203ac0e10502) (w 0x44450640e189e6 0xb7c1f44115822a 0x1432140c5950b26 0x5242eb4405882a)))) (q (q (q (w 0x1d406d802c88b7 0x14a624f849889e7 0x1e3403e83a70f4d 0x1c9c0f7802d00e2) (w 0xb403e87a700f2 0xbe60f982f88a83 0x1c942bfc11302cd 0x1c42d0859d0f16)) (q (w 0xb403c854107e2 0x175e05f80ee8bab 0x2acc113815d0f25 0x6bc319878512ce) (w 0x26c3cb8b0b034a 0xf0415e8ab503de 0x179603885a10b3a 0x1cb4300c49f0935))) (q (q (w 0x5e4559857d0286 0x18c4319887f12ce 0x44c2d0859d04a6 0x1c6c15e8ab50836) (w 0x1e421680710bca 0xf2c4be45e5805a 0x17562ea84f30bca 0x16743cd857f0e69)) (q (w 0xb403c80710b42 0x7f4357457f8baa 0x310435c45d58732 0xdfc1c1834505fa) (w 0x136c2ea87b50792 0xaf455a87ab085a 0x1ebc3db83f10f4a 0x150403c871d16ee)))))) (q (q (q (q (q (w 0x13cc03e857f0e76 0x2ac42444541805a 0x10440a484a3072a 0x2a2448a879d09c2) (w 0x1afc360822313ca 0x14fc2c6850d037e 0x1ea43cf85690a4a 0x258414783cb0f66)) (q (w 0x10421cac7a50f56 0x1ed466284530d02 0xbf418282a1072a 0xcc41bf8383082a) (w 0xf243d983cb12c2 0xaf43d78ab5078a 0x1e9403c871d16ee 0x1e9c3c1873b07e2))) (q (q (w 0xb94038859d0f56 0x150401684f300fa 0x128e20a805e872b 0x1cca2bfca170a21) (w 0x1054150805f139a 0x1ca4396873112c2 0xc142d081130782 0x16340f58ad280bf)) (q (w 0x15a42b885250a7e 0xc8437d82f90f32 0x1e4c4b084150542 0x17c3c7871b0f2e) (w 0x1d403c80710b42 0x74202fc3cb005a 0x44c23e84150542 0x1c9c410881d12c2)))) (q (q (q (w 0x133c02f88190f1a 0xe0c18182fd0b4a 0xf141e4833106fe 0x1c42d082bd156a) (w 0xe542a084f300fa 0xe5202fc02d00f2 0xfc439241d18782 0xfc43c542f98e4e)) (q (w 0xbe40e883958f1a 0xb403c807100be 0x7460d781d880bf 0x10942138c6b104d) (w 0x11f615e8ab88783 0x2e2c3e381ef0bc1 0x1cac3d683030706 0x11f415e8ab500f2))) (q (q (w 0xb402f807100fa 0x15c441e454189e6 0x88a2f2c1eb03e6 0x1f1c07780c7035a) (w 0xa8419085e50bc2 0xdfc1c182fd05a2 0xf142a085a50792 0x1eb439582bd156a)) (q (w 0x1d4038807908fa 0xf0401684f300fa 0x21c45cc41ad80be 0x2aa40a484890d42) (w 0xaac2d0859d04fe 0x104c012807905f2 0x1f41be82bf155a 0x134c143802d09e6))))) (q (q (q (q (w 0x6b45558ab900e2 0xfc43d2405f80be 0x1c41ca43218f4e 0x6b4190805f072b) (w 0x203a02fc02d00fa 0x11320d6c81f07e2 0x4340898aab050e 0x2efc0d643c1872a)) (q (w 0xf040b3454180be 0x13242d0859d09f2 0x2aac089836e82cf 0x170c0b38301050e) (w 0x132403c82f90a82 0x1f41908395035a 0x26220b3c05f005a 0x186c0ee41ad8b4a))) (q (q (w 0x212443481f30822 0xc1416882a10946 0xcc41bf838305fa 0xf141e488470796) (w 0x210408982bd156a 0x20ac41c87950e5e 0x169c264881f0f62 0x11f403c85a10b3a)) (q (w 0x17c0d68b7700fa 0x59c016807109e6 0x1f941fa881880bf 0xe1c142885082cf) (w 0x14941b5855504de 0x29cc0ed81a50a3e 0x59c2d0859d1472 0x2bd41e1807d146e)))) (q (q (q (w 0xb406d805f1412 0x23ec2b741ad80ea 0xa14137836b0a3e 0x6b46188851087a) (w 0x1a8434d862310ee 0xc6c20984190912 0x2bd41e1807d02ce 0x2b9c0a482110556)) (q (w 0xf241608ae500e2 0x2824016807501b6 0xfd439341ad80be 0x7bc22c41f38e42) (w 0x52403c81f30b42 0x28d40d7807115ce 0x17c016807d146e 0xf241608ae5035a))) (q (q (w 0x2824016807501b6 0x9fc55241ad80be 0x28241e48025035a 0x1f451b807501b6) (w 0x17c016807903e6 0x1874293857e835b 0x29cc2c981db1476 0x169423384bf1472)) (q (w 0x16841be844b08c6 0xb403e8a3700e2 0x107451a83830662 0xd140b3826f0696) (w 0x9fe02f8a09035a 0xa1e2d0811310c9 0x131c131856d08f1 0xdf4225827f0b4a))))))) (q (q (q (q (q (w 0x2b9420e8287155e 0x734090822502ba 0x40408281cb0392 0x1c457381a5037e) (w 0x1f451b807501b6 0xe0c1bf8331005a 0x28240d6834b146a 0x11ac085412180be)) (q (w 0x154a13fc9610456 0x28ec293862d0d96 0x434225845104fe 0x28e453988f703ba) (w 0x59c50485a10b3a 0x73c10641678796 0x311213fc56d15e2 0x44c55742878b1a))) (q (q (w 0x161c13f836f02ce 0xbe651b807115ce 0x59c47b8a3f155d 0x1c457385a114e6) (w 0xc6e23a856e82cf 0xdf411c8101039e 0x59c13f85a50b86 0xa1c17c83ef04c6)) (q (w 0x54c20e83c5018e 0x89c111815d004a 0x36c03c80710242 0xb403e8a3700ea) (w 0x28d41a2838306fe 0x17c50481ad0696 0x6bc04d81f28243 0x2a9403c8a37146a)))) (q (q (q (w 0xd2c016807d0242 0x17e02f8a09035a 0x154a090c16f0985 0x50c46341678a4e) (w 0x7ce2ce88c4835b 0x17a0d6c1ad044d 0x17e03a802d01be 0x1c602f80711291)) (q (w 0x9fe2d0859d05b9 0x2b605683e10789 0x1fec27084cf0a51 0x18dc0a1814913ca) (w 0x264c13f890f118e 0x235c52e85a10b3a 0xc6403883f300be 0x183c4c1895e84ff))) (q (q (w 0x23403b808b0f46 0x17c03a802d01de 0x134c3fc805d00e2 0xf6442c83510b4e) (w 0x2b41e483c512c2 0xb405c87f714ba 0x297415e805f11ae 0x9a16ec05f11ae)) (q (w 0xfbc17088c70286 0x20c1e280e506c2 0x16842ce82bd1716 0x2e40388a5d00ea) (w 0xbe602f88d7005a 0xd4459c8ca10ff5 0x2e2c1e283cb06c2 0xb7440182f9057a))))) (q (q (q (q (w 0xb42ce827f0172 0xfcc02f88d714ba 0xb403a80df0632 0x12645d282fe84ff) (w 0x27943fd84cf14be 0x231c31b81430292 0x29742d0859d121e 0xb4216ec07100be)) (q (w 0x2ddc17cc2ff10b2 0xc8652e84cf14be 0x235c01680b90fee 0x2444113436f80be) (w 0x26c31881a510fe 0x26e2d0859d1732 0xd841a881bb0359 0x1e8c15e8b8b078a))) (q (q (w 0xb743de80b90136 0x1c0c02780e90e46 0xb42d0859d04fe 0x17c46b8a5d00ea) (w 0xb4a027c3f300e2 0x2b8c28e841909a6 0xd440dd8223018e 0x2e2c0a983c506c2)) (q (w 0x26e05c87f7057a 0x200c26985870b4d 0xf2c0898ab30ff2 0x21fc4b383c502f2) (w 0x94c3188633057a 0xaf417c41ad8ff6 0xb76269827f8b4e 0x6941bec85f0ff2)))) (q (q (q (w 0x26c3d181ad0446 0x2e43fb85a10b3a 0x2e43fb837c8137 0xd441b083c4835b) (w 0xe5615e837d9716 0x6b41e0c7a30376 0x2e404d8227034a 0xdbc0388a5d00ea)) (q (w 0xb4027803507e6 0x22f204dc05f11ae 0x6b62d0859d1296 0x6940d681df0781) (w 0x26c0a18177044e 0xfcc0388a5d0b42 0x235c01680b9009e 0xc8446b409b80be))) (q (q (w 0x9fc52e417780be 0x13c01a84f311ae 0x6b602f83f30fee 0x114053805d0bad) (w 0x403b85e30bda 0x1ac3d180018b96 0x85c10980030226 0x18c443f862502f2)) (q (w 0x3442d0859d121e 0xeb44a28075005a 0x1f4c3bd807111ae 0x6b426987f900be) (w 0x13cc0bb87fb0292 0x13c01a809b1326 0x17c52e83f30fee 0x4580e2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040737353930081128049114918552515823544688646),(6,954875282531164297),(22,1294431),(27,941365585442832528),(34,7584096351),(37,9335079442422691332250),(47,1761375),(56,778286),(57,770185909185765402),(58,1310815),(86,1139531115805270173),(105,1135011021960085660),(112,8892402629445961728170),(123,196819561537571),(126,14905419600110310195234),(138,2089335797133173826439968243073042),(139,10846928735012546469894),(144,1135039063399170237),(148,7302553858654636807934968194465862),(149,1135011021960126620),(165,1342104577880981547),(166,1342130966965354539),(179,113643749973274493660758072),(187,1058471267093561439),(191,17181565103),(205,833263249520951440),(207,131953275027600),(208,1950092726666346510),(227,114859759356126423664803893),(232,93695994050526330485137446),(249,20334764094),(268,38689094494809606832078874),(289,1414189110826229786),(294,100062001037350),(295,175930450862136),(303,196819561537603),(304,2312442308819152052944432278290450),(319,8781677120211203080334),(320,77380587606835734288760988),(323,1103514964445528253),(334,62871485144761566481203340),(343,842273747042099354),(344,71937986173608953753321614),(346,8892402629447102718157),(357,1071970524056518815),(360,8412701700842472407194),(361,71939498968770178855420046),(366,8523422703179269357710),(378,1094498968359354550),(379,9187311815254539993232),(380,636373119691654231477005271182),(381,1094498968963571890),(397,616567892894588971334980010152),(398,1085464278964977806),(407,1089973926376104090),(416,977399328853983289),(417,316946805790553202896428195902),(420,626472924476876542457144828104),(446,8929210537655118815386),(458,8929210537655454359706),(462,1026940026482163865),(466,1121521666105114777),(467,463922992180027439),(483,1058466873409683643),(495,31133455732201210855743526),(501,138553297944732),(502,3023201),(514,13651113095330943262802),(524,15705358563),(525,16242229475),(526,16242262243),(543,136355079839911),(554,1630427866859126826),(555,15680214381902067785766),(557,481937390890770458),(558,13282196222757367775272),(559,16712081643),(561,1085494518957662409),(570,1080992019110232232),(571,42540427928838137853405614699615723720),(572,1117024664621220008),(596,2271899778577775247328590166507564),(597,13429788193594314162220),(599,106390195001530327535124559),(607,1080994218401956012),(608,9298226494919463903404),(609,1135039063399170220),(633,1269855),(662,2434178864865468816033824912195636),(663,13724936101522781667380),(664,13724936103172250435636),(667,1121529913046163637),(669,1139544311555596466),(673,1117027414004367540),(674,1135041812513849524),(675,1135043461982617780),(678,114852675792889121291837497),(705,1616856045618741298),(721,237503102304318),(739,1751936541212688390),(740,8781686124661679145102),(742,1787965338231652358),(743,247605539200129040543652315170),(744,1823994135250616326),(745,1625835751646314502),(746,37783396483988588099018777),(748,833265998635532440),(749,633900564749477809754446954696),(750,15828247737940170227804),(751,3547451),(755,14499591230488700059682),(756,3547417),(759,3350811),(760,3383583),(764,3514655),(765,3547423),(766,14647165183078376472610),(767,1071983718195601507),(768,1058470170803388525),(770,1071970522513096870),(772,14942313105852063088706),(778,1914063929647382542),(780,3547439),(783,4722789855323237048370),(785,3547447),(786,3383611),(787,4722789855323438268442),(790,14020102025499160502364),(791,16040878255),(797,4722875446807511941176),(798,136355885326525),(799,247613398103517356855681761286),(800,129204361674911),(802,15052993570294320398402),(806,563003285842886718),(808,3023183),(810,2353044269854780335416785989156878),(811,3481935),(812,3514703),(814,3514715),(815,3383639),(817,12655042948649678766168),(818,2332744531810993868252225357930575),(819,3514711),(821,2596457949340031954778941471473743),(822,2842911),(823,3039579),(824,264948790558054204299589271594),(825,17181843691),(827,4612122917624391122975),(832,1589841044790116432),(833,36573806509521463931437135),(835,3023207),(837,2941263),(838,826976288808761382545797021775),(842,1878064824006230098),(843,2974017),(846,264948790558054204299589312554),(850,309521584070648513799190675530),(851,13466573562360965169186),(852,12483764403),(856,13614273640482575417424),(857,38689795678274732618809406),(861,3039535),(862,3039595),(869,3121529),(870,13909421545661928276056),(871,3449191),(874,316944992291134308760995618878),(877,209465555796030),(878,1103484725191131290),(883,77380144857958016494444720),(884,8006463442074871758910),(885,228707009282110),(886,230906032537662),(887,233105055793214),(888,2596433186609757704566984049025086),(889,24898437182),(925,141299459285046),(939,8965923859824256737326),(1065,12322934001327489499206),(1066,125359158403281),(1067,1071970524324806737),(1069,3383655),(1070,576512433510932506),(1071,3800457151388693422122),(1072,1117019159009239136),(1073,1117019161626460249),(1075,4722789871266558337055),(1076,1117024659184681049),(1077,157236270161951),(1078,86447346669393529881428065),(1080,3547457),(1081,194072392745016),(1082,576512433108279310),(1083,3449209),(1084,38690090848697359949873208),(1085,1094503917638443206),(1086,316950433453550337364429570077),(1087,3383599),(1088,12215238719),(1089,111225898279994892219064399),(1090,299615645461932319830211756057),(1091,316949224343182218854134317112),(1092,4612208498113818263615),(1093,13872496542763753201752),(1094,10589007612394208985168),(1095,235304079048766),(1096,190773858123838),(1097,576512433510932494),(1098,70375052664846),(1099,227057741840443),(1100,227057741840446),(1101,38690090808160015501213752),(1102,13688060629973029552153),(1103,1139536064882999453),(1104,194072393007166),(1105,4722803383716452892734),(1106,316949224232528772709898043417),(1108,8855473062466563088465),(1109,38690090862203211029659704),(1110,3481959),(1111,316949224343254281396377288766),(1113,71939498959765728715653262),(1115,13208413754460270772294),(1116,1135011022027186332),(1117,4722803380417850900550),(1119,8590704702),(1120,8590704699),(1121,8781708627814261244046),(1123,576494840318345230),(1126,1094478076094898346),(1127,423364206046470158),(1128,1071971074416164935),(1129,12987016787982040104977),(1130,12483739711),(1131,14631485535),(1132,86441664500193498298048526),(1138,11142315339769518088206),(1140,102266258841646),(1141,12483674175),(1142,38690090848694061817790526),(1143,1396182408629731366),(1144,1135043461982617785),(1148,70375052918840),(1149,102266998014131),(1150,1153060609203740843),(1152,1139543212648366288),(1153,8781695141208057634991),(1154,9335137999664885547210),(1155,316950433158366406686861361232),(1156,9445854496203099275465),(1157,819742552952848430),(1158,12655042961844489355320),(1159,21475885115),(1161,38690238350587407987507259),(1162,3514721),(1163,11843386209406458495064),(1164,4722803383716721328190),(1165,13023824698389683552270),(1166,10604257310),(1167,2744623),(1168,3449143),(1169,3121473),(1170,41377110018849265485556407881297526846),(1171,3383643),(1172,2892123),(1173,2842939),(1174,3416379),(1175,12483305530),(1176,2064513),(1177,14630789210),(1178,14056842373115293614106),(1179,21475885103),(1181,1040449725382910154),(1182,6604510890821530615863),(1184,1153060608197214364),(1185,87420771762254),(1186,14362075215),(1189,3383607),(1191,576494840922431526),(1192,140754468774108),(1193,3449175),(1194,28413003779752413135888410),(1195,3468240117676453912590),(1196,176480206962750),(1198,2810191),(1200,1139536064883155144),(1201,1117010367546597430),(1202,2892119),(1203,3416445),(1204,77380440028378443594170535),(1205,136345884762167),(1206,136351656443961),(1207,963869287847886934),(1209,140754468774076),(1210,1135006073687965820),(1211,27918336062),(1212,7637740267720612986910),(1213,71938023085116998112633005),(1214,120960977592474),(1215,100066161844254),(1216,96218006151322),(1217,9445872513350522044600),(1219,16309330098),(1221,12617998514),(1222,2892079),(1223,4722803383716721393726),(1224,28723642430),(1225,117660227199034),(1227,87420771614766),(1228,8781713157803979792559),(1229,12214599743),(1230,6752314558881529806872),(1232,1139547611231699122),(1233,576494840318312462),(1234,3383631),(1235,13023824698389683585038),(1236,3416411),(1237,28413151371728748513148998),(1238,9445872513350522175704),(1239,2744607),(1240,16644055165),(1241,16644964481),(1242,2031745),(1243,14362353750),(1244,2170465435547780508135207559380998),(1245,1657439570428305512),(1246,927837191353917486),(1248,1044962120432017583),(1249,8781690611216728539278),(1250,7896143326083057901743),(1251,8929260079443331440723),(1252,8965941876971545247774),(1253,11678236735),(1257,8929278060856559296542),(1258,1053905541636317280),(1261,981870487116439579),(1262,16309330130),(1263,1071959527463968910),(1264,113812004274351),(1265,140754200338616),(1266,3481969),(1267,9150548926544216793134),(1268,1135026963334561885),(1269,1071985917487980717),(1270,1135039063399211180),(1271,3383659),(1272,990912328102273183),(1274,3449203),(1275,792727553399988360),(1277,3383667),(1280,3121515),(1281,3039601),(1283,102816753819802),(1285,4722929496601049923646),(1287,436900847076180030),(1288,9298275992726473170974),(1290,86441664446150300890513425),(1291,3416435),(1292,1697920838911410226),(1295,1616856045618741330),(1296,3121521),(1302,38690238458685343916343325),(1304,136349642858551),(1305,9150422825756194070571),(1310,990912328639144095),(1314,1085492868750647503),(1316,1117005962520502327),(1317,13208332681418425950255),(1324,130857656139931),(1325,130857656139919),(1326,14362984543),(1327,129206979223647),(1329,316949224232528776009641082936),(1330,13577380161131920498705),(1333,9335137999664885547178),(1336,9445872510601608913116),(1339,1360165706708410410),(1340,28455206974),(1341,24764219454),(1343,9335079442422691348680),(1345,8154447284909110681770),(1348,3481963),(1350,1153060608667254965),(1351,1071960626908471438),(1352,1071952929991499918),(1353,3416427),(1354,134706416500947),(1357,35063092006408789468790858),(1361,9335079442422154461338),(1363,93695551328666912121307183),(1368,247615211787421711076870914114),(1369,14020102025498623565916),(1370,1094495120404332698),(1371,13577380167729594327120),(1373,936862535503962271),(1375,134704738697353),(1376,1116994424494465176),(1378,113643749955257344492765209),(1379,1153058409375531125),(1380,58657378227427374000817078859119427664),(1381,1153058408301527145),(1382,932356186829086879),(1383,1562819447831232604),(1384,1508776251497480272),(1387,87971601793169),(1388,134156726853683),(1389,1094477526070542490),(1391,1153060608667230421),(1392,4722789855323438333978),(1393,1103503417425625244),(1396,119311374598343),(1397,133605831188693),(1399,9445854496201354322089),(1400,1153058410180837545),(1401,8154384215269987958920),(1403,1094498968359362743),(1404,133056142303399),(1405,247615514129579597174357114886),(1406,1966209),(1407,316950433453550339013697060920),(1408,316941063208429076372567580701),(1409,133605831123122),(1411,9445872510600199250093),(1412,14765744338),(1414,2596457948433337590067969590444111),(1415,13356005721448725102666),(1416,1441222257623416857),(1417,856686849419560108616812060701),(1419,134702725243050),(1420,1288081174434144285),(1421,141295566651488),(1422,515043509127709532471063355532),(1423,12765709902292852490266),(1424,932341341543014542),(1425,130855844044955),(1426,316941969976585272188461531210),(1427,38689205305894383349112858),(1428,1157539467336695983),(1429,287236849347507371761057022026),(1430,17247748158),(1431,1099011914909311159),(1432,111225898279994892151955529),(1433,133604756594739),(1434,38689205292379186219532358),(1435,1058448728716075162),(1436,1094503914618151066),(1437,8892402627248079167657),(1438,106390195037559124554121241),(1439,8154037394664548139070),(1440,1855553423610380396),(1441,14056995498251604688984),(1442,38690238350587407786033181),(1443,57128644842754463595454510),(1444,38690238436163497690366014),(1445,279802861550175750018283290641),(1446,16980517102),(1447,38690238400128653357416477),(1449,2535581007247940333295042699133007),(1450,8486475169637500305608),(1451,8486470663288825380953),(1452,106390195001530327535157327),(1453,13577380161132188934223),(1454,8486331036855090659496),(1455,130857723322594),(1456,623996742240588306150480822446),(1458,12802616901239355179088),(1459,38689205319407381657608274),(1460,77380440005868694613459113),(1461,9187550532427431993513),(1462,316950433269073898775002185808),(1463,71939646596776410226475208),(1464,1121530463808970968),(1465,1139547611231781084),(1466,15200693630821596889168),(1468,8855486620552901755047),(1469,104575551798932479471476767),(1470,74961333870937287085834423),(1471,232756606401022289577106423822),(1472,896342341883292443312474710090),(1473,76171477315282266889027794),(1474,316949224343213745701196070992),(1475,316941969976585265590451822609),(1477,120410617757883),(1478,5192910949640801730603416551030984),(1479,118209178230847),(1480,14429831231),(1482,1139543212715376828),(1483,9187564047075276284112),(1484,1441222253663936537),(1485,8389378110),(1486,17181761743),(1487,17181843687),(1488,130855844044998),(1489,846779546229530781),(1491,14056842373115293548570),(1492,9187573055923462799573),(1493,2596413376848972257368425701302301),(1494,133597307232307),(1495,134156726722611),(1496,623997044324487282064988283088),(1497,1878060425422848074),(1498,828762948696940713),(1499,120960977158227),(1500,1508769654561849426),(1502,17780534069267299817583672046115242063),(1504,819750798283751480),(1505,25569525816),(1506,9445872497405590134972),(1508,102266259374174),(1511,633901773859746849622091989192),(1512,120960976576587),(1513,940911810296795772581045051484),(1514,13208337187768711700559),(1515,104576695506072249255043098),(1516,9445872511151029059765),(1517,810743601982406702),(1518,38689795628729639025369150),(1519,184176788095032),(1521,118761685827667),(1522,68625776815219043325679982822327705674),(1523,8929206035155875692742),(1524,14942785992609566883906),(1525,8966203116541158547657),(1526,9445818464107209760967),(1527,9445818464107209760944),(1528,4192714342501109059612010883309064809450373186),(1529,38689795628729638756933694),(1530,1139544311555875029),(1531,134156727894099),(1532,1630361895557636173),(1534,1040450275608510665),(1535,38690238436157450376413272),(1536,38690090776634818378055705),(1537,129207382007962),(1538,1117027414004367539),(1539,1071983720075436198),(1540,1094505567174353127),(1541,1089973926376063130),(1542,9335137998014275797193),(1543,316941969976585266139402330138),(1544,77380587593334282329465036),(1545,1396214294936748087),(1546,103366643761309),(1547,129205234262173),(1548,14020102025498824941675),(1549,846785747288966696202599587919),(1550,940931148645387678607005655102),(1551,8929206035155875668169),(1552,8929264583050610270409),(1553,120960977158219),(1554,1089992070801309908),(1555,13577380161131920351249),(1556,1094477526137757862),(1557,9445872510601608790221),(1558,16712081639),(1559,17181794535),(1560,1121521666105204940),(1561,71939646596776410427867342),(1562,76171514204273961640591561),(1563,77380587579823482910359725),(1564,1139547610493149365),(1565,1139547609687875765),(1566,8929070911221921120426),(1567,133056947904739),(1569,9445854495651665469621),(1571,9445854489604351516841),(1572,9445854489054595702953),(1573,9445854489604351467689),(1574,9335174030111171870889),(1576,316941969976585272188461465626),(1577,77380144830929271703052433),(1578,76473745663674071132086487),(1579,626472924476854018960980017339),(1581,1094478076094898330),(1582,911162559152462534475478999119),(1583,1121529911972421813),(1584,9445872510601608528045),(1585,626472924476876542457211945160),(1586,9003105606939157643476),(1587,73450729886136926427529384),(1588,1080992019110232241),(1590,633901773859764865120717177045),(1593,38689795678270884328177681),(1594,1071971074416656555),(1596,977334451762331710),(1597,316950433453550340663367401560),(1598,15237433991633413226566),(1599,995415378108162204),(1600,1157554310810820750),(1602,13761721485134651785282),(1603,134156727894067),(1604,3039575),(1605,9445854489054595588249),(1606,1080994218402029740),(1607,38689795660256485818695697),(1608,12618090912057635045463),(1609,103367400751576146292432966),(1610,1562783159517790234),(1611,9150368735829206351897),(1613,77380587629364179128525016),(1614,2974031),(1615,7584071742),(1617,6510329918),(1618,77380587629363629439811801),(1619,95663820357678),(1620,1135041812513890484),(1621,633901471628318969761451409588),(1622,38690238436157450376380445),(1623,13023964332520536506431),(1624,104575551798932480008347677),(1625,7895990143215137570841),(1626,113648177448561211071070304),(1627,9335137999664952508592),(1628,986403780672577695),(1629,636374026755025878766524383374),(1630,4722803383716721393711),(1631,38689795628729638756794385),(1632,103366643802266),(1633,3579091738698310991901),(1634,9150404803109803728950),(1635,175930451370009),(1636,851283146058317978),(1637,175934075682944),(1638,237511759347774),(1639,1116992766971658265),(1640,13577380161132188786705),(1641,238052858339353),(1642,129205167079578),(1643,102816485294234),(1644,819754099772031030),(1645,133605831155925),(1646,1139513521471725722),(1648,8781587041620982096031),(1649,119861331804371),(1650,38689205292378636128141329),(1651,235301998673951),(1652,70427603630808318149271692),(1653,940873120095347690419899826265),(1654,8781690607368437842089),(1655,77380144857966262831521965),(1656,10551947471814895312910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908857,get4 s1908857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297401680b705f1 0x169440c805f11ae 0x5246118488809f 0xa0c40e8961016e) (w 0x11242268413082e 0x134c40c8071005a 0x17602f88d714ba 0x2a8a04dc5a103b9)) (q (w 0x169c40e85c514be 0x1c402f88d70292 0x29e022881909b6 0x29c0bd803504fd) (w 0x4342268283016e 0x206c22884d30136 0x29742d088790aae 0x17c40c807111ae))) (q (q (w 0x21dc318894b10fe 0x208c2ce890f0c6a 0x26e022802d12d6 0x138c29782cf1909) (w 0x1742288cb509be 0x20842d385c50aea 0x4340d781a709a6 0xe9c12681db1036)) (q (w 0x25ac04d8389071e 0x1c452e85a11046 0x1fd440b87d709b6 0x18c44f7894b00be) (w 0x18dc4f2863510ee 0x167402287a7121e 0x13c0a18a7680bb 0x128440e8a5f0932)))) (q (q (q (w 0x1c402f85a1093e 0x744296404f808a 0x117407c81ed021e 0xb3414a86090d26) (w 0x15e427084df06ba 0x1684216804f0afa 0x21fc40b87d700e2 0x18cc4b386311296)) (q (w 0x1674487863713ca 0x5da027c0451636 0x52401a881d016e 0xb42d0817902fa) (w 0x2064038805f11ae 0x114487863110fe 0x13c2d3409b8b3a 0x26c089881b09a6))) (q (q (w 0x114038805f14ba 0x1143d3805d0a92 0xc0358000809f 0x5ec1098179042e) (w 0xeb44a280d10b42 0x1f5c038805f11ae 0x21fc016804f0efe 0x11448786310c4a)) (q (w 0xbfa000c59d00ea 0x127c270830501be 0x20742678a5f0932 0x279400081430292) (w 0x1d42ce890f0c6e 0x114038805f14ba 0x1b2c2bc4001805a 0x2e44be8a5c809f))))) (q (q (q (q (w 0x235c0008993005a 0x50c157405d80be 0xd4204dc10d02f2 0x6ec15e8b8b06c2) (w 0x7cc04d40a783d2 0x2e452e805d014e 0x17c000899311ae 0x1762d0802d00e2)) (q (w 0x18f404dc4190a39 0xd8410284d306a2 0x2e2c08582d3078a 0x231c01a8177057a) (w 0x89c0e7814302ca 0x167402e81e30446 0x20640388a5d0b42 0x264c01680b9008a))) (q (q (w 0x17602f88d70002 0x17c4a289430059 0x2b8c04d40a7808a 0xd8407284d306a2) (w 0x2e2c04182d3078a 0x2e41138165057a 0xb840b680328137 0x9c1e280e501d2)) (q (w 0x26c10d82bd0106 0x5dc02e8a5d00ea 0x2e405380451032 0x235c01680011326) (w 0xb7440d409b80be 0x8940d2814310be 0x1e9c053809b0446 0x44c980b900ba)))) (q (q (q (w 0x297401680451032 0x6038805f11ae 0x17c3fe83f3103d 0x9fc46b40018002) (w 0x17c52e80010992 0x250a022c3f31032 0xfcc0168045128a 0x38417f404580be)) (q (w 0x297400084c914be 0x116c038405d80be 0x235c05c8993012a 0x172038c02d00be) (w 0x264c038881d00e6 0x11404a80dd0172 0xb42d0859d07e6 0x11602f88d700ea))) (q (q (w 0xaf43fb805505a5 0x235c00084f30992 0x17c022802d14ba 0xf645e2804a8003) (w 0x1184224402d84ca 0x17618f828c808b 0x15a202fc29b0519 0xa64146407188a2)) (q (w 0x1d605480e280e7 0x2cba04dc4150a1d 0x11b428040a78a66 0x126c10d81bc81bb) (w 0x16442c982d50396 0x86c24d40e18966 0x3e62c885930772 0x169a087c58f1505)))))) (q (q (q (q (q (w 0x8741e24177891a 0x43e0878595034f 0x5dc087848f0b4d 0x31942b588fb01f2) (w 0x3841378c310546 0x16fc299851d0a36 0x3e462b410f99b6 0x43c0848429037a)) (q (w 0x147428d80e119b6 0x164a070c5bf0a66 0x109c08584b5045e 0x2bc42b488fb0392) (w 0x147407085bf0ada 0xb5c24e40e18a66 0x10c37c40f9892e 0xec380410f807e))) (q (q (w 0x329a087c10f0ebe 0xc3c3804177937a 0x6f60218892835b 0x7464258b450e99) (w 0x12ba0edcaa7194d 0x4d42b541dd8b72 0x1314258849683bf 0x16c42dd884a83db)) (q (w 0x9362de88f883e7 0x89213fc5b91105 0x48607c84970242 0xaac24f8ad110a5) (w 0xc3c2dc849d092e 0xf445b283b48507 0x42a146c5a10b3e 0x2e411342958f8a)))) (q (q (q (w 0x60c26a812485a7 0x6c0c34125830e 0xb7605a822485af 0x53c17cc2d70449) (w 0x25fa18fc7690216 0x7940c243218482 0xe261b0835286df 0x1da4085438f8776)) (q (w 0xeee32882ec874f 0x165c2c9836b0a85 0x1d6c0b4897a8783 0x2e9c55943ef874e) (w 0xfce2d0859f055a 0xe9c0a783ef06dd 0x28642a9436f8eb6 0x1dc44e98a1107df))) (q (q (w 0x1dcc2cf81a50376 0x167c02785528823 0x284428e8770809f 0x1284208804f0a4a) (w 0x1dcc229876d0eea 0x8bc0f18220809f 0x18bc3b5876f009e 0xdbc26884d50996)) (q (w 0x7ac3ad83a7029e 0x81c0ff89cb0476 0xb5a0ffc3210406 0x23c21b7c4cb031e) (w 0x7fa208c51d1606 0x132c0c241ff8482 0xab4188828c88b3 0x63c0a88458851b))))) (q (q (q (q (w 0x116e366855482a3 0x195222ecc070511 0x125c24c84130556 0x73c110446b8b42) (w 0x4d4097818488fb 0x123e1178c3c891b 0x892251c27718f9 0x1e2a257c14f151e)) (q (w 0x12c61e583d1078a 0x1dc045890b01c5 0x13ce11e823f03fe 0x60a23ec1c908f9) (w 0x1e72294c135025e 0x8f411d81ff016a 0xc643f544f389e6 0xf443a9452f8622))) (q (q (w 0xa343df4541879e 0x1f243dd86ff0e7a 0xa3604a80b5016e 0x13ca2bfc4d10939) (w 0x103a0ffc1ff00ee 0x16842cf88d3035a 0x13ce317851c835b 0x1c5a2cec59f164d)) (q (w 0x1c922e5c7510732 0x22122ebc8130732 0x1e343ca85e18632 0x1e6438d86fb0f22) (w 0x17964d282ec8bc7 0xbaa2f6c4ad0a05 0x1f446a4603855a 0x186e11e86fc8c1f)))) (q (q (q (w 0x1cea30ec23d0f5d 0x18de2d38629847a 0x242a321c1570c1d 0x832323c175047a) (w 0x190c323852908fa 0x183e03e81ff0c1e 0x2f6a321c23d0f49 0x2e41124649847e)) (q (w 0x193e266844c8c97 0x88a307c60f171d 0x205232aca07037e 0x15062a0874307ae) (w 0x1a2638a85270e21 0x116e2d0859f08b5 0x2d4071801d0449 0x131426384188d27))) (q (q (w 0x6fe0df82268d33 0x3242356c5330b25 0x58c11246638cc6 0x16842cf8b668d5f) (w 0x12fe16f84be8d73 0x191e440864701c5 0x3362363c23d0f59 0xce435c46cb847a)) (q (w 0x1b4e26888c28d9b 0x1eda323c0b50c8d 0x8f43d946d7847a 0x1c5e24f89988dfb) (w 0x1db23a9c54113d1 0x12843b647178e2e 0x164c25f85948ef7 0x191e3238320897f))))))) (q (q (q (q (q (q (w 0xa400a82390449 0x1240c1813100c2 0xa60c880ff0202 0x16b455b871709c1) (w 0x64c0c783a689c3 0xb644b083e88e2f 0xc7a3bfc36b113e 0x5ac26880ff020a)) (q (w 0x5a416b47ab82de 0x214611087d3844e 0xa8c5bc48598376 0x15c242fc56b0ada) (w 0x15141b3826516f2 0x16b426f486590be 0x21e62d28b5e90df 0xcae19582630659))) (q (q (w 0x1dd2196c2690651 0x622441c22f1566 0x4d4097848d003a 0x22c622984de914f) (w 0x22d62568bd914e1 0x1dfe2c9877f0b2d 0x22f623084c70a05 0x164a461c4c5186d)) (q (w 0x263a462c53f0456 0x232600085bd047a 0x932465c1350a11 0x44ac424d83de) (w 0x236e2de88d784a6 0x272c46ec4cb0b4d 0x236e3b285c111b6 0x15aa46fc3850ec1)))) (q (q (q (w 0x238629f859b039e 0xed2471c9d30ed5 0xc9c13748e7855a 0x23ce05983c291e3) (w 0x10ca345c68b0865 0x128435948f5943e 0x52424246b38b5a 0x23fe1e7876291ef)) (q (w 0x242e151829910f5 0x5f2488c4690891 0x170c0904939923e 0xe2c2b88772927f) (w 0x16d44274943870e 0x26aa4a2c9b1104a 0x279c3c649478672 0x1f3c1c8871e9293))) (q (q (w 0xe2c1c887269297 0x1ccc1c68822929b 0xe643914733929a 0x13f418e494d8fea) (w 0x1a3218ec2a108ea 0x10542d083391772 0x1ccc4a6880092b7 0x1c841c687de8e67)) (q (w 0xe1414d8b54929b 0x20741c6872c8537 0x1cc41c6882092bf 0x25c600e818492d7) (w 0x1d7c3b683f30edd 0x25f626b84d10996 0x169a4bfc1c103d1 0x1974658498589a2))))) (q (q (q (q (w 0x1ec3b049898662 0x25c64b881889327 0x144a489c5af1225 0x265619c8c911912) (w 0xc7602f831d0601 0x2c8c01084ff030d 0x267e11d8a0e89ff 0x22ea4d8c05313bd)) (q (w 0x8f43d049bd84ee 0x109c1d48568937f 0x2736133842b04da 0x1e8a4dfc4d7137d) (w 0x13542d347a3847a 0xf2c1e18752939f 0x7a403b89c893a3 0x272403b87709393))) (q (q (w 0x2c5a4cec1e9133a 0xdfc67149c982b2 0xa1e1b5828693af 0xad2260c4290981) (w 0x13444cc42b5898a 0x27662638b969333 0x1ab2462c5bf1189 0x16c448746ad8b7e)) (q (w 0x27ce1928c5293d3 0x2ada4fcc3fd16f5 0x13145a649fd8b5a 0x18b62d5862c93ff) (w 0x3242502c5ad1565 0x13546764a0987f2 0x17b626285ec941b 0x2c4a470c5bf11c1)))) (q (q (q (w 0xfec3464a1387f6 0x28562018a148d1b 0x236250cc29f183d 0xfec60d43fd87fa) (w 0x286e1338c3491b3 0x339a200c40101b1 0x16e45ac4a1d87ee 0x288e2de8250943f)) (q (w 0x21f2512c9dd1705 0x974130487d8b56 0x289e1368c6c84c3 0x14b2514c5bf179d) (w 0x16e462e452d8846 0x1bc61fd86f09457 0x2e62517c23b1985 0x9b40164a35847a))) (q (q (w 0x217e4f1885e805b 0x22ba489c3f11225 0x16ac57f48af8b66 0x1a761fd869c946f) (w 0x28b251cc5ad16d9 0x16e41a14a2d8b56 0x28ee2018b4a8687 0x300251fc3f516a5)) (q (w 0x16e46394a418b6a 0x26ae1fc89aa9487 0x231a0e3c5b1038d 0x3c408a48c7847e) (w 0x241e2d68906822b 0x178a452c5b71149 0x16d45c245e38002 0x93611e824c948f)))))) (q (q (q (q (q (w 0xc72526c3ff1779 0x16b4564431d89ae 0x7761fa81dc949f 0x2492528c5b71621) (w 0x17042f64925898e 0x22d62e088b48bdb 0xff2529c5b91661 0xfe46494245848a)) (q (w 0x1006124840087fb 0x289a50fc3f5143d 0x17046084a278b7e 0x28be1f88a2e94ab) (w 0xd0a51ac5bb1469 0xfec36a434387ea 0x295e2668c088dab 0x251a52ec5b11181))) (q (q (w 0x132427f494787f2 0x19961ff866489ff 0x249218ecb210639 0x151c28e49258b7a) (w 0x90445f45479606 0x270e26a89c294bf 0x1e1a530c3390b39 0x132437d878d0622)) (q (w 0x167c5a74a678996 0xc4438a4a698b42 0xc4439f4a6d8fe2 0x1745664a6f8dee) (w 0x10a45af405d9576 0x1fc413b883e94e3 0x29d61f9876c94e7 0x29de2d0859f1959)))) (q (q (q (w 0x217a53ec9671409 0x942e4485f823e 0x112460384789503 0x114c486837888f3) (w 0x24362d0859f04ee 0xc3c4dec59f1379 0x20fc229884e9507 0x45e3038116950b)) (q (w 0x3142303c4430a39 0xc4c3f14a8787a2 0x27043b54a8b8e0e 0x130a54bc27104ee) (w 0x213207cc49701f2 0x42a54cc83b08a6 0x11742274a9d9062 0x2a7e15f85c888bb))) (q (q (w 0x20844028a090fe9 0x1ffc29388029543 0x2a9615684889547 0x2a1a553c3111379) (w 0x116a543c5a10b3e 0xa9c008445b8732 0x62421f8300854f 0x2aa64c98718887f)) (q (w 0x1062555c1bb0821 0x6ec6148547023a 0x319c0968c28955b 0x60c0f08220955f) (w 0x42a55bc01b1567 0x6d40854ab9884a 0x2b0e1b18544957b 0x2b264258527108d))))) (q (q (q (q (w 0x114c2878a0309bd 0x1e92501c59f082a 0x11aa124c7630492 0x1be43b8875f0626) (w 0x2b4e4e7841888d7 0x2f5256ac0230449 0x2b763b0876b13a6 0x19ea572c34b0a35)) (q (w 0x167c2064a7d94fa 0x2c8c1134ae78b42 0x135c4bc815703ce 0xc14187875f1396) (w 0x1d6c1908a7d15ce 0x25a457c4a7d8476 0x6c4f68c8105fa 0x7a4110822713d6))) (q (q (w 0x57415f849d0932 0x25e44e54969899e 0xe2c3b9896903ce 0xe1c2ba807b0ec2) (w 0x8ec3ad81ff0642 0x47c20d849692d3 0x106a4f6c9cb0f56 0x6ec55e80f9023a)) (q (w 0x6ec3b4857513da 0x8ec3ad815d0642 0x27b426889ca93db 0xdea4f6c4db0eda) (w 0x1dac36082770cce 0x1d8c19c8c2f0a22 0x151454a836b078e 0x1d6c2d0856d0a4a)))) (q (q (q (w 0x1d843b8875f0476 0x19fc4f284e0878f 0x272c0c5840d003e 0xe2c3b983c70b4a) (w 0x27b403d876102ba 0x167c0d281bb036a 0xc841c385750b42 0xc3c11d875b03fe)) (q (w 0x29f43b689690ebe 0xf1e3b2871909b6 0x47c13189c90635 0x272c26182390232) (w 0x15d42d2849913d6 0x319c432431b8642 0x30bc09981d509a2 0xc6c4a1856d0b4e))) (q (q (w 0x1dcc11082270046 0x1ec3b0838b02ba 0x15d41c383c703d2 0x2fc0ff87690642) (w 0x1c6453e876d09b6 0x4ce11d875b0eca 0xcc419c851f0ee1 0xf1c2928a76878f)) (q (w 0x1c6403d87610d72 0x89c05d87630642 0x1d6c53e876d02ba 0xb045c548658476) (w 0x282435c87630662 0x19e432f807b0ec2 0x21940dd87710816 0x167c53e876d0266)))))))) (q (q (q (q (q (q (q (w 0x8ec3ad83210b42 0x2b72099c7190eca 0x7c22883a31332 0x140c2b6811f0ebe) (w 0x284422c89e1030e 0x6ec0da87710e2e 0x272c0ab84cb03fe 0xc84292823b0eb6)) (q (w 0x2ec3b148658aea 0x1ae411383c712d3 0x216c432807b0ec2 0x29dc33c849f0a4a) (w 0x16842cf840b14d2 0x1d6c4e581570642 0x27143af43c78476 0x10dc2068277060a))) (q (q (w 0x1b64371885b122a 0x11b42b685250af6 0x250c3b5877308a2 0x1d84086811f0716) (w 0x16842cf807b03d2 0xc841c389cb03fe 0x21960f38458886f 0x10dc0da89438e2e)) (q (w 0x1d6c1908157078e 0xf1e4e587650476 0x89c20c80231331 0x26740dd851d023e) (w 0x127c2928a110ee2 0x55c2ba8a6914ee 0x1d6c190871903fe 0xe2c4c9499d8476)))) (q (q (q (w 0xf1c2e18773133a 0xc84099876f1396 0x287a099c7190eca 0x2a5c18783c79236) (w 0x4e401a87610ede 0x62c03d875f0e2e 0x2af408c8979030a 0x89c11281b5045a)) (q (w 0x2bc3b485a10b4a 0x246e11d875b02ae 0x19ec3b9896717a5 0x1d7c3b08a1f0716) (w 0x8ec2cf897900f6 0xabc190838703fe 0x1d6c0ab80af0ede 0x264e190891b0476))) (q (q (w 0x267655e822d0449 0x6d438b84590232 0x2bc3b48993086e 0x246c11d875b02ae) (w 0x28844fe44378642 0x6540c3491b940a 0x1d924e2c4cb1327 0x4cc39b8719086e)) (q (w 0x270c20d44379396 0x134409089c9803e 0x127c3b689991672 0x1be418c8a43120e) (w 0x1d9419085750b42 0x8ec3ad89cb02ae 0x267411341218ede 0x2bc3b48029133b))))) (q (q (q (q (w 0x6d410f402982ae 0x4644ce49e18452 0x1da4090871708b2 0x2bc4e5815713c2) (w 0x486190823b0eb6 0x272c09080eb0051 0x1d6c1908575086e 0x4cc39b87190476)) (q (w 0x126461f849a8053 0x4ce657840a8243 0x272c11d81570eb5 0x18bc027876a886f) (w 0x123409a8a0d040a 0x8ec3ad83210aea 0x21410749ed83d6 0x83e11d875b08fa))) (q (q (w 0x287c5278387120d 0x15c2d2875f061e 0x11f42508ab3063e 0xc7e11d875b0642) (w 0xc6420683ed13f9 0x16842cf818d0df2 0xc7c5e18882920f 0x11f41d3820f120e)) (q (w 0x7ac11d875b0b3e 0x1d943b6843713da 0x287a107c9cb0052 0x15c3af830f134e) (w 0x216420d89c3006a 0x1eac4cc84970556 0x134423e848d074e 0xc842d0820f02b2)))) (q (q (q (w 0x272c3b2823b0eb6 0x125c42c89c8841f 0x1d6c0ac87ab1332 0x171218fc4d10476) (w 0x147c1bf85a70636 0x204114841b0046 0x7a41108227023e 0x1da41d38abd162e)) (q (w 0xc7c07c8029010a 0x8ec3ad81590642 0xa62ba89cb09a2 0x1d7c1388319078d) (w 0xd402b844d0df2 0x62c20d81390322 0xa408c8c29030a 0x564268831f01f2))) (q (q (w 0x1d6c19085750b42 0x136c4e587650476 0x2e2c3b14029841e 0x120c1bf82ab055a) (w 0x1d6c42d89ef15ba 0x7a2042c47b0476 0x1da41d38abd0402 0x113c4cc841c841f)) (q (w 0xbbc17682710556 0x6140c5816b006a 0xc6e2d084d5029e 0x1c5a1bfc30f0ec9) (w 0x1184283856b0402 0x13541bf876f0b86 0xc6a1bfc3051396 0x167c1bf8c270ca2)))))) (q (q (q (q (q (w 0x5a4466818d0df2 0x53c08f84d5030a 0x181218dc23b0eb6 0x8921bfc14f09ae) (w 0xf1e0a7818b0036 0x1d7a283c7171395 0x8ec3ad831b06fe 0x16940f1856c8637)) (q (w 0x53c0b48221078e 0x89a1bfc23b0eb6 0x15b40f186058036 0xdfc0c281830b4a) (w 0x53c18d84750546 0x8ec3ad84511396 0x1d6a18dc0ff0ede 0x1d921bfc23b0c0a))) (q (q (w 0x78c190460591a6 0x245420487648ca3 0x15c428783870d82 0x164c3b983cb0a4a) (w 0x1dd422884530b2e 0x16842cf89fd09c6 0x138e3b684150ede 0x164c508831b0ad5)) (q (w 0x1aac4fd850f0a4a 0x1054189865109c6 0x1db43b5875f034a 0x134426a84d70442) (w 0x141c3b7816b0b4a 0x1dc40c686f9020a 0x5a40a78321119a 0x21ba271c23b0eb6)))) (q (q (q (w 0x114c24289ef0d56 0x1dcc3b684a113a6 0x1d6c102820e8ca3 0x167c1f747ab8476) (w 0x16842cf8b3c87df 0x1eac208865090b3 0x50c0a78181157a 0x15d411d875b0ed2)) (q (w 0x132c3b7862f09a2 0x10464e584d50ed6 0x105424289ef1681 0x1eae5e185788ca3) (w 0x1d8a441c37f0305 0x1b6449380bb17ae 0x25419885790e6e 0x233456d8af7045a))) (q (q (w 0x8ec3ad85a10b3e 0x13443b684a10c5e 0x1eaa2bcc4cb0ede 0x1dbc25081eb0b3e) (w 0x272c268876d0996 0x138e2718ab68f57 0x1d6c110822503c2 0x1d92469c9cb0476)) (q (w 0xc6c2b4838714d2 0x241e3b784a103c2 0x2544b483d307e5 0x8b439b8907044e) (w 0xe9c3d5852511a6 0x1d7c208847d009e 0x135c3b7876d0ed6 0x132c268862f09aa))))) (q (q (q (q (w 0x7ac11d875b0b4a 0xdfa027c5751396 0x8ec3ad89cb029e 0x5a4547818503c2) (w 0x1d6c0e783a7029e 0xdfe02789cb0476 0x272c11d897b0eb5 0x882027c37f009e)) (q (w 0x8ec3ad83f382ae 0xe4450444119396 0x13c55e84108f57 0x8ec3ad876906fe) (w 0x1da41e38abc809f 0xdfe11d875b1396 0x73c1e3c22f074d 0x894271837e8823))) (q (q (w 0x1da40f08abd029e 0x13c3ba84111396 0x10441f9823b0eb6 0x1d6c4e5804f0eea) (w 0x78c441404f8476 0x13c4e58135025e 0x8ec3ad89cb02ae 0xf046468542809f)) (q (w 0x13c190412f897e 0x14f41b2856c809f 0xdcc46f41e18b7e 0x10cc1d9840b04e2) (w 0x1b04456865d122a 0x167c4e9850f0d7e 0x272a1b9c7710b42 0x1daa1bfc3211386)))) (q (q (q (w 0x15c4228837f06e6 0x13c0d28321119a 0x143a1b9c23b0eb6 0x1d7c4fd893b11c6) (w 0xce415686790ec2 0xe1c2ce8a870816 0x1494090876d06e6 0xb7c16c801b0b26)) (q (w 0x9bc39b8ad50ec6 0x167c3b4889f12c2 0x6943b885bf0b42 0xe3c1e580950442) (w 0x8ec3ad8225119a 0xdce027832103c2 0xdfe11d80af0eb5 0x8941bf80bb07d1))) (q (q (w 0x13c0f0823b0eb6 0x272a0f0c37304c6 0x119c2b882991382 0x7860f0876486e7) (w 0xb5c26b827f0ebd 0x143c35f89cb13ca 0x1dbc4e98139071f 0x12f425b84b3157a)) (q (w 0xc8411d875b0ed2 0x114424f81a50ee2 0x12d44e9838e87e7 0x11cc3b78abd02d6) (w 0x1d941f9826f08da 0x13c3b4857108a2 0xc844668771044a 0x14f42928221034a))))))) (q (q (q (q (q (q (w 0x7842cb849f0b2a 0x1dac2df823b0eb6 0x29845848762871f 0x1dc41cf8761152a) (w 0x89404a8321119a 0x16fc1c381e10b2a 0xfce11d875b0e6e 0xc3c1e883d51561)) (q (w 0x294c241840f0816 0x1b044f28a89122a 0x1db44e9850f0d7e 0xb1425b84b30ede) (w 0x1d743b483f304de 0x1dc42d0859f0ece 0x14f42928221034a 0x7842cb849f0b2a))) (q (q (w 0xc84466876b0b7e 0xe1c39b823b0eb6 0x8940578765071e 0x9ba1c7c23b0eb6) (w 0xc84027876906e6 0x112c1c0828886e7 0x10742348c49023a 0x98c25e84b3157a)) (q (w 0x14f41c78b9d06e6 0x8840f085950b2e 0x1d6c1908769119a 0x273a0f0c5bf0476) (w 0xdce4e582898b7e 0x4c024832b05c5 0x6140c184d7003e 0x4e42c5858d04de)))) (q (q (q (w 0x15c42b68a2708e6 0x46446d85bf0ed2 0x8ac11783a71396 0xc8411d875b03c2) (w 0x1812195c373009e 0x309c35a838f922a 0x135c3af80490df2 0x114409c81850306)) (q (w 0x236c3b785a10b3e 0x8bc1d389cb0232 0x8ec3ad81e10456 0xf5619583870642) (w 0x274c287838f0d81 0x1244cc838f8df2 0x8ec3ad85a1003e 0xe3a1f9c3870ee2))) (q (q (w 0xfcc0c186d30322 0x1dc446d876f0b42 0x4640f481a51852 0x8ac11783a71396) (w 0xdcc3b5823b0eb6 0x162c292832b070e 0xc8402783d50ad6 0x13820f0c1e10b7e)) (q (w 0x62c00f830f0d62 0x16842cf89790ebe 0x272c3b2823b0eb6 0x15ac2d285c30ede) (w 0x30a40f481b51952 0xc84027823b0eb6 0xcae1c381e10eea 0xdce0dd81b50a89))))) (q (q (q (q (w 0xe9c46685790fa5 0xdcc29287751952 0x1d6c19081e106ce 0x4642b58b170476) (w 0x13c190832b1396 0x29a21c7c23b0eb6 0x1cdc3a980290ef6 0x1d6c11380bb015e)) (q (w 0x1d940f087750476 0xe3c0f385c30ede 0xa61c383210656 0x1aaa195c71708b1) (w 0x128418984dd010a 0x1243b689d30df2 0x4e40c2818309a2 0x11442cf876b08ea))) (q (q (w 0xc840278c290546 0x2163b7823b0eb6 0xc6c0428469074d 0x1dd44bc875f0656) (w 0x6d4014855f03c2 0x1d6c190804f03d2 0x2782042c9cb0476 0x237442f438f815e)) (q (w 0x15944e5855f009e 0xa604283210052 0x250c11d82270eb5 0x21619083a706de) (w 0x15b411d8b170eb5 0xdbe02780290b86 0x1dc44e985830869 0x2121eac1a50376)))) (q (q (q (w 0x15e42a2408586de 0x149458b8265074e 0x13542b8856d08ea 0x13c11d875b0b4a) (w 0xdbe0f087750642 0x2141b785590b4d 0xb2430443f38052 0x1b645298b0f0aee)) (q (w 0x27ec30689e51512 0x1944287814b0d7e 0xd5c481876b13a6 0x6ec1b98771083a) (w 0xfcc4288765034a 0x1d6c2cf87670eba 0xa41b781750476 0xc7c3b684a102c2))) (q (q (w 0x1dbc0f087750642 0xf543b5414b810a 0x1144086811f10a2 0x1d6c0a5856f0636) (w 0xa4042836f0476 0x52e190804f063e 0x15bc18d81e710a1 0x8ec3ad814b0a4a)) (q (w 0x2141b78321009e 0x29d43af414b8052 0xf5c26187630932 0x25405d80231646) (w 0x89c3b282630542 0x1dd4027856f08ea 0x1da455e876f03c2 0xc841d3838f0e6e)))))) (q (q (q (q (q (w 0x47c58b823b0eb6 0xdbc0a583a7041e 0xc8411d875b010a 0x11ac3bd40858052) (w 0xc4c13484c31112 0x15bc37c85250a8a 0x15c09c81910ebe 0x1dd40c58185006a)) (q (w 0x30a407f802903c2 0x7a40d2823b0eb6 0x464195876f009e 0x52e04281010642) (w 0xa6c35f88ad15b9 0x15144e983630a1e 0x1dac3af84510a4a 0x135c26885710ada))) (q (q (w 0x6940a585a509aa 0x46461481e90ee2 0x8ec3ad80850202 0xa40f08321009e) (w 0x24d431640299396 0xf1a042c5a107a6 0x2120a5c7750456 0x127c56740858672)) (q (w 0x106419889990766 0x1c620f0c51d0a3e 0x1b9403d8871198e 0x1dc4042862d0ec2) (w 0x21441d38b1703c2 0x16842cf83d312fa 0x1cdc04a80290ee6 0x2ec3b1802306fe)))) (q (q (q (w 0x46411d875b044e 0xc840f489cb023e 0x272c08c814b009e 0x13c11d875b03d2) (w 0x134452d404f8642 0xc4c1dd40858da6 0xd402486f9184e 0x173a0a5c5a10b3e)) (q (w 0x122424181f7094a 0x1aac43889ef04ae 0x64437c8c270d6e 0x1d9c3aa814b0306) (w 0x5d401487730b3e 0x8ec4bc875f024e 0xf120a5c3210232 0x9c0c8803307ba))) (q (q (w 0x1ec38c40338306 0x95c56e81fd03c3 0x1adc355887110b6 0xcc02486f9184e) (w 0x52c15582ad0ec6 0x1d7c042876d13a6 0x8ec3ad859f12f2 0x114c20d83210232)) (q (w 0xce01487730ed6 0x2664177849f15a1 0x7c20e82710626 0x1d7c48189c10df2) (w 0xd402b81390322 0xcc4e184d5141a 0x8ec3ad85a10b3e 0x464195876f0642))))) (q (q (q (q (w 0x1da4118822f157a 0x87419081b50376 0xce11d875b009e 0x127c25081210ed9) (w 0x12437c83131112 0x1dd402b875f003e 0x6ec3b880331422 0x6d4195876f0052)) (q (w 0x8ec3ad8321009e 0x1db42508a028297 0x52c4e186d30ed6 0x6943b9832b0ede) (w 0xcc5088775036a 0xc8402781bb0ee2 0x52e014823b0eb6 0x1b6431683d70ec9))) (q (q (w 0x1cdc4e9850f13f6 0x2af44ce876b063e 0x28440a58119023e 0x1dcc3b480330eea) (w 0x1dc410e81a50052 0x1d6c190804f0376 0xbe2019c9cb0476 0xcc11d875b0e2e)) (q (w 0x882027c9cb0996 0xc8411d875b036a 0x1dbc027c04f0066 0x52e014877308a6) (w 0x8ec3ad80330441 0x4bc0b583c0841f 0x3e40b58496825f 0x894011857e8543)))) (q (q (q (w 0x272c019823b0eb6 0x1c2f381168593 0x280c21a88b7094a 0x1afc0fb81fb115a) (w 0x1db44e9850f07de 0x83c0d2823f0592 0x106c0a5804f0ede 0x75c3b38755085a)) (q (w 0x23343b880290ee6 0x8ec3ad83210066 0xc8400d89c2800f 0x1dac11289cb009f) (w 0x8ec3ad8033000e 0x45e09c8478800f 0x6c09781e70305 0xb2426d81b50b4a))) (q (q (w 0x272c02782210836 0x1dc40038a11044a 0x1d6c0148321119a 0x62a003c0330476) (w 0x272c003801b03ce 0xc840198221044a 0xb5a003c23b0eb6 0x1dbc28389cb0996)) (q (w 0x88411281b5000e 0xc8411d875b0066 0xa608f81e8800f 0x2ae2003c437000d) (w 0x2ae2019c47d091a 0x88a027c201040a 0x1b74597412f8456 0x840128ab48297))))))))) (q (q (q (q (q (q (q (q (w 0x7de106856c83af 0x42a0fdc059087d 0x16fc2ca420f8e52 0xb5e2df8b070593) (w 0x1e8218dc7e50215 0x329a18fc7e70226 0x25c3a1432b91d2 0xdbe06b824506c7)) (q (w 0x105447b86bd0a1d 0x5e21ddc1af06ff 0x17d21e3c50f0d76 0x1d2a1eac50f13ea) (w 0x84c10a8149012e 0x25e1b785f3125a 0x20121f7c5330ad5 0xd8a1f9c7e3055a))) (q (q (w 0x115c31043638142 0x91c08981af03b2 0x10462628a6a83b3 0x1c7a216c5b51231) (w 0x10de00087c11482 0x1cda21fc5b51145 0x42a22bc09d0142 0x209c085446b9032)) (q (w 0x5ec48f82ec88eb 0x121e155848688f3 0x2b82246c40316fd 0x149456c44a58476) (w 0x1b3c2a988ef086a 0x14ea259c8771242 0x157459741b98372 0x55446644bd9556)))) (q (q (q (w 0x130e0a1817882ab 0x169424b84f50541 0x13762e188bc8543 0x1386498853f1369) (w 0x362271c043119d 0x18542fb44f58086 0x44b688f88a0f 0x151612080068a77)) (q (w 0x15a22a9c24b000d 0x6722acc42b084e 0x4dc0ce4565826a 0x23e2031c06700c6) (w 0x6ec28f406783e2 0x6760268992826f 0x2b022bbc27705dd 0x32541da4579820a))) (q (q (w 0x160e4f488028aff 0x1fea2cec0011131 0x16940a18481093a 0x288a240c2ab0826) (w 0x7f451145cf90e2 0xaee15d87f28bcf 0x26c2302c0011659 0x1e240ac86098542)) (q (w 0x8ec11f85450f7a 0x16943fe85c10c0a 0xbe2306c7fb0826 0x125c07c82a102de) (w 0x1e2207cc5a502b2 0x1ef426d80f9047e 0x161416e42a18476 0x15143c48159092e))))) (q (q (q (q (w 0x8ec3de82a1047e 0x16943fd860d0c0a 0x50c24342a18826 0x1694028818705fe) (w 0x88c05c834e80a3 0x16040ea854685f3 0x6ec57b8b0305f2 0x1ef42a287a3165e)) (q (w 0x1ffc30284878476 0xa8620982a1082a 0x161643880011999 0x21e20a6c14d02f1) (w 0x1aac20984df093e 0x42e187fd1132 0xaea306c5a90542 0xa0c04a87df163e))) (q (q (w 0x50c240849d127e 0x1694217843102f2 0x1e243fe88030fea 0xa842e185bf01f2) (w 0x186432e860d0826 0x42d485a3111e 0x16fc2c285830f7a 0x27a2141c7fb0542)) (q (w 0x6444b742bb8c62 0x146028842f831a 0x1fca240c3cf1409 0xd417f8481057a) (w 0x14dc028878902fa 0x1f7c38182bb0f7a 0xc1418783190862 0x186454489fd09be)))) (q (q (q (w 0x168c37786ab0db2 0x104c2d285a91132 0x200c25087f50002 0xa842e187fd0b7e) (w 0x14614184150ffe 0xbe408c816912dd 0x12f429a81e91362 0x14dc59781bb15ee)) (q (w 0x3e43fd84150ffe 0x8fc2a287bd0f12 0x16fc028823b0f46 0x104c2d282a10b86) (w 0x3e62928c8680a3 0x1694141c11f12e1 0x240c08f81168543 0x102208bc5a50542))) (q (q (w 0x2d425742a199d6 0x159c0f48abd00a6 0x2dac3c48903023e 0x1fdc3d1823f0a8a) (w 0x1443fc84130b4a 0xaee302823b0f7a 0x1e8c11f81170f11 0x181402887f90826)) (q (w 0x117217cc4db0576 0x47c27d84f903f6 0x8fc2a287891206 0xaec17c87fd0f46) (w 0x104c02887f90c0a 0x1b413040518b4a 0x169402489de83f7 0xbe61e7840c8577)))))) (q (q (q (q (q (w 0x16940ad8057030d 0x10c60548ad685ff 0x1ef40dd80b5166d 0x1e243d185450476) (w 0x1902240c605047e 0x1e8c2a2849d823e 0x13e6302823f0f12 0x120427c841b0c11)) (q (w 0x8ec3de85a502b2 0x181411f87890a8a 0x15e40ab80328903 0x106408f8c2900ee) (w 0x8ec3de85a5090e 0x8fc3c487a30a8a 0x1dc39944878c0a 0x1b8c48a840b09f3))) (q (q (w 0x219227dc5a10c5a 0x50c113899d0326 0x143435f8a890912 0x23cc1e283310556) (w 0xf5c3f987410166 0x2a8c27d83cb079e 0x170c40084870ffe 0x151402885a90fee)) (q (w 0x1fec11f87890f46 0x8ec3de85750902 0x2aec3ef44878c0a 0x103450f82ab060a) (w 0x1b8c4f78915161e 0x1442d48a050db2 0x8fc3c485450b42 0x18142ba84810ff6)))) (q (q (q (w 0x89a27dc4870ffa 0x1e8c0dd853582ae 0x1fcc059823f0f12 0x181411d87bd079e) (w 0x14d22b3c3d70e82 0x27d43ff8513034a 0xaac587869b0ace 0x2cc47983c50662)) (q (w 0xf3c1eb87f30e82 0x121c3fe84fb0796 0x1e2411d87bd00a2 0x12043fd8605047e) (w 0x89a028c7f50aea 0x1ef4240c157016a 0x8fc3c485450476 0x55c3c444878c0a))) (q (q (w 0x181411d87bd047e 0x464029818a89f7 0x8bc16e45678b4a 0x121c27d8567157a) (w 0x1e8c11f85450f12 0x181411d87bd0fee 0x121c0288802890f 0x121e230856a80a3)) (q (w 0x23e227dc11b1221 0x2c0c1a7456787ee 0xc4448c45838a46 0x168633c8a1e8b0b) (w 0xbe62d6831905f1 0x243c31888970f79 0x43fa85bd0f7a 0x18362db80668c13))))) (q (q (q (q (w 0x32c230ac30f0859 0x14cc2ca462187a2 0x16f411d8bdc8ca3 0x1ad611d898e8d63) (w 0x2302204c3970811 0x14f452246bb8b7a 0x1b0620b80e08d7b 0x1b7625684c5196d)) (q (w 0x112a371c6990b4d 0x1262327c64f083a 0x23c20b5c16302d6 0x52410946e5864a) (w 0x3ec0e284a90ddf 0x15ec167835b0a5a 0xa4c31289670afa 0x244c32686310c66))) (q (q (w 0xf3c2de823b121e 0x74c0e7859281f7 0xa4e20a8512838b 0xf2c254c387133d) (w 0x1c5e15a8a288c67 0x31a23b4c30f11d9 0x1dee4c183ef0546 0xfbc32882a3113d)) (q (w 0x1a9c25547d39306 0x1fce08c897e8d4f 0x231a3fbc5bb1181 0x4ac1124827807e) (w 0x216e04a885c90a3 0x1d8a42fc931117d 0x151445f48658c9a 0x220e0ab8c1490f3)))) (q (q (q (w 0x222611188b9044d 0x168a44bc5451735 0x15c59041a18342 0x22f61e7857a9173) (w 0x159a467c2771495 0x5a426e45678482 0x29b448c48d382de 0x1c04187870e91bf)) (q (w 0x11a4226452f8a5e 0x238e1b583728e03 0x103c1e783110fc1 0xa8c1d448e98816) (w 0x23b62b6856b06ca 0x282a478c3cf0cc5 0x6340c348f7879e 0x333c38e4907829e))) (q (q (w 0x8fc38d49119462 0x247e2998c649227 0x24b6117822b08d5 0x24d60cb81990215) (w 0x1e3249dc9dd1059 0x23643c8493f847e 0x250e3c587870f2e 0x25a65ad83ed143d)) (q (w 0x9fe50f83ed04fd 0xfb61878681143d 0x1c12340c0431129 0x1dd24bcc715079e) (w 0x21cc50f48ff91fe 0x171e2e386a292f7 0x15c2351c3110ced 0x1b543ec497d8336))))))) (q (q (q (q (q (q (w 0x33c23eac25d0faa 0x24e42bb47d98bf6 0x27439f49398226 0x107c2a849938fc2) (w 0x12dc652441f8846 0x154623085708847 0xed24d3c143118d 0x1bac48c89a9058e)) (q (w 0x2af409742c7879a 0x16f42b343cd8216 0x272652e87ba8acf 0x1ab24efca331085) (w 0x12324f0c4b5046a 0x328a12dc25904b6 0x17ac05249ed847e 0x17ae03685cd8b9a))) (q (q (w 0x10224fdc2ad0e95 0x8fc64f44098616 0x8b411483a693fb 0x1fa425087ea874f) (w 0x282e52487a09407 0x20324d1c23f1345 0x125a506c845079e 0x28c2e84a1182de)) (q (w 0x2886117810a8ba3 0x284a19ac3350c7d 0x58c0854a3387a2 0x28cc3ec86749487) (w 0xab404c8a3a8fb3 0xf444468cf09467 0x1f441228774911b 0x1eec021875a9477)))) (q (q (q (w 0x2236187888c948b 0x42a524c10d0281 0xe643f74a4b9056 0x10c4464a4f8e42) (w 0x294e404810a911b 0x1bd2530c3990f9d 0x293c18887130732 0x213a535c40b081a)) (q (w 0x1c7a53ac7350732 0xf5c3f84a6194c2 0xf3c5364a7d8e7e 0x29d2543c40f0816) (w 0x200a547ca6b079e 0x2a1a54bc735071a 0xc3c4344a8f951e 0x2ac6205840d149e))) (q (q (w 0x204c40a8caf1021 0x1fc4501857c9023 0x2004551857a9567 0x336c6324ab59006) (w 0xd761ae8bf0956f 0x2b0626284ad16bd 0x211a52dca5b153d 0x23c6425880f11e2)) (q (w 0xf84479802d06a1 0x175c474402d8166 0x29ac5478979102a 0x23a651d88148167) (w 0x25e65308b190b95 0x211a51dc2d907cd 0x29f2535c84b146e 0x29f6205840f061e))))) (q (q (q (q (w 0x2b3e3e881491089 0x222a535ca6b1091 0x1c4c454870f0d12 0x19e418885e48d13) (w 0x260c4eb851a9153 0x22343a84ad18a66 0x22363f788491026 0x1f1c3e585e10dfd)) (q (w 0xc5c1ae45e18f9e 0x263c45786c9062a 0xc562298899087e 0x2d7218bc38115d1) (w 0x128445841c18382 0xd7638a870d0e1e 0x211c4208ac90135 0x20dc2938c189163))) (q (q (w 0x2b5641c883f1076 0x1d0e58c886b0e85 0x226433c8a7d03a1 0x29f62508b4883a3) (w 0x228c53683d714dd 0xe343fe4a6f931e 0xc643a64ad98e5e 0x257c3fd46f78dee)) (q (w 0x1c7c1c687bc8ff7 0x1c5465f884a92bf 0x1c54647884a95bb 0x228c1eb86f695c3) (w 0x2a1457046f7931e 0x1bdc56e4ae19096 0x2b9e29388ae8def 0x1f3a2f0c5e10e3d)))) (q (q (q (w 0x19e40594aed886e 0x1c4c01f87ee95eb 0x1fb450487e095f3 0x1ae41bc89c704ee) (w 0xa9e09f82a695ff 0x22022a9c5530ead 0x16fc1f74757937e 0x19462df865087df)) (q (w 0x121a4c1c5bf1305 0x131c59d44878b86 0x85611d8214937f 0x84a10bc23b042d) (w 0x8ec47242138476 0x2c162e08c6091cb 0x672481c4d51205 0xffc2bb419d8996))) (q (q (w 0x15de1fd860287ff 0x1882301c5bb184d 0x16fc617462187e2 0x10c60738430960f) (w 0x138a267c4cf153d 0x6d40a544e38806 0x2a7e2dd82548297 0x1dea019c62f0065)) (q (w 0x1354141477b8b7e 0xbe61f882f88507 0x1022585c23f04a9 0x8ec32644098b6a) (w 0xdbe11d836e9623 0x1f4a2bfc23b0afd 0x91c30647d38b7e 0x108621086a68c1b)))))) (q (q (q (q (q (w 0x221a10cc23b0431 0xfdc60746a78b6a 0x221e2dc8c8e87ef 0x23da033c23d00cd) (w 0x16f44bd48f78b5e 0x6f620181bc9627 0x198a201c23b0c4d 0x8c4016462787e2)) (q (w 0xa3611d828c805b 0xa82331c1011559 0x8ec04b42a18b6a 0x2ab626b8ce0812f) (w 0x2a7a27fc05709fd 0xfd42044b15847e 0x10262d788bc87eb 0x1bba1fdc3fb11cd))) (q (q (w 0x16e41f645af8476 0x16e62df8ad087db 0x19a1fcc3f91329 0xfc447b40678b6e) (w 0x1bbe2dd896887e3 0x6f245ec23f1625 0x91c49c41bd8496 0x92e18882ec848f)) (q (w 0xcb2473c01f06f9 0x23c43fe432d84ca 0x2124458883891e3 0x1a2618c86889163) (w 0x23de05c88e701c5 0x1f3c37f8453110d 0x207249cc7cb0f8e 0x114428449698942)))) (q (q (q (w 0x2b4620a83f8932b 0x1ef2589c1a5043d 0xf4c39e494b9296 0x28dc5424b198f7e) (w 0x2bfc55a4a379136 0x19e433d865f12ce 0xf3c3134ab59562 0xf3c344880e95ff)) (q (w 0x263c56e88a30d92 0xe2c3e046899132 0x28dc54c47bd8f7a 0x149c53b489b9136) (w 0x329c3cd878d0e72 0x15c2674a378f2e 0x125e268849680af 0x1cf2267c89b14d5))) (q (q (w 0x13463e887c1168a 0x200e412838b1005 0x70218ac315107d 0x1d1244dc97f025a) (w 0x2ebc65845cb8b96 0x25fe3128927042a 0x114c1cc8319148d 0x1c7c3e086ff0a4e)) (q (w 0x1fca18cc7cd0f8e 0x2ff413747f38202 0x29ae5758a24948f 0x2d7256ec34b1612) (w 0x1ef43e74b1b976a 0x287c49483fa8f7b 0xfea494c09d07a2 0xab423c4b1f813a))))) (q (q (q (q (w 0x4ce1eb8132964f 0xd720a7c14f0215 0x221a1aec45314ca 0x212c38a8a75150a) (w 0x1f4418c87ca87af 0xb0420c43198f9e 0x299608c8970910f 0x1b24398845302cd)) (q (w 0xe644318a7510d2 0x21420b3c4cf1132 0x178a431c0b50862 0x178e489823f03fa) (w 0x178c218823f146d 0x2bc1ca45e39396 0x10fc37b86890a5e 0xe542a046898e66))) (q (q (w 0x2d4218898f03a2 0x1ccc2f186890102 0xaf405b83c4872b 0xf2c21881d10ea6) (w 0x297439a45e3931e 0x1cac57387308d13 0x133c0fe872f0e6a 0x1ccc1ca84cf91d6)) (q (w 0x202c2ea8724872b 0x2ad41eb83cf141a 0x17144c285a709ae 0x8b410f43d78e66) (w 0x2a440c581a303ce 0x2d402981571362 0x1ccc1eb88f08347 0xd7456a421f872a)))) (q (q (q (w 0x19fc33d89e512ce 0xdf415e82c1035a 0x6b610f87330172 0xdf435382bd0a5d) (w 0x6b4564872f03fa 0x6b6399821f0172 0x7f439a862d0e61 0x2a8c5048a98843f)) (q (w 0x21dc10f85550aae 0x19f4408865f12ce 0x1d4c20586790cf6 0x23c439980e301ce) (w 0x60a10fc733016a 0x55c11381e710c6 0x13410f80b9009a 0x6b62a28395035a))) (q (q (w 0x7f439a864d0e49 0x1cc210fc73302ce 0x2b5445887350d4a 0x7f436c8a170e5a) (w 0x1bac15582c1034a 0xdf411381671132 0xd7610f873302ae 0x87e1ae80bb043d)) (q (w 0x1cac39885271115 0xd76364872f0e6a 0x6b61ca81ad043d 0x1c09984310e79) (w 0x9043e887cd0632 0x4ce0d687330476 0x59c44c81fd06b9 0x4ce0998733035b)))))))) (q (q (q (q (q (q (q (w 0x151c6148181162d 0x6ec31784f31556 0x87e0a585468303 0xc660dd8b390832) (w 0xd760998081016a 0x2214187817f0f75 0x1f2c3e3871f03fa 0xe562e2823b11d6)) (q (w 0xf5e5708a5d1271 0x29743e544f38bc6 0x29743df45559096 0x1f7418a45d58c9a) (w 0x2264364841f0baa 0xb0415e84d8862b 0x175459f83c48bab 0x142c2e283150b4e))) (q (q (w 0x159a2f1c733072a 0x178c397876f03fa 0x4cc1ae839509e6 0xa7417e44f38e66) (w 0x3b421f81d1060a 0xf5c18a80b70162 0x5400d850b0e66 0xe542aa84f30046)) (q (w 0x1c82099c13306ba 0x2fcc2d384d70bce 0xd741ca88990c62 0x4ce39985c50266) (w 0x18c409985e70e5d 0x4ce1ae83951132 0x4cc0e8c07d0a89 0x6b464f8868853b)))) (q (q (q (w 0x1284437429d853a 0xe6453a88690e5a 0x59c0d686ab0a9e 0x21943ba41679132) (w 0x102c34285fb01aa 0x25405d80af0a82 0x216c18c40d58632 0x272c06a83990e32)) (q (w 0xa742d3818100fa 0x298206ac1330b8a 0x261426783990d12 0x59e2e281d102ce) (w 0xc541e5834b1611 0xe542858555131e 0x4ce06a813302ce 0x4cc5308a5d14e9))) (q (q (w 0x1dc4e540d581aa 0x59e03b85448267 0x8fc3ca40d581aa 0x35606a88be8303) (w 0x6b61e78b430811 0xddc05a8bb70f15 0xf2c03e87890f56 0x1b4432f891510b2)) (q (w 0x244c0fe85570d92 0x1e4422987971396 0x244a099c133047e 0x4cc1cc894900f6) (w 0x16341e24133847e 0x10640128b2f0b06 0xa7659c8223044e 0x4cc0dd807d016a))))) (q (q (q (q (w 0xf32099c0d51396 0x189a18ac225045e 0x2a0c23a435d87a2 0x135c21781910636) (w 0x79c077818b0306 0x38c118822b045e 0x2d40298cc1044e 0x1dc1cac07d02ae)) (q (w 0x13e21ebc241000e 0x1c1eb842f80fa 0x14a461443d78482 0x8bc00d810b0232) (w 0x55c46682270456 0xf5c09944cf8376 0x940c5413381aa 0x2aec13888a5021a))) (q (q (w 0xc3c3dd84d7155a 0x1784442804d060a 0x8ec3e3871f03fa 0x23ac03b8241000e) (w 0xf5e0998241000e 0x1c11d807714c1 0x4ce09983d70482 0x79c07781910305)) (q (w 0x89c07183150462 0x55c05a80531982 0x1e5400381671056 0x4cc3e5823f0482) (w 0xa7206ac0d50476 0x54c1e641338376 0x35445f429d862a 0xc564d3822681ab)))) (q (q (q (w 0xf1419883cb16cd 0x25e438c43cd8792 0x21ac2eb43d780f6 0x13ce03d871914c2) (w 0x147a2a7c85d1551 0x27f44244347868e 0x21322aac0d50f32 0x1ccc1ae83950632)) (q (w 0x1dcc03e880100ee 0x3544248ca30482 0x2a0c3f7435d8aaa 0x68c39984d7072b) (w 0x260421880e51002 0x2124120877300fa 0x2c844838a9c8347 0x1c4c3f7804909ae))) (q (q (w 0x55c1e782f9143e 0xbe466e884e85f3 0xe3c0d188990cf2 0x212441e835d0ea2) (w 0x68e2aa815701aa 0x1dc15e87330729 0x1dcc03e880106fa 0x55c11381bb0482)) (q (w 0x20f40d18813117e 0x68e2aa80d51092 0x3540d188c10f9d 0xbe635d87ce8347) (w 0x21721aec1330631 0x35405a87730482 0x35417c81a3012a 0x1c8c11f8a5081ab)))))) (q (q (q (q (q (w 0x197c13883790f12 0x1a1433c830110e2 0x1ccc077840b0646 0x132402a80e300ee) (w 0x102c4b289428347 0x263a17cc9490f12 0x68c17c823f09f2 0x67403b80ee8347)) (q (w 0x23420cec1571302 0x1cfc1fe84c900aa 0x10fc3788667060a 0x1d3c11f838b111e) (w 0xf4439c87490e82 0x294403b872485f3 0x1e2c11f88990c62 0x6741ae81a305f2))) (q (q (w 0xfe45a38b12833b 0x1e4c3c484150c4e 0x1c8a0d1c7910f2e 0x7f4138873107fa) (w 0x254c1828b0b0602 0x168c376843f10e2 0x39439981a3047e 0x1542e48075004a)) (q (w 0xab467240758992 0x1e243c386fb04ee 0x8fc3c889490f26 0xbe61b680ce8347) (w 0x88c0e68543002e 0x17041188595044a 0x19e44c78a870796 0x9415840179132)))) (q (q (q (w 0x1542e48075039b 0x3541ae819d0992 0x5e0d1801680eb 0x132c0ab80530561) (w 0x1ccc2188075002e 0x3541ae819d00ee 0x271c13b87ec802f 0x197c1bb83791412)) (q (w 0x2cc339867900a2 0x13140ae8a5b0822 0x1ccc218841b002e 0x3541ae819d00ee) (w 0x8fc4ac8b0a802f 0x2ce0c78a5280eb 0x14c4d88a91071e 0x1e2a0d1c4cb02ae))) (q (q (w 0x1c940fe81a300ea 0x3540ce8077002e 0xff41388ba0802f 0x223c21f8667060a) (w 0xe2c378875f0992 0x1dac3b187610ee2 0x3541ae8017000e 0x263c1cc81e0802f)) (q (w 0x179c38c419d800e 0x1c44c863100f6 0x5e52f801700fa 0x27120d1c02518e9) (w 0xce414940498092 0xa4e217854483c3 0x169c20c85c1043d 0x6ec11384cb02b2))))) (q (q (q (q (w 0x1c7c6698668843f 0x1ef419c807706ee 0x904003807d0c12 0x13ca158c23b0f9a) (w 0xac445f436d80fa 0x228454342b1802e 0x3d410c8778871f 0x239441b421981e6)) (q (w 0x2bec13e80050f8e 0xddc14883af0432 0x2f22002c60906f2 0x11dc1374219802e) (w 0xe560c9810a8523 0x6dc0f3818902a2 0x116c19885250a42 0x1ef438f86b903fa))) (q (q (w 0x1f402980770c12 0x1f142658241000e 0x10dc03d87bc82a3 0x1f441e781510c9a) (w 0x23042658b4d0832 0xac400b80d50432 0x1eec18886828563 0x1bfc3e3860900ae)) (q (w 0x1f441e7815b0092 0x13dc24c43af93fe 0x131415f82ff1652 0x1f41d742bf82b6) (w 0xc442168241000e 0x1f4437f87bb079e 0xafc0ad804913fe 0x8ec1c742ff930a)))) (q (q (q (w 0xff60c98a64875f 0x1f403d88670e31 0xebc1c583990c12 0x56c02482ff0476) (w 0x8644c289ff057e 0x86600b80d50562 0x1f343e885270359 0x23043df41ad8476)) (q (w 0x64c08c81848563 0x86415841858996 0x941be4017802e 0xb041be42198c96) (w 0x244c44e850c857f 0xf2c47980770662 0x149c53b8bff0e72 0x1e4c3cd8791082a))) (q (q (w 0x904003823f0f2e 0xdf400f81cc85ff 0x35417f84cb039b 0x5c15f88bf002e) (w 0x252217fc8bf03a2 0xebe11f89cb00fa 0x22fa217c07b14e9 0xa4c45f43af875e)) (q (w 0x17a4043429385fe 0x66403286690012 0x3bc1bc830503fa 0x1dc13b89bd1226) (w 0x239c15e80190f0e 0x23dc11f878906fa 0xa742e0802d1396 0x1e445c8823f0f1e))))))) (q (q (q (q (w 0x5c14988bf047e 0x2d32004c3af01aa 0xa4c004802d8996 0x21e5e4800981aa) (w 0xa4e3e389e9107d 0xf2c60e807b0e69 0x226436c8631078a 0xb0616083c885ff)) (q (w 0x1dc286889d0e3d 0x31ec1e583c30662 0x1f240038527082a 0x9043e387cd0fa2) (w 0x300a1d7c8bf0476 0x1f343e88c7b0796 0x241d788bf0476 0xf412543af802e))) (q (q (w 0x29743ad87bb0dfe 0x7c01282bd138a 0x151417f424b8556 0x19641cc824b00fa) (w 0x182403e8545111e 0x2404383af0716 0x182421780d5002e 0x261d780090716)) (q (w 0x17433c84a30f75 0x1f1c1e583b90816 0xb4004405d8662 0xa4a004c0d5010e) (w 0x29ca043c60904ee 0xdd404382bd1392 0x226444786310cce 0x21e47586090716)))) (w 0x1eec125caa70dfd 0x1f1c01282bd0092 0x2938476 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95),(2,2096679904510732934741942491716733878965893135520611532847),(3,10603716638),(4,5030636814204615218988844216754270),(6,954875282531164297),(11,5030607100016894911018359113654366),(20,1040432681274720431),(22,16980517039),(25,8375664084311025746090),(27,941365585442832528),(34,9187564047074940698790),(36,132502896590993),(37,9335079442422691332250),(39,1121521114201645228),(40,17248731222),(43,1058472370632253615),(46,1477497828016962535134198106694858868822590289421789749306),(47,128108541427911),(49,594274089419844137426158207116),(51,8120942647),(56,1153058410180837481),(57,126458401571015),(58,70375052869679),(66,1058470169796796582),(67,2810206991184383102147017705724910559317180498),(75,4746623636263194523599776988258318),(77,13651113095330943262770),(83,9335174031210079281335),(86,1139531115805270173),(89,72845824222942796591726682),(105,1135011021960085660),(106,74962256289190917616443486),(110,77380440019383342457290953),(112,9335174031210683580598),(123,196819561537571),(124,133605830336563),(125,20771621605575931284374485218900795439),(126,14905419600110310195234),(135,927828394320977935),(138,255045873673483133110347685906),(139,77682634576291403742503087),(144,1090000867967975594),(146,6715407572583371309198),(148,7302553858654636807934968194465862),(149,1135011021960126620),(151,1139513522210095258),(153,76473524244190692732493978),(155,1099011913835569335),(165,8966135536155247419546),(166,747805852612919974604900237350),(167,8412557569709665771688),(168,2765623199126022079896940841984066508139520058),(170,8966176069101918019757),(179,12282175551),(181,1071985917487882413),(187,927837191353647150),(191,17181565103),(192,131953073193023),(194,1085468127255675049),(205,833263249520951440),(206,4361171198596780376578881686831134),(207,131953275027600),(208,4722789855322632962062),(209,130855844044971),(211,8117553791813956362419),(214,41875590670901318405650614714427441215),(220,1139544311555645621),(222,70374046162975),(223,8929066404873380380826),(224,599232499111769452597506064552),(226,1153060608666968245),(227,14020966716625669046325),(230,599234918181028900908731588762),(232,14429904959),(235,133605361377451),(236,34760565381055563587575855),(237,767575416430541658444316205106),(238,1585329197751664719),(239,9445854496202494976169),(240,111829881547431942942285874),(246,1085496717980573866),(249,16913399937),(251,633900564749369696971889377432),(253,282280555275775397087943393307),(255,12416393279),(263,810742502202212376),(265,172627285393450),(266,172627285393434),(267,172627285327898),(268,73148092724463036754288794),(271,614091710621456779331247661210),(289,1414189110826229786),(290,1288079525166702606),(291,255044061059643080644877475854),(292,981884784928833599),(293,3772884744143943808164961855201338),(294,53332622630937),(295,175930450862136),(301,2914887338908084027406),(303,196819561537603),(304,282280555275775397087943393298),(319,4169450606599229636687),(320,77380587606835734288760988),(321,127005875372207),(323,134706416558269),(324,139104932913327),(326,579418203932035384258610339903),(328,42540427928838137853405614699884183752),(329,40047658869508527610743677082137190463),(330,837768498281513018),(333,8597218685024632193230),(334,9335079424828693086362),(336,63145469517485573163278127267844948048),(339,15637610633),(343,842273747042099354),(344,981886981938856026),(346,1085496717980950733),(349,1157527920384008337),(351,8929282597998741119130),(352,129207314825370),(355,38689205319406831163392026),(356,1139547611298758844),(357,1071970524056518815),(360,8412701700842472407194),(361,986391134678106271),(363,1139547611298758829),(366,103366643761311),(378,1094498968359354550),(379,9187311815254539993232),(380,74054823978158554413744268),(381,1094498968963571890),(394,6899884008972029911054),(395,14564311239),(396,76171477315283363783172250),(397,927840490828922958),(398,70428415458710187276583054),(399,8486430115490425069607),(400,12215107647),(405,102266259095598),(406,117112015798416),(407,1089973926376104090),(410,19109680895795185690677187267669409798),(416,977399328853983289),(417,4169401060405654708286),(419,1099011914171326642),(420,626472924476876542457144828104),(430,74962366969672406264111258),(433,981870484633411611),(438,5801383230798253396584391477239832),(439,86446239585475346231975950),(441,9298262511619103187123),(446,8929210537655118815386),(447,287236849716500806075570077743),(452,133055739805907),(455,5111677294942458833018332706963518),(458,8892357563210970554540),(462,1026940026482163865),(466,1121521666105114777),(467,6973711525362110013470),(477,287236849716500806075570118703),(480,77380587624863328548389044),(483,287236849347363233480283865126),(486,542278793643060787966607294551),(490,1292596872448065586),(491,389324238186601568388069992643184479117336),(495,31133455732201210855743526),(501,138553297944732),(502,508963939007823951),(503,1139547611231748280),(504,563013731606028350),(505,981897975645864011),(506,12987052816778924777545),(507,38689205310393583587811354),(508,4243192539750364536882),(509,12765628834750780792858),(510,1085498364362350761),(511,12322888959833724805134),(512,1288077325875011598),(513,576512433309696026),(514,13651113095330943262802),(516,1711436585662947419),(520,1139543212648317098),(524,15705358563),(525,16242229475),(526,16242262243),(527,1693423836756484184),(528,307042983687456028022492430370),(529,633901773859769370369075126477),(534,4464548966684787605566),(536,10671595665),(539,6862873409089941520442),(554,1630427866859126826),(555,711654509138894875),(556,1085464278964977830),(558,8781690634858846077094),(559,16712081643),(561,1085494518957662409),(565,98967590600800),(570,1035926881885814886),(572,232756908816962648371078971406),(574,102816753819818),(576,102816284008607),(579,1121530463808970936),(582,23879015370797896071069710),(583,76473487157030168680571050),(587,1062978719843737770),(590,1058472918307430559),(594,576512433309761562),(596,977334451762331707),(597,13429788193594314162220),(599,8781492448434943377550),(600,61057174051084099417128989),(601,8539496120686536751460354921783334),(606,77682782163752040904728759),(607,77380587606847830393061548),(608,1135037413930541228),(609,1360181099871199270),(615,9335147001363360571567),(616,623978000606404402238418567226),(622,1121528814205984944),(624,16443154561),(625,43433863725087),(634,10551960991961706782751),(637,9187550532427431927977),(639,1157557609278333083),(643,1292567181070254094),(660,833262149740863630),(662,297140974714950986839901093940),(663,1080977169931051089),(664,13724936103172250435636),(666,102816284008602),(667,1121529913046163637),(669,1116992771736731710),(672,1135026963334570077),(674,1294399),(675,9298276039463032750258),(678,114852675792889121291837497),(679,453133811671113826983259357208),(680,9445854494553160745144),(681,1094473127419953215),(684,140754200338648),(690,1080965627274182828),(691,6510018591),(699,12322906976431257542726),(700,136351858401432),(703,28413151371721600143802394),(705,1094498968896454834),(706,38689205319407381053423633),(718,27717009470),(720,1855545175393927247),(721,237503102304318),(727,1414189110826254383),(732,9335174031210079535288),(739,1643850150155796486),(740,8781686124661679145102),(741,1116978479696125980),(742,163425615864568328805763137542),(743,238050777481272),(744,122407096840672632358789126),(745,1625835751646314502),(746,8855513642150062022830),(747,9150566928848098377817),(748,833265998635532440),(749,633900564749477809754446954696),(750,15828247737940170227804),(751,3547451),(754,15237433987234829778958),(757,205517995937372218446829543430),(758,1139543212648366256),(759,3350811),(760,3383583),(764,3514655),(765,3547423),(766,14647165183078376472610),(767,1071983718195601507),(768,1058470170803388525),(769,1657386792259280913),(770,2105406),(771,9003105614086855344295),(772,14362820694),(774,66526762164271),(775,118209916428351),(778,36574175444404037969633342),(780,3547439),(781,100065222320144),(782,128655075131455),(783,4722789855323237048370),(784,12765583798204147130397),(785,3547447),(786,3383611),(787,38689869415704834284912727),(788,141299459285055),(790,1711436585998639196),(791,16040878255),(793,995414821170823227),(795,130854098821183),(797,4722875446807511941176),(798,136355885326525),(799,247613398103517356855681761286),(800,129204361674911),(801,119858981978175),(802,15052993570294320398402),(803,102816552321087),(804,810743601982406719),(805,986391685037899935),(806,563003285842886718),(807,1089998668676251814),(808,1139547611231649980),(810,8929070911222122463386),(811,3481935),(812,3514703),(814,3514715),(815,3383639),(817,623996742166819330510323900585),(818,284758853980834210783664201807),(819,3514711),(821,2596457949340031954778941471473743),(822,2842911),(823,3039579),(824,264948790558054204299589271594),(825,17181843691),(827,4612122917624391122975),(832,576512434651914271),(835,3023207),(837,1508763056686776390),(838,100949254004974105169363023),(841,103366643679391),(842,1878064824006230098),(843,2974017),(844,16175194339),(846,32342381650910976496230442),(849,37782510941178462323597329),(852,12483764403),(854,1139547611231781052),(855,846779546162536602),(856,4169401061505434771515),(857,37783101309060161110409278),(858,4722803383716721393723),(860,3579082729849721864255),(861,6510329915),(862,76473745672688417816322255),(864,9335174031210683621558),(867,126456051843135),(869,819754099772031039),(870,34760196396652087829258303),(871,3449191),(873,1058448728514674830),(874,38689574245281106435366974),(875,138550679928895),(877,209465555796030),(878,1139543212648169648),(881,17181843683),(882,1085492868750647441),(883,77380144857958016494444720),(884,8006463442074871758910),(885,228707009282110),(886,230906032537662),(887,508966138031079503),(889,24898437182),(894,133053121708095),(896,9187550532425552830630),(907,5132066196709925290091024949665992),(921,136353804386393),(925,141299459285046),(929,10552519480648845975583),(937,138553096110173),(939,131403853971519),(948,38690090848694061817782334),(957,76473745663680668939780273),(959,77380587570812434626707644),(977,117659958689855),(990,1117010367815032890),(1001,76473745663674069051441309),(1002,70730203804383279225266238),(1004,264948488215860273458540945422),(1017,8929061902373466005673),(1019,7584071739),(1021,1053959970750283865),(1025,1135024762164027481),(1043,576504186167181329),(1064,76169226524246856866955418),(1065,12322934001327489499206),(1066,125359158403281),(1067,1071970524324806737),(1070,576512433510932506),(1071,16912203838),(1072,1117019159009239136),(1077,157236270161951),(1078,86447346669393529881428065),(1080,3547457),(1081,194072392745016),(1082,576512433108279310),(1083,3449209),(1084,10604249182),(1085,1094503917638443206),(1086,37783396492986990253768733),(1087,3383599),(1088,12215238719),(1089,103366643802269),(1090,299615645461932319830211756057),(1091,126459072700619),(1092,9298001285247925452954),(1094,2765619111915682818268645997089399288101199903),(1095,235304079048766),(1096,190773858123838),(1097,576512433510932494),(1098,70375052664846),(1099,10604224606),(1100,227057741840446),(1101,599232499111769452597506089134),(1103,1139536064882999453),(1105,4722803383716452892734),(1107,130854300278953),(1108,106691282672723124969152526),(1109,38690090862203211029659704),(1110,3481959),(1111,36574286196931022201487422),(1113,71939498959765728715653262),(1114,1139543212648267957),(1115,13208413754460270772294),(1116,113811198918825),(1117,4722803380417850900550),(1118,4169401060405050540079),(1119,8590704702),(1120,8590704699),(1121,77380587593334281792471213),(1122,1139547610761617589),(1123,70371898638350),(1124,53332488683575),(1125,77380144848956864553492649),(1126,1094478076094898346),(1127,108202661326189092844003375),(1129,1121528813870096557),(1130,12483739711),(1131,1048638),(1132,103367400792108542938767439),(1133,139104395444254),(1134,17181843631),(1135,5111677294942458954617172114767934),(1136,9335174027362191507637),(1137,9298262516566905512115),(1138,1360145915297783822),(1139,8929210537654111912079),(1140,86447494243346119557873678),(1141,12483674175),(1142,77380440032884794013974680),(1143,1396182408629731366),(1146,35063091988392191936053318),(1148,70375052918840),(1149,102266998014131),(1150,1153060609203740843),(1151,9298140884736309698590),(1152,1139543212648366288),(1153,1044962122311065775),(1154,9335137999664885547210),(1156,9445854496203099275465),(1157,1094503917571219657),(1158,299615645461891783585207672888),(1159,21475885115),(1160,136351656902713),(1161,95667712679960),(1162,3514721),(1163,11843386209406458495064),(1164,4722803383716721328190),(1165,563012083009683536),(1166,10604257310),(1167,76473745663672971553325268),(1168,3449143),(1169,3121473),(1170,616566985867709923647397003326),(1171,3383643),(1172,34156102444244244965580829),(1173,2842939),(1174,1139514622124294240),(1175,12483305530),(1176,2064513),(1177,14630789210),(1178,1085492866602901649),(1179,21475885103),(1181,15369650290),(1182,6604510890821530615863),(1183,11677728831),(1184,1153060608197214364),(1186,16913465473),(1187,4243165518152533098566),(1189,9150548933144977547322),(1190,7896134288640320413774),(1191,576494840922431526),(1192,140754468774108),(1193,3449175),(1194,28413003779752413135888410),(1195,3468240117676453912590),(1197,2353044272575195520487022754652223),(1198,2810191),(1199,7896044216647773003834),(1200,1139536064883155144),(1201,1117010367546597430),(1202,2892119),(1203,3416445),(1204,1053911039865626720),(1205,1089954680358510679),(1206,136351656443961),(1207,963869287847886934),(1208,130853696299174),(1209,140754468774076),(1210,1135006073687965820),(1211,27918336062),(1213,38689795628728538641186872),(1214,633900564306647836453678448784),(1215,8377239354493023094520142769659930),(1216,96218006151322),(1217,1139547611231617208),(1218,17181794479),(1219,16309330098),(1220,129665079103057033033113629),(1221,12617998514),(1222,2892079),(1223,4722803383716721393726),(1224,28723642430),(1225,8043708243427744768027),(1226,9445818463005818880105),(1227,87420771614766),(1228,1062978718233223343),(1229,12214599743),(1230,68915671624569631903293594),(1231,436900847076180027),(1232,1139547611231699122),(1233,70371898605582),(1234,3383631),(1236,3416411),(1237,3394610784962907553862),(1238,9445872513350522175704),(1239,2744607),(1241,16644964481),(1242,2031745),(1243,14362353750),(1244,2170465435547780508135207559380998),(1245,1657439570428305512),(1246,31133418919791602235465791),(1247,1085494518957400233),(1248,1044962120432017583),(1249,1040432130981970062),(1251,8929260079443331440723),(1253,11678236735),(1254,1153058409174188184),(1255,17181761711),(1256,1135022565288525917),(1257,8929278060856559296542),(1258,1053905541636317280),(1259,14631510227),(1260,1121528814205984976),(1261,981870487116439579),(1262,16309330130),(1263,9150639005139001606187),(1264,9335174031210683146397),(1265,140754200338616),(1266,3481969),(1267,9150548926544216793134),(1269,1071985917487980717),(1270,6510329903),(1271,3383659),(1272,990912328102273183),(1273,9445818460806594273425),(1274,3449203),(1275,792727553399988360),(1276,12765561280205473407007),(1277,8633778838071021232156),(1278,7584071727),(1279,16980517099),(1280,3121515),(1281,8855491110951476633678),(1282,1711436585461702748),(1283,102816753819802),(1284,1540294300586934359),(1285,1117005969499996217),(1287,436900847076180030),(1288,8781708649255677567146),(1289,104576031414278396255133725),(1290,10551893428619366842385),(1291,3416435),(1292,1089990971021205705),(1293,9298280542513911234761),(1294,28723388447),(1295,1585329197751697487),(1296,9335079425928473247912),(1297,175928370511928),(1298,9298276039463033012434),(1299,9335174029561080512725),(1300,76473745632148873740386504),(1301,111225787599529900205940815),(1302,4612231017210325745693),(1303,436899197540065309),(1304,136349642858551),(1305,279806791001833873330267201553),(1306,175929444196377),(1308,37783212016548400826384464),(1309,1135028616763703505),(1310,990912328639144095),(1311,309519165923820841466545766479),(1312,4464548966684787458073),(1313,1026919682966642856),(1314,7600896314764337471503),(1315,69823878770938177635631308),(1316,8560118009301033877543),(1317,1080962878159519856),(1318,2170475350252355925755882562535503),(1319,9150512885652569923662),(1321,981883686357368922),(1322,9335137998015148269772),(1323,133606502392039),(1324,130857656139931),(1326,8389378107),(1329,316949224232528776009641082936),(1330,1071957328440713385),(1331,1085498911500148782),(1332,4612172460519363960861),(1333,9298276039463033086162),(1334,9298086833846011830353),(1335,5111677298569826727285816853987390),(1336,130857656164578),(1338,9298275989428407902297),(1340,28455206974),(1341,24764219454),(1342,316950433269073898224575283262),(1343,9335079442422691348680),(1344,8781686124661678891150),(1345,34155954870290006558761023),(1348,3481963),(1349,927820695659610193),(1350,1153060608667254965),(1351,58491143595836943402431902241421770843),(1352,1071952929991499918),(1353,3416427),(1354,134706416500947),(1355,9298122867041077305433),(1357,35063092006408789468790858),(1358,1116991675178483832),(1359,175929444253752),(1360,12618662937388286476376),(1362,13355924648408021327914),(1365,76171477315281164759933111),(1367,73450729886136926427553966),(1368,7140022271288023457899419850752092),(1369,940910601039015841513018720334),(1371,9003105606939157668054),(1372,124806650757288),(1373,936862535503962271),(1374,8412557571359201657000),(1375,134704738697353),(1376,139104396075234),(1377,1135041812513841332),(1378,113643749955257344492765209),(1379,1153058409375531125),(1381,1153058408301527145),(1382,932356186829086879),(1383,9298212957725321977899),(1384,34760565381073157921366066),(1385,140753193689263),(1387,87971601793169),(1388,8855401009271242760281),(1389,1094477526070542490),(1390,9298276039463033069783),(1391,1153060608667230421),(1393,1103503417425625244),(1394,1099011914909573335),(1396,119311374598343),(1397,133605831188693),(1398,9150422813659686748218),(1399,9445854496201354322089),(1400,1153058410180837545),(1401,8154384215269987958920),(1402,68460353564227441218953696636872433758),(1403,1094498968359362743),(1404,9150512881256066572303),(1406,1966209),(1407,38690238431653850547683415),(1408,316941063208429076372567580701),(1409,133605831123122),(1410,1139544862318100653),(1411,139104932946151),(1412,14765744338),(1413,175930450837551),(1414,2596457948433337590067969590444111),(1415,13356005721448725102666),(1416,563003285842886715),(1418,175929444204591),(1419,134702725243050),(1420,8043618171438351753274),(1421,8486331036855090684078),(1422,515043509127709532471063355532),(1423,104576031414278396255363101),(1425,130855844044955),(1426,316941969976585272188461531210),(1427,2170450587824128617957102752972814),(1429,287236849347507371761057022026),(1431,1099011914909311159),(1433,133604756594739),(1434,38689205292379186219532358),(1436,1094503914618151066),(1438,106390195037559124554121241),(1442,38690238350587407786033181),(1443,57128644842754463595454510),(1446,16980517102),(1450,8486475169637500305608),(1451,8486470663288825380953),(1456,623996742240588306150480822446),(1460,77380440005868694613459113),(1461,9187550532427431993513),(1463,71939646596776410226475208),(1464,1121530463808970968),(1465,1139547611231781084),(1466,15200693630821596889168),(1470,74961333870937287085834423),(1472,896342341883292443312474710090),(1475,316941969976585265590451822609),(1478,5192910949640801730603416551030984),(1480,14429831231),(1482,1139543212715376828),(1486,17181761743),(1487,17181843687),(1489,846779546229530781),(1492,9187573055923462799573),(1493,2596413376848972257368425701302301),(1494,133597307232307),(1496,623997044324487282064988283088),(1497,1878060425422848074),(1500,1508769654561849426),(1504,819750798283751480),(1508,102266259374174),(1512,120960976576587),(1518,38689795628729639025369150),(1519,184176788095032),(1521,118761685827667),(1522,68625776815219043325679982822327705674),(1523,8929206035155875692742),(1524,14942785992609566883906),(1525,8966203116541158547657),(1526,9445818464107209760967),(1527,9445818464107209760944),(1529,38689795628729638756933694),(1530,1139544311555875029),(1531,134156727894099),(1532,1630361895557636173),(1538,1117027414004367539),(1541,1089973926376063130),(1542,9335137998014275797193),(1545,1396214294936748087),(1546,103366643761309),(1547,129205234262173),(1552,8929264583050610270409),(1554,1089992070801309908),(1556,1094477526137757862),(1557,9445872510601608790221),(1558,16712081639),(1560,1121521666105204940),(1561,71939646596776410427867342),(1564,1139547610493149365),(1565,1139547609687875765),(1566,8929070911221921120426),(1569,9445854495651665469621),(1571,9445854489604351516841),(1572,9445854489054595702953),(1573,9445854489604351467689),(1574,9335174030111171870889),(1578,76473745663674071132086487),(1579,626472924476854018960980017339),(1581,1094478076094898330),(1583,1121529911972421813),(1585,626472924476876542457211945160),(1587,73450729886136926427529384),(1596,977334451762331710),(1599,995415378108162204),(1605,9445854489054595588249),(1611,9150368735829206351897),(1613,77380587629364179128525016),(1614,2974031),(1617,6510329918),(1619,95663820357678),(1620,1135041812513890484),(1621,633901471628318969761451409588),(1624,104575551798932480008347677),(1625,7895990143215137570841),(1628,986403780672577695),(1629,636374026755025878766524383374),(1630,4722803383716721393711),(1632,103366643802266),(1633,3579091738698310991901),(1634,9150404803109803728950),(1636,851283146058317978),(1637,175934075682944),(1640,13577380161132188786705),(1642,129205167079578),(1643,102816485294234),(1644,819754099772031030),(1652,70427603630808318149271692),(1655,77380144857966262831521965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4c447866706ed 0x21c06a83190c12 0xd2c18c86090716 0x241e183c50662) (w 0xf6c5124087802e 0xb0403e83d70832 0xe642fc86090696 0xc644c7888f0716)) (q (w 0x21c1e580170012 0x2418c88eb0583 0xf24443815085ff 0x54618c823b0796) (w 0xd2c3de805d0c11 0x35411d854502a2 0xbfc16080170632 0x4ca02ec009010e))) (q (q (w 0x1745e48adb03ae 0x17401680170012 0x1314482400981aa 0x11c400682a8802f) (w 0xe2c1cc854e801b 0x2bc4e58541131e 0x1760048095016a 0xe2c1cc836d0c11)) (q (w 0x17602e8bc8810f 0x5462e4854514dd 0x24540a88a1d0339 0x2bc02485410816) (w 0x8c00d8021016a 0x35402e84cb0012 0x75e44b880282a3 0x1cc42e582411459)))) (q (q (q (w 0x67403d872514ea 0x2d4057854103ae 0x5460a883990012 0x22fc11d81ad0f7d) (w 0x17c457a419d82a2 0x169c27f836d00f6 0x6741c583990c12 0x132c00480210092)) (q (w 0x1760a880d500ba 0x5245678b450e95 0x2c8a0a8c4d10806 0x1244518a6f060a) (w 0x15140a8832b0996 0x25401080b70162 0x153a0a8c0bb0163 0x15141c58399012a))) (q (q (w 0x35402e8151016e 0x2964004405d8012 0x35402e84c50836 0x1d3c504874080bb) (w 0x21743b1415187a2 0x263c447866702a2 0x5441b8854e82a3 0x2bc2a288f903fa)) (q (w 0x5460048095016a 0x25405a85450a9d 0x5441cc838b0012 0x100a0a8c0090176) (w 0x6c2e4419d8292 0xb447541ad8046 0x73c11b41d7917e 0x1740a881d68483))))) (q (q (q (q (w 0x66c557405d81aa 0x9bc238800d0a12 0xf4436a400d85c6 0x175c2e58a4f0e5a) (w 0x3418288a30732 0x42c03d89d70706 0x8bc2c584c91396 0x151c2e08b4d099e)) (q (w 0x2bc4668b170c7a 0x8c00a8021016a 0x2c0c198842b069e 0x3540dd8af7165e) (w 0x3620c805d0012 0x254c04a82c70009 0x263c45185a30c32 0x1bb443b841f0562))) (q (q (w 0x18241c588eb0656 0x1240d6828c800b 0x132c2a280a90042 0x1240d6838e802b) (w 0x2d3426580150042 0x18241c580050996 0x3400480d50562 0x140e888be800b)) (q (w 0x1405d8008800b 0xefc1988376801b 0x263c4a983cb0046 0x24002838b0dda) (w 0x36006860911d6 0xbec05b85531945 0x17420c8005001a 0xe2c058400d8012)))) (q (q (q (w 0x2ec26585a700a2 0x14006802d0012 0x340168add01aa 0x17406a8419000a) (w 0x40423e8c66800b 0x2bc4c589eb0472 0x6ec4ff80230042 0x1406a8bc9098a)) (q (w 0x32ea006c00900ba 0x1314011801b0042 0x354004800d130a 0xfec3af4005800a) (w 0x263b188ff0eda 0x2822006caeb07cd 0x1f440080770e66 0x204c42686ed12a6))) (q (q (w 0x560028799047e 0x2c9a00dc07d06b9 0x277c3f78af90622 0x2d344ff84c91086) (w 0x6c3e780fb109e 0x136c38980150a16 0x204c41787db01aa 0x560028799047e)) (q (w 0x1f43a887331985 0x5456b843101d2 0x144098799047e 0x1f3c11d888e802b) (w 0xf3c333884f053a 0xff441886271412 0x2c44427401b8996 0x213410f8b4d0f9e)))))) (q (q (q (q (q (w 0x200403b87330036 0x35400a84cb00fa 0x86200ac0051026 0x27b43cc401b80fa) (w 0xcf419a4049800a 0xde41bb827d04ea 0x228c4c78667059a 0x7343e7823b111e)) (q (w 0x20bc3ed8781109a 0x1dc3998801107a 0xa4c45f405d80fa 0x1ccc02e821f079a) (w 0x132c03e880100ee 0x5400280d50092 0x6ac08a401590f2 0x62c09a814e8093))) (q (q (w 0x14e41a3405d8312 0x2c605d837c8153 0x21f207dc4d90b4d 0x10a4280411583fa) (w 0x2ec1e2414f884e 0x43c4634151856e 0x6b615e80b08357 0x85a0e6c35f1611)) (q (w 0x176428e41d79326 0x278a13ac56d15e2 0x9f60848103041a 0x212a146c4611865) (w 0x2052149c5b30b56 0xaa642287f107f6 0x2972158c2d50585 0x16b442442b78002)))) (q (q (q (w 0x1b543b642c18b56 0xeca163c7630ebe 0x1b52166c0010142 0x19b416642e38662) (w 0x151436a42fb90d6 0x1e9c033882285ff 0xd1e1968a3a866b 0x41a7c9310819)) (q (w 0x41a7882486bb 0xdb65058566869f 0x1c921bec5850e09 0xe0e40288131482) (w 0x20521c5c09f04c1 0x115c2bf438f8b62 0x15fa1ccc001055a 0xe1c35a43af813a))) (q (q (w 0xf5e01f84788773 0x29c21ccc1490731 0x9941f343db884a 0x2eb41d843fd84c6) (w 0xab40a485af0912 0x44f789270c4a 0xfc454840c8807 0x2d5220fc0010622)) (q (w 0x1cd2217c7f105c6 0x1f43db824d00f2 0x10fe00082b7104a 0xd3e4128a6d069d) (w 0x285422dc66d07f5 0x159c4b3854c88e3 0x11de00086eb131e 0x295c20b82df0019))))) (q (q (q (q (w 0xc2c0e3852c801b 0x21c44b3835b060e 0x1bac1f8864d1232 0x27e20e3c0010b46) (w 0xf2c1be42e785ce 0xdf616c86e686b7 0x29aa1f8c92b042d 0x2ea451d44a38826)) (q (w 0xb7c5c644cf9762 0x5ac1be44d185b2 0xb9c47444f385aa 0x1bac48c85fb1352) (w 0x2054108823b0b46 0x311a173c0010eea 0x24c417344f788de 0x10fc3f888250796))) (q (q (w 0x277452342b7856e 0x10fe0008b0c85cf 0x15da07cc0f90af5 0x1b641c289a504e2) (w 0xc3c21f8a050662 0xb3616682c689f3 0xd0c53e854b0d65 0x151a27fc001061e)) (q (w 0x1f8a290c109084a 0x17fa296c0011562 0x15dc2418a2b04e2 0x1b844d289ef13ca) (w 0x2814250830f0db2 0x16c0134539855a 0x150e2ac85da8a83 0x152e16c82e119d1)))) (q (q (q (w 0xe142b4843d0a35 0x153e0008be48a9b 0xa4c42745538b42 0x155636d8ab28527) (w 0x1d8a2bbc4770ebd 0x25a440f458588ee 0x21c40f78a228b43 0x263c40245af8d0a)) (q (w 0x17265fb86d48b67 0x263a2e5c001141d 0xab458745d98002 0x10641718a248bb7) (w 0x1f417a45e1908a 0x179e00088c08bc7 0x17a63f082fb0ebd 0x115c1fd87430ed9))) (q (q (w 0x223c2fc86eb1352 0x1e922f8c0010476 0x2e7a2ffc81300ce 0x2cf439646258b82) (w 0x1b5448a881d1086 0x263a336c001111e 0x19fe00088050bae 0x283a341c625056d)) (q (w 0xf2c3f18079149e 0x1a96000823b0d13 0xe0a353c3cb0cd9 0x26d41e586a70002) (w 0x1a94353c0790707 0x1a0c20c85e30662 0x1f8a341c2110476 0x1d12352c0010d76))))))) (q (q (q (q (q (q (w 0x2ac440e86b5963e 0x1bac44789a9122a 0x1b264da80010476 0x1d141f98149075d) (w 0x1b221d7c001103a 0x203a364c6a500f2 0x1b24358c8050d62 0x1cfa352c0010d4a)) (q (w 0x18863f187e10c42 0x1a9634183cb0d49 0x2102344c0010d11 0x1b5448a881d143e) (w 0x26d400083cb111e 0xf941f182e70662 0x19fa344c23b0d12 0x8ec1e5868900f2))) (q (q (w 0xadc3528683136a 0x43fb87ea8d13 0xcc4341823b0d4e 0x84434484190bc6) (w 0x8ec42e875e8bc7 0x115e0008457136a 0x115e22b89b50be1 0xd8c22b819d1019)) (q (w 0xcc426582c70656 0x98c16c8b550522 0x189420c8bf507d2 0x8ec1e585c11282) (w 0x178c4da8211056e 0x1ac43f0419d8002 0x178c1e5819d08ae 0x27e43b2419d8002)))) (q (q (q (w 0xb3222bc81d07e6 0x21c43642cd8476 0x1064166833105ea 0x17e422b898f0c4a) (w 0xf2c375888f1352 0x178c4da82110476 0x1e92043c001056e 0x175c12781f100f6)) (q (w 0xf2c2d1898f10e2 0x201400088130476 0xbd2043c9b5010e 0xcc4173807b0832) (w 0x245422b8ab1059a 0x8ec375888f1352 0xf941e580010422 0x178c4da82b707c6))) (q (q (w 0x203a0cec087033a 0x1f8440988050c2a 0x8ec1e58087033a 0x6540c440878002) (w 0x8ec4488456833b 0x435d424f8002 0x179c4ff89b2859b 0x2fba043c087056e)) (q (w 0xb9e2e084ad098a 0x105c16f8bf507d1 0x98c63f42f594ae 0x1d7c187876e88af) (w 0x8ec58087448bc7 0x2a7c40f45e78002 0x6944d0841908c2 0x19d431885df042a))))) (q (q (q (q (w 0x1d1404e83fb12fe 0x8ec40e88050fc6 0x8322f8c0010a66 0x2a414081cf00f2) (w 0x2bc44c1807d11f6 0x1502054c5bf0a66 0xb8407689cf0a96 0x1db4494876e8a83)) (q (w 0xfda2a5c2fb0e6e 0x152c3b1893306c6 0x22c2f480690a5e 0x5a447e8541011e) (w 0xb6417081cf046e 0xcc41b083e90502 0xac411d84610a9a 0x15a44c181eb0be2))) (q (q (w 0x2f41e585bf0a66 0x84415b80870152 0x1d7c1cc876c811f 0x2c7408780970ec6) (w 0x8dc076832b02d2 0xb64170820711ba 0xa040d288fb0392 0x150c5fa851d07d2)) (q (w 0x260c1e5808f0832 0x2a42df853315e2 0x84415b808708ae 0x1aa428e408f8002) (w 0x23c44f84670832 0x15a42ac89830422 0xadc04385bf0a66 0x169c24581c4811f)))) (q (q (q (w 0x16fc03e80e1041a 0x16ec545863a812f 0x1e404b40bd903e 0x201417d8764812f) (w 0xa6c1988097059a 0x260c1e5808f160e 0x16fc299856915e2 0xee2043c2b7010e)) (q (w 0xcac1d7808f936a 0xadc0438211005a 0x134204bc0010796 0xb3622b85c105ea) (w 0xfa416680970b65 0x8ec1e58941136a 0x21c1b283870422 0x25e00082b70b82))) (q (q (w 0xcac28d814908a9 0x2a4c46e83310a4a 0x8ec37586d51156 0x20741f987e30422) (w 0xe7439381fd0002 0xe1c1e588191046 0x26d41f285c1010e 0x1e8217dc2b7012e)) (q (w 0xb8c41443639192 0x23a171c7e513ba 0x21c17d80010796 0x13141ed8a54811f) (w 0x20241ce867e85f7 0x26d417d808f0733 0x8ec1e5809707ca 0x1f8a047c087056e)))))) (q (q (q (q (q (w 0x1bac4d4881d0d6a 0x25e000823b0796 0x25a17dca2f0e95 0xe1c11d83cb0bb2) (w 0x25e043808f1366 0xcc44578b330949 0x207c2f3881b013a 0x26cc11d88230e8a)) (q (w 0x25c17a85d90002 0x26cc1c3823b0796 0x25e04382b7011e 0xf2c04b899f1009) (w 0x25e0008087070e 0x1f40d2861f0f4d 0x22ac19885250a3e 0x8ec1e5824f0daa))) (q (q (w 0x7f4000881d0fc6 0x206a127c8230e4e 0x7f4127890b14c6 0x207c44f839d0e4e) (w 0xe1c11d88191046 0xf9404789b3010e 0x93e00082b7012e 0xf2c1cec0010dd1)) (q (w 0x23c4d980870476 0x25c1f28399049e 0x8ec1e5808f1366 0xcaa047c087056e) (w 0x7f443940979382 0x69456989a0849f 0x5242ef832b042a 0x2741fd857f0cea)))) (q (q (q (w 0x1f8c40e874507e6 0x85600082110b7e 0x19e42ef840303ad 0x102a0ebc1490d0a) (w 0xbea1ccc0010b7a 0x27ec31041d783ae 0x146c1988cb10762 0x75c19589cf0832)) (q (w 0xe1c1cc8679124e 0x16fc29982150422 0xf2c15b8087011e 0x18cc40241d78002) (w 0x75e000808703ae 0xab41d885cf0ce9 0x278c414833103d6 0x206440487e513ba))) (q (q (w 0x8ec1e581d7113e 0x23c1cf82b70b7e 0x18aa0ebc001010e 0x72c10b851f1312) (w 0x12644f5846b0286 0x14cc48084c508de 0x243a0e5c001013a 0x25fc31881cb15fa)) (q (w 0x42998745013a 0x41c3823b141e 0x72c25488048397 0xfa416c82df05aa) (w 0x16fc29983650502 0x23c1e582b703ae 0x20620e5c001010e 0xe7c0e5889f141e))))) (q (q (q (q (w 0xadc0438387011e 0x21e000823b0796 0x22042d188711995 0x23ac36a408f8002) (w 0x2cbc0dd8b608397 0x856000855483af 0x1b5454985251701 0xade15686eb14fa)) (q (w 0xbee2ed8a011409 0xada1dcc00113f9 0x110453542b78002 0xb0414943db870a) (w 0xb0621788448527 0xfde01f85e50c61 0x9a201c923126d 0x235421b442f80a6))) (q (q (w 0x10bc0ab807d0f9e 0x107a220c8dd0b86 0xcac37f87c1055a 0x115600087bb0f92) (w 0x22040d28a310c3d 0x1f42e182230e76 0x42208455173e 0xf9c1358bb08917)) (q (w 0x12961fe83650756 0x1e2c5d8823f0cfd 0xd1c24584411012 0x21c1e580e501ce) (w 0x31406080c70562 0x1f02062c3eb1262 0x1eec3ad86ff0d46 0x11062a28aec81cb)))) (q (q (q (w 0x396441854501c9 0x39407588830881 0xfac06380870796 0x156426740e5818a) (w 0x220c3df44418b86 0x1104063808701ca 0x11dc3e740e587d6 0xd8a245c75b0f82)) (q (w 0x1d921b1c7e3149e 0x329a254c0011232 0x8940a180010342 0x21c1e5810f08aa) (w 0xfac49880c1018e 0x406289cb194e 0x88c0dd807e8343 0xf2c0d080eb0916))) (q (q (w 0x24c406080c7010e 0x3144e583eb0882 0x7c403a41a181ca 0x1efc4098c5b0f4a) (w 0x3944e58ca70342 0x30406380870882 0x406283eb1262 0xb6404684a48183)) (q (w 0x236060836507ce 0x1dd444181bd0f35 0x31404687f10fa2 0xfac04380c71262) (w 0xfec01c85ea811b 0x269449382ed0762 0xab4188840d0cf2 0x10c437f40c18002)))))))) (q (q (q (q (q (q (q (w 0x1de405f80d10182 0x45c340c58f72 0x98404f83fa81cb 0xe4c1cb865d060e) (w 0x193450e89190daa 0xdf461841a18002 0x6843e785c3099e 0x151407286ff032a)) (q (w 0xf2c1b880c50eb6 0x1f1449884c70a16 0xab43e087d10f86 0x21c1f587bb0f92) (w 0xc460558980818b 0x1be21cbc5770fdd 0x1db43ae87550182 0x1c4c38481a0899f))) (q (q (w 0xe5c26786a30e1a 0x41908371066a 0x2fc28583cb0343 0x23406283111262) (w 0xca1cbc08707d6 0x1ec555857902ae 0x10b2019c11f1852 0xe5c412884f14da)) (q (w 0xc441e580330642 0x41f5808d018a 0x170c0a78bb0872f 0x131c1a38397029f) (w 0x241c981fa872f 0x263b98767058e 0x240fdc477038d 0x1f54183830b1352)))) (q (q (q (w 0x142c32689190dd6 0xf2c49883210a76 0xe4c1c544d18002 0x1dd442782a90daa) (w 0xc2c4d48833108a 0x246437584d1060e 0xc8429d850b131e 0xaa600083cb1262)) (q (w 0x11aa1c5c11b12e1 0x25d454e83a708ee 0xf2c01983210716 0x220c11682291262) (w 0x8b426084dd0067 0x131c1cb81951106 0xfac04680c50622 0x2014498835a818b))) (q (q (w 0xca1adc0010fc2 0x15141ad8195124a 0x20543df88050622 0xfac04383cb018a) (w 0xce000808d098e 0xf2c3e885b108a9 0x7449e8226818b 0x1e439d88811462)) (q (w 0x2e7c05580e300fa 0x11c20cac0011262 0x6840dd8315012a 0x1f8c40e87070eca) (w 0x43c498850b104a 0x24c40d088de86b7 0x1ec547438b8002 0xe2c00088990cf2))))) (q (q (q (q (w 0x6544e58ca706b6 0x449880bf0a16 0xf2c0628347029e 0x23426383eb010e) (w 0x1e457640c58066 0x422d80d6829f 0xf2c0a7848a832b 0x1f442d8803311d6)) (q (w 0x2154220414f810e 0x1f140a783479762 0x419a414f810e 0xcd41b6875e866b) (w 0x1bac4d4800886b7 0x12a4183830b131e 0xe4c13040098002 0xd6c0de80088617))) (q (q (w 0x329c19a850b06e2 0x24c406284311396 0x41e583eb0066 0x23340108c5a8013) (w 0x66409d80608043 0x89c085801d0cc6 0x30c11480cb045a 0x240dd85210042)) (q (w 0x53c062808d07d6 0xf9c16c84a48013 0x2422083650746 0x23600085fe8013) (w 0x204c046807d0b09 0x20141a3878b047e 0x244048815071e 0x2352004c0330796)))) (q (q (q (w 0x1f2436a803383a2 0x220a046c3cb0f76 0x11da062c311018e 0x1fc43f7875f0a8a) (w 0x2072065c9450fc6 0xdc4154414f85fe 0xfac04680c50196 0x2bac5128331010e)) (q (w 0xf2c00489450832 0x32c057821e8197 0x289419883eb011a 0x10645758087128a) (w 0x72c3e4408d8012 0x19b41b140cb8f76 0x75c44081cb80f2 0xd6a10fc9450832))) (q (q (w 0xcc44a282c7037a 0x272c6538419144a 0x2894198821f0002 0xd8a10fc41903ae) (w 0xcc41e580790706 0x23410f80ca8553 0xf2c4a28a250662 0x2420c8aeb010e)) (q (w 0x32e2e188dc811b 0x934390421f811a 0xbfe00087e30f42 0x2112188c6d51039) (w 0xc443ea86d5038e 0x71e49885490a16 0x263c000834100e9 0x71c1988b55070e)))))) (q (q (q (q (q (w 0x329c17f80011262 0xff410f83cb1102 0x404680790012 0x6940ed408d80fa) (w 0x2d5429189210682 0x1e9c18883310dda 0x71e00084191036 0x2344e5800110bd)) (q (w 0x19ac40e408d843e 0x87e00088250fc6 0x201217fc5c309ed 0x3143b1854508ee) (w 0x204c1c788150796 0x248407c88ee866b 0x1bac376811312ce 0x1e2c0eb823f0f4a))) (q (q (w 0x2bac1e58813066a 0xe3c40587bf102a 0x11bc05940f98002 0x170c265850106fa) (w 0x1c92059c2df05b2 0x1d8a126c001049a 0x9361268079037a 0x158411081630a11)) (q (w 0xbfc5298c67045a 0x6ec57b8b2f13ae 0x2cc3c5824d0f4a 0xf9c40282d905be) (w 0xe3c07c85c30a6e 0x2bac04687e10f7e 0xfac04380090832 0x1b641508a2a8013)))) (q (q (q (w 0x1a7c4f789150d56 0x236000830f0942 0x1f0404684a30bb5 0x1f2c3e7843f0662) (w 0xf2c3dd87c90fa2 0x18f4010408d928a 0xe2c41240b3965e 0x3e619089450342)) (q (w 0x88a0d0c5c5139d 0x18c07c42a1815e 0x31c113801d01c6 0xb8415080c3045a) (w 0xd8428c83e705b2 0x142c1e585a707b6 0x2340d085c5017e 0x3e604383eb0012))) (q (q (w 0x209440e82b7103d 0x1e41ad898f066b 0x3e41c383650756 0x6844a283cb1102) (w 0x3e6000800907fa 0x272c4fb81ab194d 0x1f42b2813b0286 0x31c6148adb1572)) (q (w 0x110c0618229045a 0x251407c85a70042 0x2404681a10b8a 0x3e6000808707d6) (w 0x21020d5c9450395 0x246436a81cb861e 0x25141ad8335068f 0x22040d580011102))))) (q (q (q (q (w 0x2bac51283310166 0xf2c04681a101f2 0x1f02046c009010e 0x1f243e887cb0a72) (w 0x85207cc4d50f76 0x68649887a1047a 0xbec40f41ab8796 0xaea17dc825103a)) (q (w 0x1dbc072870f0322 0x1742b742bb8aa6 0x36420480350a4a 0x1a1433d85fb12ce) (w 0x21143b68841143e 0x421282bb055a 0x82c005809280bb 0x2ae402e82fa8577))) (q (q (w 0x220c222843d045a 0x24c41e58c5f070a 0x3144e7841309aa 0xcd6061853480bb) (w 0x1721adc5191106 0xd6c06281ab0642 0x10ba02ec3cb01f2 0x86c03f80c58156)) (q (w 0x156c170851f1106 0x109402e83a31862 0xf2c07c89cf06b6 0x47c2ae8c2880bb) (w 0x273c1ad805d026e 0x121202ec3cb01f2 0x6ae3f887e91406 0x1c0205ec3410179)))) (q (q (q (w 0x13ea1adc4d50236 0x8b4085836d89aa 0x14dc1f3826b1106 0xf2c07c805d15d6) (w 0x23400482b1010e 0xc3c48d405d87d6 0x1f243e887cb0f82 0x21c451a40f98f76)) (q (w 0x6ac10586a10e42 0x89428b81430ade 0x1fac20980af1316 0x54c60a41ab9572) (w 0x10f462f87a10356 0x1c1a0d5c021070a 0x5ec01f870f117a 0x10c412a863110fe))) (q (q (w 0x15bc0f5820b00fe 0x317c55c898b0a2e 0x40a18881194e 0x6ac0108c1502a6) (w 0x3e44988385087a 0x21c00483eb00ba 0x28d20d5c08d0796 0x1fac3d08721122e)) (q (w 0x2c521c1c0010fc6 0x207c1a085db0d2e 0x1cb21c5c825103a 0x2a943d78841146a) (w 0x1a1433c887113de 0x8940a1838b0816 0xe1c2098931015e 0xab40e5438b8002))))))) (q (q (q (q (q (q (w 0x72e00082f105de 0x2204653838b0705 0xe1c49883cb0042 0x3e40d580010746) (w 0x241f5808d00ba 0x20920d5c3cb010e 0x1464150438b8b42 0x241f580f90356)) (q (w 0x2aca0d5c3cb010e 0xa8649887870806 0x9c40f58bdf0395 0x146428b83850ade) (w 0x38c01a801d044e 0x72e20982fb1262 0x145c005810f0629 0x1fc105856f0126))) (q (q (w 0x24c44408ca70396 0x21c07c82a108d2 0x7a2005c0010796 0x24e0dd804f023a) (w 0xf2c04380f90016 0x72e0008cbc8017 0xbea18ac3871979 0xe1c1d183830396)) (q (w 0x32406189310016 0x24c4408ca7018e 0x6ac11682291572 0x241f5841301f2) (w 0x17404683cb010e 0x100c502400b8002 0x72e1e582a08357 0x1c1c1568a8b07ad)))) (q (q (q (w 0xbee000881d103e 0x9540bc81eb1491 0xd7434288710c32 0x42c23482fb0a5e) (w 0x67c007814302a6 0x1e434980e7044a 0x465389310156 0xbec0758062833f)) (q (w 0x1fc0a1801d02a6 0x220465380af044a 0x138c26740eb8002 0x434096813115e6) (w 0x1fc64585a50892 0x740a9810b08d2 0x2fc1e580af044a 0x67c075853704d6))) (q (q (w 0x14dc17082d91262 0x9ac1e580f90396 0x840008881194e 0x207a075c3cb01f2) (w 0x24c4412881d0356 0x14bc0008918825b 0x24c4218812d0263 0x329a0d5c001194e)) (q (w 0x4b60008881025a 0x1c3c38684f90e29 0x50c00e882700c6 0x1fc15d805a80c7) (w 0x4b40858063004e 0x220465385371262 0x8b444081ab0002 0x2dac2d28c4880b7))))) (q (q (q (q (w 0x8b429b805b0216 0x3ac06180c9018e 0xb8416c826b0396 0x21d202dc3cb01f2) (w 0x41a087650086 0x329c1c185d90193 0xe8c01083871102 0x22041c1819f0002)) (q (w 0xe1c29b89310042 0x3ae13583cb0746 0x259c48a857b069d 0x4340be86110c2e) (w 0x146c23485250896 0xe044eb84310216 0x14dc49880e3006a 0x322096c001194e))) (q (q (w 0x2204653812d197a 0x415083871262 0x4b64eb8af68193 0x30c11680c70192) (w 0x9ac07c805b01d6 0x1740058aeb07ce 0x21c1e5808d07fa 0x2e00482b107d6)) (q (w 0x201202dc45104fd 0x203c250805d8dde 0x2c3f08815101a 0x1f2a005c0090796) (w 0x1eec3e487d1087e 0x53a046c2930796 0x8542f087d503f6 0xc6432382a9058e)))) (q (q (q (w 0xf2c44180c3018e 0xcc404682930a16 0x21c1f58009144a 0x3ec005841915d6) (w 0x236004800b0b8a 0x149403c8b2f0491 0xc3c51f8a390bae 0x1284229880509fe)) (q (w 0x203440788131016 0x2343f088150f7e 0x2404383cb0526 0x3e2046c00b0832) (w 0x102c40f40c98796 0x444782b7122a 0x3160ab80c481d7 0xe1c19081f301d5))) (q (q (w 0x3e62ec881c81d7 0x3ac42583431049 0xc840f9838701f2 0x3e619086d481d7) (w 0x3e4420830f0ced 0xb041988311058e 0x31419080eb16aa 0x7cc17083fd0562)) (q (w 0x106457583e70342 0x2400580870192 0xd1a062c3cb07d6 0x2d54075c3310002) (w 0x3ac28d40f983e6 0x10642d380f90ab6 0x13640f981c703e6 0xf2c0d080c51102)))))) (q (q (q (q (q (w 0x2400583fd011a 0x6ec19a8020811b 0xa84031821e818b 0x3fc05780c7044e) (w 0x169c25e8c670042 0x14940dd81f30796 0x136457b8331165e 0x106406289cb194e)) (q (w 0x23403e812d0002 0x21c1f580090192 0x2bac1f382e105b2 0x172005c00b0832) (w 0x205425087e10796 0x24005880d101e 0xf2c03c84368013 0x1d6a005c0870f9e))) (q (q (w 0x23540f8800b0ace 0x21c3e087cf0f3a 0x151423b875a8017 0xf2c3e0800b00fa) (w 0x21c3e887cf0b56 0x18e000806680bb 0x23616f82d51331 0x3161b0836516a9)) (q (w 0x3404680c987ce 0x3ae02e800907fa 0x12ca07cc0010c19 0x57424c414f83e2) (w 0xf9c16f82d5033f 0x13141fe805d018a 0x151a0d0c009001a 0x88c11382290926)))) (q (q (q (w 0xcc42498a248357 0x25406183b30442 0x72e00083cb0356 0x14640f9c15d0935) (w 0x45e041fb96aa 0x7c41a18848842b 0xe1c10a83411416 0x7ee1e5888103f6)) (q (w 0x1e843d88a1f0f4d 0x169c0fd81ca842b 0x245410a86eb1352 0x3144408945111e) (w 0xb5400083cb0b8a 0xfac06283e705be 0x2400683fd00ba 0xf9a0d0c0eb0342))) (q (q (w 0x23320e5c26b04da 0x67c0d584930186 0xf9c0eb82df05aa 0x341fe83eb018a) (w 0x4da0cfc1bb0012 0x6820d5c36106d6 0x17602e80eb033e 0x1262075ca1f0f95)) (q (w 0xb5416f84c50986 0x2614195811301d6 0x1f1c3e087bb0796 0x170c07541a18002) (w 0x226430c86790342 0x1e743e088d50b46 0x17404383cb0f76 0x2400680c507ce))))) (q (q (q (q (w 0x3ae000893107fa 0x150a047c931011d 0x22f20d0cb550a2a 0x23404741d783de) (w 0x3406283e701d6 0x7da047c00907fa 0xd841b58c5f15e2 0x30c41b5854281d7)) (q (w 0x72e0e583fd07ce 0x7de004845f00b9 0x287a0fdc4c509e5 0x29140a1817b131a) (w 0xf2c0d0807d0936 0x1f2c4c2832b0f76 0xe1c1a142158002 0xf2c4c288eb042a))) (q (q (w 0x5ea10ac7bb0f96 0xb5410a421f948a 0x1f040fb81cb05be 0x341fe805d010e) (w 0x2aba0e5c08f0012 0xdf40fd8495009e 0x23416a82df098a 0x6860d081f283ef)) (q (w 0x124c46680c315b5 0xfac2d381a1025a 0x7dc16a82df07fa 0x3404781ab07ce) (w 0x30e0e5800900ba 0x151410f815b0655 0x1864000814300fa 0x1f043e58a1f0d0a)))) (q (q (q (w 0x23c04383cb0f76 0xb7c24c805d0b86 0x3141f382d50b4a 0xff4004800d0186) (w 0xb7c16a849902ba 0x30c2d280c507ce 0x176004800d07fa 0x1efc046824d0f15)) (q (w 0xff400688050192 0x21c3f08009071e 0x532047c05d0f4a 0x17f430c810d0c16) (w 0x7d434284a71852 0x287c37781eb03f2 0x7da061c23f117a 0x1c94061880f0b86))) (q (q (w 0x11ec1e5819f00f6 0x201440a877d100e 0x2343c587e1001a 0x1efc04781ab07ce) (w 0x2602e8009010e 0x103420583070615 0x19741fa83fb00da 0x1b5444c888f0cf2)) (q (w 0x1f0c1e583710f9e 0x23543dd87c90f82 0x1722006c001125e 0x1f6202ec7c90832) (w 0x1b63dd875b148a 0xe8c20585af0e3d 0x43e083cb070e 0x30e4e7832a811f))))))))) (q (q (q (q (q (q (q (q (w 0x2dc40f587cb117a 0x1e741e5808f1306 0x16fc49788d50f82 0x14cc02e80010a66) (w 0xf2c46a892f001a 0x1eec3df80090a16 0x114c1f6400d810e 0x32616687cb00bb)) (q (w 0x1f2a096c0c507d1 0x2fac24f887b00b6 0x1eec1e58a57050a 0x2404387c5113e) (w 0x18e42ee86dc80b7 0x71411b825102d2 0x150c0f584ad0d5a 0xf2c22b808f1306))) (q (q (w 0x24bc29985bf0f82 0x9fc3e5408f8002 0x714228846d093e 0x2bbc55c89830ad2) (w 0xf9444f89e11862 0x1f141e588d5011e 0x14cc2df87c10f3a 0x3400586c101c2)) (q (w 0x2e00480870f76 0x202441885b705c5 0x1d60008074801b 0x304a047c0010dd9) (w 0xcc42d185230c46 0x53600083cb0daa 0x1d444218bab0ee5 0x442e419f8002)))) (q (q (q (w 0x1cfc3af80990343 0x189400440998fc2 0x7ce03c83628397 0x44248bdd1045) (w 0x7cc4da83cb00c6 0x1d92031c1cb0796 0x43a2881d1756 0x178c509874c83eb)) (q (w 0x1bac48c89a9061e 0x25ec42041f78002 0x67c0f881f503ee 0x7c44bd419f936a) (w 0x26d4409880f100a 0x72c0318099033e 0x1ec2031c9b50796 0x1ed43d386250c2a))) (q (q (w 0x241e580630f42 0x19c3d040638002 0x2d5a0cfc0010fde 0x436a898f0662) (w 0x7c4089894e8397 0x210c0008ca703eb 0x71c1e581cb106e 0x202a0e3c9b50796)) (q (w 0x67c0e3881303ea 0x115c14884cb194e 0xfa416c85c1001a 0xf2c004841917ea) (w 0x360008063136a 0x1e943d381cb0f5d 0x115c4da819f001a 0x262006c0630796))))) (q (q (q (q (w 0x298a04cc9b503e6 0x207c188833116ae 0x26d4411881b12da 0x174420419f8002) (w 0x67c0e58843106e 0x174402419f936a 0x67c409880b101e 0x18c006809908ae)) (q (w 0x2f743d8400d8796 0x18a419040638f4e 0x153c03c83aa8133 0x67e1568a1f0cf2) (w 0x1d5c0cf823d0f61 0x273c2d388dd018a 0x190c44083210132 0x115c006861d1336))) (q (q (w 0xbd4004400d8796 0x2c540a786348133 0x1f9c22987a1063e 0x71e3f78a0b0fd6) (w 0x26d442481f51071 0x18d4089814e83e7 0x22f458a881b10c2 0x22343b9414f83e2)) (q (w 0x208c45e8a3100f2 0x71c1e581f3029e 0x1ec20f9c001136a 0x1ed43d387ad00ba) (w 0xb3402ec1c703e6 0x26141f48ca704d6 0x26400483cb018a 0x422b89b5001a)))) (q (q (q (w 0x26d41e5805c83e7 0xfa40468ca70b82 0x7cc04c8457018a 0x4005800d0012) (w 0x2204046812c80bb 0x3404c845700ba 0x18343f7400d8016 0x1834411405d8002)) (q (w 0xe745f1412d8002 0x22f440788410daa 0x2f7442441f383e2 0x2e7c09681f303eb) (w 0xa144da83cb00ba 0x341188973113e 0x2c4e78ca70012 0x1da43d8405d8002))) (q (q (w 0x1e843da87a70c4a 0x400489b500ba 0x403387ee80bb 0x329c4da807480cf) (w 0x1d646e800103e2 0xa6c2c489350a11 0xc141c387130a36 0x24644c7841f0662)) (q (w 0x210c41182ad0daa 0x329c03380751026 0x25cc4da83cb11ba 0x10640dc800d0462) (w 0x4005800900ba 0x71c441878680cf 0x5344204075936a 0xf2c0f8814f101e)))))) (q (q (q (q (q (w 0x329c09681f50832 0xf2c03380751106 0x340058231136a 0x176000805d0012) (w 0xfec130809f0eb1 0x26a41838393198a 0x1b54375842d131e 0x1ed43d487a70f5e)) (q (w 0xdc402e87a50f42 0xa3c4da850b0796 0x2c1188973113e 0x1760008009001a) (w 0x2c02e8231182d 0x1fba02ec009001a 0x329c09680f903ea 0x26d411883cb1106))) (q (q (w 0x19e00080090b82 0xf2c03380630f41 0x170400689b50016 0x176000800900ba) (w 0x8c402e88831101 0x360058009001a 0x1d9202ec1350ef5 0x207440f87071466)) (q (w 0x150a031c8050e8a 0x273c20c851b13ae 0x115c29985bf11ba 0x9d2033c009001a) (w 0x1a6403ac51b13ae 0x342df85a70a66 0xd94075409f8012 0x4ec023806481d7)))) (q (q (q (w 0x10ec55c83ef0aca 0x1f8c2de838281f3 0x2bf41fb8b0a825b 0x207c3838a8b07e6) (w 0xe1c09685cb103a 0x3e41f7856903d6 0x329c29985bf0876 0x27c03a800109b2)) (q (w 0x8ac03383cb0b4e 0xb642998281045e 0x16fc07583e905c2 0x1d6004800d0016) (w 0x42c23788cb07dd 0x172c031409f8b7e 0x159409d812d00d2 0x11a457883ef070e))) (q (q (w 0x3e607685330b7e 0x292c18d81d7041d 0x8bc115892d19b2 0x4b407c80fa825b) (w 0xb641708075013e 0xfa42c7822b045e 0xf2c13e80eb0502 0x3429985bf0016)) (q (w 0x40338ca70012 0x1d6510828080cf 0x14cc2df800b018a 0x27e22b8009001a) (w 0x27c2a6836100e9 0x15644c18af10412 0x16fc00580670746 0x19e004800d0a66))))) (q (q (q (q (w 0x183c4e784190b71 0x16fc03388810642 0x2f2033c009001a 0x1d60008387141e) (w 0x1d404fc04715e5 0x2f61e58451027e 0x206c0898afd1345 0xd4075ca0f0f4e)) (q (w 0x3ee4eb851e81f3 0x3ec10e80f901c5 0xe1c4408ca701de 0xfbc09d809f0002) (w 0xf2c22f805d017a 0xe8c1f489851102 0x8ac1178ab915e2 0x26422b80c50502))) (q (q (w 0x16fc03380e10016 0x27e00680090a66 0x2f6262846f0a01 0x1d62288ce900e9) (w 0x4ec034810f01d5 0x2f402e807507de 0xe1c1d1809f01da 0xb641708ab915e2)) (q (w 0xfa42c7822b045e 0x329c22b80c50502 0x2c1e589851102 0x38404c85330b7e) (w 0x4004800d00ce 0x22c05780cc80bb 0x10640b882750112 0x119c23687d3097e)))) (q (q (q (w 0x8c44b98c310ad2 0x2ae2033c5bf0a66 0x38425a849108fa 0xf943e98aef00ce) (w 0x8c44b9889f0a66 0xf941f18c570b7e 0x24005800d00ba 0x23ac5cf81ca8017)) (q (w 0x1eec3e785b711ba 0x9c41988b7c801b 0x153c42983b106ca 0x287c33c89a5124e) (w 0xab41e5800d0f96 0x3600087c10f76 0x16dc2a28bab0eb5 0x1cf43dd87c90f9e))) (q (q (w 0xd942a7405d8002 0x1f2c50f819f0cf2 0x115c02e800d0b82 0x2c00483cb0f82) (w 0x1f243df87bb055a 0x2e7c002400d810e 0x1f043e785b70002 0x16dc2a78b7480bb)) (q (w 0x19e000830f0f9e 0x221445e80c30f8d 0x19c1d0871f03fa 0x1f3c02e87cb061e) (w 0x1f2415680010f82 0x22f404b87c680bb 0xa6438f81fd110a 0xc3c03383a10546))))))) (q (q (q (q (q (q (w 0x1f0402e85c10f96 0x1f24156800d113e 0x1f143df87bb0f9e 0x2c00480870796) (w 0x1a64059400d8002 0x93c296405d8b4e 0x19e4da87ef0e42 0x19c034813100c5)) (q (w 0x4ec10189b501da 0x181c0858c29026a 0x842c6822b045e 0xf2c4e7807d1396) (w 0x9ac2d381bb0012 0x6ac1f482e105b2 0x176005800d00ba 0x3402e84190165))) (q (q (w 0x161c4c5405d8016 0x8c401040638376 0x34031805d00d3 0xfa2006c00b0012) (w 0xbd43e380c50192 0x241e587c108ae 0x1f3c3dd87c5001a 0x16c002405d810e)) (q (w 0x34005805d0f82 0x404387cf0b6e 0x354340876480b7 0x272c0bb89b300ce) (w 0x55202ec00100fa 0x1ec02e4063845e 0xf2c17a83e9011a 0x3400489ff0356)))) (q (q (q (w 0x16c034800b00b6 0x2a2006c0090016 0xcac475806d062a 0x342df83cb139e) (w 0x1cf449787bf0012 0x16e00080870f82 0x2a40f5854504a1 0x19d41c388711306)) (q (w 0x146c19883b1164a 0x14cc1e5805b0832 0x1eec3df87c9055a 0x24006892f0f82) (w 0x268202dc001010e 0x15a4233841903c6 0xf9444f8c311306 0x14cc2df800b00b6))) (q (q (w 0x21c3e28009001a 0x19cc63c854280b7 0xf2c3e0845705ea 0x261447580870a66) (w 0x2400685bf00b6 0x310c14a405d8002 0x278444f8c3115de 0x1f1429985bf07ca)) (q (w 0x2c043805b00ba 0x2ae202dc009001a 0x84115822f0126 0x275c4c1405d814e) (w 0x17420c8063009e 0x16c29980a7026e 0x26004800b001a 0xdd2005c00101b1))))) (q (q (q (q (w 0x4207400d8002 0x16e000840a809f 0xed202ec00101ad 0x41d840638002) (w 0x1a6000837880cf 0xdda036c00106f5 0x41db40758002 0x22600082ec810f)) (q (w 0xbaa045c00105dd 0x4178408d8002 0x25e00088948127 0x255a04cc0011125) (w 0x4442409f8002 0x2a600085a2814f 0x2902059c0011655 0x465340bd8002))) (q (q (w 0x31600086708187 0x32c2064c00103b5 0x435940cd8002 0x366000847881af) (w 0x91a070c00106dd 0x453e40eb8002 0x16000800481f3 0x2fca06ac00101a9)) (q (w 0x447c40fb8002 0x4c60008954825b 0xf3209ac00109e9 0x400a413b8002) (w 0x564a88c628003 0x1a209fc5a90b4d 0x16a45cf414d8cce 0x14cc4848014829f)))) (q (q (q (w 0x9dc345809282ab 0x5de198806c82e3 0x2a0cfc4eb0b4d 0x1a542f941ab807a) (w 0x71e2e185508373 0x112a0e5c04700c1 0x75e2348c4915d2 0x55c05d82af0305)) (q (w 0x76e1e58a048177 0x16a045c9af0115 0x141c00541f1922a 0x12e467741f38076) (w 0x7de29e8b7083eb 0x30120fcc0b519a9 0x80e2cb85990b7e 0x4da104c23f11ad))) (q (q (w 0x19bc04342158662 0x4ac0c1421f8a26 0x12bc548810a8453 0x31c1e2424782ae) (w 0x106409985830472 0x52c099cc5b0376 0x2e4473414b8832 0xffc4ae88d88473)) (q (w 0x9362938ac48493 0x34c09580ff0249 0x16e462a898281a7 0xc9c1928a28824b) (w 0x93e20a8a4c8257 0x172128c5c70955 0x6aa12ac65b0bf6 0xf62cf803d0116)))))) (q (q (q (q (q (w 0x4fa045c5bd08d5 0x138404542618992 0x98457e426b8ad2 0x20840ec87a684c3) (w 0x7662de881b103a 0x42408181070115 0x9f62de881c84eb 0x23142c9822f0115)) (q (w 0x15a213fc9310b52 0xfc406642818a7a 0x20843a28339013a 0x11bc13f409d8b7a) (w 0xa4600e8a80819b 0x42a149c5bd1035 0xa56578856d039e 0x7d40e7c1cf0115))) (q (q (w 0x15a20fac9310b52 0x11b464d429989c2 0xaa62de88208543 0x5241498485082a) (w 0x1e9a158c92f04fa 0xb5c0e742b78b7a 0x73e2ca8af10ada 0x22a15dc05d1239)) (q (w 0x8060ec82050402 0x30c41f285bd075d 0x9d44da82611262 0x1f8a160c3cb1266) (w 0x87a163c2610b7a 0x9420d9c33f0366 0x16f440b4147828e 0x28e05181b2843f)))) (q (q (q (w 0x3c412e833d0ba5 0x5e400681290006 0x18644a986cf11ca 0x52415886a10d36) (w 0x136c4da85490b3e 0x1054108821f15fa 0xa4c13b827d0552 0x14cc55b4003858e)) (q (w 0x24c449986650552 0x26dc16389b5070e 0x4a601280b081e3 0x6ce29985891849) (w 0x724045820511f5 0x7264da89311342 0x802108c2050115 0x16a42b581eb0392))) (q (q (w 0x1a6426284c7136a 0x167c57e84cb0186 0x84461e4201925e 0x30942c7812908fa) (w 0x24c44da8afd0972 0x188c06482b68423 0x694198800d0cd2 0x8444d0851b165e)) (q (w 0x6cc2b5820103d6 0x24c42d4859f0972 0x132c34c89b5070e 0x131c14989b704ee) (w 0x9fa064c2c715fa 0x77e4da85a903be 0x89448e80950261 0x9dc2cf81290c96))))) (q (q (q (q (w 0x2bf42638293136e 0xf5402e4131858e 0x4c2108c1a5012a 0x77c2998c250b1a) (w 0x3244da83871262 0x9460b482008263 0x24bc00185330d5a 0x3c406485090262)) (q (w 0xa3c151839f136e 0xe1c49885a904ca 0x131c1498699136a 0x132c06184c504fa) (w 0xe2cf8afd027e 0x164416b84e50401 0x26d449885a912c2 0x30aa064c27515fa))) (q (q (w 0x3240788c310582 0x9d44da89310b52 0x9f426382930d32 0x2bf426580c3098a) (w 0xada064c92f0b3e 0xdfc28481a51636 0x9bc15484b70776 0x14f4299855f0ac6)) (q (w 0x16a449780c90a4a 0xa4c13a89b51262 0x30c262827d098e 0x167c57e813f0996) (w 0x9cc31f40c98006 0x1b3c0be84390082 0x1a8434d83370c32 0x167c15684831536)))) (q (q (q (w 0x25840a84131882a 0x16f43eb81311266 0xb1c13a80f50362 0xb14262827d043e) (w 0x131c14981131262 0x167c57e84cb0186 0x10e4174848281eb 0x18644568a8902fa)) (q (w 0x3d428786c30d7e 0xb1c58d82b70226 0x10542cf84cb0186 0x131413e84c70526) (w 0x69c10140f595fa 0xaac156893312c2 0x143c35f8a890906 0x105428480f5034a))) (q (q (w 0x158c13782a9096e 0x149429e85330abe 0x9d44da89310b52 0x9f42638293058e) (w 0xc57e813f098a 0x13a40ef40f58192 0x1422098cafd09da 0x2bf44da85a9019a)) (q (w 0x3c41b281cc819b 0x33425b8c3104de 0xc06480f50262 0x1a6413a89b51262) (w 0x131413e84c70526 0x272001cafd027e 0x52416089b7123e 0xf941ee892f1266)))))))) (q (q (q (q (q (w 0x1644066826f0796 0x26d4284855f0546 0x131413e869904ea 0x167c57e84cb0186) (w 0x16a4001849f15be 0x164a04ec931027e 0x24c42d4813104a2 0xf1a064cafd09da)) (q (w 0x3362cf8113035e 0x524066889b056d 0x10542cf80c3125e 0x1c1a066c2930552) (w 0x4c601f80f58b7a 0x143c361861902f6 0x2bf42cf81a5126a 0x29fa0a8c2c704ea))) (q (q (w 0x24cc19889b7073e 0x2a9428688cf0556 0x2a4c50b86cf0912 0x44c0bc86110c26) (w 0x9d40a88b1b056e 0x167c26580c3058e 0x10542b1853f0a4a 0x27406485330552)) (q (w 0x26d44988003093e 0x131413e84c70526 0x26da0a8cafd027e 0xb3c0208c3101d6) (w 0x6a421089b9058a 0x1434287825d00de 0xb1c26d82750aea 0xa4c1548415043e)))) (q (q (q (w 0x167c061814501e6 0x123c0458127056e 0x158c06681510286 0x131413e85250a66) (w 0x14fc57e84c70996 0xc24f809d0192 0x10649889b5027e 0x1b0c30c813102f9)) (q (w 0x44c04581990082 0xa4c16382b7091e 0x158c066859f0186 0x24c44da853f0a66) (w 0xc24f80c90a4a 0x132c262827d013a 0x50c09f8afd098e 0x4c4163404182a2))) (q (q (w 0x1f409a891c80df 0x1bc0498277136e 0x1b0c35f85fb0cae 0x2c6c0d289350a1e) (w 0x10540a8847f0082 0x14fc29985630552 0x127c04e80c90a4a 0xa4c13e80c30006)) (q (w 0x4fc26384c50996 0x2bf44da89310b3e 0x4fa001c2c704ea 0x1060018afd09de) (w 0xa4c15482491265 0x24c426e8b730256 0xb1c13a8afd136a 0xa34149409d860a))))) (q (q (q (q (w 0x120c20980f10193 0xab404486531526 0xc1416382611266 0x24c41928a5504fa) (w 0x26dc04e84e7093e 0x1044da86e50736 0x2bf41c3827510aa 0x1b941af8b090006)) (q (w 0x9d4001885515fa 0x3362cf82ba813b 0x3344f88243125d 0x143436185fb0bbe) (w 0xcc404a8525082a 0xefc168859104fa 0xb6c01b8275056a 0xcb400a82a90652))) (q (q (w 0x24c42d48afd04c2 0x52413e4037936a 0x2bf44988ac1042e 0x327424440eb925e) (w 0x105415681490112 0x24c44978ac104fa 0x332078c2c715fa 0x6a404a82b700fa)) (q (w 0x51421081a5044e 0x120c28780f30286 0x17ec5498a170912 0xab4044865b0ca6) (w 0x49c2f6827d082a 0x164404585250abe 0x165c078822b045e 0xdc4998249136e)))) (q (w 0xaa426e82930836 0xca400a82c505b6 0x16a4020809d065a 0xe1c13089310aea) (w 0xb1c57e84db136a 0xa7c13a8855060a 0x158006 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150620989089882570849),(1,14564327553),(2,9150620989088137683041),(3,10603716638),(4,1094496220117393614),(5,157234323775502),(6,1540279456911474758),(10,119305669042190),(11,1139543212648317130),(13,73148092607368896418406554),(16,133603280773303),(20,1040432681274720431),(22,16980517039),(25,14429929535),(27,37555153553317587737443461383972053006),(30,4759620302422661128209),(34,9187564047074940698790),(36,19109741775205299105091099539819257874),(37,9335079442422691332250),(39,1585337444088873040),(40,17248731222),(43,1058472370632253615),(45,1585337444088905816),(46,1288063580369010702),(47,128108541427911),(49,1558296054712582170),(51,1558296054712647754),(52,188022394642502),(54,188022327492678),(55,79173494628367),(56,1153058410180837481),(57,126458401571015),(58,188022394642514),(66,1058470169796796582),(67,1558295504352788506),(68,1504246261309063182),(69,98967590600833),(70,1504246261309063238),(71,28186771518),(73,1504245711217672206),(75,8590188558),(76,70372905181198),(77,13651113095330943262770),(79,252231819058208782),(81,4243192539749424783379),(83,36574175471427284195803161),(84,28992077886),(86,1139531115805270173),(88,1089991520709853371),(89,35063091961364546388115530),(93,8080516178032228425870),(94,544988887400300569),(96,1427393349677757698625255076527183845795266577),(97,11677450286),(98,32342381650910976496189482),(100,5050916750347626661645900269494374),(101,16712081583),(105,623978908260229533159916798094),(106,9150666050926625685601),(107,4612194984016132833342),(108,24181431311156690043617294),(110,77380440019383342457290953),(112,10552519480646496935950),(114,38689205310393034637303825),(117,11585573194068622958618),(122,9664733200),(123,196819561537571),(124,38690238436166247341850686),(125,4722875442959758254142),(126,14905419600110310195234),(135,927828394320977935),(138,37783396492986990253547545),(139,77682634576291403742503087),(144,1090000867967975594),(146,76473745663674071601832120),(148,1089991520709730475),(149,626472924403067048164169752721),(150,8590442552),(151,1139513522210095258),(153,330793345231513003510034692125756616876186),(155,1099011913835569335),(157,66196141802131443843530839),(163,168798665395774055638519414805783537401862),(165,40380047025331177186283531753095438490),(166,235851150450758),(167,16175128705),(170,633901773859778381966376370388),(179,12282175551),(181,1071985917487882413),(184,31435871780660140250316814),(187,188030649032774),(191,17181565103),(192,131953073193023),(194,1085468127255675049),(202,264946977058585755172072538126),(205,833263249520951440),(206,8892402596457726746766),(207,140753663500497),(208,70372905181210),(209,130855844044971),(213,1288072928298262545),(214,1089991520709894331),(217,76473745672686218189127892),(220,1292596872448065618),(222,70374046162975),(223,8929066404873380380826),(224,599232499111769452597506064552),(226,1153060608666968245),(227,1121528813870317752),(228,8966135535605625749633),(229,6493974577307047788680),(231,77380587629368026613874817),(232,14429904959),(235,5192913422498196722857129886949542),(236,599233709660893508818931482671),(237,1711489362825191531),(238,1585329197751664719),(240,111829881547431942942285874),(246,1085496717980573866),(248,1932114615396434008),(249,279249018239049745),(250,72846562218813132281020545),(251,9335174030110903435477),(252,129205167079583),(253,9445818462456935719085),(255,12416393279),(260,1048623),(263,810742502202212376),(264,443229384219838798232400683022),(265,172627285393450),(266,1099011912292032595),(268,73148092724463036754288794),(271,1056869),(276,623978908149531051570102501518),(284,8929210537654111953039),(288,851282596570955932),(290,1288079525166702606),(291,71939498824640145560649870),(293,3772884744143943808164961855201338),(294,930969599781064652067789275161),(295,2332742055024220923773504356761679),(298,1508739962110165006),(301,2914887338908084027406),(303,196819561537603),(304,1695873),(309,77380439978838846887755905),(314,1876097),(318,15704531050),(320,9445872513349783847125),(321,127005875372207),(323,134706416558269),(324,139104932913327),(328,1071983169514365099),(329,15436095590),(330,77380440032888642438930604),(332,9445854489604351500417),(333,8597218685024632193230),(334,9335079424828693086362),(336,633901773859769372568165482697),(339,15637610633),(340,16241401970),(343,842273747042099354),(346,1085496717980950733),(347,12214870070),(351,8929282597998741119130),(355,1056846),(356,1139547611298758844),(357,1071970524056518815),(361,986391134678106271),(366,103366643761311),(371,1139543212648112304),(379,9187311815254539993232),(380,74054823978158554413744268),(383,1121528812863414441),(395,14564311239),(398,70428415458710187276583054),(406,117112015798416),(407,1089973926376104090),(420,626472924476876542457144828104),(429,1121523314097250473),(438,1121523315976298665),(441,9298262511619103187123),(452,133055739805907),(453,1135039063197065312),(458,8892357563210970554540),(460,193520556802136),(466,1121521666105114777),(476,925743),(477,287236849716500806075570118703),(480,77380587624863328548389044),(495,31133455732201210855743526),(508,4243192539750364536882),(509,12765628834750780792858),(511,12322888959833724805134),(512,1288077325875011598),(514,13651113095330943262802),(520,1139543212648317098),(524,15705358563),(525,16242229475),(526,16242262243),(529,633901773859769370369075126477),(536,10671595665),(543,316950433158366403938015133775),(556,1085464278964977830),(558,8781690634858846077094),(561,1085494518957662409),(570,1035926881885814886),(576,102816284008607),(579,1121530463808970936),(582,23879015370797896071069710),(587,1062978719843737770),(590,1058472918307430559),(600,61057174051084099417128989),(622,1121528814205984944),(624,16443154561),(660,833262149740863630),(664,13724936103172250435636),(666,102816284008602),(674,1294399),(684,140754200338648),(705,1094498968896454834),(718,27717009470),(742,163425615864568328805763137542),(744,122407096840672632358789126),(746,8855513642150062022830),(748,576514084792107070),(751,3547451),(758,1139543212648366256),(759,3350811),(765,3547423),(768,1058470170803388525),(769,1657386792259280913),(770,2105406),(772,14362820694),(775,118209916428351),(780,3547439),(781,100065222320144),(782,128655075131455),(786,16980517095),(787,38689869415704834284912727),(790,1711436585998639196),(791,16040878255),(795,130854098821183),(800,129204361674911),(801,119858981978175),(802,15052993570294320398402),(803,102816552321087),(804,810743601982406719),(805,986391685037899935),(807,1089998668676251814),(808,1139547611231649980),(810,8929070911222122463386),(811,3481935),(812,3514703),(814,3514715),(815,3383639),(818,284758853980834210783664201807),(819,3514711),(825,17181843691),(835,3023207),(838,100949254004974105169363023),(844,16175194339),(846,32342381650910976496230442),(854,1139547611231781052),(855,846779546162536602),(860,3579082729849721864255),(862,76473745672688417816322255),(867,126456051843135),(869,819754099772031039),(870,34760196396652087829258303),(871,3449191),(873,1058448728514674830),(875,138550679928895),(881,17181843683),(882,1085492868750647441),(889,24898437182),(894,133053121708095),(907,5132066196709925290091024949665992),(921,136353804386393),(925,141299459285046),(937,138553096110173),(959,77380587570812434626707644),(977,117659958689855),(990,1117010367815032890),(1017,8929061902373466005673),(1021,1053959970750283865),(1064,76169226524246856866955418),(1066,125359158403281),(1067,1071970524324806737),(1080,3547457),(1083,3449209),(1088,12215238719),(1089,103366643802269),(1092,9298001285247925452954),(1103,1139536064882999453),(1107,130854300278953),(1110,3481959),(1113,71939498959765728715653262),(1114,1139543212648267957),(1115,13208413754460270772294),(1116,113811198918825),(1117,4722803380417850900550),(1121,77380587593334281792471213),(1129,1121528813870096557),(1130,12483739711),(1131,1048638),(1133,139104395444254),(1134,17181843631),(1136,9335174027362191507637),(1137,9298262516566905512115),(1139,8929210537654111912079),(1141,12483674175),(1142,77380440032884794013974680),(1146,35063091988392191936053318),(1152,1139543212648366288),(1153,1044962122311065775),(1158,299615645461891783585207672888),(1160,136351656902713),(1161,95667712679960),(1166,10604257310),(1167,76473745663672971553325268),(1171,3383643),(1174,1139514622124294240),(1175,12483305530),(1176,2064513),(1177,14630789210),(1178,1085492866602901649),(1181,15369650290),(1183,11677728831),(1187,4243165518152533098566),(1189,9150548933144977547322),(1190,7896134288640320413774),(1192,140754468774108),(1193,3449175),(1197,2353044272575195520487022754652223),(1199,7896044216647773003834),(1200,1139536064883155144),(1201,1117010367546597430),(1202,2892119),(1203,3416445),(1205,1089954680358510679),(1207,963869287847886934),(1208,130853696299174),(1210,1135006073687965820),(1211,27918336062),(1214,633900564306647836453678448784),(1216,96218006151322),(1217,1139547611231617208),(1218,17181794479),(1219,16309330098),(1224,28723642430),(1226,9445818463005818880105),(1227,87420771614766),(1229,12214599743),(1230,68915671624569631903293594),(1234,3383631),(1236,3416411),(1237,3394610784962907553862),(1238,9445872513350522175704),(1239,2744607),(1242,2031745),(1243,14362353750),(1245,1657439570428305512),(1246,31133418919791602235465791),(1247,1085494518957400233),(1249,1040432130981970062),(1251,8929260079443331440723),(1254,1153058409174188184),(1255,17181761711),(1256,1135022565288525917),(1257,8929278060856559296542),(1258,1053905541636317280),(1260,1121528814205984976),(1261,981870487116439579),(1265,140754200338616),(1267,9150548926544216793134),(1269,1071985917487980717),(1271,3383659),(1272,990912328102273183),(1273,9445818460806594273425),(1274,3449203),(1279,16980517099),(1282,1711436585461702748),(1283,102816753819802),(1284,1540294300586934359),(1288,8781708649255677567146),(1291,3416435),(1292,1089990971021205705),(1293,9298280542513911234761),(1299,9335174029561080512725),(1300,76473745632148873740386504),(1301,111225787599529900205940815),(1310,990912328639144095),(1313,1026919682966642856),(1317,1080962878159519856),(1321,981883686357368922),(1322,9335137998015148269772),(1330,1071957328440713385),(1331,1085498911500148782),(1332,4612172460519363960861),(1340,28455206974),(1341,24764219454),(1345,34155954870290006558761023),(1350,1153060608667254965),(1352,1071952929991499918),(1353,3416427),(1354,134706416500947),(1355,9298122867041077305433),(1357,35063092006408789468790858),(1360,12618662937388286476376),(1362,13355924648408021327914),(1373,936862535503962271),(1374,8412557571359201657000),(1375,134704738697353),(1376,139104396075234),(1377,1135041812513841332),(1379,1153058409375531125),(1381,1153058408301527145),(1382,932356186829086879),(1384,34760565381073157921366066),(1388,8855401009271242760281),(1389,1094477526070542490),(1391,1153060608667230421),(1393,1103503417425625244),(1394,1099011914909573335),(1396,119311374598343),(1400,1153058410180837545),(1406,1966209),(1407,38690238431653850547683415),(1410,1139544862318100653),(1412,14765744338),(1415,13356005721448725102666),(1420,8043618171438351753274),(1431,1099011914909311159),(1434,38689205292379186219532358),(1436,1094503914618151066),(1443,57128644842754463595454510),(1446,16980517102),(1450,8486475169637500305608),(1460,77380440005868694613459113),(1461,9187550532427431993513),(1463,71939646596776410226475208),(1464,1121530463808970968),(1465,1139547611231781084),(1480,14429831231),(1482,1139543212715376828),(1486,17181761743),(1489,846779546229530781),(1497,1878060425422848074),(1500,1508769654561849426),(1512,120960976576587),(1523,8929206035155875692742),(1524,14942785992609566883906),(1526,9445818464107209760967),(1527,9445818464107209760944),(1532,1630361895557636173),(1541,1089973926376063130),(1542,9335137998014275797193),(1552,8929264583050610270409),(1554,1089992070801309908),(1556,1094477526137757862),(1557,9445872510601608790221),(1558,16712081639),(1560,1121521666105204940),(1561,71939646596776410427867342),(1564,1139547610493149365),(1565,1139547609687875765),(1571,9445854489604351516841),(1572,9445854489054595702953),(1573,9445854489604351467689),(1574,9335174030111171870889),(1581,1094478076094898330),(1587,73450729886136926427529384),(1611,9150368735829206351897),(1613,77380587629364179128525016),(1620,1135041812513890484),(1621,633901471628318969761451409588),(1625,7895990143215137570841),(1628,986403780672577695),(1632,103366643802266),(1636,851283146058317978),(1640,13577380161132188786705),(1643,102816485294234),(1652,70427603630808318149271692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1908857 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127c27386650191 0xe6c4db82c7070e 0x2954584893304fa 0xaa41308855064a) (w 0x1b941af83670a36 0x26d413a8afd0006 0x1b942d48adf1262 0x2bf449882750006)) (q (w 0x1040a784188083 0x1bc020c32514aa 0xc57e8931002a 0x104498401584ea) (w 0x10657e800304ea 0x63c0c988e10115 0x2bf44da893109fa 0x2742118502813b))) (q (q (w 0x132c020832905b6 0x215414f80150186 0x26d457e82750006 0x98449885a90b3e) (w 0x1a3420a8bb88007 0x44c1ef40158672 0x9f414981ef082a 0x16f42cf8727056e)) (q (w 0x1e4138807d0083 0x23740618003070a 0x131c49889ff0b3e 0x26dc57e85a90b4e) (w 0x15a2064c3390662 0x2762066cb710536 0x16342ac8b550efe 0x308402040f1819a)))) (q (q (q (w 0x30c0788041981a 0x142c498859f11ba 0x16a4130838504e2 0x3c6001807d00f2) (w 0x9c428580411261 0x167c0618003070a 0x234c372819a8083 0x2d544ec81c709ba)) (q (w 0x1e446e8b950082 0x984066853d0ab2 0xc03e89310b52 0x1b8c28d404181e2) (w 0x24c42d482a90a66 0x2bf406489b501e7 0x65c17b40c98662 0x6400f817301c6))) (q (q (w 0xf2200cc3bd004a 0xbfc0458019016e 0x14fc2c681eb03b2 0x132c2b485710186) (w 0xf842cf84c7098a 0x2c244b0846d135a 0x16a4498800304ea 0x7142b94019925e)) (q (w 0xc49885a909c2 0x44e00c85a6803f 0x3244da89330b52 0x192a093cafd0662) (w 0x2e41e4822f004a 0xbfc01281be8263 0x4c609881358116 0x7c09380b90792))))) (q (q (q (q (w 0x2c244b0846d135a 0x26d4001893304ea 0x24c457e83310192 0x25842368c9b0b52) (w 0x26d413a89331612 0x24c42d483310192 0xa82064cafd0006 0x16a449889b50006)) (q (w 0x9d458489610226 0x16a449889b515fa 0x2bf2089c3c90172 0x362093c5a90ce6) (w 0x374182832700de 0x167c49780190292 0x26d458489610b52 0xaac498827515fa))) (q (q (w 0x366093827d0226 0x258423689ad0261 0x16a4498800304ea 0x49e4da8b09077a) (w 0x30c098c18f0729 0x49c00c80d917de 0x11b42d4859f003e 0x26d4584827512c2)) (q (w 0x326c089893115fa 0x16a4584896108da 0x26d457e80031262 0x105454d401984ea) (w 0x118c2b482930a4a 0x9f424f826506a2 0xc4d6841d0552 0x12b415585a9136a)))) (q (q (q (w 0xa0413740d99262 0xc25b827501b2 0x44e2d48931136a 0x27c416482410ae5) (w 0x16a413789610a7a 0x2b413a89b50006 0xc2b441279262 0x30a09fc5a9136a)) (q (w 0x237414982b70776 0x27c423182ff125e 0x14fc2c481b30116 0x49c132813f0a4a) (w 0x26b4154841d0226 0x26d400185a90b3e 0x9f425b84b9093e 0x169a089c931095a))) (q (q (w 0x2bf42d4811309ca 0x122089c0190192 0x3ac109843500d6 0x1b0c35f85df115a) (w 0x23d4286814904b2 0x10540b0892f0186 0x9f4045822f11ba 0x2a345ca82a90a4a)) (q (w 0x106c1498c2b056a 0x118451489610692 0x167c228846d08de 0x87c13a89b50b52) (w 0x1bc01b40499262 0x142428184cb0186 0x234c0b4841b0526 0x98c1ee89f3172a)))))) (q (q (q (q (q (w 0x26d400189ad0b3e 0x832035c5a91262 0x30942b8807900fa 0x7c2d48003135a) (w 0x1ac514826501fe 0x3ae13a89b51262 0xd42093c58d0ad1 0x30c0f581d900fa)) (q (w 0x131c26284cb0ae2 0x26d400189ad0b3e 0x169c0a2c5a91262 0x9d40358a2904ca) (w 0x24bc2d48931136a 0x5146258bee82a3 0x24bc13a896107b2 0x16a400181510116))) (q (q (w 0x5e64da8931003e 0x274044806f0185 0x140428183050dca 0x1afc15581450cae) (w 0x14f411b8511015a 0x5e42c88b950a4a 0x22c17f82b7035e 0x9d42cf892f02a2)) (q (w 0x1244d682a9003e 0x2bf406480190226 0x16a449889b50006 0x3ac09a89f080df) (w 0x7c2d48003135a 0x2bf406480190092 0x2e44da89310226 0xbfc14e401f80de)))) (q (q (q (w 0x15a42b8858d0caa 0x1bc05c801f135a 0x16a400c81130092 0x32457e80031262) (w 0xe2200cc275136a 0x24c44da8003135a 0x14f41a9401f8b52 0xc4d680498b22)) (q (w 0x7c2d48931136a 0x2dcc024401f8032 0x26d400c89310b52 0x247c34c81f480df) (w 0xd4c4c180090d5a 0x1bc1b0826f05b2 0x24c400f846d08de 0x26d457e800304c2))) (q (q (w 0x260a00fc01904ea 0x26d400189310392 0x21c13d85d080df 0x1b1421980f704be) (w 0x1a7c29886cf0cba 0x10542418a9b0d36 0x30ec497806f0552 0x10641ab83610386)) (q (w 0x1184137808b0526 0x15d4228846d08de 0x152413a8afd1262 0x27613e82ad136a) (w 0xab420a8ac71535 0x26d400189ad0552 0xd32056c5a91262 0x131c223826f050a))))) (q (q (q (q (w 0x1074056829303ee 0x12b413e809d135a 0x7c24f84b9096e 0x2bf400189310b52) (w 0x24cc13a89b50192 0x53c57e401f8032 0x3ae5608930813b 0x9dc0b4899511e9)) (q (w 0x2a344db85250116 0x16a40208b950b22 0x9f420a80c91262 0xa4c285841b01d6) (w 0x26d400f80f3013a 0x52089cafd0032 0x1042c889b70a4a 0x16a40898305002b))) (q (q (w 0x9f414989331262 0x142c04e841b01d6 0x644da801f01e6 0x16a400a404195fa) (w 0x9f414989331262 0x142c04e841b01d6 0x644da801f01e6 0x312c284401595fa)) (q (w 0x1042378015060a 0x2bf44da80030b52 0x1494038824e802b 0xf2c07880b3136e) (w 0x9f41568415002a 0x32400185a901d6 0x27420d82931266 0x26d400f80f30a16)))) (q (q (q (w 0x26da00acafd0032 0x1b3c2198277019a 0x120c22885250d36 0xab420a80ad1536) (w 0x5424f84ad04fa 0x7c079809d0526 0x16a44da80191266 0x2bf400182611262)) (q (w 0x95404440158192 0xefc02582ab012a 0x10c01680c28033 0x2bf42cf8015123a) (w 0x326c284401f9262 0x10e094815e8083 0x1040cb819904d5 0xf741ec826f08da))) (q (q (w 0xc57e89b504ea 0x102038c5a91262 0xf64137846d12fa 0x2bf44da827507ba) (w 0x1c42d489310006 0x167c0a481f2813b 0x8841088224815b 0x2c1429280ad125e)) (q (w 0x105404e812702c6 0x167c0618c2d0526 0xaa400a891d003e 0x1044d6890104fa) (w 0xf741ec826f08da 0xc57e89b504ea 0x24c403880f50b52 0x132c64d80dc80e3))))))) (q (q (q (q (q (q (w 0xf64137846d00e2 0xc57e827507ba 0x1c649885a9136a 0x6aa01ec2770079) (w 0x26dc1c283310372 0x9f41498415007a 0x24742cf82e709ba 0x24c44d682a9002a)) (q (w 0x3d42b48525052e 0x11b42d48305064e 0xf600189b515fa 0x162401e84ef1699) (w 0x9bc23680710ad2 0x16a41ee83d904ea 0x24c44da8afd0006 0x9940aa8c2480e3))) (q (q (w 0x26d403889310b52 0x9ba04ecafd0006 0x22c29e84b900d6 0x1c44a88c390ad2) (w 0x26d417f85a91262 0xda035cafd0006 0x13c4149841b0256 0x641a4806b08c2)) (q (w 0x167c46e80c3013a 0x254400f89b515fa 0x24742d4893100e2 0x2a5200cc305002a) (w 0xa4c1df8b710a66 0x195c04483ff0556 0x6415b84010bee 0x26d457e8003060a)))) (q (q (q (w 0x24740388931003e 0x276200cc371002a 0xde5b881f70366 0x195c0368bd10125) (w 0x10042fa85f712a6 0xaac04a848c8113 0x1c5a025c3bf0096 0x25402e40ad895a)) (q (w 0xaac34883c50bf6 0x9f420a81710866 0xd24154841b015a 0x27403584510096) (w 0xa4c13b8089056e 0x167c1b88019006e 0x7c4da8afd0006 0x16a4498807112a2))) (q (q (w 0x70200cc015123a 0x2a342b0808b045e 0x9bc25b8c2b172a 0x118414d83450692) (w 0x1c44a8826100d6 0x2bf446e800305fe 0xde49885a9136a 0x2e540b4803d0a11)) (q (w 0x11b461c808b0972 0xc2d482ff006e 0x1c449889b515fa 0x2a01bc019136e) (w 0x9f201ec6c30bf6 0x30b41498415002e 0x2bf4498850d0826 0x16a40e74017936a))))) (q (q (q (q (w 0x1fa025c0031262 0x24bc117808b0416 0xadc0f5809f035e 0x7c00a891d006e) (w 0x12c29982a90a7e 0xde4da893100e2 0x2b4198840504f9 0x11b414d82930836)) (q (w 0x2bf41308571038e 0x247401e85a912a2 0x167c001801f002a 0x12c29982a90a4a) (w 0x24c40388019136e 0x36400b4019936a 0x12dc584826f0662 0x642b08037172a))) (q (q (w 0x149429e85330552 0x2bf42cf803d0096 0x1c44a8801f136a 0x5448e85a91262) (w 0x12e411a8b94802f 0x7c20082b68033 0x5446d800305fe 0xde4da8afd1262)) (q (w 0x240449982ad04f9 0x195c1ff8093060a 0x24c413b80370bee 0x2bf42378017003e) (w 0x313420e4037936a 0x11bc4d684c716d2 0x26dc01b8292807b 0xc57e89b5007a)))) (q (q (q (w 0x24a01bc5a91262 0x9f4156800b135e 0x14f45f382711266 0x167c01b8c4d15e2) (w 0x5446d8017003e 0xc57e846f135a 0x2e2d48931136a 0x2eca01bc0190115)) (q (w 0xaa424f85f3082a 0x19442cd82ad048a 0x30ec119827d125e 0xa4c04584e1116a) (w 0x24c42d484610032 0x2c00f89b515fa 0x5c4998015123a 0xc2d482988033))) (q (q (w 0x2bf44988019006e 0x51a00cc00b136a 0x120c2448bf901ee 0x2a4c367827b0146) (w 0x96c0ca848d082a 0x28415485f30bea 0x24bc156806f01c2 0x22d461d827d0832)) (q (w 0x24c42ba859f020a 0x5448e801f09b6 0x114400c80171266 0x26d457e84610526) (w 0x26dc0248b54806f 0x9f4156841502e2 0x2dcc154841b01d6 0xa4c01b808b0972)))))) (q (q (q (q (q (w 0x16a4228846d08c2 0x2bf400182611262 0x24cc005801f136a 0x16f44ed4037802e) (w 0xce45f389b68093 0x123413880870097 0xdc4d682a91266 0x16a449889b50006)) (q (w 0x12402e85f31352 0x247400f80170032 0x9f200cc59f002a 0x6415582ad1186) (w 0x24c42d485690a7a 0x24cc4da8afd0006 0x27a00cc037002e 0xadc49781eb035e))) (q (q (w 0x138461c8c3b0ae6 0x26b415480190116 0xc49885a9006e 0x2474005801f136a) (w 0x27ac14a4019802a 0x131403185930556 0x17cc13e89a9095a 0x227c024805d032a)) (q (w 0x16a42cf813f08da 0x26d457e80031262 0x5448e8275003e 0x641e580171266) (w 0x7ec0ca827c806f 0x167c44f826f0092 0x9d400f8afd0b52 0x5c4998015123a)))) (q (q (q (w 0x22c00c853d0796 0x24c44da80370a7e 0x12c05940498016 0x2fb40b584130556) (w 0x16a426285ed01d6 0xf2c00b89330006 0x642c4853d0a4a 0xaa4005853f0116)) (q (w 0x11b449880370a66 0x12e57e89b50092 0x26dc50c86af0081 0xa4c20a80b30672) (w 0x149400185a9185a 0x2c29f808b0b1a 0x2bf4024846d0552 0x26d449880370a66))) (q (q (w 0x2844978095055a 0x167c025827d032a 0x247400f80190796 0xb1c00b8933002a) (w 0x2e05a829c8007 0x4b200ac0350131 0xc04c40178006 0x7e19c806c8033)) (q (w 0x68201bc00311ad 0x10ac35e4041812a 0x7ac2a280168093 0x17644080c28097) (w 0xda031c6f30a1d 0x151401b406b847a 0x1514001897680df 0x1fe15680e480e3))))) (q (q (q (q (w 0x21e00187a311ad 0x165c1e088550079 0x11944808101095a 0x71a01ec41d0836) (w 0x1e72044c4871952 0x1912045c23b0c8e 0x282204ec30d0612 0x13e1c6804f12ca)) (q (w 0x27e13b814d1321 0x352050c0031175 0x151404c40a389aa 0x120402540ad8ede) (w 0x15140d0404b83c6 0x3263b780b38006 0x3362408227012a 0x35600180a3103d))) (q (q (w 0x14c056c0030159 0x79c06a818b006a 0x2d406440cd819a 0x332064c225012a) (w 0x2b2c21940cd82ae 0x23c04f86cf070e 0x15c206ac277082a 0x79c24040d99956)) (q (w 0xfe4584880e81bb 0x15ac1c38a95050e 0x5a452581390ae2 0x21042d28415044a) (w 0x62c0c181a5036a 0x20e406e81e90da6 0x1ff456d89c3108e 0x12c03e80b500a6)))) (q (q (q (w 0x1c206ec157019a 0x210420a850f142e 0x37441c841b010a 0x14940f481a5108e) (w 0xd6a042c04b1852 0x2b2070cc49062e 0x15ac09c8183006a 0x55c45c80e1010a)) (q (w 0x21602580cd01ba 0xc2a280150305 0x20ac0428abd02d2 0x7a406e876f02ae) (w 0x55c06440158096 0xd404b4015802a 0x542d485a50316 0x5606e876f02ae))) (q (q (w 0x1dbc0ab8041044d 0x1514001801503ce 0x2ac112401581ba 0x8c45d140418462) (w 0x2160ae82dc8097 0x22ea04bc30f014d 0x42a053c30504e2 0x6d40c28459031e)) (q (w 0x18e20a8062815b 0x1d843b580d50ed9 0x3262a280030ee2 0x1f7a066c003037a) (w 0x1fb43f487e703c2 0x275440d40d58fc2 0x38647188ec81bb 0x20843fa83f91009)))))))) (q (q (q (q (q (q (q (w 0x1d940de87e281cb 0xd441af856c81d7 0x3243af40f19586 0x3ce0018a7a8193) (w 0x3f200fc277003d 0xe14618827317d2 0xd6429583310222 0x10d4064875f0516)) (q (w 0x132428785130866 0x22b433985a713a6 0x30c0388a79142e 0x5840a980ad0006) (w 0x11b4237876b0216 0x364044877508a2 0x278c0f381b5034a 0x1d743aa81e30b86))) (q (q (w 0x6ec3b880070ece 0x25405940c991b6 0x170c4f180ff053a 0x132402485008167) (w 0x18c38540498b86 0x6401d870d0e22 0x662a280030332 0x3c25b83250a11)) (q (w 0x5041528091157e 0x64c00c80c2801f 0xbfc2b58525001e 0x694059810b08de) (w 0x278c0f381b50376 0x151406481e30b86 0x18e0ab80ac8033 0x107400c84c70089)))) (q (q (q (w 0x71a00cc1e70376 0x48420d82b914aa 0x640ae8411095a 0x78c2e189e30376) (w 0x30c41d280808033 0x33a40878098808b 0x1514061800301da 0x3ac4e885d88103)) (q (w 0x8b4040807b01e2 0x30c00180c9043a 0x42c01883870a8a 0x13b427584c908de) (w 0x278c03180450b4e 0x6ec00c80d903ce 0x2060da81e30b86 0x13b404084bb02e5))) (q (q (w 0x54c02280310b4e 0x6406c846f0216 0x78c2e189e30376 0x2bc4ce4031836a) (w 0x13241e180d4808b 0x6842d38a17012a 0xc2e180cd00e2 0x1c2a040c5450186)) (q (w 0x18438687110136 0xec04a822502da 0x2640d08a17006a 0x3b42a2800300e2) (w 0x11b4040807b0022 0x7b42a280c308de 0x170c2b685250836 0x4427685a68023))))) (q (q (q (q (w 0x15b456188e3008a 0x54c06481a50062 0x22406c846f0216 0x18c0dd81b50032) (w 0x79c0f185c313c6 0x238c17c83728023 0x3841b480ce8033 0x1f4116802f0752)) (q (w 0x11b400880b500ee 0x6ec06c846f0216 0x6d40f185c313c6 0x19419182c28063) (w 0x37c0778027126a 0x254c2ec8aa0806b 0x1b343c5403b811e 0x24fc11f87970f12))) (q (q (w 0x18c32587530076 0x6ec001807d03ce 0x265c53389bc80c3 0x24fc11f87890f22) (w 0xf0c4e880e30076 0xee001832d0a0a 0xea038c4c90595 0xd201dc0710396)) (q (w 0x5bc0b4803b0786 0x2d4134836500c2 0x18c03b82a701e2 0x4403e805f03ce) (w 0x11bc085815303da 0x106c2e189e301b2 0x6ec0f181b50112 0x1e2a01ac031070e)))) (q (q (q (w 0x1e243c9879115a2 0x27c38140618f2e 0x271c03a40718e16 0x3bc071407b813e) (w 0xea401a80130056 0x11b405a80770062 0x11bc085801100fa 0x6d42e189e301b2)) (q (w 0x38a018c1bb03c6 0x8fc65940138026 0x214201ac913127e 0x42c0a98011016a) (w 0x6d44f180d908de 0x2060f185c30376 0x1b642bd8a971049 0x5bc01d80350b3a))) (q (q (w 0x8e43a98081044a 0x2d4077801301c6 0x17c03b82a701e2 0x18c001801100fa) (w 0x11bc085815303ce 0x6d404489e301b2 0xdcc47185250376 0x78c2e180310ada)) (q (w 0x8b401780188027 0xac0cf80648033 0x1dc1538935008e 0x6400981b50216) (w 0x11bc08580310ada 0x278c0da81bb01b2 0x4405a81e30b86 0xc10480608027)))))) (q (q (q (q (q (w 0x106c2088a3d0033 0x162c02483170c9e 0x1f4112804115c6 0xfc0384031870e) (w 0x35426482908077 0x27d430c817b0076 0x18411f808f0152 0x57401e89bf0432)) (q (w 0x66401881430436 0x15ac1c3800f152a 0x3fc23782ff0006 0x1f405a80130016) (w 0x170c4f180630022 0x79c0f181bb034a 0x208406e80e4801f 0x135c0ab818a8023))) (q (q (w 0x1f400c401380aa 0x6940dd81e70026 0xc11f89908033 0x207c1c584de8063) (w 0x3e4203803b8006 0x1674355857501ae 0xea01ec003047e 0x26ec17e403f952e)) (q (w 0x289c239826f0566 0x15401e803f0016 0x8fc2ce86ab070e 0x17c22887fb0006) (w 0x11e56c881e807b 0xf602384270079 0x143c2888415138d 0x15c4028896b0093)))) (q (q (q (w 0x23c4fa8387007a 0xf63fd8003047e 0xfc180830501ad 0x16942df845100be) (w 0xf4292856d0ade 0xe1c02a87fb008e 0xc11f859d0d56 0x3c03b81e3034a)) (q (w 0xf600c81bb00fa 0x1c6c3c4838d0f19 0x1dc03e8019007a 0x3ba00cc1e70026) (w 0x192015c02f0056 0xa9c07180ef10a2 0x109c4ce402f816a 0xbcc0178153016a))) (q (q (w 0x42c0a9802b004e 0x11245b584270016 0x38c00c84d3089e 0x1dc0f381b500aa) (w 0x660dd841d016a 0x35403d80fb0ff9 0xc4047866713ea 0xc0308011047e)) (q (w 0xfc515803a804f 0x122015c0470ff6 0xac228856f0a4a 0xe1c2df805112d6) (w 0x1aac06a85a70ff6 0xd4047859d13ea 0xc20e845d004e 0xec015894c804f))))) (q (q (q (q (w 0xae001803514f6 0x8fc07985d90075 0xbe3a984510006 0x1e2c3c6830f009d) (w 0x1c6c3cb87890f2a 0x114015802f0f0e 0x42c06c815308a2 0x169426c81d70016)) (q (w 0x107403b807d004e 0x79c00780190006 0x6940dd81b503c6 0x36402080ee8033) (w 0x5a408581390322 0x60c2d28cc1004f 0x55c02989810316 0x78c0da81bb0032))) (q (q (w 0x6605a807703ce 0x9b421383a90add 0x78c00c82670856 0x1e5200cc07700fa) (w 0x189a015c0030412 0xc3c68035168e 0x1e2c017c7890186 0xac1dc80850f2e)) (q (w 0x79c0dd80190c82 0x6603b807d001e 0x2c07880e11479 0x278c2d385d503ae) (w 0x3c0f381e3036a 0x2d415f841d00ee 0x6ec03e81ad0162 0x27c3f5402b8032)))) (q (q (q (w 0x11741dc8839008e 0x8fc01585a500a2 0x107403b81e702ea 0x6415f800f035a) (w 0xc05a807d0376 0x1e441c68a828063 0x30c3ca871b0f0e 0x1440c5845d0f1a)) (q (w 0x9c05d403b8b4a 0xc401d89e30056 0x86c47380e3035a 0x6415f8219083a) (w 0x6ec03e8077016a 0x3c0f381e3036a 0x273200cc06f001f 0x125a013c9e3040e))) (q (q (w 0x2d43c2402b82b2 0x134c42b40318476 0x4012878b009e 0x3c3c482190e36) (w 0x88c02a807d00ee 0x1e142cf8031044a 0x3e3c387970476 0x1e5c03b8b91005d)) (q (w 0x6b2017c23b0f0a 0x1e2c11d87851722 0x1e343c3800f005e 0xcc42c0851e801f) (w 0x12c409986b9173a 0x1dc01a8b39004a 0x2b6c0b2878901c6 0x1ce403e893f025e))))))) (q (q (q (q (q (q (w 0x1e1462d81bb0096 0x3c3c389970476 0x3e11d8785016a 0xfe2017c031000d) (w 0xd457f4031992e 0x6b43c5859f127e 0x1e6c11d87850a16 0xee3c1807d0f12)) (q (w 0x9c449f80351175 0x134c0d18303060a 0x940a580250b3e 0x2b6c62d8b3902ca) (w 0x1e24071803b0f2e 0x8ec3c2807d00aa 0x3c01780770f06 0x8f400387830f0e))) (q (q (w 0x5fa017c23f001f 0x8f400387a10e76 0x56c4e1403b805e 0xf602c807d00ae) (w 0x2d40ab82af0025 0x4e01780070076 0x15ac03983671165 0xc740f280010ae2)) (q (w 0x8c012818b1386 0x16426b807d0b3e 0x2b340538aba807f 0x2bfc3e840418b3e) (w 0x42c185bf0f9a 0x270c3df81e70832 0x9415e803f0316 0x18244af80410046)))) (q (q (q (w 0xf400987c50f82 0x167c11d807d00ee 0x135c00380590076 0x28c3f14013805e) (w 0x62c26582270032 0x1eec0ab80b50b3e 0x5d401d89970476 0xabc0098007005e)) (q (w 0x4c3dd80b502ae 0x8ec003802f0076 0x1c0688544800f 0x4e532810a800f) (w 0x30a011c01903d1 0x16d4002400f801e 0xbe05c82be800b 0x28a01dc5ab0499))) (q (q (w 0x256c003403d8996 0x1064868006807f 0x10fa022ca83000d 0x2d400d40478b5a) (w 0x12605a82468037 0x112c18b85a5188d 0x11a408e844909a6 0x162a480048097)) (q (w 0x302024c0530091 0x242c8404f80fe 0x1462158429105a 0x15638f81fd0f9d) (w 0x2f202bc2311105 0x9dc006405987a2 0x121a006c1dd12ca 0x1c46b405f8a4a))))) (q (q (q (q (w 0x9dc20a88b680c3 0xb94001806080c7 0x1960dd858280c3 0x169405a8cd70091) (w 0x151439e873902ae 0x18143a3823b047e 0x1240ab8cc880df 0x4543cc40719982)) (q (w 0x1e62039c7390e36 0x118436c807b8c5a 0x11c0338795124e 0x1e4c39c82ad07a6) (w 0x135408f845c80cf 0x220439d89ce80ff 0x1f2a040c23d0a8a 0x15ec0f5805500be))) (q (q (w 0x21c436c8257140a 0x2c6455286a113de 0x270c0a181570f92 0x8ec1d6807700a6) (w 0x151420980070b3e 0x2042a2811f0c82 0x75410a80c480bf 0x2d456d88890286)) (q (w 0xab40dd85450042 0xf4c20b8793000e 0x17c39c88eb0f2e 0x20411f85750826) (w 0x1e5c03e806480bf 0x1172044c23f11d6 0x1354047c00705ca 0x1f422e4091823e)))) (q (q (q (w 0x22404ac4d5023e 0x15141d6808100be 0x25202fc00705ca 0x1e5204ac00705ca) (w 0x13342638793008e 0x286c39980728133 0x11c6198b6f0f2a 0x142c172879300ce)) (q (w 0xf4c3c483390132 0x2af2023c5750e72 0x7e4042815d1422 0x11a033c78f023a) (w 0x264047806700ee 0x23ac00387890672 0x17c04a873907a6 0x151403e823f0a8a))) (q (q (w 0x69400c8030808f 0x1e2403b871b03f2 0x8fc2a288eb00fa 0x142c023841d0826) (w 0x11c20e849d00be 0x20402f850b0a8a 0xf3c02787ae8063 0x39c4cd861b130a)) (q (w 0x11e39d87770f3e 0x8ec46a86471102 0x8f42a280070b3e 0x252027c031017e) (w 0x261c038405f883a 0x2ac320805f0376 0x1bfa033c4d5023e 0x27401c87cb033a)))))) (q (q (q (q (q (w 0x17bc13c808d0126 0x19741fd80a50b9a 0xccc19d869f0cb2 0x270c0a1869d154a) (w 0xab4048841300a6 0x135406880070f92 0x1ee43e18779023e 0x190403e86090476)) (q (w 0xe605f811f00ce 0x1a7c49f803503e1 0x1f40a18413154a 0xeb42858adb0112) (w 0x2ac03b80070b3e 0x1ce11f879311d6 0x167c49f80350c4d 0x1ca040c23f0f12))) (q (q (w 0x1f404087971672 0xe447580ab00ee 0x13c018823f0a8a 0x24fc03387c08073) (w 0xc40278039079e 0x92a018c5450476 0x1c03b843112be 0x8ec3e0807d0c12)) (q (w 0x151411d87c711aa 0x400840398062 0x79c00c86410e66 0x2b6c03b8227034a) (w 0x1f4055859f02ae 0x8ec02386468003 0x2fc11e80070b3e 0xe400085450072)))) (q (q (q (w 0x60188545075a 0x8a2008c277128d 0x2d4660822703ce 0x15d42a2805302ae) (w 0x34c66040398002 0x37c06d8157044e 0x15d401c86470a8a 0x197c03440398002)) (q (w 0x458c805b0cf2 0x182413b859f075a 0x257c00380310f8e 0x23542a2807d0476) (w 0x8ec01c87c10072 0x151401c88d500ee 0x574300857c8003 0xab4330879312ce))) (q (q (w 0xce44d5806d0556 0x167c5c8878904ee 0xf4c4758791000e 0x106c000823f0e72) (w 0x106201cc0310a16 0x1e5c0448adb02ba 0x11e475823f00ba 0xc42a283ad0072)) (q (w 0x151447580b50002 0x1f43c440398002 0x24fa027c23f00ba 0x1ea02dc001079e) (w 0x259c3c981f90032 0x1b40088661055a 0x8fc3c8827700ba 0x11c0278339000e))))) (q (q (q (q (w 0x447580390156 0x16c1d685450062 0x7f41c880408003 0x8fc0ab87968023) (w 0xc611d87cd044e 0x1f3411f8cc10f2d 0x4439840398476 0x1dc00c883b109a)) (q (w 0x1f43ff80531386 0x8f43cb821b0f66 0x8ec3e6823f0072 0x151201cc5450062) (w 0x8ec3e68041816a 0xc201cc039009f 0x151411d87cd016a 0x330410d81868063))) (q (q (w 0x20b40da80530262 0xc42a2823b0f9a 0xe442384cb009e 0x8fc3cb40318dfa) (w 0xe605480318062 0xe4438803104a5 0x6dc09840318006 0xf1201cc0290506)) (q (w 0x13e58782ab03b6 0x5fc3178ae50011 0x2b6c03587b48013 0x12401e882280b7) (w 0x16c66b832f0a8a 0xc46b80031062 0x12600087d0807b 0xc2033c34b0061)))) (q (q (q (w 0x147c0184069836e 0x1b6285841c80d7 0x95a039c5170061 0xc2ab407b8006) (w 0x21628583548103 0xc2044c1bb0061 0xc59a40919672 0x2562858c248127)) (q (w 0xcba04ccc670061 0x2cbc018409b8a16 0x27e6148030813b 0xc2051c1370061) (w 0x142c3f940a59306 0x2a6001813a814f 0xc200dc50b0035 0x142c01740218042))) (q (q (w 0x2ae285864e805f 0x10a057cadb0061 0x247c01840438a16 0x2ce09280308163) (w 0x334205dc50b1815 0x142c02f40038006 0x196032803080bf 0xc201cc0390061)) (q (w 0x16c01840098012 0x190c00086d68063 0x1e9400087b680b7 0x16942c68008817b) (w 0x24ec063807101a6 0x26040298067147a 0x894113807d0136 0xda004c0b502ae))))))))) (q (q (q (q (q (q (w 0x16e03e800900b6 0x1adc033c87100f5 0x1ec404b87a680f7 0x1c11e86c70e3a) (w 0x2cc0188911002e 0x144317810b0a52 0x1e40bf85a7139e 0xb40048cd70136)) (q (w 0x16c117807d00a6 0x5e05a8157044a 0x24b45298059041d 0x2a440388831047a) (w 0x16942df873b00de 0x16c02b822f002e 0x55c1128cd70012 0x1e405a807d00a6))) (q (q (w 0x6440c6810a8013 0x30c000878a802f 0x1243df40318f36 0xc3c04940498476) (w 0x644026818880a3 0x202026c11b09aa 0x26a02bc87708a2 0x1b4c0364059816a)) (q (w 0x3c18780a080b7 0x9c43c6806f81a2 0x4f43cc80ab0722 0x1e543c48205023a) (w 0x7fc489805d0c4a 0x1743c7800b0186 0x19f402b80aa80e3 0x3c03781dd04e2)))) (q (q (q (w 0x3e0fe839101a2 0x47401187990f1a 0x1c403b89130016 0x1e3c3c486250f2a) (w 0x1b202bc05d0186 0x169c2df81170c82 0x16426a8625023e 0x18dc01b405780ae)) (q (w 0x16c03f405d89aa 0x184029805d023e 0x244c007893e80b7 0x12c03b87950f32) (w 0x2ec55e811d137e 0x30c036804305a6 0xc405c87890f1e 0xc4017805700b6))) (q (q (w 0x32007c05700b6 0xb4394882b071a 0x240c23a800700ee 0x27419c8819084e) (w 0x1f44b784250856 0x424083823b0f8a 0x202400088350206 0x27bc4b3804e8003)) (q (w 0x19e433d89751056 0x9c1cc85bf0b86 0xf2c3948831071a 0x2e404a8077000a) (w 0x25bc13688190002 0xac414841500fa 0x1f14215809d0852 0x109c48184750476))))) (q (q (q (q (w 0x4240818107084a 0x40c36586490a8a 0x601b81070212 0x4005400d8216) (w 0x9e0008a428017 0x2b2009c0010025 0x401c402b8002 0x600080168073)) (q (w 0x8ec0c080150f95 0x5e14488ea802b 0x180a025c0670cd1 0x8ec3de404f80f6) (w 0x18244af804480af 0x32c3e5405b8476 0x59c475803300b6 0x1f0411e823b0f3a))) (q (q (w 0x1f3a019c23b0f8e 0x1e743e08033000a 0x2a2019c23d0476 0x270c304895f004a) (w 0x1f0402980b700fa 0xcc475854502ce 0x16e11e823b0f3a 0xcc02d80170091)) (q (w 0x126320805e802f 0x15c304804b00e9 0x151403b805500fa 0x5c11d823d0f3a) (w 0x5c198806a802f 0x9c034802903a6 0x19044b889c300be 0xcc26a811f00a6)))) (q (q (q (w 0x8f411d879d0a8a 0x2843e0401791d6 0x252c226831304e2 0x1f409c80150c12) (w 0x229c00980770072 0x3fc080800700be 0x8f43ce84d50232 0x23ac2a2804d0dfe)) (q (w 0x1514320823b002e 0x1e7447580170232 0x15ba009c23d0476 0xa403e8ae900e6) (w 0x814234835b014e 0x1c172801306da 0x8f411d879d0a8a 0x4e019801711d6))) (q (q (w 0xc449f80350151 0x47401287890016 0x27c057802900ee 0x4c05a823f0112) (w 0x279c53440178a8a 0x1ce449f80190942 0x222414187930f36 0x8bc1168169005e)) (q (w 0x3c042801b020a 0x8fc2a280b5002e 0x7f401d401b8026 0x1b7c489879910ee) (w 0xf2c50280770032 0x1e6c0178b090f26 0x3fc00d800b0062 0x1e240098545001e)))))) (q (q (q (q (q (w 0xb4c0184019847e 0x3fc00c81530016 0x4c11f8545001e 0x2c08f80488017) (w 0x54c006400b8a8a 0x8405a81d5055e 0x2c051809f023a 0x2e00985450036)) (q (w 0x5c0078153055d 0x151400980b5047e 0x18940178030802f 0x5c04f808f00da) (w 0x131c009823f0a8a 0xe200bc00b002a 0x5400b811f0092 0x151403e85450016))) (q (q (w 0x1e2c02182d28017 0x10e43478667003e 0x79c0fc8793082a 0x4c2a2812301fe) (w 0x1e440e8878904ee 0x434003800b047e 0x66002893e802f 0x4c00b80230f32)) (q (w 0x2b8a00bc00b047e 0x27407183c5018e 0x2bc20c801d004a 0x3fc05a8091008e) (w 0x4c2a280990042 0x4a00bc0170016 0x2d40f380170a6a 0x4a00dc5450026)))) (q (q (q (w 0x1a1c031401d8082 0x4437a872d0c06 0x4640d800708a6 0x1c0c22981fd009d) (w 0x5400887f90e46 0xac01e80050002 0x55c02986410306 0x27c0f481b5003a)) (q (w 0x4c003801b0046 0x1dc00b81d10016 0x78c29a40018a8a 0x8fc3c4801d0026) (w 0x162a280010c1e 0x2e55280670d41 0x2a008c1570025 0x1c032878b0826))) (q (q (w 0x1e4c000860f03d6 0x4c11f854503f2 0x2c054878c8017 0x1e641c88019001e) (w 0x54c012800d040a 0x4c11f8a0703c6 0x1400e85450c1e 0x40ff89130286)) (q (w 0x89c00940058022 0x400e800503c6 0x266c1c680448003 0x23743d88009010e) (w 0x4c2d384d50d8e 0x22042a2823d0e76 0x5dc65c40058002 0x269432f808d0556))))) (q (q (q (q (w 0x1ec418980030d56 0x1354363827711ba 0x21c11e873b0b4e 0x4c2a288810012) (w 0x1c72001c0070002 0x22c2a280e9000a 0x292002c23d0002 0x241c3896300b2)) (q (w 0x186c00184a10f6e 0x4c46e87b1000a 0x220439d89850c3a 0x411e81ff0a8a) (w 0x23743d8899b008a 0x1cec2d384d50d8e 0x22040048087047a 0x20c00080130a8a))) (q (q (w 0x4c2a288810012 0x8f44b140038002 0x151400088810012 0x1444cd40058026) (w 0x135415686c704ee 0xb42d3861d0f62 0x21c39d8007130a 0x1e942a288810012)) (q (w 0x40098003017a 0x16002800b847a 0x1c7429281ff0ad9 0x266c187838d007e) (w 0x13543638a270162 0x169c30e87b10c5e 0x1cec0038985005a 0x15144408009010e)))) (w 0x400180bd0f4a 0xe1c0028013047a 0x370016 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h24 h30 h32 h55 h59 h61 h69 h75 h95 h111 h112 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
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
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4122,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1424,(R u63 Z2401 63),Z3491⟩,⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z1777,Z2719,Z3762⟩,⟨(R u82 Z907 82),(R Z2009 u111 111),Z2906,Z3906⟩,⟨Z1168,(R u75 Z2205 75),Z3216,Z4013⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z4138 u112 112),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3577⟩,⟨Z634,(R u98 Z1837 98),Z2755,Z3809⟩,⟨(R (R Z964 u67 67) u81 81),Z2044,(R Z2962 u123 123),Z3928⟩,⟨(R Z1233 u96 96),Z2258,(R u63 Z3246 63),Z4038⟩⟩,⟨⟨⟨Z319,Z4158,Z319,Z319⟩,(R u63 (R u32 Z1563 32) 63),Z2632,Z3635⟩,⟨Z701,(R u69 Z1898 69),Z2804,Z3840⟩,⟨Z1021,Z2086,Z3007,Z3950⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2324 u111 111),(R u127 Z3292 127),(R Z4056 u112 112)⟩⟩,⟨⟨Z400,(R u34 (R Z1729 u2 2) 34),Z2678,Z3718⟩,⟨(R u75 Z761 75),(R u98 Z1949 98),(R (R Z2883 u24 24) u55 55),Z3877⟩,⟨Z1076,(R u98 Z2148 98),Z3112,Z3970⟩,⟨Z1369,Z2365,Z3341,Z4104⟩⟩⟩,⟨⟨⟨⟨Z141,Z4126,Z141,Z141⟩,Z1436,Z2456,Z3517⟩,⟨(R u75 Z594 75),(R (R Z1794 u67 67) u97 97),(R (R Z2726 u55 55) u61 61),Z3786⟩,⟨(R u82 Z914 82),Z2014,Z2911,Z3910⟩,⟨(R Z1180 u95 95),Z2226,Z3220,Z4023⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4144,(R u69 Z275 69),(R u69 Z275 69)⟩,Z1532,(R u98 (R u82 Z2586 82) 98),Z3594⟩,⟨(R u69 Z646 69),Z1850,Z2776,Z3823⟩,⟨(R u18 Z974 18),(R Z2059 u112 112),Z2971,Z3933⟩,⟨Z1239,(R Z2271 u112 112),Z3264,Z4042⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4163,(R u69 Z329 69),(R u69 Z329 69)⟩,(R u63 Z1572 63),(R Z2642 u123 123),Z3651⟩,⟨Z716,(R u34 Z1910 34),(R u127 Z2840 127),Z3858⟩,⟨Z1038,Z2096,Z3071,Z3955⟩,⟨(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3318,Z4060⟩⟩,⟨⟨Z405,(R u98 Z1739 98),Z2682,Z3724⟩,⟨Z808,Z1971,Z2889,Z3881⟩,⟨(R u82 Z1113 82),(R u98 Z2158 98),(R Z3118 u123 123),Z3974⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2377 u112 112),Z3439,Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4130,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1447,(R Z2461 u16 16),Z3538⟩,⟨(R u75 Z600 75),(R u34 Z1800 34),Z2733,Z3792⟩,⟨Z924,Z2020,(R (R Z2935 u59 59) u61 61),Z3915⟩,⟨Z1214,Z2233,(R Z3224 u125 125),Z4028⟩⟩,⟨⟨⟨(R u69 Z283 69),Z4150,(R u69 Z283 69),(R u69 Z283 69)⟩,Z1536,Z2598,Z3614⟩,⟨(R u69 Z653 69),Z1880,Z2783,Z3829⟩,⟨(R u82 Z999 82),Z2064,Z2991,Z3937⟩,⟨Z1251,(R Z2297 u61 61),(R u63 (R u32 Z3268 32) 63),Z4046⟩⟩,⟨⟨Z336,(R u32 (R (R Z1629 u16 16) u30 30) 32),Z2647,Z3680⟩,⟨Z724,(R u34 Z1922 34),(R u127 Z2847 127),Z3863⟩,⟨(R u69 Z1052 69),(R (R Z2114 u73 73) u97 97),(R Z3092 u59 59),Z3959⟩,⟨(R u82 Z1328 82),Z2333,Z3325,Z4064⟩⟩,⟨⟨(R Z429 u11 11),Z1746,Z2692,Z3738⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1984 u55 55),Z2897,Z3885⟩,⟨(R u82 Z1121 82),Z2170,(R Z3122 u123 123),Z3978⟩,⟨(R u32 Z1401 32),(R u63 Z2385 63),Z3460,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4134 u112 112),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R Z1473 u61 61),(R (R Z2537 u81 81) u97 97),Z3543⟩,⟨Z622,(R u98 Z1827 98),(R Z2750 u125 125),Z3803⟩,⟨Z948,Z2031,Z2958,Z3919⟩,⟨Z1227,Z2242,(R Z3228 u125 125),Z4032⟩⟩,⟨⟨⟨Z307,Z4154,Z307,Z307⟩,(R Z1552 u96 96),(R (R Z2620 u55 55) u59 59),Z3618⟩,⟨Z660,(R u69 Z1888 69),Z2794,Z3833⟩,⟨(R u82 Z1009 82),Z2076,Z2997,Z3943⟩,⟨Z1268,Z2307,(R u63 Z3272 63),Z4051⟩⟩,⟨⟨Z346,(R u34 (R u1 Z1663 1) 34),Z2655,Z3686⟩,⟨(R (R Z749 u11 11) u16 16),(R u98 Z1942 98),Z2855,Z3873⟩,⟨Z1064,(R u34 Z2125 34),Z3108,Z3964⟩,⟨(R Z1363 u59 59),Z2361,Z3333,Z4093⟩⟩,⟨⟨(R u75 Z545 75),Z1764,Z2699,Z3758⟩,⟨(R u18 Z891 18),Z1997,Z2902,Z3897⟩,⟨(R (R Z1151 u24 24) u55 55),(R (R Z2195 u11 11) u59 59),(R (R Z3199 u30 30) u61 61),Z3985⟩,⟨(R u32 Z1411 32),(R u63 Z2394 63),Z3465,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4123,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1428,(R u63 Z2402 63),Z3495⟩,⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z1778,(R (R Z2721 u55 55) u61 61),Z3763⟩,⟨(R u82 Z909 82),(R Z2010 u111 111),Z2907,Z3907⟩,⟨(R Z1176 u95 95),(R u75 Z2211 75),Z3217,Z4017⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R Z4139 u112 112),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3579⟩,⟨Z637,(R u98 Z1839 98),Z2756,Z3810⟩,⟨(R (R Z966 u67 67) u81 81),Z2047,(R (R Z2964 u123 123) u125 125),Z3929⟩,⟨(R Z1234 u96 96),Z2259,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4039⟩⟩,⟨⟨⟨Z320,Z4160,Z320,Z320⟩,(R u63 Z1568 63),Z2633,Z3639⟩,⟨Z707,(R Z1899 u97 97),Z2805,Z3841⟩,⟨Z1023,Z2088,Z3015,Z3951⟩,⟨Z1288,(R (R Z2325 u111 111) u125 125),(R u127 Z3295 127),Z4057⟩⟩,⟨⟨Z401,(R u98 Z1735 98),Z2679,Z3719⟩,⟨(R (R Z774 u95 95) u111 111),Z1955,(R (R Z2884 u24 24) u55 55),Z3878⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3113,Z3971⟩,⟨(R u75 Z1370 75),Z2374,Z3384,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4127,Z184,Z184⟩,Z1440,(R Z2458 u16 16),Z3521⟩,⟨(R u75 Z597 75),(R (R Z1795 u67 67) u97 97),Z2727,Z3787⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2016,Z2912,Z3912⟩,⟨(R Z1181 u95 95),Z2229,Z3221,Z4024⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4146,(R u69 Z276 69),(R u69 Z276 69)⟩,Z1533,(R u98 (R u82 Z2587 82) 98),Z3595⟩,⟨Z647,Z1852,Z2779,Z3826⟩,⟨(R u18 Z986 18),(R Z2061 u112 112),Z2972,Z3934⟩,⟨Z1242,(R Z2275 u112 112),(R u63 Z3265 63),Z4043⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4164,(R u69 Z330 69),(R u69 Z330 69)⟩,(R u63 Z1573 63),(R Z2644 u123 123),Z3661⟩,⟨Z717,(R u34 Z1911 34),(R u127 Z2841 127),Z3859⟩,⟨(R Z1044 u5 5),Z2102,Z3085,Z3956⟩,⟨(R u82 Z1319 82),Z2329,Z3319,Z4061⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1740 98),Z2683,Z3733⟩,⟨Z814,(R Z1979 u55 55),Z2891,Z3882⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),(R Z3119 u123 123),Z3975⟩,⟨Z1394,(R Z2378 u112 112),Z3445,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4131,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R (R Z1469 u30 30) u61 61),Z2488,Z3539⟩,⟨Z617,(R u34 Z1810 34),Z2739,Z3799⟩,⟨Z935,Z2021,(R (R Z2938 u59 59) u61 61),Z3916⟩,⟨Z1215,Z2235,(R Z3225 u125 125),Z4029⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4151,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1545,(R (R Z2615 u55 55) u59 59),Z3615⟩,⟨Z654,(R u69 Z1882 69),Z2787,Z3830⟩,⟨(R u82 Z1000 82),Z2065,Z2992,Z3938⟩,⟨Z1254,(R Z2299 u61 61),(R u63 Z3269 63),Z4047⟩⟩,⟨⟨(R u69 Z340 69),(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),Z2652,Z3682⟩,⟨(R (R Z745 u11 11) u16 16),(R u98 Z1932 98),(R u127 Z2849 127),Z3864⟩,⟨(R u69 Z1057 69),(R (R Z2115 u73 73) u97 97),(R Z3093 u59 59),Z3960⟩,⟨(R u82 Z1329 82),Z2339,Z3327,Z4081⟩⟩,⟨⟨Z466,Z1752,Z2693,Z3739⟩,⟨(R u18 (R u1 Z836 1) 18),Z1985,Z2899,Z3886⟩,⟨Z1126,Z2172,Z3123,Z3979⟩,⟨Z1404,(R u63 Z2388 63),Z3462,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z4135 u112 112),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1478,(R (R Z2538 u81 81) u97 97),Z3572⟩,⟨Z624,(R u98 Z1828 98),(R Z2751 u125 125),Z3805⟩,⟨Z950,Z2040,(R (R Z2959 u123 123) u125 125),Z3922⟩,⟨(R Z1229 u96 96),Z2252,Z3229,Z4033⟩⟩,⟨⟨⟨Z308,Z4155,Z308,Z308⟩,(R u63 (R u32 Z1557 32) 63),Z2621,Z3619⟩,⟨(R u69 Z664 69),Z1892,Z2795,Z3835⟩,⟨(R u82 Z1010 82),Z2077,Z2998,Z3944⟩,⟨Z1274,Z2309,(R u63 (R u32 Z3273 32) 63),Z4053⟩⟩,⟨⟨(R Z351 u67 67),(R u34 (R u1 Z1666 1) 34),Z2656,Z3688⟩,⟨(R u75 Z751 75),(R u98 Z1943 98),Z2859,Z3874⟩,⟨(R u69 Z1065 69),(R u34 Z2131 34),Z3109,Z3965⟩,⟨(R (R Z1364 u11 11) u59 59),Z2362,Z3335,Z4099⟩⟩,⟨⟨(R u75 Z548 75),Z1765,Z2700,Z3759⟩,⟨(R u18 Z894 18),(R Z2005 u111 111),Z2903,Z3900⟩,⟨(R (R Z1153 u24 24) u55 55),(R (R Z2196 u11 11) u59 59),(R (R Z3200 u30 30) u61 61),Z3995⟩,⟨(R u32 Z1412 32),(R u63 Z2396 63),Z3467,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),(R Z4124 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1429,Z2440,Z3496⟩,⟨Z565,Z1780,(R (R Z2722 u55 55) u61 61),Z3764⟩,⟨(R u82 Z910 82),Z2011,Z2909,Z3908⟩,⟨(R Z1177 u95 95),(R (R Z2217 u111 111) u123 123),Z3218,Z4018⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R Z4140 u112 112),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3589⟩,⟨(R Z639 u5 5),(R u98 Z1840 98),Z2757,Z3816⟩,⟨(R (R Z967 u67 67) u81 81),Z2053,Z2965,Z3930⟩,⟨Z1235,Z2265,(R u127 Z3250 127),Z4040⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4161,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u63 Z1569 63),Z2636,Z3641⟩,⟨Z712,Z1905,(R u127 Z2834 127),Z3848⟩,⟨Z1027,Z2091,Z3016,(R Z3952 u112 112)⟩,⟨(R u18 Z1297 18),(R (R Z2326 u111 111) u125 125),(R (R Z3316 u96 96) u112 112),Z4058⟩⟩,⟨⟨Z402,(R u98 Z1736 98),Z2680,Z3721⟩,⟨Z804,Z1958,Z2886,Z3879⟩,⟨(R u82 Z1107 82),(R u98 Z2154 98),Z3114,(R Z3972 u112 112)⟩,⟨(R u75 Z1375 75),Z2375,Z3397,Z4107⟩⟩⟩,⟨⟨⟨⟨Z186,Z4128,Z186,Z186⟩,(R Z1441 u96 96),(R Z2459 u16 16),Z3524⟩,⟨(R u75 Z598 75),(R (R Z1796 u67 67) u97 97),Z2729,Z3789⟩,⟨Z917,Z2017,(R (R Z2933 u59 59) u61 61),Z3913⟩,⟨Z1211,Z2230,Z3222,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4148,(R u69 Z277 69),(R u69 Z277 69)⟩,Z1534,Z2594,Z3596⟩,⟨Z648,Z1866,Z2781,Z3827⟩,⟨(R u82 Z997 82),(R Z2062 u112 112),Z2989,Z3935⟩,⟨Z1245,Z2276,(R u63 Z3266 63),Z4044⟩⟩,⟨⟨⟨Z334,Z4165,Z334,Z334⟩,(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),(R Z2645 u123 123),Z3663⟩,⟨Z718,(R u34 Z1916 34),(R u127 Z2843 127),Z3860⟩,⟨(R Z1048 u5 5),(R Z2111 u97 97),Z3087,Z3957⟩,⟨(R u82 Z1323 82),Z2331,Z3321,Z4062⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1742 98),Z2690,Z3735⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1982 u55 55),Z2892,Z3883⟩,⟨(R u82 Z1119 82),(R u98 Z2163 98),(R Z3120 u123 123),Z3976⟩,⟨(R u32 Z1399 32),(R Z2379 u112 112),Z3446,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4132,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R (R Z1470 u30 30) u61 61),Z2499,Z3540⟩,⟨Z618,(R u34 Z1811 34),(R Z2747 u125 125),Z3800⟩,⟨Z936,Z2025,Z2946,Z3917⟩,⟨Z1218,Z2236,(R Z3226 u125 125),Z4030⟩⟩,⟨⟨⟨Z300,Z4152,Z300,Z300⟩,Z1546,(R (R Z2616 u55 55) u59 59),Z3616⟩,⟨(R u69 Z658 69),Z1886,Z2788,Z3831⟩,⟨(R u82 Z1007 82),Z2067,Z2994,Z3939⟩,⟨Z1262,(R Z2300 u61 61),(R u63 Z3270 63),Z4048⟩⟩,⟨⟨(R u69 Z341 69),(R u32 (R (R Z1631 u16 16) u24 24) 32),Z2653,Z3683⟩,⟨(R (R Z747 u11 11) u16 16),(R u98 Z1936 98),(R u127 Z2850 127),Z3866⟩,⟨Z1058,(R (R Z2116 u73 73) u97 97),(R Z3094 u59 59),Z3961⟩,⟨(R u82 Z1332 82),Z2342,Z3328,Z4083⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z1754,Z2696,Z3741⟩,⟨(R u18 (R u1 Z838 1) 18),Z1990,Z2900,Z3895⟩,⟨Z1129,(R Z2191 u59 59),Z3177,Z3980⟩,⟨(R u32 Z1406 32),(R u63 Z2390 63),Z3463,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R Z4136 u112 112),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1479,(R (R Z2539 u81 81) u97 97),Z3574⟩,⟨Z628,(R u98 Z1829 98),(R Z2752 u125 125),Z3806⟩,⟨Z952,Z2041,(R (R Z2960 u123 123) u125 125),Z3923⟩,⟨(R Z1230 u96 96),Z2253,(R u63 Z3235 63),Z4034⟩⟩,⟨⟨⟨Z309,Z4156,Z309,Z309⟩,(R u63 (R u32 Z1560 32) 63),Z2623,Z3620⟩,⟨(R Z667 u73 73),(R u69 Z1893 69),Z2799,Z3837⟩,⟨(R u82 Z1011 82),Z2080,Z3003,Z3945⟩,⟨(R (R Z1282 u73 73) u81 81),Z2311,(R u63 (R u32 Z3274 32) 63),Z4054⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1668 1) 34),Z2671,Z3697⟩,⟨Z752,(R u98 Z1944 98),(R Z2880 u55 55),Z3875⟩,⟨(R u69 Z1069 69),(R u34 Z2134 34),Z3110,Z3967⟩,⟨(R (R Z1366 u11 11) u59 59),Z2363,Z3337,Z4101⟩⟩,⟨⟨(R u75 Z557 75),Z1766,Z2707,Z3760⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2006 u111 111),Z2904,Z3901⟩,⟨(R (R Z1154 u24 24) u55 55),Z2198,(R (R Z3201 u30 30) u61 61),Z3997⟩,⟨(R u32 Z1413 32),(R u63 Z2398 63),Z3488,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z104 1),Z4125,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1430,Z2446,Z3500⟩,⟨(R (R Z590 u11 11) u16 16),Z1789,(R (R Z2724 u55 55) u61 61),Z3784⟩,⟨(R u82 Z912 82),Z2013,Z2910,(R Z3909 u112 112)⟩,⟨(R Z1179 u95 95),Z2223,Z3219,Z4022⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4142,(R u69 Z244 69),(R u69 Z244 69)⟩,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3591⟩,⟨(R Z640 u5 5),(R u98 Z1841 98),Z2768,Z3817⟩,⟨Z970,Z2056,Z2966,(R Z3931 u112 112)⟩,⟨Z1236,Z2269,(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4162,(R u69 Z328 69),(R u69 Z328 69)⟩,(R u63 Z1571 63),(R Z2641 u123 123),Z3644⟩,⟨Z713,(R u34 Z1906 34),(R u127 Z2837 127),Z3854⟩,⟨Z1032,Z2093,Z3017,Z3954⟩,⟨(R u18 Z1303 18),(R Z2327 u125 125),Z3317,Z4059⟩⟩,⟨⟨Z403,(R u98 Z1737 98),Z2681,Z3722⟩,⟨Z805,Z1962,Z2888,Z3880⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),Z3115,Z3973⟩,⟨(R u75 Z1381 75),(R Z2376 u112 112),Z3408,Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4129,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R Z1446 u96 96),(R Z2460 u16 16),Z3536⟩,⟨(R u75 Z599 75),Z1799,Z2730,Z3791⟩,⟨Z922,Z2019,(R (R Z2934 u59 59) u61 61),Z3914⟩,⟨Z1212,Z2231,Z3223,Z4027⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4149,(R u69 Z281 69),(R u69 Z281 69)⟩,Z1535,Z2597,Z3613⟩,⟨(R u69 Z652 69),(R Z1874 u5 5),Z2782,Z3828⟩,⟨(R u82 Z998 82),(R Z2063 u112 112),Z2990,Z3936⟩,⟨Z1248,Z2283,(R u63 Z3267 63),Z4045⟩⟩,⟨⟨⟨Z335,Z4167,Z335,Z335⟩,(R u32 (R (R Z1628 u24 24) u30 30) 32),(R Z2646 u123 123),Z3665⟩,⟨Z722,(R u34 Z1917 34),(R u127 Z2846 127),Z3861⟩,⟨Z1051,(R (R Z2112 u73 73) u97 97),Z3091,Z3958⟩,⟨(R u82 Z1325 82),Z2332,Z3323,Z4063⟩⟩,⟨⟨(R u1 Z426 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2691,Z3737⟩,⟨(R (R Z829 u96 96) u112 112),(R Z1983 u55 55),Z2895,Z3884⟩,⟨(R u82 Z1120 82),Z2166,(R Z3121 u123 123),Z3977⟩,⟨(R u32 Z1400 32),(R Z2381 u112 112),Z3449,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z4133 u112 112),(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R (R Z1471 u30 30) u61 61),Z2525,Z3542⟩,⟨Z621,(R u98 Z1826 98),(R Z2748 u125 125),Z3801⟩,⟨Z938,Z2028,Z2947,Z3918⟩,⟨Z1224,Z2240,(R Z3227 u125 125),Z4031⟩⟩,⟨⟨⟨Z306,Z4153,Z306,Z306⟩,(R Z1547 u96 96),(R (R Z2619 u55 55) u59 59),Z3617⟩,⟨(R u69 Z659 69),(R u69 Z1887 69),Z2793,Z3832⟩,⟨(R u82 Z1008 82),Z2070,Z2995,Z3940⟩,⟨Z1265,(R Z2302 u61 61),(R u63 (R u32 Z3271 32) 63),Z4049⟩⟩,⟨⟨(R u69 Z342 69),(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),Z2654,Z3684⟩,⟨(R Z748 u16 16),(R u98 Z1937 98),(R u127 Z2852 127),Z3868⟩,⟨(R u69 Z1063 69),Z2117,(R Z3096 u59 59),Z3963⟩,⟨Z1341,Z2345,Z3331,(R Z4085 u112 112)⟩⟩,⟨⟨(R u75 Z544 75),Z1763,Z2697,Z3756⟩,⟨(R u18 (R u1 Z840 1) 18),Z1994,Z2901,Z3896⟩,⟨Z1141,(R (R Z2193 u11 11) u59 59),(R Z3198 u61 61),Z3983⟩,⟨(R u32 Z1407 32),(R u63 Z2392 63),Z3464,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z4137 u112 112),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R Z1494 u95 95),(R u34 (R u18 Z2557 18) 34),Z3575⟩,⟨Z631,(R u98 Z1836 98),Z2753,Z3808⟩,⟨Z961,Z2043,(R (R Z2961 u123 123) u125 125),Z3924⟩,⟨(R Z1232 u96 96),Z2257,(R u63 Z3236 63),Z4036⟩⟩,⟨⟨⟨Z310,Z4157,Z310,Z310⟩,(R u63 (R u32 Z1562 32) 63),Z2630,Z3632⟩,⟨Z671,(R u69 Z1894 69),Z2802,Z3839⟩,⟨(R u82 Z1012 82),Z2083,Z3004,Z3949⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),(R u127 Z3291 127),Z4055⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R u34 (R u1 Z1669 1) 34),Z2673,Z3716⟩,⟨(R u75 Z755 75),(R u98 Z1948 98),(R (R Z2881 u24 24) u55 55),Z3876⟩,⟨(R Z1071 u81 81),(R u98 Z2145 98),Z3111,Z3969⟩,⟨(R (R Z1367 u11 11) u59 59),Z2364,Z3339,Z4103⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z1768,Z2710,Z3761⟩,⟨(R u82 Z906 82),(R Z2008 u111 111),Z2905,Z3902⟩,⟨(R Z1155 u55 55),(R u75 Z2200 75),Z3215,(R Z3999 u112 112)⟩,⟨Z1423,(R u63 Z2399 63),Z3489,Z4121⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
