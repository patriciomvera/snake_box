import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2559809 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1384489) (lf 5973401683) (lf 9664512016)) (node (lf 113811198713999) (lf 106114751783057) (lf 7047274535) (lf 1876131)) (node (lf 720660063086346376) (lf 11658617006051033448476) (lf 16443662549) (lf 13825261646)) (node (lf 8191075032088930599054) (lf 129207314768011) (lf 3408175) (lf 8191075032088930599054))) (node (node (lf 13355901063) (lf 129204361732267) (lf 103972048106303450790821912) (lf 131951596797976)) (node (lf 82209907429036952849072140) (lf 133603213615283) (lf 131407411962027) (lf 136351119769646)) (node (lf 87421711769739) (lf 12684992669) (lf 2039929) (lf 14630568026)) (node (lf 18143888220177) (lf 1695823) (lf 3506497) (lf 18143888220177))) (node (node (lf 11476770955) (lf 12684992683) (lf 990912328639266970) (lf 133051376877596)) (node (lf 12013756563) (lf 16443220149) (lf 15906480301) (lf 12482797626)) (node (lf 8043618172539944263826) (lf 1876169) (lf 1958111) (lf 16241279077)) (node (lf 88521223381137) (lf 62127843434513) (lf 3391835) (lf 88521223381137))) (node (node (lf 918828891648401546) (lf 1071953480082833550) (lf 14967070879) (lf 131951999451166)) (node (lf 47832447049751) (lf 94300641405253634983526424) (lf 132507057856689) (lf 12885737536)) (node (lf 121508719763613) (lf 15638012103) (lf 3277077) (lf 121508719763613)) (node (lf 1384611) (lf 1728595) (lf 3187075) (lf 1384611)))) (node (node (node (lf 1204363) (lf 3825541129) (lf 5839151127) (lf 136349106503696)) (node (lf 96217938911367) (lf 132504104607917) (lf 136905372803273) (lf 16107462768)) (node (lf 972865490711134344) (lf 12953559227) (lf 136905641074869) (lf 136353267253326)) (node (lf 999886538786652302) (lf 6241755211) (lf 3211577) (lf 999886538786652302))) (node (node (lf 92918464454791) (lf 129205167055019) (lf 1794139) (lf 10940022812)) (node (lf 7674566190327676371080) (lf 133603213598867) (lf 1071986469458493610) (lf 113261912113206)) (node (lf 120407060603027) (lf 1441187618913386528) (lf 16712106200) (lf 136354072559706)) (node (lf 53328528777233) (lf 131405666967755) (lf 3195205) (lf 53328528777233))) (node (node (lf 11476885643) (lf 12684992653) (lf 53332555767837) (lf 95668115193886)) (node (lf 15944596496403) (lf 3825655831) (lf 16175194287) (lf 12483035194)) (node (lf 1286173) (lf 125358554317000) (lf 3293443) (lf 15704342630)) (node (lf 725166411895472272) (lf 132505178595533) (lf 3473761) (lf 725166411895472272))) (node (node (lf 43431850270727) (lf 26941189365777) (lf 1585320401323098144) (lf 12214255651)) (node (lf 100615985504407) (lf 1414163272302936090) (lf 1085498367650955440) (lf 136352327729216)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 3359007) (lf 8117414157133615939724)) (node (lf 1482925) (lf 119860996235410) (lf 83572547584016) (lf 1482925)))) (node (node (node (lf 1105927) (lf 11879653513) (lf 53332287348821) (lf 100065759117336)) (node (lf 7600770206283894702214) (lf 132503030800529) (lf 1117024664621449416) (lf 16644333688)) (node (lf 17044376608779) (lf 12685107373) (lf 991319) (lf 1876054)) (node (lf 35736342749213) (lf 14027432139) (lf 3473723) (lf 35736342749213))) (node (node (lf 110511187435657) (lf 8633913991695816810658) (lf 122610379350219) (lf 113260167282716)) (node (lf 7674638256168252833928) (lf 1482805) (lf 132507057873101) (lf 12214640694)) (node (lf 102815008776339) (lf 12953551008) (lf 16443613373) (lf 16107044960)) (node (lf 53330676293657) (lf 8781650092566125297806) (lf 3244363) (lf 53330676293657))) (node (node (lf 1155085) (lf 11142049619144025096206) (lf 121510733455517) (lf 113260301500446)) (node (lf 99516339658901) (lf 12282380438) (lf 1080995317913600174) (lf 128655343566906)) (node (lf 85835946946058649289785356) (lf 13423403142) (lf 3514795) (lf 131957099724906)) (node (lf 1335331) (lf 132505178595473) (lf 3285391) (lf 1335331))) (node (node (lf 43433863667727) (lf 62125695688721) (lf 133056209641634) (lf 12886237248)) (node (lf 711652314142883974) (lf 103366643826842) (lf 133605898215603) (lf 835651)) (node (lf 1288047087694594070) (lf 1663051) (lf 3490079) (lf 1288047087694594070)) (node (lf 1368103) (lf 14564368595) (lf 95667175669776) (lf 1368103)))) (node (node (node (lf 11208302727) (lf 1400875) (lf 66526426882073) (lf 10201251864)) (node (lf 7600842271574514024582) (lf 1466419) (lf 131407546245347) (lf 11677646894)) (node (lf 50029859659795) (lf 106115557073053) (lf 942135) (lf 16241279062)) (node (lf 53328528793625) (lf 15906513101) (lf 3309885) (lf 53328528793625))) (node (node (lf 2885902347) (lf 3020251149) (lf 122610245001371) (lf 15369207836)) (node (lf 12013707411) (lf 12685058227) (lf 130307900154029) (lf 131953610063926)) (node (lf 120409073868947) (lf 614467) (lf 16376496316) (lf 1876070)) (node (lf 106113677910173) (lf 53331750412365) (lf 3539279) (lf 106113677910173))) (node (node (lf 86321394720907) (lf 1360112928808026126) (lf 14832803997) (lf 10604027934)) (node (lf 30238650327059) (lf 35737953558569) (lf 1657386792527724592) (lf 113262583201856)) (node (lf 86322065875085) (lf 5973352521) (lf 3293453) (lf 136355548954736)) (node (lf 1466531) (lf 941365585509941392) (lf 3506545) (lf 1466531))) (node (node (lf 87420906365063) (lf 132503030849709) (lf 1908965) (lf 1335382)) (node (lf 88520954929289) (lf 35738222026805) (lf 133605831098546) (lf 119860592590926)) (node (lf 122606352326807) (lf 129207314784459) (lf 3260709) (lf 122606352326807)) (node (lf 100616656707719) (lf 16443449557) (lf 113259361976336) (lf 100616656707719))))) (node (node (node (node (lf 1138823) (lf 3825541159) (lf 5973401671) (lf 128652524994576)) (node (lf 96217938911371) (lf 132504104607919) (lf 6912794663) (lf 835619)) (node (lf 7969714099905612644488) (lf 106115557187765) (lf 16443662517) (lf 128656685744206)) (node (lf 999887088878043286) (lf 981897982156300426) (lf 3457327) (lf 999887088878043286))) (node (node (lf 13356032135) (lf 102815948431499) (lf 136903762026649) (lf 133051108442136)) (node (lf 82209907429036952849072136) (lf 102816619585683) (lf 129207851638955) (lf 102266795671606)) (node (lf 102815008792731) (lf 7084401006900703232156) (lf 136905641238745) (lf 128657491050586)) (node (lf 35736342732825) (lf 1504246261309063182) (lf 3522881) (lf 35736342732825))) (node (node (lf 10403045515) (lf 15906218155) (lf 999919527894007962) (lf 136349911810076)) (node (lf 14161240211) (lf 1499191) (lf 8855504637150434525356) (lf 113262180548666)) (node (lf 8043618172539944263818) (lf 1745101) (lf 1949918) (lf 16242221170)) (node (lf 106113677893785) (lf 53331750395921) (lf 3244381) (lf 106113677893785))) (node (node (lf 918828892453707914) (lf 1071952929991475342) (lf 14966972575) (lf 133051511095326)) (node (lf 87421443301523) (lf 1531963) (lf 1085498367919587536) (lf 128655746220096)) (node (lf 121506572181645) (lf 13490512009) (lf 3391773) (lf 121506572181645)) (node (lf 1417385) (lf 133605361361107) (lf 3219847) (lf 1417385)))) (node (node (node (lf 1335435) (lf 11879653543) (lf 5839052823) (lf 85772107743256)) (node (lf 113810124955783) (lf 132503030833297) (lf 136905372803241) (lf 16241279011)) (node (lf 972865490711117960) (lf 103916399665309) (lf 9150688575524852891828) (lf 14630469718)) (node (lf 1318945) (lf 5167996941) (lf 3309881) (lf 1318945))) (node (node (lf 92919001325703) (lf 129204361715851) (lf 1558296054712647706) (lf 100066027552796)) (node (lf 7674638247921714299016) (lf 6863008549520194945170) (lf 1071985919098699946) (lf 12214517814)) (node (lf 102814874558603) (lf 1441187618644951072) (lf 136905574121688) (lf 1876064)) (node (lf 53330676293661) (lf 8781650092566125297862) (lf 3227973) (lf 53330676293661))) (node (node (lf 13624369291) (lf 15906349229) (lf 53332555702301) (lf 100066161770526)) (node (lf 29139004497941) (lf 100617327796375) (lf 16040943823) (lf 12483076154)) (node (lf 33537051025421) (lf 1630279) (lf 3326211) (lf 16107044966)) (node (lf 864779649745649816) (lf 114912858316945) (lf 3490145) (lf 864779649745649816))) (node (node (lf 25840603766799) (lf 35737416622121) (lf 1585320401323032608) (lf 12215148598)) (node (lf 100615582834823) (lf 103916399648939) (lf 1085497268139327664) (lf 13825065027)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 3408159) (lf 8117414155484147122316)) (node (lf 1876141) (lf 133055135768722) (lf 85771570872336) (lf 1876141)))) (node (node (node (lf 2617434119) (lf 15637815465) (lf 53332287348809) (lf 102264782405656)) (node (lf 7600842263877932630150) (lf 132504104607889) (lf 1080992018976014504) (lf 100067235512366)) (node (lf 32437673631771) (lf 12685107357) (lf 991287) (lf 835670)) (node (lf 53328528793629) (lf 14832738507) (lf 3506491) (lf 53328528793629))) (node (node (lf 900812294115631238) (lf 8633859947400709554314) (lf 122610379350171) (lf 10469687324)) (node (lf 5570207763) (lf 3825639475) (lf 132507057873069) (lf 15369420854)) (node (lf 102815008776331) (lf 106115489988768) (lf 16443482301) (lf 16241279072)) (node (lf 53330676293649) (lf 8781650092566125265038) (lf 3359055) (lf 53330676293649))) (node (node (lf 15944059559947) (lf 1360113478899417126) (lf 14832853197) (lf 10603905054)) (node (lf 954862087519248530) (lf 12282282134) (lf 1974385) (lf 131953878499386)) (node (lf 85837127663781805736280084) (lf 13826056326) (lf 3547567) (lf 133056611369066)) (node (lf 319523) (lf 132505178579089) (lf 3375473) (lf 319523))) (node (node (lf 87420906365067) (lf 62126769446929) (lf 860261) (lf 13825064995)) (node (lf 1253401) (lf 103366643761306) (lf 134156727894226) (lf 16241279043)) (node (lf 1288047087694594062) (lf 58829979639883) (lf 3522847) (lf 1288047087694594062)) (node (lf 56628540203047) (lf 14832804051) (lf 100065222246416) (lf 56628540203047)))) (node (node (node (lf 10134610055) (lf 58827831894059) (lf 66526963769429) (lf 10201333784)) (node (lf 1187857) (lf 102816619602099) (lf 130307900334283) (lf 11677728814)) (node (lf 50029859659787) (lf 12953559213) (lf 843863) (lf 16643981398)) (node (lf 35736342749201) (lf 14027432077) (lf 3350935) (lf 35736342749201))) (node (node (lf 5033517067) (lf 3288702989) (lf 999920078253867210) (lf 10469818396)) (node (lf 10403111059) (lf 12148170901) (lf 16175177933) (lf 133053121708086)) (node (lf 120409073868939) (lf 11953940565911115726914) (lf 16376365244) (lf 15705350250)) (node (lf 88521357598865) (lf 53331750412361) (lf 3424599) (lf 88521357598865))) (node (node (lf 112710479093899) (lf 97318524510375) (lf 14832738461) (lf 15369224222)) (node (lf 47830836371475) (lf 66524816023607) (lf 1657386792259289136) (lf 12885606464)) (node (lf 103914386186389) (lf 5973286921) (lf 3457297) (lf 136355683172466)) (node (lf 1859747) (lf 1080978823360118928) (lf 3539313) (lf 1859747))) (node (node (lf 96216999387271) (lf 106114751783081) (lf 1941733) (lf 14630469667)) (node (lf 119307817394327) (lf 35738222026781) (lf 16712114419) (lf 13825212494)) (node (lf 122606218076311) (lf 129207314800843) (lf 3309861) (lf 122606218076311)) (node (lf 100617059360903) (lf 14564368533) (lf 9664380944) (lf 100617059360903))))) (node (node (node (node (lf 1204359) (lf 2751782921) (lf 48934106488855) (lf 131951059927056)) (node (lf 113810124955787) (lf 132503030849681) (lf 1908841) (lf 1335398)) (node (lf 972865490711134356) (lf 106115557187757) (lf 16712114389) (lf 131955220676686)) (node (lf 999887088878043278) (lf 1053955576194228362) (lf 3506479) (lf 999887088878043278))) (node (node (lf 9740205152083657170950) (lf 129205167038635) (lf 136903761928345) (lf 136349643374616)) (node (lf 114908697059469) (lf 133603213631667) (lf 1071986469458690250) (lf 105565330604086)) (node (lf 120407194837147) (lf 1581121) (lf 136905574121688) (lf 131956025983066)) (node (lf 53328528777241) (lf 1504246261309030414) (lf 3547567) (lf 53328528777241))) (node (node (lf 11476787339) (lf 12685025453) (lf 1810525) (lf 10603487262)) (node (lf 14161436819) (lf 31339772698647) (lf 16175194347) (lf 12482953274)) (node (lf 8043618171440365453450) (lf 1876173) (lf 3162371) (lf 16643981413)) (node (lf 106113677893777) (lf 53331750363153) (lf 3318163) (lf 106113677893777))) (node (node (lf 1171471) (lf 1450033) (lf 122610177917086) (lf 136350046027806)) (node (lf 100615582834835) (lf 1414163272303001642) (lf 1085498367919587504) (lf 131954281152576)) (node (lf 8117288054694580748428) (lf 14564335817) (lf 3490077) (lf 8117288054694580748428)) (node (lf 1482921) (lf 133605361344659) (lf 3416479) (lf 1482921)))) (node (node (node (lf 1335443) (lf 11342766217) (lf 12617969311018801217558) (lf 86871619387416)) (node (lf 113811198697607) (lf 106114751733905) (lf 132506789159081) (lf 16241680498)) (node (lf 1269787) (lf 12685107381) (lf 991347) (lf 786518)) (node (lf 18144022470681) (lf 5436448781) (lf 3359035) (lf 18144022470681))) (node (node (lf 110512261111943) (lf 129205167022219) (lf 1558296054712582170) (lf 102265050841116)) (node (lf 7674638256168252850316) (lf 8929043885775664726162) (lf 1941613) (lf 119858981978166)) (node (lf 120407060603019) (lf 106115557105825) (lf 16712007896) (lf 835680)) (node (lf 35736342700049) (lf 8191291231262545068174) (lf 3293509) (lf 35736342700049))) (node (node (lf 13624500363) (lf 15906218125) (lf 12839352759550854397980) (lf 102265185058846)) (node (lf 10182981059645284720658) (lf 100617260679318) (lf 16040943791) (lf 15369453626)) (node (lf 51129237069837) (lf 56630687948871) (lf 3350935) (lf 16241279078)) (node (lf 864779649745649808) (lf 132505178595529) (lf 3514795) (lf 864779649745649808))) (node (node (lf 43432789811215) (lf 35737416622097) (lf 1585320401054597152) (lf 12482723875)) (node (lf 100615985488019) (lf 103916399648923) (lf 134706483716307) (lf 704579)) (node (lf 8117414157133615890572) (lf 15638012041) (lf 3440927) (lf 8117414157133615890572)) (node (lf 1876149) (lf 6241853525) (lf 86871082516496) (lf 1876149)))) (node (node (node (lf 9597689991) (lf 15637749897) (lf 66526963769431) (lf 105563317338136)) (node (lf 7600842271574581174410) (lf 8855301943827497320616) (lf 1117020815994978472) (lf 105564793733166)) (node (lf 50029859676187) (lf 106115557138589) (lf 942183) (lf 15704342614)) (node (lf 18144022437905) (lf 15906480331) (lf 3522875) (lf 18144022437905))) (node (node (lf 1138699) (lf 8633913990596238000266) (lf 121510733439131) (lf 119857237147676)) (node (lf 1812127763) (lf 4094107701) (lf 15906726093) (lf 12214648886)) (node (lf 120407194820747) (lf 12953452704) (lf 15906611389) (lf 16643981408)) (node (lf 88521357631641) (lf 8781650092016033906830) (lf 3457359) (lf 88521357631641))) (node (node (lf 24740957921293) (lf 1360113478899417102) (lf 121510733389981) (lf 119857371365406)) (node (lf 1237015) (lf 100617260679318) (lf 1657386792527921232) (lf 133053390143546)) (node (lf 85837127663781805736280076) (lf 1646665) (lf 3383707) (lf 136355146301546)) (node (lf 1368227) (lf 132505178546321) (lf 3457393) (lf 1368227))) (node (node (lf 96216999387275) (lf 106114751783085) (lf 893029) (lf 13825761358)) (node (lf 48932092846101) (lf 102816283967642) (lf 134156727894194) (lf 16643981379)) (node (lf 1288047087694561294) (lf 99740291233316286277107722) (lf 3178789) (lf 1288047087694561294)) (node (lf 100617059377319) (lf 16443416787) (lf 102264245534736) (lf 100617059377319)))) (node (node (node (lf 11208351879) (lf 102816082665643) (lf 66526963769417) (lf 15369175064)) (node (lf 26939175854093) (lf 100617462112403) (lf 130307900334251) (lf 11677777966)) (node (lf 50031738740763) (lf 12953559197) (lf 843831) (lf 14630518874)) (node (lf 53328528793617) (lf 15906611405) (lf 3375425) (lf 53328528793617))) (node (node (lf 9597722763) (lf 4094009357) (lf 999920078253867162) (lf 128653330300956)) (node (lf 12013723795) (lf 16443154611) (lf 16175177901) (lf 136351656640566)) (node (lf 6862900449933387776138) (lf 1679561) (lf 15839494332) (lf 16107044965)) (node (lf 106113677910169) (lf 62128917192783) (lf 3211609) (lf 106113677910169))) (node (node (lf 95118293082253) (lf 1071953480082866342) (lf 995415378645057692) (lf 10604036126)) (node (lf 30238650327047) (lf 66524816023605) (lf 132507192107241) (lf 12885688384)) (node (lf 121506572230805) (lf 14027399367) (lf 3490065) (lf 121506572230805)) (node (lf 368681) (lf 1080978823360086160) (lf 3252619) (lf 368681))) (node (node (lf 113809185431687) (lf 97318524493969) (lf 2007269) (lf 1335392)) (node (lf 119307817394325) (lf 35738221977629) (lf 136905641320661) (lf 13825253454)) (node (lf 122606218043535) (lf 120410416439435) (lf 3326245) (lf 122606218043535)) (node (lf 783718705347707014) (lf 16443482325) (lf 119856431841296) (lf 783718705347707014))))) (node (node (node (node (lf 1335431) (lf 3825606697) (lf 5973401623) (lf 133050571571216)) (node (lf 113811198697611) (lf 106114751766673) (lf 66528037642343) (lf 15704809578)) (node (lf 972861642219094152) (lf 106115557187741) (lf 16712114357) (lf 133054732320846)) (node (lf 999887088878010510) (lf 1053962173263995018) (lf 3522863) (lf 999887088878010510))) (node (node (lf 84122371432583) (lf 102816082649227) (lf 119311240331416) (lf 86871887822876)) (node (lf 6493974569610265067656) (lf 133602945163411) (lf 1071986469458690218) (lf 12214362166)) (node (lf 102814874558611) (lf 1441187618913452064) (lf 16712106216) (lf 133055537627226)) (node (lf 35736342732817) (lf 1504245711217672206) (lf 3178821) (lf 35736342732817))) (node (node (lf 13624270987) (lf 15906250925) (lf 53332555816989) (lf 10940039198)) (node (lf 7748434236364146507923) (lf 3825655847) (lf 16175194319) (lf 119859250413626)) (node (lf 8043618172539877081226) (lf 1876181) (lf 3195139) (lf 16644874360)) (node (lf 106113677861009) (lf 62128917192721) (lf 3375457) (lf 106113677861009))) (node (node (lf 25839664226315) (lf 35737416622125) (lf 53332555800657) (lf 11678277678)) (node (lf 87421443301511) (lf 1414163272303001626) (lf 1085498367919390896) (lf 133053792796736)) (node (lf 8117414157133615939732) (lf 15638077641) (lf 3522845) (lf 8117414157133615939732)) (node (lf 1876137) (lf 133055538430163) (lf 3383707) (lf 1876137)))) (node (node (node (lf 89070240874630) (lf 15637749927) (lf 1777753) (lf 10939990040)) (node (lf 113811198828687) (lf 132504104607913) (lf 136904835670185) (lf 16643981347)) (node (lf 17044376608787) (lf 103916399599773) (lf 991335) (lf 827478)) (node (lf 18144022470673) (lf 6241755149) (lf 3391803) (lf 18144022470673))) (node (node (lf 92919001391241) (lf 6862972516324592599178) (lf 122610379350227) (lf 105563585773596)) (node (lf 7674638256168252850312) (lf 8929061900174174208146) (lf 16175177963) (lf 12214599734)) (node (lf 120409073885339) (lf 12953551024) (lf 136905574121688) (lf 15704342624)) (node (lf 53328528744465) (lf 8781587041621250719886) (lf 3342661) (lf 53328528744465))) (node (node (lf 7453250302387237781643) (lf 1433647) (lf 14832853205) (lf 105563719991326)) (node (lf 86321931657363) (lf 12282380454) (lf 16040714415) (lf 12483084346)) (node (lf 51131384569883) (lf 56630151012359) (lf 3482023) (lf 16643981414)) (node (lf 864779649611399312) (lf 114912858284177) (lf 3539297) (lf 864779649611399312))) (node (node (lf 43433863553039) (lf 62126769446959) (lf 128658163130530) (lf 12483584058)) (node (lf 100615985488007) (lf 103366643826858) (lf 134706483585203) (lf 14630469699)) (node (lf 1302559) (lf 8560262142083443769480) (lf 3473695) (lf 1302559)) (node (lf 1026919682631073954) (lf 5973385237) (lf 10939924496) (lf 1026919682631073954)))) (node (node (node (lf 10134560903) (lf 1044931881915957384) (lf 53332287348761) (lf 113259898847256)) (node (lf 7600842271574581174406) (lf 8855234388183685070992) (lf 1925227) (lf 113261375242286)) (node (lf 50031738724379) (lf 12953559221) (lf 942167) (lf 16107044950)) (node (lf 35736342749209) (lf 14832771277) (lf 3277117) (lf 35736342749209))) (node (node (lf 2885804043) (lf 4094009387) (lf 122610245066907) (lf 10469769244)) (node (lf 10134659219) (lf 3825639445) (lf 15906726061) (lf 128655075131446)) (node (lf 120409073901723) (lf 581699) (lf 16376496348) (lf 835685)) (node (lf 88521357631633) (lf 1712209) (lf 3490127) (lf 88521357631633))) (node (node (lf 9887797121271134789642) (lf 1360113478899384334) (lf 14832853149) (lf 10603986974)) (node (lf 47830836387863) (lf 35737953558581) (lf 1657386792527921200) (lf 136351925076026)) (node (lf 121506840682651) (lf 5973286983) (lf 3211529) (lf 133057014022256)) (node (lf 1400995) (lf 1080978823360118984) (lf 3482023) (lf 1400995))) (node (node (lf 113809185431691) (lf 97318524526737) (lf 1876195) (lf 704547)) (node (lf 119307280507029) (lf 1548349) (lf 134156727763122) (lf 13825130574)) (node (lf 122606352326811) (lf 129206509478091) (lf 3195173) (lf 122606352326811)) (node (lf 96218610196615) (lf 14832836821) (lf 105562780467216) (lf 96218610196615)))) (node (node (node (lf 11208417415) (lf 96218878664843) (lf 66526963769369) (lf 10201382936)) (node (lf 82208726765350394861289480) (lf 133602945179827) (lf 130307900137643) (lf 131953073193006)) (node (lf 87421711769747) (lf 12685058205) (lf 712759) (lf 14630559834)) (node (lf 53330676293663) (lf 15906480269) (lf 3473729) (lf 53330676293663))) (node (node (lf 10403029131) (lf 11879686315) (lf 999920078253801626) (lf 131951865233436)) (node (lf 14161207443) (lf 12685058197) (lf 132507057627309) (lf 105565599039546)) (node (lf 8043492070650799079562) (lf 1745097) (lf 134156258083004) (lf 16108003440)) (node (lf 106113677910161) (lf 53331750412305) (lf 3359067) (lf 106113677910161))) (node (node (lf 112710479126669) (lf 1071953480082866318) (lf 14967070927) (lf 128653464518686)) (node (lf 47830836371463) (lf 66524816023593) (lf 132507057856721) (lf 15369502784)) (node (lf 121506572230797) (lf 14564270279) (lf 3522833) (lf 121506572230797)) (node (lf 10773348927599370633250) (lf 1080978823225868432) (lf 3449251) (lf 10773348927599370633250))) (node (node (lf 96217938927759) (lf 132503030849705) (lf 7047274567) (lf 1335397)) (node (lf 119307817394313) (lf 35738221912093) (lf 136905641320629) (lf 15369617486)) (node (lf 720663361889681550) (lf 129206509461643) (lf 3359023) (lf 720663361889681550)) (node (lf 819747502366670982) (lf 16443416725) (lf 9664462864) (lf 819747502366670982))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6e2ff82710d35 0x1a5613882730d29 0x1a542f8826f0bed 0x1a561b283488be3) (w 0x1d761da835d0761 0x1af23afc51b0e35 0x1ac12a47618a3a 0x1d962f385688ec7)) (q (w 0x179c2ce47678b3a 0x1dae3b383288ed3 0x1d64398841f0c41 0x1dbe08e81708edb) (w 0x1dc6396850f0e69 0x168a3b9c0bb05e1 0x15442d045a38aa6 0x15fa3bac5710656))) (q (q (w 0x67c23647778bce 0x1dee3b285c68ef3 0x143c3b0477d82ea 0x1d3c28986b48ec3) (w 0x179c2c647618ec2 0x1d2c1e386008b1b 0x16b42e2857a8eff 0x1e0e19d878183be)) (q (w 0x10ea3b4c7690afd 0xe4434a478586f6 0xf2c1e783488f0f 0x15ce2a985728f13) (w 0xbca2aec5cd0ab9 0x954086878b8432 0x15542b4857f02e6 0x3ac0fd82d28aab)))) (q (q (q (w 0x15fe15282ee8ad3 0x15ba3c6c26f0655 0x1b5a3c7c5830bae 0x1d623c8c6cf0a1e) (w 0x39416847938a22 0x1e5e06a82d08f2b 0x11b23ccc51b0d9d 0x1b823cdc3c7035e)) (q (w 0x1444389479d8a1e 0x1d7c3a7450f8a1e 0x4740b9475f8a1e 0x144428f86bc8f3f) (w 0x1e8e10d82548f43 0x17fa3d2c6490c9a 0x18ca3d3c19f0336 0x1c2c30c8447036a))) (q (q (w 0x11b42358415083e 0x8c0fe47a98316 0x97c02384a88f57 0x90412185388f5b) (w 0x1ec62c6859c8f5f 0x13da3d9c4af09c5 0x1d9c0ba47b589f6 0x122429247678652)) (q (w 0x60c07486aa8f6f 0x1eee33c800e8f73 0x17342e547bd8106 0x11ac3e0c5a10f7f) (w 0x16d23e2c3290f87 0x17342db45b58bae 0xe943e3c5850b6f 0x1dec23547c984ae))))) (q (q (q (q (w 0x16fe2f385be8f97 0x17942c747cd8b8e 0x3a3e8c56b0f9f 0x19f400746718ce2) (w 0x19be337800e8cfb 0x77c2b085d10af1 0x1f0419440cd819a 0x160e2a785828ac3)) (q (w 0x5060a180090281 0xd240a1c681001d 0x11ec23e85368d03 0x16ee2ef85ba8fa7) (w 0x177e38485130d51 0x1f56325851f0ca5 0x402335c66b001d 0x154c2c347d781d2))) (q (q (w 0x1f6610f825e8b0f 0xd223edc2750665 0x105435e47dd88a6 0x15c23efc6af0d56) (w 0x83c0f745518aa2 0x16242f185768ae3 0x19e40f7457783be 0x11f429c45898e22)) (q (w 0x1444332467988f6 0x144c33247e18ca6 0x15342be47e38c96 0xadc3c0454d83be) (w 0x38c0c1457d8676 0x14a2098c1310f03 0x8fc17747e589f6 0x15c23f3c305065e)))) (q (q (q (w 0x14a4296847d09fe 0x6f43eb457183aa 0xbc402482ee8faf 0x1fae3bb85c68fd3) (w 0x1fbe23587ed84ae 0x1fc6374850d0dcd 0x1fce35285130dd1 0x1b9e36d85170dcd)) (q (w 0x13d2141c283065d 0x179c2d947f589f6 0x179e1d285c70b67 0x14923fbc5e50b81) (w 0x16d42b747f989f6 0x139a3fec3a50ff7 0x1ff40ba47ff8976 0x1d1c28887108ffb))) (q (q (w 0x1b3c17d863a9003 0x190417d86d49007 0x1dd63ba8174900b 0x1d142bbc57705c1) (w 0x199e333800e900f 0x34a33ac675001d 0x1e3c0ba42bb8576 0x7540fe480984ae)) (q (w 0x146c28a871883fb 0x1974089863a9017 0x11f4293480d8d9e 0xa8c168480f88f2) (w 0xda4274481181ca 0x153c2ea481386ca 0x90412584a8902b 0xcfc1a183de902f)))))) (q (q (q (q (q (w 0x2066136832a87bf 0x1060208045014d 0x15d42a2c5e10a89 0xca2bac1df0002) (w 0x1da4194436b86d6 0xd741a845e184aa 0x8d23b4c3b50762 0x17942c0481b847e)) (q (w 0x1ec4174458f8b1e 0x1b5c10d86a08f63 0x1e2e17b878a8d43 0x165240ec3cd0691) (w 0x11dc23845538aa6 0x22c0c3447183b6 0x207e1bd83b48b2b 0x1394273836707b1))) (q (q (w 0x208e16d832a9043 0x11722a7c54f0b3d 0x153c2ea482587fa 0x175625785368a9f) (w 0x10ec3eec44f0fb9 0x20a615e853a904f 0x20ae120824504bd 0xfaa416c20b04bd)) (q (w 0x12b429e43eb87ea 0x20c609b82f4905f 0x1b92419c3fd0a79 0x9b4302483589d2) (w 0x93c137869f8d3e 0x1a7e2f8869e906f 0xc8a41cc3f70691 0x1214296483b8572)))) (q (q (q (w 0x20fe109852c907b 0x3b40c180c105a1 0x183e307800e9083 0xcec00085450b4d) (w 0x169e266846e8a8b 0x6120f0c1e1001d 0xa9417a484380e6 0x211e18282f2908b)) (q (w 0x18ca424c3f90a6d 0x11ba425c70b022e 0x1584234446f88ee 0x21361e3846c8ac3) (w 0x13ca2ecc5cd0bb1 0x1ac2f9484f87fa 0x1dec23446938d26 0x4f2429c17110a3))) (q (q (w 0x5c209ec0c105da 0xa9427c485581ae 0x216614e82d090af 0x5ca42dc5e50ad5) (w 0x1f44174485d8fa2 0xe1242ac11310aa 0x10f621e843b0096 0x217e15e84ef0a15)) (q (w 0x1392430c13705e1 0x70c1984863851e 0x170642d85c090cb 0x216e15e82c105dd) (w 0x5cc433c77b08d9 0x21ae03683bf10d3 0x98a436c11302e1 0x1f34234482d905a))))) (q (q (q (q (w 0x17642e547cd8856 0x176615284f48b97 0x21be03981bb02fd 0x5c2438c31d0661) (w 0xef426a487390ce 0x21de116884490eb 0x1a7243cc3bb08d9 0xa3419a469d8a36)) (q (w 0x1a7634e869890f7 0x21f603981bf02fd 0x219243fc1f905a5 0x16bc19d4307860e) (w 0x2192440c3b90b5f 0x1dec0b84883863a 0x221e147832e910b 0xeba444c3bd09b1))) (q (q (w 0x7f2445c54106a2 0x223616782d1003e 0xb42447c0e102e1 0xa7c27a4891817e) (w 0x16ac19d489389fe 0x225600e83b28b57 0x14da44bc4fb09e5 0xdc4254489989f6)) (q (w 0x83c249489b8432 0x13fc14f84f6913b 0x10b608e842c913f 0x150a2d6c5ad0675) (w 0x179c23648a1898a 0x108c29445e780da 0x229626585429147 0x129c252804d0705)))) (q (q (q (w 0x22a614c82e4914f 0x5ca455c3930a79 0x7c16748ad80da 0x2e415d48af85a2) (w 0xaee0ed846e8173 0x142a157c1d9055d 0x764156446f88fa 0x8be0eb822e855b)) (q (w 0x8d2118c1d70461 0x75c119423583ae 0x7fe0ea81fe8467 0x130a155c1d90555) (w 0x11e424844c388f6 0x124e23c84928923 0x1a7a24ac4790929 0x75c40d450b864a))) (q (q (w 0x169e0ed85a68d3f 0x1eaa40dc47d10bd 0xce41ba47ab83aa 0x217e075887e86eb) (w 0x201a3c2c45f0f09 0x152400048078d1e 0x152e2a580008a93 0x77a000c5470001)) (q (w 0x15ec0ef45478af2 0xcee2d4833a83bf 0x156a2b1c5e50ac5 0x17342b2455b8bae) (w 0x157e2d2855e8acb 0x22b3c5a50acd 0x178c19d40018bc6 0x15e62ee85aa8677))))))) (q (q (q (q (q (q (w 0x15622a3c5d10a8d 0x17142a445598b8a 0x15ee2e285ac8a93 0x3a2a5c59b0a95) (w 0x76c00741d583aa 0x7460e8800e83b7 0x3a0ebc1d7001d 0x19fc00741d983b2)) (q (w 0x1696323800e8b37 0x3a2d4c685001d 0x1a2400745ab8d1a 0x1716314800e8b5b) (w 0x3a2e6c691001d 0x17bc00745d18d0e 0x1e00381ee801f 0x7ba005c00b03dd))) (q (q (w 0x11dc2d3400d801a 0x169e1fa881a83df 0x21aa0c6c18d10a9 0x1f3c17345d7833a) (w 0x2c00381d88bbb 0x179602482328bc7 0x17be17882410465 0x213a314c115111d)) (q (w 0xfd427c464787e6 0x1fec0b9467f89ea 0xe1a1d3c3a70d0b 0x11e1d983ab008e) (w 0xeae29d824b0985 0x5d406f80db0a95 0x3bc07681da81b7 0x1a2618c83328d0f)))) (q (q (q (w 0xfa2346c81509b1 0x3141f44691817e 0x206e42e82e88ff7 0x512342c6850745) (w 0xf043424145800a 0x3b4168468580da 0xa64168484f854e 0x2176184853c90ab)) (q (w 0x17be15285ef1089 0x1a6034834f0749 0x1e5a1a7c5c10855 0x1e40c345c18532) (w 0x21fe09b843e90d7 0xcd41988245052d 0xeae1d58536911f 0x141429b48b18a0a))) (q (q (w 0x224606288909167 0x11ba45ac2c10a79 0x22de29b853d0582 0x13ca45cc1ab0ac1) (w 0x116c1a448bb8576 0xfdc42448bd88b2 0x139c1b384e49093 0x230614f82d0917f)) (q (w 0x230e14f850309e9 0x1132462c3950709 0x1292226c5790b86 0x1eca1bcc4b106f2) (w 0xdc41d144b1898a 0x1ece18482f28b87 0x5c245cc2fb1171 0xda425848c78f96))))) (q (q (q (q (w 0x89417944b186ca 0xa9416748c9860a 0xd3e1a781709197 0x114622a84510691) (w 0xd2222ac2930669 0x108c1a448cd8912 0xe5c34a48cf884a 0x141c293469587ee)) (q (w 0x141c186853a91a3 0x12dc190853c91a7 0x235e260853c91ab 0x226246cc3e509f1) (w 0x92c29d48db8fba 0x237e1cb834891bb 0x13da470c2a505e1 0x29a471c4ff0542))) (q (q (w 0x12f429c48e580ba 0xd2425d889891cf 0x23ae1f187dd11d3 0x1fee27987fb09e9) (w 0x2232476c305065d 0x84c24948ef854a 0x1e161f8878491e3 0xd22479c48b03f9)) (q (w 0x12dc29c48f58a0a 0x22c6458834891ef 0x22ce3ee88b30691 0x36e0b9811101b5) (w 0x10fa47cc5cb09b1 0xfdc3c2445188a2 0x23ee07081748f0b 0x20e247ec1c50661)))) (q (q (q (w 0x4ec43b48398726 0x20761e4881c91ff 0x12bc25888490691 0xaa615482f49203) (w 0x14a2481c4c70a85 0x172c236490591ea 0x12ec45b44d589aa 0xd0c26148b78686)) (q (w 0x24261db8872920f 0x2134485c5cb09b5 0x3b40c1490d878e 0x244614c82ce921f) (w 0xcf41af84b1008d 0x244e2838528808f 0x11a48ac5070a75 0x9941974047898e))) (q (q (w 0xf1c47c884c922f 0x242e485846c91f3 0x136a48cc0e9030d 0x2cc066491b890a) (w 0x8ec07a83ef056e 0x5540a9842b040e 0x159c2df83270652 0xbec2e785c70b46)) (q (w 0xe341f7857c8167 0x5540a982070476 0x3d608f866a819b 0x1ad2103c1ab0d5d) (w 0x173c235423b8a2a 0xe3611482f4856f 0x3d21f7c04903ad 0x6a435740f58242)))))) (q (q (q (q (q (w 0x15f611682f48857 0x46608c811b0a91 0x1ffa2a4c4471171 0x2c33545bf87a6) (w 0xbca3ffc6b3001a 0x111c3e6491d825e 0x1ffe00387fe923f 0xfe61fc83f109e5)) (q (w 0xed2490c07b04c1 0xfc41f44923810e 0x98434f8262924b 0x10fc061843a8d3f) (w 0x249e1f886908877 0x12ac25383950705 0xe5635987fe8707 0x1ffe32581990d5d))) (q (q (w 0xcc2344c2870d11 0x83c0ff4929862a 0xa8427f84f49257 0x24be0df8334925b) (w 0x189a498c11502e5 0xbdc17449338352 0x24de0f88256926b 0x12b426c49398b0e)) (q (w 0x8642c382549277 0x24fe1c883d8927b 0x237a4a0c0bd03b1 0x250e221843f07e6) (w 0x8dc2ba494586ba 0x75c0ea8262928f 0x252e2c782e89293 0x253617d81a70651)))) (q (q (q (w 0x9b439883d10bfd 0x163c172494f84de 0xed44a283b092a3 0x254e1ce845c928b) (w 0x94a4aac80f0e8d 0xaf429c49578b0e 0x20a615c882892b3 0x934027495b855e)) (q (w 0x24f42e7495d8486 0x257e22b843e927b 0x7c44884961824a 0xb3c07789409223) (w 0xd841a8496385a6 0x25961af835086c3 0x14e02980550ae9 0x138a02ac4fb0bb1))) (q (q (w 0x17b24b3c4c70912 0x17e24b4c06f00e2 0x25a64b4865100d6 0x13524b5c3c109b5) (w 0x6742fb44d5877a 0x18c24b6c6dd0c9e 0x25be36186510226 0x1b4c33081130c7d)) (q (w 0x131425984a68c7f 0x1ab428f870a92e3 0x2c43d3896c92e7 0xef41d149758316) (w 0xd941b3852a92ef 0x1b64038864e8a57 0x2c00385aa92f3 0x1c337497b8e86))))) (q (q (q (q (w 0x61a337c6cd0016 0x19ba4bec0e70112 0x111429e466f801a 0x1656231859492ff) (w 0x196c003800b0b49 0x11ba4c0c65b001a 0x260e29e853907fa 0x1c005800d0ce1)) (q (w 0x3ac16a49858dbe 0x224338498783f6 0x262e264825c9313 0x21aa4c4c0831311) (w 0xfcc1f4498d8376 0x20ce419846e931f 0x1a7a46ec8dd0a6d 0x14da131c2630442))) (q (q (w 0xd141a3847b08ba 0x20ac179469f88fa 0xf1c382421d843a 0x7bc27a482b877e) (w 0x1b24223862c9323 0x25fe256897e9327 0xe8a4cac4af09c9 0x20c007499786e6)) (q (w 0x6224ccc08900fe 0x88c17940938126 0x267626282ba9337 0xcc24cfc4fb0a71) (w 0xe7426149a18606 0x24824d1c5390a76 0x7c130492183ee 0x25044d2c5410036)))) (q (q (q (w 0x237a4d3c2d3059e 0x8844b848df87fa 0xa9c14e800d08e2 0x14a41b4889c853b) (w 0xcf41ee489d8a4e 0x12417843db87b6 0xf7615e82c110b6 0x40a4b8c3bd08d5)) (q (w 0xc4c48e49a98062 0x26ae184832e923b 0x17524d6c5170cc5 0x117245ac4af116a) (w 0x237c29e4397872e 0x145432e48df8a72 0x141c1868538935f 0x26ce28a86629363))) (q (q (w 0x194a4d7c9af0cc5 0xd224dac65d0a36 0x99405549b787aa 0x26ee02581469373) (w 0xeb61d68541075d 0x124a1d7c4c709d1 0x7544b149bd898e 0x105420c861a937f)) (q (w 0x189420b87348833 0x107c30c44198832 0x9ec19a49c18e1a 0x13bc06282ae9387) (w 0x270438d49c5857a 0xdb405544198832 0x271e18d832e9383 0x11412e49c984ea)))))))) (q (q (q (q (q (q (q (w 0xb3c05e82ae808b 0x13342a149cb85a6 0xc6418a8980939b 0x1eb611587ac939f) (w 0x182022c04504c1 0x5b429e803f073e 0x226c32f403f82ce 0xefc3d282550746)) (q (w 0x19242f6865112d2 0xa3c144898082db 0x84c10782608c93 0x103c29684188f4b) (w 0x11e421385249137 0xd061a0847d068e 0xbc417982271281 0x17b40d98656868f))) (q (q (w 0xa241ca45258f4e 0x14241a447a7851e 0xa1c14683948a13 0x274e068810a93a3) (w 0x275603883bd10d1 0x1f1617d81ab0f89 0x19aa4ebc8cf13a5 0x42a4ecc0e301ce)) (q (w 0x125624a836906da 0x276e19e8343084d 0x25b21bcc4c506f1 0x11844b045258a4a) (w 0x25b607489d892c3 0x22922f1c00d0bc5 0xf344b349d988be 0x259e073898c879b)))) (q (q (q (w 0x11a4c6c4c51329 0x13343d6404786ca 0x25d60b789748f5b 0x275a44ec80f1139) (w 0x117c4a2499583da 0x2540018096928b 0x25e08b80b2812b 0xd341df806f0749)) (q (w 0x19be366866e8167 0x1ae2366c3170661 0xe641ec46b9895e 0x5124ebc4e909ca) (w 0xdec4a241458006 0x277e18b832e93bb 0x150a42cc0ed10b1 0x11ec45349e188c2))) (q (q (w 0x3041574345868a 0xabc00281fc93c7 0x11e423d84e493cb 0x27a600d82d293cf) (w 0x22724f5c4fb0a4d 0x47c48749ed89f6 0xb4415e89e293df 0xfe421349e38312)) (q (w 0x227424981e51396 0x27c6293836903de 0x18ba4f9c89d05a5 0xef432b49f5834a) (w 0x216642c800c93ef 0x60a4fcc31b0b11 0x13411749fb81d2 0x21c24fec4a7094a))))) (q (q (q (q (w 0x82c4e549ff8372 0x24a60dc89289403 0x7524dfc0ef137d 0x216642c896303f6) (w 0xf062ff83c10df5 0x121424385270cc9 0x280e0068948890f 0x1c005800d0b99)) (q (w 0xdfc3b447478e8e 0xdf44a2437f8006 0x1ccc28b870c940b 0x28261cf8062940f) (w 0xe5a2f2c5e505e1 0x14f21cbc4e70a02 0x20cc4734a0b897a 0x90c1774a0d897a))) (q (q (w 0x23bc10588ca941f 0x2c00681da91df 0x178a508c477000e 0x340ea4a138536) (w 0x285e13a88ec942b 0xcba2a3c5470b2d 0x32c029459784f6 0x14e0aa81530192)) (q (w 0x54e088810f0a95 0x284a50cc28504bd 0xb4a50dc287051a 0x7c1684a1d8042) (w 0xb4250fc2a51196 0x7c0fc8a219426 0x260c483846e9447 0x744f449079346)))) (q (q (q (w 0xd9c1b2852c93d3 0xd9e25684d686cb 0x289648382471305 0x3c2513c2710bd9) (w 0x82c29682d301f6 0xcbc1988a130426 0x343074a2985e2 0x1874003861d0016)) (q (w 0x28ae20581748c1f 0xe3c11e82090f05 0x28c194832b08d6 0x156c2ce85c70142) (w 0x15bc3b284130822 0x1b41df88ad0bae 0xd6c2088782945b 0x11ac1c7823d0412))) (q (q (w 0x28c194832b0ef2 0x156c2ce85c70142 0x174211ec56f0eca 0x1cec006800b000e) (w 0x3400381d686b7 0x2c0038674871f 0x9722adc6ff001a 0x174614784c903ee)) (q (w 0x19444b7806b1035 0x7cc354473b8d86 0x1e0e0f889630e02 0x54406580c90ae9) (w 0x159412c8067013a 0xba42c885930b06 0xe44275406784d2 0x2764c683850976)))))) (q (q (q (q (q (w 0x1f74299852b09d5 0x1be4230843f0a6a 0x1e0c033810d022e 0x1cec19a81bd0c2e) (w 0x1bf433986ff0bf2 0xc7431882f70dd6 0x86c008809d0402 0x1c0c11a85d10d2e)) (q (w 0x156c147848b131a 0xc24361831b062e 0x1aa428e87008023 0x4344a5406783f2) (w 0x15043c1818904a6 0xc7400889d70e76 0x17e40168015002e 0x86c03382170052))) (q (q (w 0x8d42e886970d86 0xbdc184898d0e06 0x156c33a848b051e 0x17e40d0831b062e) (w 0x85c01580290c2e 0xc74318867500ce 0xc5c2ad828f0916 0x14c427240118636)) (q (w 0x237c27340178a4e 0xa628283490976 0x5cc3cf81130c69 0x14e427085268057) (w 0xb3c3d3402d865e 0x1c4bd81d50a32 0x141c2f1800d0016 0x221c016847d09f6)))) (q (q (q (w 0x25ea016c32f0512 0x28442f187f50a32 0xc6c2908955001a 0xe52033c02d062e) (w 0x1c0ea8067059e 0x255400585e3001a 0xb418b831b0a42 0x1c6428a871280cf)) (q (w 0x86c089863c813b 0x15ac3e782e505ce 0x145436740c98056 0xa6406480cb8daa) (w 0x5044b483e7018e 0x6f407d80fd136a 0x1a741a483d3084e 0x150426483650876))) (q (q (w 0x218c275881d0f0e 0x14cc29884fb0a0a 0xc2417b85270a5a 0x62c4c681e7063a) (w 0xa3c016848b066a 0x2cc38a40c780ce 0x86c30187490e5e 0x15bc2c185b504b2)) (q (w 0x13c00880cb0056 0x27ac063818b0282 0xc6c118893f136a 0x1a744b48095131a) (w 0xf641cd83090992 0x85c0f884eb06ca 0x14c4431852d01fe 0xcd418e81c90a4e))))) (q (q (q (q (w 0x19c245828f005a 0xfac2a088268023 0x13ac1b2893f0022 0x79c293853110c6) (w 0xa3c24589eb018e 0x14ba008c02d00ce 0xf242728531119e 0x72400884c7075e)) (q (w 0xb419a81e7063a 0x46033848b051e 0x14b204ac4830749 0x14142758365084e) (w 0x440de85270a62 0x122c147802d066a 0xf4c1a4401180ce 0x14c428284eb06ca))) (q (q (w 0x122c14781e7005a 0x122c008852700ce 0xc2429c401180ce 0x146428e874c805b) (w 0x19c11d86ba80cf 0x34003867c80cf 0x6942f440c78016 0x47431340c98352)) (q (w 0x45431640cb822e 0x1adc4cb86a881fb 0x6540cc85fe81ff 0x9543c7879e8283) (w 0x31e39580c682a3 0x16a20cac7eb04a9 0x1ce4005800d000e 0x8c6006897a8343)))) (q (q (q (w 0x8d612a87c70745 0x6740a8c06b02a1 0x1d4c30386630436 0x9a61e883ae8477) (w 0xe164b880710ef9 0x95c1298037128d 0xe6e0df8332806f 0xca2112c2250afd)) (q (w 0x288c16943af84de 0xf743b981d48793 0xb3c168801f0582 0x1c4404401f857a) (w 0x9b4035877487bb 0x20dc2f886e487cf 0x2a410882948877 0xa9427b4211815a))) (q (q (w 0x7bc2508232852b 0x138603f8a188907 0xe92275c2870665 0x1ac0b9434d869a) (w 0x86c0a84519823a 0x61409087ba82a3 0x14be20e88788a57 0x1e0229ac0eb05a5)) (q (w 0xf8c1a44565823e 0x2c18887e88aeb 0x17c628e87128ba3 0x5ca34bc08704bd) (w 0x48442146b780e2 0x1dc1be83b08d77 0x1cee08986328dab 0x9e613f82790b11))))))) (q (q (q (q (q (q (w 0x5fa3a9c3770951 0xfa23bac0e3023e 0x150a27cc4f90cfe 0xc5443247818992) (w 0x1e0e0e18334862b 0xc5413d82750b11 0xae414142758f06 0xc7c19085888f07)) (q (w 0x13644bf846a8f0f 0x167c2d088150f7e 0x1fae20d85ae8f4f 0x414080801906d5) (w 0xda424942bf857e 0x22fc3ee436b8a52 0x20de00e892a9037 0x14b2421c42f09ed))) (q (q (w 0x218e25d848b119e 0x1aaa41dc24b1075 0x26442a145f18be2 0x33c0b3487989f6) (w 0x61407187bc9257 0x25f429540e38306 0x47c3dd47bd8eea 0x25f43de80e30106)) (q (w 0x111c3e240e3836a 0x1f160d5870c8f7b 0x20ee43c883b1131 0xcd24bec4fb0a75) (w 0xe741a4497f837a 0x5d21cec4e71026 0x12144f54991858a 0x27e618b89f8932f)))) (q (q (q (w 0xcfc1a186471161 0x31606282aa9433 0x12bc517c4c509cd 0xe761fb839c9463) (w 0x5fc43780790f75 0xcec2de842090df 0x8fc12384a88677 0x13a425f88cc8843)) (q (w 0xf4c4db44bf89ce 0xb4a466c4bf0b7b 0x3543bb8937926e 0x26de19487670b3a) (w 0x24fa519c21b05c9 0x139c45f84a9011e 0x88425984e104be 0x12ce02e80ac811f))) (q (q (w 0x1dbc270c5c105cd 0xca42ce87650b1a 0x143c38d45c1823a 0x28de2868718946b) (w 0xb4421783f30d21 0xfce14f850309ee 0x237a348c045134d 0x22e43194a39917e)) (q (w 0x14a422288bd081e 0x234428388b50912 0x1b14388826504f2 0x11c41bc88b29173) (w 0x103c22387e50e16 0xb4406a8873118e 0x1eec319829d0226 0x269c46f81fb0f0e))))) (q (q (q (q (w 0x1eb445f83b70916 0x12bc45c8a31131a 0x17c436287111142 0xaec449880a853b) (w 0x17c438b82790e26 0x204c47583e884f3 0x1f9427983f9054e 0xde638884fb09ea)) (q (w 0x17c438982bb1016 0x1c5c14e827984f2 0x23c2458858853b 0x12bc45c84e50f5a) (w 0x9e42f8870d0e22 0x1c5c51a829d0ca6 0x1eea047c6db0e1a 0xda4478427981ca))) (q (q (w 0x202c14ec7e513d6 0x22f23d6c71309a6 0x1f944f5897d06d2 0x216644e86909027) (w 0xdae468850706d5 0x150a459c40f1079 0x1eb404e84fb10b2 0x23c3af84d30be2)) (q (w 0x6ec3dc408f8d32 0x212c089865308c2 0x17c416186c50c66 0x103c3f247ad821a) (w 0xbdc222856110b3 0x202c257899f1132 0x240448248b98e26 0x28c445f85fb07a6)))) (q (q (q (w 0x12bc45c826504da 0x22a43fa48b98e22 0xca42ce880b0b1a 0x202c38888129153) (w 0x22a417b82fb0c66 0x17c246fc6c50436 0x237c132880b06f2 0x1c4c45c87150576)) (q (w 0x12b444c43798e1a 0x12142b084d7088a 0x15863f289eb081e 0x1c4c28a88b98e32) (w 0xca42cf88150e2e 0x1c5c137870d05ee 0x23c36d875f06f2 0x145440a88b891bf))) (q (q (w 0x202a45cc3290b3e 0x23ae17d86331026 0x1c3436287111172 0xde438b826f0e26) (w 0x23c36d875f11be 0x1c4c15d88a8811f 0x25f422b87fa86f3 0x18cc40584fb1432)) (q (w 0x1c4c15d837905f6 0x86c38b826f0e22 0x56c43748a98e2a 0x1e1c0178101019e) (w 0x10c3dd486f81d2 0x27bc3dc818712ce 0x2723dcc0e90586 0x21bc3af88df9026)))))) (q (q (q (q (q (w 0x194c31986190bf6 0x67c0d581b10366 0x17c4388808f0316 0x23aa047c6db0e1a) (w 0x9bc3af88b905ee 0x131434c87170e26 0x13163628711099a 0x18ca437c2f71171)) (q (w 0x1e9c19482fb11be 0x1c4c362871110de 0x12b446d486f877a 0x103c242836909aa) (w 0x28643f289eb0ff6 0xc7c0fa89cb09f6 0x1c5c2f887110f0e 0x1eb44f885289173))) (q (q (w 0x25c42e7855305ce 0x21e441d8299088a 0xbdc45c880b09f6 0x1c4c0f786c50be2) (w 0x1bdc43782730bf6 0x1504262875f099e 0x132438b86db0e1a 0x265c43a41ef811e)) (q (w 0x11144b885c9102a 0x2744cf897d095a 0x133c38b86f703de 0x23c3af870d0992) (w 0x122c4f5880a83df 0x216423442738f0e 0x164c44c87bf088a 0xa6419182e5097a)))) (q (q (q (w 0x202c17b87f51186 0xde4137871704e6 0x1d7c2f887130576 0x1b140f786990436) (w 0x1c3404784c50e2a 0x27aa139c2f70db6 0x22a4405899f09ba 0x1a6413986c50e26)) (q (w 0x1c34262875f03de 0x17ea0f7c08f0db6 0x194c31986190f72 0x67c0d581b10366) (w 0x23c2a081ef0316 0x23e36d85f10e1a 0x10b20f7c2a711b1 0x7d44e54273888a))) (q (q (w 0x7c406a82d286f3 0x252c3d1442d82ea 0xafc16644c58436 0x27e215fc2b903ca) (w 0x23c1988335051a 0x13760378254859b 0x1e1e28885170eb5 0x9523d6c26d1045)) (q (w 0x168c2c383290f16 0x1df4236478b8b9e 0x8640f882508f73 0x43406a82f305a6) (w 0xca40b9817505ee 0x9462d185870ae6 0x1c00581d505a9 0x1c2216aca13001a))))) (q (q (q (q (w 0x11a42358415077e 0x20ee22f86a89047 0x8640ba878f04b1 0xb4417a81f101aa) (w 0x90c179478f859e 0xefc41d48598496 0x17f241dc5f30d5a 0x21be035896908be)) (q (w 0x104c20883c30b5d 0x11a4204888490f3 0x101c1a744098f9a 0xe921a7c4090802) (w 0x171c2b985b31456 0x100c3fe44018b9e 0x1026200846d080e 0x117c41d86a900da))) (q (q (w 0x1f3628f85f30852 0x1d322a3c5470601 0x1d9a3a6c51b0a2e 0x12e425447fd80d6) (w 0x30e06189248973 0x1cca3fec26d0ff9 0x17aa41dc2a50a2e 0x221631488fb00d6)) (q (w 0x1ab4234877b1261 0x1a4e3ef862b0d26 0x1812019c36d0065 0x181641585f9077a) (w 0x1f7e476823f108d 0x1d62415c11510a5 0xf0c2a24847882a 0x105422f87288a8b)))) (q (q (q (w 0xbc2411c4691046 0x1ad20b0c16102ae 0x1c8235ac51f0a36 0xda421348538166) (w 0x14a429383f71153 0x122c14884e89173 0x9dc12f48d987a2 0x23ae1b289c091bf)) (q (w 0x5d23e0c7c10f51 0x982476c0d700e2 0xe3a478c27d03ea 0x12d4030438f8016) (w 0x24067823302d6 0x25f429e82ad0486 0x5ae27d87fa80c3 0xab64be8953133d))) (q (q (w 0xaec46784b50ea5 0x117c2a084fb0ff6 0x21423a9c80f0846 0x1d32314c629088e) (w 0x241635a8851854a 0x22bc17787e903ad 0x204418989051297 0x4541a749058d6a)) (q (w 0x1c9c4cbc44712a7 0x62c28b87330c82 0x1ad4152890508be 0x1ad423182a5135a) (w 0x83c2e881d4920b 0x22bc07d89130a5a 0x204448282d1059e 0x31a4d3c6b5101e))))))))) (q (q (q (q (q (q (q (q (w 0x2724e0c311061a 0x153c26b49ef854a 0x269c4f785f08a9f 0x14b410785d093df) (w 0x22bc07d87bb1226 0x17c440882d1059e 0x17464d3871113de 0xb7c16e82ff03bd)) (q (w 0x105431449a78652 0x27c6136825093df 0x28663ac84af0ea9 0x1e1a515c85f000d) (w 0xc445074a35854a 0x28ee2888728941f 0x1e1a51ec5d108be 0x90c119849d09f2))) (q (q (w 0xbbc3f4853d024e 0x28fe0b0831305e2 0x62c33289970c85 0x111c4154a4188c6) (w 0x28fc2888a409057 0x174422f8905147a 0x1512482c5d10ee2 0x11ac08d841b083a)) (q (w 0x1d943df817308d2 0x16742d080dd01b2 0x46e03587ad07ce 0x28aa2a2c5d10ec1) (w 0x49c3dd8a0f003e 0xbc43f4853d0a76 0x143438c82a502c2 0x1c6c38881cd0626)))) (q (q (q (w 0x151423185d1120a 0xca402889b8803f 0x158c2ce82f702aa 0x1d941db87e900ee) (w 0x5c446387bb0ad6 0x35407c80eb01ca 0x18cc08a84470316 0x194c22f870b0382)) (q (w 0x1c6415282d108c6 0x1c6c2a2801f0a1a 0x1744482870d0db6 0x234c03082f0803f) (w 0x247422b8313025e 0xbdc4be4051839a 0x176c2d187dd0652 0x1f94242842509ae))) (q (q (w 0x13ec256847b0a4e 0x237421982f280c3 0x1820aac3110486 0x1794177406184de) (w 0x14f421982f082c3 0x13ec421889889af 0x122c14884e48a8b 0x1d0c11844e58a82)) (q (w 0x156c27287048463 0x28441c784a68ba3 0x65423545e58a82 0x14f417984450432) (w 0x1d0e4ab85ce832b 0x8fc2828a39097d 0xc4442c82f311ce 0xc4450544bf8a82))))) (q (q (q (q (w 0x231e43184e49087 0x241625f84331085 0x244c4abc4250fb9 0x127c11949b991a6) (w 0x169c42c8441009a 0x4bc29d82f10a7a 0x169e48e84570626 0x1e32346c68d0add)) (q (w 0x1e3613783bd0f4e 0x123415d857509e5 0x13424f88c49417 0x25f429e83eb0882) (w 0x115c189812f0a76 0x145c383449f923a 0x24760c58061118b 0x24142578a1302c1))) (q (q (w 0x203c48e8705118e 0x9bc444491d8d3a 0x222451585ac9113 0x5cc469856f102a) (w 0x203c08684330276 0x176a469c0711022 0x1c4137888904a2 0x114c1f584409457)) (q (w 0x8b402684c31346 0x178c42f8a2b0b5a 0xbcc17882a50536 0x12b4408880f11a6) (w 0x90c2bf874c87d7 0x198403086628987 0xfae28b84c307d6 0x234e14d88c70bc5)))) (q (q (q (w 0xfac25784bd02c2 0x1a74407818b123a 0xb4c10782d4923b 0x14c4294852701f6) (w 0x203c48e8311061a 0x3ac111894085ab 0xc424781071426 0x203c46783490a5a)) (q (w 0x114c1fe82f301a6 0x14f429c84d70866 0x26c4408849f01a7 0x20542b088c487fb) (w 0x174413783290b3e 0x22cc23644d79362 0x168440a87bf09b6 0x9bc1de83290b3e))) (q (q (w 0xbb445785ac8ac3 0x145c3ab459f8276 0x1c42cf878f054a 0xb3a2cfc8110cc2) (w 0x1c00585d183aa 0x167c2728a131167 0xbdc18884d70ac2 0x62c16a89b107fa)) (q (w 0xb5634e8811101e 0xf2640780eb0791 0x1fa426bc2a50dcd 0x204426183c90ce2) (w 0x121426a86e48987 0x14a429388c7081e 0xc441868531130a 0x130e40784ad0986)))))) (q (q (q (q (q (w 0x19c409d84d70f1d 0x130c1fe83110792 0xb5432786d912f2 0xb5634e88110316) (w 0x19f429689e911d5 0x10cc09d88cf1162 0x12f412684c1048e 0x20444078859096e)) (q (w 0x19f441d87e88987 0x34a26bc8110792 0x204426b81e90986 0x1cc413789b681a7) (w 0x34c17b89c1118e 0x195c36e86fb00e2 0x734407818b05aa 0x119435a8811093e))) (q (q (w 0x11b2069c01f0d3a 0x275c302843b0e86 0x83c296840f084a 0x7c434e85410416) (w 0x10ec3a1846a85ab 0x14f422284bf0c0a 0x86416a8a1310b2 0x7c4407869d05e6)) (q (w 0x1b6403785f685ab 0x168c2c3832904ae 0x181421d846d0b9e 0x14b4207842513ae) (w 0xc442f1820b041e 0x1a742a082d505ee 0x20ec0f8829b101e 0x5e40dd82d105a6)))) (q (q (q (w 0x7c0c580d302ee 0x28d416840d38d6a 0x1ad400f846502f2 0x27a405542d581a6) (w 0xcfc1eb81d9004e 0x1304123857f08de 0x90c4218a0f049a 0x14f429d881103d2)) (q (w 0x178c51181e0849b 0xf5e16882d30536 0x3ac21dc5110b99 0x10cc09d824d07ae) (w 0xbc2126c6791022 0x10ea126c24d146a 0xf5e09d82ed115e 0x1e3a21dc5110e11))) (q (q (w 0x10ec3f0846f80e2 0x16a225fc18b054a 0x1e1a261c5ab0a2a 0x1a7412683d7097e) (w 0x73400f881108c2 0xb5423080d30b4e 0x8b448340d38d6a 0x172c4b8422d85e6)) (q (w 0xefc3e142d59112 0x178c1c782f4897f 0x20644c8825689af 0x9b42d185870ae6) (w 0xcee1ab833a89cb 0x119208dc2db0235 0x1e2c235405180a2 0x5dc319870b088e))))) (q (q (q (q (w 0x9b402881b508c2 0x1bdc2fd83bf00de 0x34c00f818b0db6 0x139415b40518d3a) (w 0x80c2a34177877e 0x95412b82b5046e 0x168c2c388190652 0xefc136846b0b9e)) (q (w 0xade35886690be6 0x18222a3c2370a8d 0xadc0bb85ab8a26 0x1a743f9814905c6) (w 0x17b425f87ac856f 0xadc327864b0cca 0xade34e85df12d2 0x2862226c71f0899))) (q (q (w 0xd5c22683730a26 0x222419c838907da 0x176c1d183a508da 0xefc27285b90b9e) (w 0x111429e85ab095a 0x3fc44486b8889b 0x3fe25685b90bb6 0x95416f82dd0a8d)) (q (w 0x168c2c388190652 0x1af41df826d01fe 0x1ac433485f30d5a 0x1fcc222853d089a) (w 0x169c2ef82b70fc6 0x7344b481490626 0x3fe34e82e30316 0x1c6c1df87c10f59)))) (q (q (q (w 0x1b6c37b86ab0bf6 0x62c02880ff08c2 0x14634e80d3003e 0x31a07fc51d0e59) (w 0xade3958863097a 0x14602880ff0d5d 0x162207fc5550b39 0x1c444dc88c7120a)) (q (w 0xb142c3803685bb 0xe142e780d901ba 0x1a3201bc3bd08d6 0x53c29e8173095a) (w 0xb641948037088a 0x1c43c687a705ae 0x1c4a01bc26f077a 0x16743bb825703e6))) (q (q (w 0x9bc01b82f70652 0x18cc03882dd0e2e 0x1bdc35584650ca6 0x1bb438786770db6) (w 0x36641e84da806f 0x6ec0e0818b006d 0x206c42140dd8e1a 0x7ce2a084bd0516)) (q (w 0x1faa07fc0ff0655 0x11a40a982c58772 0x1efc0b9852f08d6 0x54e2ce85a10eca) (w 0xe162a0881b0a79 0xee622584490b5d 0xb1623582c508d1 0x1a7402880dd0ec1))))))) (q (q (q (q (q (q (w 0x1bda028c0d3003e 0x11aa06ec0d3003e 0x127c232444d888a 0x7c43f744bf836a) (w 0x147616984470a27 0x18cc23081790e16 0x1bc13684bf039a 0x1c3436d85fb077e)) (q (w 0x1a7406e88110316 0x37602880d3003e 0x12b429e84330329 0x1584515826f05ee) (w 0x1c416e8717077a 0x1b6c37b84650ca6 0x1a7400f818b0e1a 0x3740dd805101a6))) (q (q (w 0x6d42d3846481bb 0x173c49c82d285bb 0x73423081790f52 0xefc037826d05ba) (w 0x1b6c38680510bf6 0x7c37b80dd0e36 0xb1216ec0d30d3a 0x9442a685cf0a5e)) (q (w 0xbf417f80ff05be 0x95a128c07105ee 0x16740a987770026 0x1c412883290ece) (w 0x9461528a3682a7 0xe14162c4af02c2 0x9bc38b82650e22 0x9443c743858d3a)))) (q (q (q (w 0x217c40887bb0276 0xe1425fc30d0b12 0x54c137871703e6 0x1c4438786ed0316) (w 0x1c40e086330cee 0x54e34e81bb0ca6 0x15342e3852f0771 0x3fc0b982df0eca)) (q (w 0xbdc17e82ff029e 0x152c1dc438580e2 0x14bc05a81110026 0x1ddc3df817304ae) (w 0x1d9c2ce85a10eca 0xe1603883850652 0x12fc38d82c50a79 0xe14137871703e6))) (q (q (w 0x194c0388153088a 0x7040dd863308ca 0x1b6c37b871b05ba 0x1c3c38886770e1a) (w 0x14400f818b0dda 0x7e06e80d30d3a 0x198a028c10d11c1 0xa9416840d38a1a)) (q (w 0x54e08e834e81bb 0x7c162c6b5011d 0x17f416d83e685bb 0x1e6404743858e52) (w 0x18b428e86c6897f 0x62c0da846102f2 0x14be00f84be8a3b 0x22022a3c99312a5))))) (q (q (q (q (w 0x15442db83a501b6 0x95c1ee8585080a 0x1016208841300e2 0x99413788cd0da5) (w 0x7c4107866f080a 0x1f9448985051396 0x1504207852d0a52 0x1b04336880f0d3a)) (q (w 0xeec1dc44058d96 0x1efc06d877908d2 0x80c2bb43bb8aa2 0xcac12b82fd05fe) (w 0x104e2c285a10652 0x178a2a5c5170c0d 0x122c44680290642 0x14b429489130912))) (q (q (w 0x1802014c80f0a82 0x1a7403585558a36 0x16ae40788128b43 0xf1c29e84af0ead) (w 0x54c11d823d088a 0x1d0439386070f3e 0x145c2d5868b0de6 0x5bc4db82f705f2)) (q (w 0x16be13685548477 0x62c0e685a10476 0xb7400f808f0d3a 0x8ee22f816f0a5e) (w 0x1d942c684e110d9 0x138617d83290b3a 0x117c2d0c51b0e41 0x111c28d863a8b97)))) (q (q (q (w 0x172e2e581530bbf 0x23c0c5823b0382 0x1de211dc52f003e 0x8f40ba84070802) (w 0x1bcc3a08401877e 0x25f438386070d16 0x26dc28b82f705f2 0x178a303c16f12d2)) (q (w 0x148c29d88dd063e 0x109416889d70916 0x994285802901f6 0x15040e684570c0e) (w 0x5bc232880f0316 0xb74297823b0d3a 0x1382014c01f011e 0x13860b7863112de))) (q (q (w 0x20144be89570fc9 0x1c44db851705ee 0x1c02270c80f09c2 0x1ae6038868d8a36) (w 0x2632379c51b0e95 0x1d2416788af11e6 0xba4173821b0532 0x15ac3e7863b0226)) (q (w 0x1c1c40681728e0f 0x1a74379851b1006 0x99413786b902de 0xa40e086b989c2) (w 0x62c0b7823b08ca 0xb7400f808f0d3a 0x121448640298a5e 0x8ee3f289eb081e)))))) (q (q (q (q (q (w 0x200a379c4631369 0x95c2c285b70166 0xbec2f5863100de 0x1be408b86308167) (w 0x17ac08b85fc8e87 0x95c173874300de 0xca42ce87770b1a 0xa642d780b38166)) (q (w 0x5e416982d103e2 0x62c4da81b508c2 0xb7429780290de6 0x14be00f869d011e) (w 0xa429781bb1369 0xbdc2d587328053 0x73413685c10a2e 0x1c740b7818b0bfe))) (q (q (w 0x12ec46789128a5f 0x9bc39884e7056e 0xbec2e08265129e 0x1c7429781c10c6e) (w 0x1a740c5854108be 0x1b2416e880f011e 0x1cca15bc01f0052 0x26dc28b82f71026)) (q (w 0x62c2ff81cd04da 0x1c1a297c16f101e 0x99413787310a36 0xbec08989b702e6) (w 0x1c429781c10c6e 0x1a740c582b70df6 0xa436482dd011e 0x163c17342b7803e)))) (q (q (q (w 0x9b4037852f84ae 0xbec08b81f10532 0x1c7416982d10bfe 0x5e40dd86fb0c6e) (w 0x195c23181b508c2 0x1a7401486c9056e 0x1e42014c2dd003e 0x152215bc029003e)) (q (w 0xf1c11e458d882a 0x1a3c304806b0a32 0xbe428886f50e8a 0x18243b285188b1f) (w 0x146619485110b3a 0x144430481511431 0x146417b858f0a7a 0x146651d8153088a))) (q (q (w 0x9b42c7c5110c11 0x190a28cc5190b5f 0x1c1e22385c18a22 0x14640e08a3b02a6) (w 0x23c34e818b056e 0x1dc422f8029003e 0x1df423442b78052 0x153416983b901aa)) (q (w 0xbf417f82df03e2 0xb7e194832b04ae 0x1a3c30484010e11 0x144417c86f50e8a) (w 0x62c4db816f12d2 0x23c2d7816f12d2 0xb7401482b70f22 0x170217cc01f0d3a))))) (q (q (q (q (w 0x44c2e0440185f6 0xca42ce876502e6 0x16be038843a8a33 0xb9a28cc4010a32) (w 0x167419388070566 0x5cc2b587650f9e 0x16bc28886430226 0x1464133826b0802)) (q (w 0x3cc3c882f90382 0x7c047869d0316 0xadc01482dd0586 0x1f82133c0290ee2) (w 0x9ae133802908c6 0x1be42fc826d0a91 0x6d423081bb0c62 0x1c2432886c3082a))) (q (q (w 0xefc037851c8567 0x19340dd85f504da 0x6d43f042b78566 0x17ac2c685fc85f3) (w 0x1ef432144018c12 0x10041df85110e52 0xacc17c81cd08c2 0xa4133826b056e)) (q (w 0x7c34e808f05ba 0x9ae0dd87e0839b 0x7360148267039a 0x734136826b0b1d) (w 0xa400f808f0d3a 0xa6014877104ce 0x54a0e6c51b0dc1 0x7340474267888e)))) (q (q (q (w 0x7e00f802904d7 0x235444c847113f9 0x24fa014c541095e 0x12bc2548a31117e) (w 0x160c49b42b38a82 0x1fa40ed42b78ade 0xb761528a1f09f2 0xad416386b10aed)) (q (w 0xca40e98203046e 0x167412b82551032 0x67c2b787650b06 0x74e035826d0a42) (w 0x8de38580e10d59 0xad417081dd0601 0xb8c0cf82f701fe 0x52417982190bc2))) (q (q (w 0x162c086826d0a42 0x8dc06f81190b32 0x384353866902e6 0x67c07981d302ea) (w 0x3fa08cc31300d6 0x1aac189819f0592 0x74c0ba826d0232 0x4660cf806b01e6)) (q (w 0x17ec0e9c51f0be5 0x26da08cc69d0232 0x776035826d033e 0xb1e405874d0e25) (w 0x20440ee82f705ba 0x204416e874c8593 0x46416483130bf6 0xe1208cc45f0d3a)))))))) (q (q (q (q (q (q (q (w 0xb260cf86ad046e 0xc4c40882dd0f0d 0x204416e42e18ec2 0x1c6c28683130e32) (w 0x117c08c876105c2 0xb860cf87cc8233 0xb842d38811093d 0x5bc08c84650dee)) (q (w 0x18ac3b289308233 0xf9c40c80e10b3a 0x11a217cc06b033e 0xf141dc857b0822) (w 0x8f42a681df0786 0x173c17e82ff05b2 0xc0627287fd07ce 0x18d4356823711f6))) (q (q (w 0x67c38f867b0dde 0x24c211bc06b04da 0x18ac1c2c4130aa2 0x147c0cf86b10cd2) (w 0x3cc136806b046e 0x117c29081190d3a 0xc020e9c5f103a6 0x1aa447d826d01c2)) (q (w 0x1bf44b485f90c62 0x5bc37b86eb0ce6 0x111c3494237833e 0x153443c43018c56) (w 0x190c17f823d0c52 0x1ff437a87450d1e 0x221416d82d905ae 0x9b40cf82f901c2)))) (q (q (q (w 0x111c08d40e180d6 0x1c3c33b871b0c66 0x3860cf80e10dda 0x17ec30489ef0bd5) (w 0x74c164830101c2 0x67c34e823708be 0x82401240e18232 0x28404f8557078a)) (q (w 0x52c08880df0002 0x5cc0ba80ff021e 0x7742ae855105ee 0x1bbc31a80018826) (w 0x67c079871f0cf6 0x1ac136845f0586 0xe12012c5210d3a 0x145c34586410e82))) (q (q (w 0x940ee82f705ba 0x9b422f82c301e6 0x14840cf869d00d6 0xe1431940259022) (w 0x9438786770e16 0x117c16180f30a42 0x67c34e806b04da 0x160c2ce82de804b)) (q (w 0xee406d856f0eca 0x208c20a8779078a 0x1bbc31a8729013f 0x9b40cf871f0cf6) (w 0x104a06dc69d00d6 0x154420a87450d1e 0x1704223893108d2 0x117c16180f301b6))))) (q (q (q (q (w 0x1ac4f885cf04da 0x206206dc19f0d3a 0xf0c2ce857b134e 0x11ac3b2841d0836) (w 0x18cc223893108d2 0x1c3c33b870b0e36 0x173c01280db0dda 0x1a74136806b13e2)) (q (w 0xa52012c45f033e 0x36e27d87e5124a 0x17ec2fe89970bd5 0x960cf845f004a) (w 0xb0c07985210001 0x1bf433986eb0dee 0x60cf869d04da 0x173c000809f0e11))) (q (q (w 0x18c4214826d13e2 0x19cc37e89690bf2 0x9423286f70dd6 0x1a740b7811901c2) (w 0xa2c2f24001833e 0x362012c4af1462 0x12ca04fc40f08ce 0xa840b040d98516)) (q (w 0x38635a85f081bf 0x3fe3f284230559 0xc4c22b892b093d 0x231c2ad410f825e) (w 0x44637f89b903e6 0x17446783cb0151 0x9c07583c90212 0x130a08cc07d101e)))) (q (q (q (w 0x22f208dc8110256 0x178a095c211079e 0x15041e888d901b2 0x1dc11181690256) (w 0xa6c3a687bb00b2 0x46408d82f105e6 0x203c40883130b56 0x1c9c4a9864081b3)) (q (w 0x46e22f81198a2e 0x145c39384470c81 0x46e22f819f0236 0x272095c3111335) (w 0x204406c80db0236 0x117c0708001003e 0x1e1c51b871a813b 0x36e02e816881b3))) (q (q (w 0x46e0018005027d 0x2e204ec09d0ebd 0x2e6084810107f6 0x4fe01380eb115e) (w 0x169c17882a3093d 0x19d2097c12f0626 0x15120a5c13b0272 0x1c1446282a500c2)) (q (w 0x38423286f70222 0x5bc34e819f0002 0x82c0204061813a 0x1e1c15288cb05ea) (w 0x4ac186855b005e 0x204433a8061049a 0x1bdc097813f0296 0x119400f800101c2)))))) (q (q (q (q (q (w 0x1de2000c09d02de 0x43a020c3a50676 0x119400f85a70742 0x1860b780010742) (w 0x173c22584490081 0xefc27281770b72 0x1c3c2fd86ab0c66 0x67c07982e10dda)) (q (w 0xe84232869d00e2 0x1484030816f0002 0xc3418884d68083 0x10435a8036813b) (w 0x41d0819f02de 0xde3b080610d3a 0x7442cd826d0825 0x2e2020c5c5001e))) (q (q (w 0x3ac45782d30032 0x5cc2a880408173 0x1060cf810d0276 0x67c34e885108dd) (w 0x1a7403880f30082 0x5bc00083a108ca 0x2e440885210586 0x10600f8061006e)) (q (w 0x4ec0ed88570e99 0x234a087c811086e 0x5bc1fe83eb10b2 0x1a74237880f0742) (w 0x231c2cf4111833e 0x44417b809d0ac2 0x203c05c8041021e 0x119434e819f003e)))) (q (q (q (w 0x1840b780010742 0x175c0074041806e 0xf5c2e6824d082a 0x4ec08683a10172) (w 0x11ba04ec01f0272 0x27434e819f146a 0x41d084650082 0x10601b806102de)) (q (w 0x11ac050814d02e5 0x104c2e7855d0aa2 0x67c13683bf13e2 0x65204ec2c300e2) (w 0x9bc2b084ad05ee 0x231c38b83bd1456 0x4ac2c4809d0bf6 0x1eec09d846f0536))) (q (q (w 0x3cc29088110172 0x1c443878071033e 0x1c5a04ec6330cee 0xadc510826f1086) (w 0x5cc3dd80eb10be 0x434219813b0272 0x11ba087c711033e 0x1c4087819f04a2)) (q (w 0xdc020809d0e36 0x41d0846500c2 0x634e816f003e 0xde0018005028d) (w 0x106006800b028d 0x233c01885090a51 0x116c29d4061932a 0x186283831f00c2))))) (q (q (q (q (w 0xb1204ec32101b5 0x122429640db8002 0x42a087c8cf0692 0x594017805f119e) (w 0x1e5202fc0cf001a 0x178c44640c18182 0x402088c80f091e 0xb2c084412f81a2)) (q (w 0x14141a4836d111a 0x203c467852d0a52 0xc8422d88d68273 0x16ac09c89ca827f) (w 0x7a40f18321027e 0x14a408888f48273 0x203c46789130a5a 0x1f9410789ca8223))) (q (q (w 0x354484414d8a5a 0x1d4c15782d11116 0x203c020814d081e 0x1244dd8037021a) (w 0x117c06081470086 0xc7c01f403782de 0x1c0ea403f81a2 0x1f940a689cb0016)) (q (w 0x178c4594041901e 0xabc10789ea8183 0x59407b82d105a6 0x30442f81e100b6) (w 0x10622d880f0082 0x34169820d0201 0x16e02080cf01ca 0xcf422d803f006e)))) (q (q (q (w 0x203c0cf81390222 0x10602f804081ef 0x44419e845b006e 0x59a01bc80f00c2) (w 0xda02fc0d1063e 0xde0cf80f70272 0x67c2fc826d0c0d 0x4b4094867481a3)) (q (w 0x1842ad885f0082 0x115c09c811101a2 0x7c01b84650d86 0x4047869d02de) (w 0x4ba01bc0db101e 0x217c16980070032 0x7642e8404181d6 0x3de096812901a3))) (q (q (w 0xfa02dc80f00b5 0x10407b805b00c2 0x115c40781390222 0x36c01b83a108ca) (w 0xde000816f003e 0x67c36385470c59 0xfe0cf845f0b96 0x1efc516814f08d5)) (q (w 0xefc0ee841305fa 0x1b0c2fa862d04da 0x67c33686c10d96 0x1060b789690586) (w 0x22fc46d81fd1395 0x15040f481e3097a 0xb04191405b901e 0x114c25d853d0a6e))))))) (q (q (q (q (q (q (w 0x142c02dc05b0222 0x3cc02084e104ca 0x106290819f0d3a 0x994137805b0da5) (w 0x1c420283bb0826 0x1b0436586c30c5a 0x14840cf80f30cda 0x1ae434e80410586)) (q (w 0x36c05c803f08ca 0x1a740b7801f006e 0x6000808f033e 0x1d7a01bc059014d) (w 0x14543a740018002 0xc44112403f8eb6 0xcdc19c83a68083 0x1862a085be80b7))) (q (q (w 0x1c3406dc51b0e59 0x9a2000c00101ef 0x2a2094c291091a 0x244412c413980b2) (w 0x9cc29e414785ca 0x15041c1414f8fee 0x6ac0d985ea82cf 0x5de4ac898282d3)) (q (w 0x43c29483ff0209 0x28440b34105919e 0x59e2e9891a821f 0x118c1c7800b021d) (w 0x122c00b410f88c2 0xf450440178a82 0xf627380b1015e 0xb440cac2a5058d)))) (q (q (q (w 0x44da80e903a3 0x14f20e9c4bf01c2 0x86c17441dd88ae 0x1c00685ac83e7) (w 0x9044fe42098016 0x13d2106c541094e 0x7f2062c4f3018a 0xae42f183210172)) (q (w 0x38407482d305a2 0x5e2a0801713ce 0x442108c99f058d 0x38410884bd0976) (w 0x5e28d874b002e 0x26d413782650ebe 0x23c00f80010d3a 0x22ea088c1d305c6))) (q (q (w 0x13ec42787e5124a 0x92111c461058e 0xb1c300829f07a6 0x134c28d80170416) (w 0x88c08282d105a6 0xa200bc0e9101e 0x26c0d980b3117a 0x88c082833d002e)) (q (w 0xb4c16881f10532 0xb8c07080e9101e 0xb1a00bc46108c6 0xa6169802593da) (w 0x5e00b80e101d2 0x26e22284ad05a9 0x23c08880170ebd 0x7c34e81d305c6))))) (q (q (q (q (w 0x4047851b0cba 0x1292000c1d305c6 0x5e2a0820d1156 0x229a000c00101ed) (w 0x17da00bc541002e 0xedc1df84e70516 0x146c36d401f8a82 0x600080b38dc2)) (q (w 0x834082c4310a79 0x1ba2088c541094a 0x64c31741d38f3a 0x8960c9882a8447) (w 0xef437284bd003d 0x5e0888016803f 0x8de328834d0cb9 0x10cc234893d0f65))) (q (q (w 0x44c0b9423d888a 0x454342424d8326 0x794249411586e6 0x13ec4f58425018a) (w 0x13e2128c0110fca 0x1d82134c5e3001a 0x403382bb04a2 0x18f4038824c84a3)) (q (w 0x93636887030cbe 0x9ce18d83171421 0xa5622387cb1261 0xab60c9819d0bd5) (w 0xade18d83170e8d 0xa3c14485e302c1 0x26ac14480df058b 0x1d8206fc3090cf2)))) (q (q (q (w 0x26ac03380df053a 0x194a033c2510002 0x16cc0b980df846e 0x9462e785c70ae6) (w 0x5cc164ca270cc1 0xb2e2c3857304ae 0x9a216ac5e309f1 0xb0427a426988c2)) (q (w 0x284413442c18572 0x304089863884d3 0xb4407480e51302 0xb5e17482e50532) (w 0x7c44c080e905a5 0x160c12a825300e2 0x19bc10d82d70b22 0x1b34441855b06b6))) (q (q (w 0x994198831b05ee 0x44c2eb4253866a 0x180c38a863d082a 0x1b4438187550cbe) (w 0x86c4a887a285af 0x27ac4b482d70f22 0xb3c4e580e90532 0x21ec109820b05a6)) (q (w 0x1b3417b826504a6 0xb664418331066a 0x1d7a060c00d0181 0xb7e00082db8022) (w 0x36428183f30a75 0xb8440080c085c3 0x171c04f897085c3 0x15bc3b285d7102a)))))) (q (q (q (q (w 0x93416b82710226 0x1d4432f86030c7a 0x110204fc6d10e06 0x25bc31f897706e2) (w 0x16cc29989c5021a 0xb4c2e3889d04a2 0x3ec236846505a2 0x203c060814d081e)) (q (w 0xc6c18b875f0316 0x71c4b482df0c0a 0x220c34e82d9037a 0xa5a16bc0670002) (w 0x2802171c1e503d2 0xb8c4d1829709f6 0x111428989ca85cb 0xb94123853d133e))) (q (q (w 0xb9617182650d3a 0x11b408984070c65 0x15443df817302ea 0x1e443f087a30b0a) (w 0x994441809f0d3a 0x181416b832f05ca 0x71c0de896905be 0x19c00082d90316)) (q (w 0x113429e409f8d3a 0xb660e3845485af 0xab615689330bd9 0xb9636180710c99) (w 0x223c174c20b05a5 0xbce0de80e9066a 0x15ac3e7821b028d 0x5820a3c56f0b06)))) (w 0x19e414482c50536 0x19c0b0c3091356 0x14dc09f0002 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,122608432824473),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,16712081601),(11,71335294344913889955102894),(15,67404698772415948243198016),(18,16712073383),(20,136905305284758),(21,86446239585456102966550542),(22,134156257861819),(25,1049431081818857606),(27,53198639728292136364368008),(30,4888650036809389061763909698068616),(31,16644980856),(32,1094503914618151085),(34,1071953480082833547),(35,8892330562506611876041),(40,1094478076094898203),(41,25942769225118331704186684376394212782683042488326),(42,1121529913046163639),(45,2914887322415409610766),(47,8117382631936224346265),(48,1085490119501545617),(51,1053964920566431897),(52,12322888955985366491143),(71,12886425686),(73,4503205015900996322278172613755014),(74,12322888955985366671374),(75,58654213782778251633642296189116481565),(77,586850375942205011821372760096),(78,8117346603139205382289),(79,70730388623156470678233185),(89,1572928),(92,824246703209259143),(96,1026921332435419304),(97,119861331779739),(98,9003105606937009897652),(99,98967590600800),(100,684626314707345437),(101,711654509138894875),(102,212523165492200682788326650029407069528578917757329434),(104,100615112966278),(105,133051511152670),(108,2031858),(109,786519),(110,133603213631638),(111,12323352869628006350862),(112,182),(113,8191142586083542507606),(122,6715331001493094449206),(123,96),(126,6862891406993494630427),(127,9187573043276192907417),(130,1062972122304438460),(135,71032804622058760063746207),(136,71335294344913890827518126),(138,279806791001833856837592784913),(140,599228871227114101085806264351),(141,981871590655615111),(148,1085481323140030609),(149,102815948292235),(151,6678442016945168629896),(152,8191196629828960985235),(156,62870046285209169762017416),(158,6973675491067398676618),(159,13758734493),(160,79167052046361),(161,125903880405126),(162,981886983818403975),(163,86747179547598770418343950),(165,8080601748622762098766),(166,9187451428493732511913),(167,126039224404754645062737951),(168,264946673646399610962649014289),(169,29319845736439718850330655),(170,9003078583692192866477),(176,8892384591956231512238),(179,1855611147165237296),(180,702640713217089569),(181,1121529913046417620),(182,3724635548803174591655555377533704620600590366),(187,1117025764334076083),(198,26296350451642499535708185),(202,12550856883),(208,98967590600806),(230,12885614656),(232,12550856854),(233,16644571200),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,129757070459037),(239,14905419600110310195234),(240,92918531571846),(247,1094498968963309715),(249,11585037196439035699226),(254,95668787273862),(255,100066833784966),(259,819690869933482013),(260,8855464075063215849584),(262,71335294344913888814252206),(264,16712040636),(270,8781492448434943377550),(273,7084252339176946802719),(274,3579078226246335963158),(278,5030636817227114384113532677603467),(279,837765199746654346),(280,1089970077414260850),(281,1053937981860438154),(282,24181431311148993462222862),(283,100952906707996479672533006),(285,75264597897590576395845649),(286,303568595659186272286060228807108795301902),(294,5801348564849305909820899254345775),(296,106695304351162116740431886),(297,4746593936888210265329294397087791),(305,71937949244090909535092874),(307,29319808824921777947009053),(308,73450656261288018413158559),(309,12886425664),(313,124807523311784),(314,869290945887281238),(316,6752197464743073595478),(321,132504104698031),(330,29319808793381737081315342),(333,72846414712423882125680737),(334,136905507078321),(340,1094477525197996179),(341,837769598330101906),(342,711654512695975969),(343,1089973376486105234),(345,72846451605912029679141008),(347,1116998823144915064),(349,1917155),(351,57128497300361709953925264),(352,133605830926517),(355,242),(356,8855148803289835233310),(357,8782877617357913024862267493269518),(358,102265319989334),(362,601707776203323052467007324306),(363,12987570780764187000864),(364,132504104411281),(365,1974465),(366,8966099507908252721298),(367,132506117849241),(368,9150589466643216564392),(369,1080963428250927248),(370,7600896314764337471503),(372,100617193595030),(377,72542670444344602361274512),(387,106115422724249),(394,106115020071065),(416,16711983256),(418,8781708650907428405454),(419,6936818041062713122950),(422,12322888959833724805134),(423,29319845736439717038383130),(429,1053941280395296874),(432,15637995654),(434,16711819465),(435,1657454962584387632),(437,136905305268392),(442,12175328519691929477130),(444,8929061901823508865193),(447,8781708647057862017163),(454,1058448728716075162),(458,819754099772031030),(459,4969792064600314293612193787543708),(461,869298093987979409),(462,72846562308902719162286256),(469,1099010266179010764),(470,936862535504150670),(471,11806425149670160719904),(480,927820695659610193),(486,1121528814205788361),(493,131955422773392),(494,23878056036510077672480790),(495,131955691233424),(503,94018647244934),(508,133605831155925),(516,29319661219454985995280398),(524,16644243545),(528,1071985917487882413),(533,819684821210210321),(534,10552361790336296804366),(541,136353266982990),(542,70730351792736862400528588),(552,68916963058801972490772634),(554,132504104468625),(568,1982691),(577,1076485117055426698),(579,9002722738840839970846),(584,136355549880520),(585,131957033337000),(586,9150634491642830332052),(600,132506923507913),(604,8781708637711677890730),(610,32340979549718945017839630),(618,34156139369260888915304480),(622,11142189231282564972561),(629,869298093786661009),(636,1094498968896159890),(645,1080959577744744497),(647,121),(658,105563720646689),(661,549693740342265188077213368406),(663,148570638214975554762364370958),(666,100616455266439),(674,9187573053174146883762),(677,133050571350032),(679,1445717610041507888),(680,3514655),(681,3547451),(682,9664389136),(684,3318029),(685,927840490828922958),(687,3547409),(688,616528295297547660582319415328),(689,3416349),(690,8191075032089131950227),(691,3547421),(692,100617059246215),(696,1121529912374952103),(697,3547423),(698,8966144560948567441608),(700,14647165200672710262850),(702,1058448728715903115),(703,1094478076094898346),(705,3481903),(707,3547439),(708,98967590600790),(711,136349106233360),(714,932333094467453063),(715,106115489980585),(720,14630469719),(721,3547457),(722,711649014735487006),(724,80273610948710),(729,3383631),(730,3481935),(731,3514703),(733,3449175),(734,1085492868750647441),(737,1504313881341321230),(742,1116972981198831736),(746,134156593750236),(748,1099011914909311159),(750,1878034033922162714),(751,702614874425614423),(753,1026919683100868776),(755,240186966941230169821418872849),(759,73450877460088965743984778),(760,1491030),(770,1080977169931051089),(775,810742502202212376),(799,8855274911783164182555),(803,133605831188693),(804,8892199937224012447774),(819,783706608773414958),(821,819735405792378934),(823,837768498281513018),(824,864771402066083904),(828,1876156),(830,80273610948704),(831,133605831123122),(832,7822338331537795268742),(835,1022417731398590602),(836,869289846577012881),(838,13825138766),(840,8781654582419776725158),(842,125359158403281),(843,8781582520977380950155),(845,783705507583754289),(846,1425454),(847,15369715868),(848,9150422825756194070571),(859,10551893420373096783898),(861,8191075032089131884683),(870,12953493664),(874,71939277607841844432085131),(883,16241918016),(889,14966972446),(899,9150287675434363215959),(925,702608824829468699),(931,1116991675178483832),(934,1982551),(942,8781650092016033931406),(943,248),(944,2031798),(945,11142049619144025038865),(946,3383583),(948,8781650092016033448070),(949,1292568831210160160),(950,1117024659184681049),(951,10551947470165694996502),(952,2031712),(953,846779546229465235),(954,5903674262249740066958),(955,3383599),(957,2892063),(959,1080943082252017745),(960,16175055023),(961,1085473625216540847),(962,1058466323519676623),(964,1026937277300465809),(968,16644522042),(969,136355548889175),(971,12282380311),(972,12482961466),(973,12987016787981636935697),(975,10551947470165694996494),(976,16644489303),(977,11142315338119512449038),(978,1071984816164249742),(981,109413085282471),(983,16375980203),(984,1445688469694529562),(986,136905506832562),(987,1121530463808848073),(988,29319698112917294823948302),(989,80273610948694),(991,3514721),(994,47283362340893),(995,2744623),(996,24181431293134594952708110),(999,3416379),(1000,2580767),(1001,1876188),(1002,12215107614),(1003,7121267458605139001480),(1004,8781442908839042203787),(1005,869298093920985248),(1006,125359158419656),(1007,106115422855322),(1008,16644292638),(1010,16712098008),(1011,106115422896301),(1012,103366643826827),(1014,1589797059895279630),(1016,136355683762240),(1018,136905506963634),(1020,136905507012824),(1021,1099011914909565140),(1022,19647258389713345988182033),(1023,819741997224173593),(1024,2031845),(1025,837755299443515453),(1028,14508844000472858901004302),(1029,1982567),(1030,837756402579324955),(1031,2040037),(1032,102816619372691),(1033,1121529913180389533),(1034,3481969),(1035,1071985917487980717),(1038,1085492868750647503),(1039,71939757236704607076925582),(1040,72846562344923268971364496),(1042,1103503419372044444),(1043,8412715217139449544904),(1044,14765433011),(1045,29319808829410534100279318),(1046,1071952929991499918),(1047,14765490285),(1048,986391134678106271),(1049,9150688575525389566132),(1050,71939646493174924548374592),(1051,128105319817359),(1052,1026942225639629000),(1055,136903694622889),(1056,999899733328912531),(1058,1094477526070542490),(1059,9150665986049667965015),(1060,15839469781),(1061,981870486445580315),(1062,12987016787981636993041),(1063,133602944999571),(1065,827009836278876743022810619921),(1066,12282150963),(1067,1094498968359362743),(1069,134702725243050),(1070,129757137608891),(1071,100616656593031),(1072,986391685037965471),(1074,106115489833113),(1075,1292586425275514912),(1076,29319698112917294823981070),(1077,8191075032088662122631),(1078,10551803340134145040406),(1079,67403444263210696227151887),(1080,12953321629),(1081,29319698112917294823981078),(1082,13577312604388730871887),(1083,8966176068551893532811),(1085,106114214789265),(1086,7121159369465101688971),(1087,8191345281055143190687),(1089,12953297049),(1091,132504104698025),(1092,111225344855148633803726895),(1094,100617260744872),(1095,8855306445777454497936),(1096,14161469587),(1097,1121529913046130869),(1098,71939277558301698171396231),(1099,136905506963666),(1100,136905507045596),(1101,15570501721),(1102,136905574187175),(1103,1121529911972389045),(1104,16175161566),(1105,136905573965977),(1106,15772401871),(1108,128107668996248),(1110,10551893412126692425745),(1111,12282380423),(1112,75264487762133718606119112),(1114,132506923532469),(1115,1117025764669882573),(1116,136905574031512),(1118,125359158263965),(1119,1085498367919333552),(1120,133602945179798),(1121,133605830877365),(1122,133054732099662),(1124,1058452027854921882),(1125,133603213631654),(1127,1121521666105114777),(1128,16712007861),(1133,9187573053174482428104),(1134,16376365229),(1135,8781438404139701903502),(1136,1094478076094898330),(1137,1121529911972421813),(1138,53199119357155448965939336),(1139,134156593365165),(1140,75264598474123358255087816),(1142,86441406191725022686732313),(1143,1094477526070599854),(1144,8781474434036165386382),(1147,134156190711981),(1148,34156139337730741036646417),(1150,106115489833105),(1151,8966176086144348250251),(1152,1085496718115152076),(1153,16175055055),(1157,34155991763778153507848224),(1158,34155991763778151360233489),(1159,8191178615430451511443),(1161,16711876789),(1162,136903963148469),(1163,12953550897),(1164,8191178615430451503246),(1167,29319808829438021958082586),(1168,8781442908838773792903),(1169,71939277553795349765021835),(1170,119861331779730),(1171,119861331779735),(1172,106115020087453),(1174,1121529913046163637),(1175,106114684543121),(1178,1414234190802927642),(1179,11142657661718971670542),(1181,1657454962584191024),(1184,98416425255046),(1185,68916963058805820916039834),(1186,71939498968770178855420046),(1187,16616688737389691836617105506075492358),(1188,8781438389294415822982),(1189,846779546565230738),(1190,11806208973588706598929),(1194,1876088),(1197,1089992068586430610),(1198,8744666513181148037259),(1199,999919527356768410),(1200,120410080534685),(1201,100616455315594),(1202,14564253830),(1203,999886538719502471),(1204,927828394320977935),(1205,13577312602188029493265),(1206,716156463526002742),(1207,7600896314770914394139),(1208,12987016787981905813536),(1209,14631223386),(1210,62871226962395530910769183),(1213,8929034874177625145458),(1214,136905506914492),(1215,106114684543129),(1216,810742502202261534),(1218,864790096045736000),(1219,824256600088977543),(1220,7084337941660231131200),(1221,1085464278964977830),(1223,121510666330258),(1226,75263159357832243644145800),(1228,788217355763310608),(1230,16175194339),(1231,136905507045564),(1232,106115422920864),(1233,1099010266178748588),(1234,1004399485672153223),(1236,65289410570967669760229521),(1237,12953542832),(1238,133051510874142),(1239,16241639454),(1241,133051511005214),(1242,1294366),(1246,1076488417939357864),(1247,824246153117843594),(1249,106114617516192),(1250,134704335896755),(1251,12953452717),(1252,12953444525),(1253,1089973376687440038),(1254,15772401839),(1255,7121294485151041167390),(1256,7121262966551994310710),(1257,7969808679346547925128),(1258,279803768576604364068803043354),(1260,15772377295),(1261,14564303000),(1262,71939757263726204840788110),(1263,12953493680),(1264,15973703839),(1265,606663767453115158639357902990),(1266,73146875086226835918618791),(1267,132507124932784),(1268,12282093703),(1269,16712098024),(1270,136905507078311),(1273,1121530463741468822),(1274,7084252339176946802713),(1275,711630868967972894),(1276,106115557032022),(1277,8191178615430451511449),(1279,12953313437),(1281,4827778040735130712100415426609286),(1282,71939498968770175634096267),(1283,1982560),(1285,4949509654996515035728706335768745),(1286,9150675064173530349741),(1288,124806650757288),(1289,8412557571359201657000),(1290,68915413320611904489603206),(1291,106115422871725),(1293,68915893003520062491336849),(1294,109413689245831),(1295,133603213631623),(1297,8412557571358731853959),(1298,74962330121231250302075057),(1300,338959124366105155195476912329339973025926),(1303,1085497268340654256),(1304,132506923434160),(1305,11585037196439035723823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559809,get4 s2559809 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559809 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250409d812b1451 0xcc40de867901d6 0x4ae40883091296 0x252c09582a51449) (w 0x4ae4d583091022 0xc2419881bd08ca 0x19444b88660858b 0x43442e8173088a)) (q (w 0x1f7c12385510f7e 0x82c12b8a130b0a 0xb1416882d303e2 0x71c0de82e312d2) (w 0x19e419882650316 0x19c34e83091356 0x27e14d809f0002 0xbb450d887d0285))) (q (q (w 0xcc419a80b905a2 0x20440de80e905e6 0x9c42fc40b9860e 0x245c3d141438e0a) (w 0x15bc0a3858305ee 0x195c08988ac8537 0x62c0e181bd0c6e 0x3a40898656858b)) (q (w 0x31c18a82bf0c6e 0x914132828f098a 0xb14198833505ee 0xb642ff806f0536) (w 0xafc0b086c8857f 0x58639780010d3a 0x17fc4b481470589 0xcbc0e381bd05ee)))) (q (q (q (w 0x94a0a3c6fb066a 0x24d2129c1c710f6 0x18dc19887cf0226 0x1e8c44182c50b02) (w 0xbcc03786570536 0x51c13282530bfe 0x1cbc00086c90436 0x1a7403386fb02c2)) (q (w 0x26ac0004147813e 0xa1c4d080c684a7 0x217215fc1c710f6 0x31c3ef82470866) (w 0x1c7409582d30416 0x17fc171818f022a 0x18dc32b8253057e 0x1cc40a383070172))) (q (q (w 0x27c37d872f02c2 0x832033c00100ce 0x27e0878a1108f6 0x22dc02484ed0881) (w 0x1f741ec822f0baa 0xcbc45f84a30482 0x442a082b31462 0x2e6257801708ee)) (q (w 0x14e4508850308e1 0x4ae138896a822b 0x26840878a110689 0x43e2a081bd08c2) (w 0x6f408783050661 0x51e0e3887a821f 0x105447c823d105d 0x198433285ed0ca6))))) (q (q (q (q (w 0x91415c809e82c3 0x3a419a833105a2 0x63c31b409f837a 0x44423d80c0831f) (w 0x44618d831704e6 0x9c42fa81130bd5 0x444232422f8c7e 0x403380e1013e)) (q (w 0x19c04f8464847b 0x5a04fc00101c2 0xcbc14484af022a 0x45639d86c4802f) (w 0x4033823d002d 0x91c0828420802f 0x71c04f8017052e 0x150411e8331065e))) (q (q (w 0x223200bc00100ce 0x284423d84a705d6 0x150418183050182 0x199c1ee85a4813f) (w 0x1fa406a81f10296 0xb4416788af05e2 0x52e33c8a12820b 0x52c46484390841)) (q (w 0x62c1328465020a 0x43c04f8331065e 0x19c2a080171022 0xbca00bc00101c2) (w 0x27e0a3897f051e 0x4070801708ca 0x12d42ba84f6821f 0x12ac25484710a62)))) (q (q (q (w 0xe040f0414b8a82 0x16dc0ba80de83c3 0x86412c85850aa2 0xd4c1b781e10296) (w 0x3ec07c81f1041e 0xb4416780d501ca 0x37e0c5885f03ce 0x194c33284151219)) (q (w 0x39616486610bda 0x15e423a88750e79 0xe8c1c483750b62 0x8bc0a1814b80b6) (w 0x52a0f0c60512d2 0x78426d87050c7e 0x171c235846d07da 0x15bc3b288150b6a))) (q (q (w 0x250401a80e502ea 0x85c242849106aa 0x35407d80f9029a 0x217c0f2849705a6) (w 0xd6302818b12d2 0x194c12b87c7046d 0x15e2072c9690592 0xdd40f085b108e6)) (q (w 0xe8c1d2838906ae 0x8bc302896900b6 0xec235846d07da 0x160c12c81430746) (w 0x9442b785b90bb6 0x125c11781730596 0x16e30280e512d2 0x25bc08a834d1019)))))) (q (q (q (q (q (w 0x16142a885b702e6 0x7c4072805b04ae 0x25a430280df006a 0xd61ed818b0852) (w 0x37c2b582990bb9 0x18dc1e082c50226 0x1b2432b87310bfe 0x2e41ed80350df6)) (q (w 0xbdc0a38969066a 0x27c34e810f063a 0x5c000806701c2 0x272c4f5875e806b) (w 0x79401a82130416 0x1d7a01ac0e1002e 0x82c16980fb0a5a 0xd4198832f0426))) (q (q (w 0xd600080e1002e 0x136423688470e2d 0x15bc3b288150b8e 0x18144b4816102ea) (w 0x8b202dc4650d3a 0x12b402d867d0276 0x3ec296846502ee 0x41446582d301aa)) (q (w 0x99414782130416 0xc24198832f0316 0x27c01a881108ca 0x7940f1885f028e) (w 0x5e00080e1002e 0x14f429c83771049 0x71c14b82470842 0x117c2a08331065e)))) (q (q (q (w 0xf1c0358294806b 0x19e18284ea80b7 0x16e38b805b0bf5 0x27e18d83170181) (w 0x27c197828905c1 0x4422f88830d3e 0x2e6000801701c2 0x37e07f81191359)) (q (w 0x3960a980fd069d 0x21bc391829b0055 0x15fc3f080e50d8e 0x71c0c580df1066) (w 0x14f429c84450662 0x1a74441869f013e 0xd411f82e308c6 0x2e41978297048e))) (q (q (w 0x1a7c04f8331038e 0x38400b845f1106 0x16c38540358002 0x16e34c86330ca6) (w 0x2e40c581c7006a 0x1a7c231809f0662 0x117c00080e11106 0x177c0724035802e)) (q (w 0x21343bd802a8173 0x1c942fe886f0057 0x53420780b90d8e 0xb4a05cc2ad03ca) (w 0x82c29680df81f6 0xc244d583310426 0x2e60a388830172 0xaa072c70701c9))))) (q (q (q (q (w 0x1ca42fe886f082a 0x117c07286c70e4a 0x362015c463055a 0xac408830905ba) (w 0x51c22f86f30172 0x38401a84631106 0x1a7400b82df0002 0x51c15682df00b6)) (q (w 0x5c231845f006a 0x607b80011106 0x14ea00bc289065d 0xd6283802b9172) (w 0x16e0cf81990c29 0x2e60cf81b10c19 0x39627d88b912f9 0xc741278001058e))) (q (q (w 0x140c443874681f3 0x1d6429e853b097a 0x173c234879b088a 0x182403581750ae6) (w 0xc7406b851111fa 0x3fe18e88fc81fb 0x12f428188870b11 0x111438b853d0a76)) (q (w 0x1b12082c4690f36 0x15cc3cf817300a2 0x17ec03581050b9e 0x36407e870b01fe) (w 0x93c0008419063a 0x3450882d480a3 0x416288862481fb 0x3e4028810f8c32)))) (q (q (q (w 0x14622f824f0002 0x1f8428b80e50cc5 0x93c00080510ca6 0x62c1984051863a) (w 0x14618e805101f3 0x1b3c31d82670e41 0x45428d880c8233 0x18c05583b710e6)) (q (w 0x3c41a180030036 0x109c0e482a701aa 0x85419a82cf05a6 0x27ac14e889d06d2) (w 0x53420782c709f6 0x27c184831b062e 0xd406040638022 0xcc40e4828d050e))) (q (q (w 0x1d7c031c063065e 0x14434f824f0002 0x182a0a3c9b508be 0x189a0a5c1990326) (w 0x5860a5860d034a 0x93c0008051028e 0xcbc14981c880a3 0x19e406041478662)) (q (w 0x71e39f820882ef 0x632028c0510165 0x78628887910d42 0x82647683bd10cd) (w 0x10ea0f0c1e10c61 0x21a210bc7930412 0x184c03883bd0226 0x86630586210c2e))))))) (q (q (q (q (q (q (w 0x93c0008419042e 0x1c5c08a89d4842f 0x420c82170dee 0xa6c3c84217849e) (w 0x4140f0807111da 0x272a082c24f0002 0x28c4298820f1416 0xc242a084e709d2)) (q (w 0x78614781e7062e 0xd2423885010ba9 0x79c257820d0fba 0x1bdc08a86b683cf) (w 0x15cc0f3824d020a 0xedc1ea846d0b9e 0xcd40e4806103c2 0x10642328217051e))) (q (q (w 0xc2417b824f0002 0x41614d88ec80c3 0x19bc307807106b6 0x1842ad89f90222) (w 0x4184831b062e 0xb82030c465049e 0xcbc0e48287051a 0x93c00080610662)) (q (w 0xef4128846c80c3 0xd04031411180e2 0x186127800100c2 0x18e30b841f0e11) (w 0x12b429c850301a5 0x11b42e4881509b2 0x34e000860d083e 0x260406980350cc9)))) (q (q (q (w 0x9944fb8287051a 0xcc419786610392 0x1f8201ac001028e 0x236c23240d380c2) (w 0x12142478875095a 0x145440a866313d6 0x19741de846d0b92 0x440a68661081e)) (q (w 0xc2418b809f01a6 0x18432d8651006a 0x93c0008161049e 0x1860e284ea806b) (w 0x18425e82891041 0x18618e8541027e 0x91c3ef81570a79 0xcbc19886790182))) (q (q (w 0x10b412b40d3863a 0xb5a09fc5870ae6 0x1840a3c2470c0a 0xc740bb4061863a) (w 0x14ec15e888c82ef 0x182420f85e883c3 0x11a42358063077e 0x18c22281e080c7)) (q (w 0x414b801102ee 0x7142e78061049e 0x18e18e832f0662 0x14b429e893b0ed9) (w 0x11b4235840f088a 0x18c14782130c0a 0x25a409f85cf0bb6 0xcc419781c504ca))))) (q (q (q (q (w 0xd418e824f0002 0x18e01a831d01f2 0x171c2c385b302d9 0x34c12380610b9e) (w 0x71432d85410182 0xc7419782650662 0x4fe41788f881a7 0x84c232889b08ae)) (q (w 0x4324866101a6 0x7142f6832f04ca 0x77a069c31d0662 0x8141c580570ab2) (w 0x2841d1803b0472 0x16cc12b82550146 0x173c2e385870abe 0x44332841f08da))) (q (q (w 0xefc06982b105c6 0x71413289690bda 0xc740a48331065e 0x93c000860d006a) (w 0x18c32886590c8a 0xd601a831d01f2 0x15cc01dc8ed0db5 0x20d2031c5cf00af)) (q (w 0x2862a083b7077a 0x14ec37484fb0dcd 0x11ac2368445083e 0x1b6400f832100c6) (w 0xd4327805b0c2a 0x28e127800100a2 0x14ec28385030fe1 0x1ba2069c469088a)))) (q (q (q (w 0x5b6207841f1226 0xec3b285c701a6 0x16c30a86d9063e 0x402880350c9e) (w 0x122c0e94177849e 0x1b942fb82910142 0x1b6423683bd077e 0x74e000864f00b6)) (q (w 0x107c37487e50dcd 0x173c0e981df881e 0x28c0bb898500ae 0x193c02d86150db2) (w 0x93c0008051006a 0x28e0ef846c80af 0x16c30a801f00c6 0x7ca00fc24f0002))) (q (q (w 0x22d435f86e30226 0x111417b830d0dca 0x11b423480d3077a 0x1d942e3856b0f9e) (w 0x16c02b862f0076 0x1b6412780010c2a 0x5b402880350c9e 0x402880350c2a)) (q (w 0x85401e4063849e 0x1b942fb82910142 0x15041db83bd077e 0x171c03189850146) (w 0x72c00f803b0eca 0x1b6430a805b00ae 0x402880350c9e 0xe5c29e401f849e)))))) (q (q (q (q (q (w 0x12f44738289141a 0xe6a01ac31b0a82 0x99449b403b850e 0xc6c198832f02f2) (w 0x25ea01ec5cf0b0e 0x1624134800d0a2e 0x163c072854a80a3 0xf401d806f0bf6)) (q (w 0x27fc34f80510636 0xf6230824f0002 0x118c0dc80610665 0x11b202bc31b0076) (w 0xd620c80350c0a 0xd40088147065d 0x118418d803b00ae 0x9a406c403588c6))) (q (q (w 0x11140e387d30022 0x105c2368469077a 0xf401a860f0b12 0x231201ac24f0002) (w 0x1bdc18d843b01ca 0x93c00080350ab6 0x44170403588c6 0xcbc19881bf05c6)) (q (w 0x93c01a81e9062e 0xcbc0bc82e8806b 0x214c2fe403d8662 0x1860df887a80af) (w 0x1c4c223806900a5 0x1c3c362884b0bf6 0x186431986770dda 0x1804242812a80a7)))) (q (q (q (w 0xb1c28d89eb0e96 0x16cc127800100a6 0x14c02b870a80a7 0x8ec40540538b66) (w 0x17e438281430e02 0x17242b3881500a6 0x181423685cf0b8e 0x804230875f0022)) (q (w 0xf418482f713fe 0x14e231803500c2 0x14c207814d0831 0xd40f2803d0612) (w 0x17ea01ac24f0002 0x17aa01ec619035e 0x14e064860b035e 0x27a01dc31b0075))) (q (q (w 0x11844ff83310d3e 0x14a02bc0350316 0xd402b89ff00c2 0x7c059824f0002) (w 0xa340e28334803f 0x6740d7860c806b 0x17b40cc85e880a7 0x1684385405780a6)) (q (w 0x18e20b861e80c3 0x1fd2034c9550bc5 0x237418b82730bc6 0x13ec45c84fb12fa) (w 0x3cc3af82c70e72 0xda44de409f8a36 0x150c050c9eb0fca 0x1c04104874a8147))))) (q (q (q (q (w 0x146c20b81990022 0x123c21340c98ebe 0x34e4f587e507f2 0x4ae16380e58576) (w 0xc7408c414393b2 0x146c27d88a51346 0xb1c481875f0286 0x7c04f81e30192)) (q (w 0x27e0cc80f3064a 0xaa442b84a10bdd 0x3c400488910176 0xa9450f854305a2) (w 0x7c127809f058e 0xfe204fc0f3064a 0xda44be842704e6 0x13ec4f587e51172))) (q (q (w 0x91c0ee81c88193 0x466198832f050e 0x1ee20a1c1c50d11 0x1c5c37b8071077a) (w 0x5e18d8016828f 0x46e0ab84350235 0x5b600580071429 0x5de4fc81190b11)) (q (w 0x1d7a0a3c0d5028d 0xaec461817701a6 0x1d7c18e881282ef 0x5dc385882b0c66) (w 0xc6c08c41778e22 0x51c45281768233 0x3cc06a8325003e 0x51e16d809f0332)))) (q (q (q (w 0xcbc128831d0229 0x1c41de820b08da 0x46438b86f70b12 0x456168829f05a6) (w 0x1bdc385811d0221 0x23da088c7170d8a 0x45408841198636 0xb6c04f819901e6)) (q (w 0x34c051409f828e 0x27c45282bb0ebe 0x27e192801f01e6 0x27c20787e50831) (w 0xaf4157409f81e6 0x27e04f82c68147 0x215c4488a1f03ad 0xbc402484d10942))) (q (q (w 0x93c184857f054a 0x446192801f0a86 0x2174199811b03ad 0x215c121823f1122) (w 0x44445282bb0466 0xa942bf82f10092 0xb6c192801f049e 0x27e163809f0612)) (q (w 0x7141988035139d 0xd60b080530bda 0x1954029c0cb05cd 0x12b42e788db0aa6) (w 0x196c1de84d508da 0x229407240cb8c9a 0xa64065865101cb 0xb3c24982f7063a)))))))) (q (q (q (q (q (q (q (w 0x121c2078369065e 0x27ac3f2829d13da 0x44330803509f6 0x7c32e89b30cba) (w 0x1f8404f80f3064a 0x2ec1f74035813e 0xc2417882ef05a2 0x27c4d782a5143e)) (q (w 0x9c43f64035806a 0xa5a04fc06b109a 0x25412b40cb848e 0x176c2e985870b66) (w 0x22344f289ca812b 0x446067810081e7 0x45601a8011021d 0xd430e8813021d))) (q (q (w 0x14b208dc31d10ca 0x95c207877702ce 0x1ac4e581f1013e 0x1434312409f878e) (w 0xb8c08d8623013e 0x3fc0c582650bd2 0x18341278331065e 0xc7443281150c42)) (q (w 0x394249409f806a 0x1f9420783690432 0x52c192801f13d6 0x45404f80350c1a) (w 0x187a04fc035021e 0xd404f86230a2a 0x27b406f8334806b 0xb6c3af87e5053a)))) (q (q (q (w 0x26aa01ac2c7006a 0xd412782c711de 0x1d2c28d8716806b 0x18ec28d8632813f) (w 0x4844f480d081bf 0x213c4df8183030e 0x3fe077886a81cb 0x207a087c0850311)) (q (w 0x6d43ba411588be 0x51e0db86ba8237 0xdfa05ec0bd0ee5 0x1504348414b8996) (w 0x59e0cd87fc82c3 0x53208ac4cb0229 0x279c1ce414d83ca 0x3bc07681d682ef))) (q (q (w 0x6fe08b891e8337 0x34c44c84990575 0x1d7c27d80c91172 0xb1c2a18035037a) (w 0xcd201ac325003e 0xd43af8011053a 0x35c4364035858e 0x71607785948193)) (q (w 0xab42ff818f0cad 0x71e18c87da831f 0x72e3a582710c01 0x18ea0e9c1e506f1) (w 0x13aa0eec65d10da 0x96c17741df8636 0x193a0f0ca13059e 0x17da05cc05b0172))))) (q (q (q (q (w 0x6cc4cc41e7835e 0x6dc48741f39312 0x4c60dd81308403 0x3c20ddc12d08a1) (w 0x12b429f42058012 0x79e0f386148413 0x11aa106c2230c9d 0x67c3134097812e)) (q (w 0x19720d5c20d0356 0x1692106c6e1033e 0x1f22107c671033e 0x27ea10bc47f0902) (w 0xbc05541b5836a 0x12c02187688157 0x6cc0d885e88097 0x88e1f883488433))) (q (q (w 0x5a431781a90bed 0x196c0cf86de82d3 0x131c1e886d4845b 0x164c42a82e6845f) (w 0x86c3d8894c8467 0x43e09a810e846f 0x268a11cc22705e9 0x11ec271423b8646)) (q (w 0xf8c21e423d88f2 0x50432b423f8686 0x17fa02bc0570c36 0x50610c861b035a) (w 0x14e20d6c83f0669 0x64432b42198492 0x6460d586dd0c6e 0x5060a081e70db9)))) (q (q (q (w 0x2384024812703ad 0x89c0eb40498afe 0x1cd40cf8664824f 0x1abc0cf864a8357) (w 0x90e24589ea83cf 0x1a2124c7d311d1 0x8c50e424d853e 0x262c41b825e84a3)) (q (w 0x966036817484a7 0x8d61b9821b0469 0x251a102c0030409 0x2d401c80130406) (w 0x5d40b9825704aa 0xca415a85730b0e 0x2a2009c5a30656 0x4cc2be403982be))) (q (q (w 0x4ce03b8138816b 0xca444482f70411 0x173c2e485a3102a 0x4e61de826f08da) (w 0x1d8a0afc1bd0305 0x2ec17a41bd84e2 0x20b400540bb8546 0x1b72101c227043a)) (q (w 0x4213401f803e 0x2c0038a028413 0x1cbc0a88656843b 0x145411841518bfe) (w 0x28442f181a10fea 0x131c23185428343 0x5860fa8160844f 0xcba110c22111bd)))))) (q (q (q (q (q (w 0xc0c50b859703c2 0x62c16641e183da 0x51c09887ba83db 0x1b6a098c00112ce) (w 0x62c4d042318f8a 0x21ec2c4425583da 0x62c0f6806704aa 0x80a0f6c23100cf)) (q (w 0x39c3dd83470616 0x1fc2a0817f0236 0x194c098812301c6 0x1c340d8819f0c32) (w 0x23c36d81ed0c66 0x19e0c5871100ce 0x194c0c5811b0a55 0x18cc13a8001033a))) (q (q (w 0x17ec0d986db0352 0x38e033870d007a 0x1eec02181b50be1 0x9d4000856501c6) (w 0x6a4319819d0ca6 0xf42fd81b30db6 0x38e0c580670e1a 0x17c43eb815b10c9)) (q (w 0x39c0af8187002a 0x194c13a800101c6 0xf40ce86db0c66 0x62c38681b30352) (w 0x26200ac0670bf6 0x33c0b2403d8992 0x1f9446788b880cf 0x22c43c285288133)))) (q (q (q (w 0x113c1a1833f0a0a 0x48e1e3846a81c7 0x60a098c4ad09a9 0x3d40c1415b92da) (w 0x16e02d86dc82bf 0x1d720b2c1c11351 0x9e20c1c37b0996 0x55c01c418781d6)) (q (w 0x55e03588088073 0x16a0bbc69502ed 0x2e430d8657032e 0x2e601a8a0680b7) (w 0x82445c83431161 0x8b439541978a46 0x19740b386008353 0x7d406041678dc2))) (q (q (w 0xd433341c183c2 0xc243f480bd0cfa 0x1f9c16888af0382 0xb20e0c195059e) (w 0xb60e0847d08f6 0x191c279842f0ff5 0x78613d81608383 0x5c433241ed8182)) (q (w 0x5c60c580d502f2 0x5c4168824d007d 0x182409185cf0ae6 0x62c14182810eb2) (w 0x165c3a386cd13be 0xada01fc9c90a1e 0x140c06c412383c2 0x1d1c01f84450a76))))) (q (q (q (q (w 0x143c4e481230b2e 0x19944ff8642807f 0x1b5c01f811d022e 0x4fa06cc50f005a) (w 0x4fe18a84570832 0x4fc3218113007d 0x36439484610cca 0x99414087590c12)) (q (w 0x1b344ef818b0506 0x272409185970e8e 0xfe016850f0dae 0x1bea06cc4030749) (w 0x1dbc12c871d08be 0xaf44f9803e8247 0x4fe07b82d10f06 0xaa0b8c03f01ed))) (q (q (w 0x5c4489850701f6 0x1b344ef813f065a 0x14844aa81ec8057 0xac07b89c9007e) (w 0x82c14e89ca8057 0x3243e88052807f 0x1c3431b86570e3a 0x110401a86c90c36)) (q (w 0x4f427888990936 0x34c45c848f032e 0x5e427d89eb040a 0xb3c16989cb0532) (w 0x53401580010d3a 0xc7417b83350316 0x304008803f065e 0x14e016852112aa)))) (q (q (q (w 0x14c05cc9ed0171 0x14e015869d0022 0x3063b780d70e19 0xec2ff869b09b9) (w 0x32610d84630df6 0x3042ff818b03bd 0x186c0648657037a 0x18da064c21b0002)) (q (w 0x6f40c685ff0286 0x1c7423086570e1a 0x164c2c185510192 0x186c10d8a330b22) (w 0x16d42e140c98002 0x48c197856f0842 0x17fc1e080570632 0x78c2a0888f0392))) (q (q (w 0x1bec03887310d92 0x35c016869d08be 0x186c23086570e1a 0x271a091c02b0002) (w 0x4fe091813d850e 0x3040c581df00ad 0x47417385930aa2 0x14ba08ec61b02de)) (q (w 0x18dc169811703e2 0x1a6c0dc817900de 0x1bec01d888f0bfe 0x1c7408e865708c6) (w 0x4064872f027e 0x1a7439886c903c6 0x1172064c02d0056 0x46429e83930a0a))))))) (q (q (q (q (q (q (w 0x1bc11a872f0842 0x6e438e86fb0782 0xbdc2a0846108c6 0xa1c2ff824704ca) (w 0x15ac1b8814e80df 0x15040a880c10842 0x9940c580010c36 0xcc40378657048e)) (q (w 0xac34e86c90e62 0xbdc1978287005a 0x41439740c180a6 0x117c09186fb0e1a) (w 0x195c03580c10e3a 0x62c14385ff00de 0x1a7417b8331065e 0x186c01686c900a6))) (q (q (w 0x1be398802b0002 0x17fc34d805702ad 0x434e813d02de 0xb3c0f8802b0e62) (w 0x32414c82d101aa 0x223a060c05300de 0x30432b803b02f2 0x1bc064829905a2)) (q (w 0x5c02981e30056 0xac34e803500a6 0xee267804a802f 0xae267802b0a85) (w 0x12e380851b0ded 0xe441d9402b8056 0xd407b4053876a 0x3ca015c02b0d3a)))) (q (q (q (w 0x1eac44a40358142 0x654167406f83fa 0x150c263804a8143 0x2ec12080bc8097) (w 0x2f42418856817b 0x37400480bb017e 0x232c4f6875e8177 0x123c446404b8096)) (q (w 0x3060458188817b 0x8ba064c961039d 0x118443f410588be 0x4662678922822f) (w 0x802087c45f021d 0x118c060411d823e 0x48e4f381768183 0x259209fc4c904a5))) (q (q (w 0xc01d41438042 0x9b43b581728077 0xc34508414d80d6 0x4ec11c414f8622) (w 0x5460a7853a8277 0xfe0f2803f0ebd 0x2554034816d059d 0xfc034c75f0a42)) (q (w 0x22a20abc3350d9a 0x27ac1fc82d301f6 0x74c0fa82bb0fca 0x1d7c4e489cd00d2) (w 0x126445c889882db 0x13ec2a184d101a6 0x1d7c01583a11396 0xcbc065899e8057))))) (q (q (q (q (w 0xc6c4e4813d1396 0x1d7c05081e903c6 0x1f9407d802a8197 0x55c16989cb00d2) (w 0xae3af80a10196 0xdac03489c901e5 0xfe3af829d007e 0x5c34e80b90055)) (q (w 0x5c0b6875f13be 0x1d7c19a89df1356 0x1d7c008802d007e 0x1f744ce87fa8023) (w 0x226442484890246 0x3cc27d87e513d6 0x7ac0f181e90622 0x226200bc24b048a))) (q (q (w 0x16a2015c7e50246 0x1324015402d8a36 0xb1c122824b002e 0xae2678696802f) (w 0x178a01fc1c3038d 0x1fd44be88990496 0x2e60d586e880d3 0x32e4be824b1131)) (q (w 0x3ce13e85411241 0x28bc274849d027d 0x6dc07f40fb8a82 0x15c18a818e8247) (w 0x4f61be81ba80af 0x23e04780110be1 0x18dc36e81a70bfd 0x205c4cf413f82d2)))) (q (q (q (w 0xef43694157896e 0x62c4e1852482d3 0x20a411184f682db 0x19fc34041718a06) (w 0x178c0038a11001a 0x3320b8c1710016 0x9c47240cd86b2 0x334234407b80f6)) (q (w 0x171c194832708d6 0x15ac3b285630b3a 0x132c4ee40cd85f6 0x5e60d1863682ef) (w 0x32c4be80550645 0x13ec04c41899186 0xce10a80328133 0x63603c80e70301))) (q (q (w 0x256a0cbc0110165 0x28416781a39172 0x62c0e2805a834f 0xfd41d541ab8022) (w 0x30607780c0836f 0x1cdc136806b0025 0x4e30086f10d06 0x1a035ca1f058d)) (q (w 0xc0358263101e 0x6e6267808d03f6 0x6e410989eb03a5 0x2340fd826100d6) (w 0xaf40d3408d899e 0x1404682cf053e 0x2360fd853503f6 0xd9429483ff0691)))))) (q (q (q (q (q (w 0x14c40788cf020e 0x23400080eb00de 0x6401181f9003a 0xaf401a40198a6a) (w 0x6426382d1113a 0x1ac075853503f2 0x20541b34019811a 0x11142b784850a6e)) (q (w 0x54c3b784fb13d6 0x22a200ec74d00c2 0x743f289eb01c6 0x65c269826f0e72) (w 0x1a7400c851b0e9a 0x1ac04780d7011a 0x5c25e899e803b 0x131c11e829f000e))) (q (q (w 0x28c0d14017915e 0x1ac00281f9002e 0x69a011c8af0032 0x6403580050146) (w 0x90c00b4035915e 0x187a00bc023006a 0x137c44c40238a36 0x1d3427e88b90a4e)) (q (w 0x23c00c8341103a 0x149a00bc01700d6 0x3bc4b189ed13c6 0x4c32e84630116) (w 0x242c23684850b9e 0x1d2c127850b0006 0x18a009c0170efe 0x1ac009808f0032)))) (q (q (q (w 0x146c035808e8027 0x4540a240138026 0x118c060812304a2 0x187c367801d0cba) (w 0x6404f808f0a36 0x5e035807d002e 0x34c46188b900d1 0x203c00c82c709f6)) (q (w 0x3dc00980170576 0x4e0cb808d0d3a 0x4e00980190355 0x5e29d88dd0645) (w 0x215c27c80bf01b9 0x440c84019854a 0x4840398180803b 0x14e3f282c6806b))) (q (q (w 0x18e161851f0be1 0x1862037c22910b5 0x140c16340238046 0x22e3da82c680fb) (w 0x54429c84c10131 0x23623b8a11029e 0x28e000808108c9 0x150413e82770439)) (q (w 0x1f74458874e8183 0xd0c389814b0a22 0x1dc22f8739067e 0x1fe43a640d7820a) (w 0x25941b087130ebe 0x35c3c483ad0006 0x1c0403b837d0e72 0x35e14f82c68007))))) (q (q (q (q (w 0xb1a06ec2a1058d 0x13d416340e389fe 0x45627b82c6820f 0xb1a0a2c4fb058d) (w 0xf94163414f87c6 0x65e27782c682a3 0xb1a0d1c4fd058d 0x15c416341a7854e)) (q (w 0x6e642b82c68357 0xb1a0ddc877058d 0x227c16341bd9132 0x71632382c68387) (w 0xb1a0e3c67f058d 0xfe416341c98ff6 0x15602a82c6839f 0xb1a0e9c92d058d))) (q (q (w 0x27ac16341df8bb2 0x7a647182c683c3 0xb1a0f5c8db058d 0x224c16341ed92fa) (w 0x7d627c82c683e3 0xb1a0fcc545058d 0xb0416340c5818a 0x39607282c683f7)) (q (w 0xb1a069c0d3058d 0x8fc16341ef83de 0x12602482c683fb 0xb1a020c041058d) (w 0x21141634201853a 0x3f607e82c68407 0xb1a0b5c16b058d 0x9241634205912e)))) (q (q (q (w 0x12e02582c68413 0xb1a0e0c1c1058d 0x32c16340bb8176 0x55e0ab82c68197) (w 0xb1a034c069058d 0x264163417182e2 0x82e47f82c68133 0xb1a0c4c189058d)) (q (w 0x230416340198032 0x23604682c68437 0x88e13e82770015 0x7d615582bb03e9) (w 0x6fa114c2bb03e1 0x1ba43218447012e 0x1b5c3a2868f0e6a 0x6fe0f2836a812f))) (q (q (w 0x1aba0afc96d02bd 0x2742117c62b034a 0x18ac18e83331252 0x69432586a50be6) (w 0x62c0cc81b1035e 0x27420ccc6110d5e 0x6964978331062e 0x62c0d2842b0be5)) (q (w 0x64e0c986ae835f 0x1a940c981af0c95 0x27fc35241af840e 0x1abc0ce81b30c96) (w 0x19aa0d9c1af0c56 0xd601a8165019e 0x22f401a814712d9 0x5740b240358d66))))))))) (q (q (q (q (q (q (q (w 0x22f401a818d01ce 0x1e401c40358d66 0x1644b640e7831a 0x6060c080a9031b) (w 0x3d40c0807302b5 0xc401a869501ce 0x5fa01ac6b3117a 0xe601c80a9031a)) (q (w 0x30428889130d79 0x5fc4b68059014e 0x592053c07f0d66 0x1a54053815d02f6) (w 0xd4000807f0072 0x1acc45e80310be2 0x79c43886a4806b 0x6cc2f980350073))) (q (q (w 0x62c0cc81af0c56 0xe60c58038806b 0x1e407a80670cd5 0x19e0c280a500e6) (w 0x19e033896701e9 0x1640ac896d0201 0x19e03380a90302 0x19c039807902bd)) (q (w 0x27402f839480cf 0x9e013802f01ea 0x5fc060803712d9 0xe5201bc07f00be) (w 0x4bc35980c111ca 0xdc07a817b01e6 0x9c033800100fe 0x1acc01a818b0072)))) (q (q (q (w 0x1a940d2864a804f 0x9c31582070326 0x8bc30840278316 0x6c43574035804e) (w 0x9c30889ff0d4a 0x9c30887ff006a 0x9c0d985f2804f 0xae10f802a804f)) (q (w 0x149201ac31f1229 0x28c1d6403780ae 0x344e9804706be 0x2425784bd070e) (w 0xc422c85bd08ae 0xe645e812908b6 0xe427183cd0929 0x22f40c584c70252))) (q (q (w 0x116429281a90b7a 0x2e201cc05b019e 0x544ca80478a22 0x16c29288bd0062) (w 0x15e0c5845b0352 0x17e145805d0161 0x1234057803d09d1 0x15c02f800d0522)) (q (w 0x22f42de80310072 0x62c29281a900b6 0xe622c8009000a 0xe40088063004d) (w 0x62c22a818e8073 0xe601c803d8322 0x3e33e819d001d 0x15e01e831d01f1))))) (q (q (q (q (w 0x31a033c19f0165 0xc402f829113a6 0x19f202fc18b007a 0x58c02c81030036) (w 0x62c02f8975015e 0x16f4033805b0062 0x116c01c83490a4a 0x6e02b803d08b2)) (q (w 0x19c00d84250ee1 0x116402b805b0692 0x6e4da803d08b6 0x1cac116831d0cf1) (w 0x5e200dc03d0036 0x27d436e40318362 0x153a018c0230062 0x1eda01cc3af04de))) (q (q (w 0x12bc0f581450962 0x2240f9867c807b 0x203c40040578106 0x1dc107867c80b3) (w 0xe84025405f8a4a 0x1ce029875e80cf 0x1e603b87890759 0x14a429681970179)) (q (w 0x3c4009875e8107 0xb40c3409d817e 0x27605f809d01d6 0xfa41fa85290ebd) (w 0x200c0b340a5924a 0x2fc05240a78dc2 0x1e602c8078814b 0x46434e851b014d)))) (q (q (q (w 0x1e61be807908be 0x53c03c812d12bd 0x19c047801101aa 0x274052845f06fa) (w 0x1034207807280f3 0x1940ba856d0b76 0x276047834b07c2 0xd444b280830ebd)) (q (w 0xdf404e8945099e 0x1492041c059086a 0x4f41ae83630266 0x44041818b003a) (w 0x29a00ec05908be 0x4b434e851b0006 0xe8400e843f0076 0x23c1be845f0022))) (q (q (w 0x26d406a845f00ce 0xd4200ec0790042 0x8400e83e9067e 0x840688079017e) (w 0x38400ec0bf00f2 0x3e00785a48043 0x842318067011d 0x16450283e880f3)) (q (w 0x144404b87288107 0xedc03c83e100a6 0x51c01883f100ce 0x84074801108c6) (w 0x19e02c8789029e 0xf7c1f481350105 0x19e01080bf00ce 0x6144a183cf0191)))))) (q (q (q (q (q (w 0x20e02c8463026a 0xfa44c78343036d 0x19c26583a90106 0x840748011017e) (w 0x3bc05f802c80cf 0x19a016c0790042 0x19e010802d010a 0x249c1f483f50a51)) (q (w 0x50c0394079817e 0x1d7c03c837d075a 0xb40108067010a 0x860708021044e) (w 0x32016c0590691 0x164005400d80b2 0x1e02c80068017 0x233a033c0591201))) (q (q (w 0x16445e407380b2 0x21602c89448107 0x207204bc059104d 0x16441c409d80b2) (w 0x29e02c8a22814b 0x142054c05903d5 0x16410e405180b2 0x2e602c80fc8163)) (q (w 0x68205ec0590f11 0x16403440bf80b2 0x31e02c817680d3 0x262064c05902e1) (w 0x164060409980b2 0x33e02c82228183 0x28201ec0590079 0x146c3784059814e)))) (q (q (q (w 0x73c0e440a18dda 0x71c0d381d4814f 0x48c0a3867081cf 0x3be28d808e81d7) (w 0x782075c11d01d5 0x84c0f040f38f4a 0x3e60c5833501eb 0x2ce07b81b10165)) (q (w 0x24207bc0f90046 0x269402b80a300be 0x1504000804504c2 0x84c0858109016e) (w 0x6b40d5852d042a 0x11607b818b03c6 0xbc04080bd015d 0x62c232816d04fa))) (q (q (w 0x1fc079402f8002 0x108c000802f0a82 0x44202fc0f7008a 0x40c5805702fa) (w 0x252411581f480af 0x20b408d81f7024e 0x1fe0f2854104c2 0x22402b803303c1)) (q (w 0x17c09f816100fe 0x62c00089c3005e 0x3d407b80450846 0x40b080e0805f) (w 0xcc13f82008067 0x4407040338002 0x15e0e7816a808b 0x1fe029805f8576))))) (q (q (q (q (w 0x38400f8039013d 0x94242825d0d3a 0x12b424e82f703c2 0x15041fb884903da) (w 0x80402b8045005e 0xcc4ed807f00ce 0xda40f0401f80a6 0xcc029801f084e)) (q (w 0x1408e8092803f 0x16076811f0012 0xaec1b480a50971 0x78402987af0132) (w 0x15040a280cb0382 0xc2c18780b88013 0x36423640258092 0x544045402f8b72))) (q (q (w 0xe605d85428067 0x60a024c0a10199 0x1334110406788be 0x22600880ea8103) (w 0xaea048c0110311 0x84221409381f6 0xdf422f8135021e 0x180411b87488143)) (q (w 0xc0a581cb1006 0xe8436786e10c76 0x10c096810d0022 0x146c22f803b0d3a) (w 0x117c1d0804b011e 0x131c04e83b08007 0xdf422f80430006 0x5342aa4003829e)))) (q (q (q (w 0x37c3cc811305f6 0x6440e689b5011e 0x115c01dc69d011e 0x4142638085010e) (w 0x2841d0804b0022 0x21622f837d087e 0x27622f837d12bd 0x12c00880870075)) (q (w 0x864027403b8742 0x35c11d87af12ba 0x4406382d1138a 0x110c00e83a10096) (w 0x214050837d08be 0x7403b803a803b 0x76050845f013a 0x19c15d82050ebd))) (q (q (w 0x25c00e80030086 0xdf422f801d0006 0x173c2b981dc8007 0xc070401d88d6) (w 0x70c44889248007 0x85c26d403b9226 0xa0419a404b812a 0x1c005800e809f)) (q (w 0x2e106872c800f 0x8ca007c1570575 0x14c20c406781aa 0x1bc2944077881e) (w 0x4c012863280df 0x7c3868465044a 0x5bc3af80770e16 0x3c2012c08f0be2))))))) (q (q (q (q (q (q (w 0x5440aa81d100b2 0x1d7c0a2808b03f2 0x942f8808f032a 0x23c0ca879702de) (w 0xec3af40258be2 0x51445c80ca810b 0x7c04280b90ebe 0xda406440858ebe)) (q (w 0x70c46889db085e 0x21e3af80bf1226 0x12140de8131013d 0x1c040f088b9007a) (w 0x117c03b812b0e5a 0x70203bc75f028a 0x21c0658431001e 0x1d7c2a0814500ee))) (q (q (w 0x384012851b010a 0xe34061806e801f 0x3740f481d30576 0x21423089b4804b) (w 0x11405980e1001e 0x20c01a400f8046 0xfc0068006806b 0x62c4e18037031e)) (q (w 0x99c3154007801e 0x147c4b986af0d46 0x1f408a400d811e 0x8610d80d70042) (w 0x7c01bc0090171 0x34010875f00df 0xec037402188ca 0x1e84047406f8ebe)))) (q (q (q (w 0xd2037c06f00ef 0xdc0078913084a 0x86010806f003e 0x2b415d80e70179) (w 0x84023808e806b 0x124c1428092806f 0x108c0538527017a 0xec48980e3084a)) (q (w 0x7fa023c01f001e 0x174040802b006a 0x30405c826100f6 0x28c01b801f008e) (w 0x840c581910a4a 0x119400780010a82 0x13c0034021936a 0x1e00780010316))) (q (q (w 0xae010801100ed 0x3c18a803f0171 0x1c008800c806b 0x84015801f006a) (w 0x443ea800f0002 0x70429d40078042 0x382006c1fb00fa 0x142008c75f0076)) (q (w 0x7c00380110012 0x23402b40078ebe 0x9400f8053028a 0x1c00780010ebe) (w 0x1cc25a80a8800f 0x3c004c053084a 0x15cc2e3802e8023 0xefc12c806d0eca))))) (q (q (q (q (w 0x443af401f8aaa 0x1f640584011800e 0x150403a80cf11e2 0x102c1df85e68043) (w 0x8400f8601080e 0x23c28d87010b52 0xaec0f781f108be 0x1d7c2b480070022)) (q (w 0x11844da800f0002 0x38404780db000e 0x15a401080d0803f 0x3c00081f103de) (w 0x340624021800e 0x7c2928021028a 0x118400882bb0ebe 0x10dc101400d800e))) (q (q (w 0x20440ed81d70372 0x40ca813b130e 0x340708007001e 0x1e4508001808a) (w 0x150a006c0011399 0x43c0400f8002 0x7e02481728023 0x17a010c1690d85)) (q (w 0x54c22280530baa 0x1d7c0a2808f0f32 0xae008869c804b 0x19a012c02500c1) (w 0x3434e402f8f7e 0xb94137804a806b 0xd436986c302de 0x27a010c6cf0042)))) (q (q (q (w 0x14c34e840f0272 0x54c2228145001a 0x1d7c010808f0d1a 0x15c0294021804a) (w 0x1d7c010807e804b 0x3bc396402180c2 0x7a010c021006f 0x1cdc341863b101a)) (q (w 0x7e222845702de 0x200c406802f0039 0xef4222845712e2 0xbe07786ce803b) (w 0xe644ed82010155 0x14c1d58069073e 0x3400e85370576 0x18040088145037e))) (q (q (w 0xef4204806500da 0xbc047809f0a36 0x1d7c010801102de 0x82424481e0801b) (w 0x401e801f03fa 0x146c20483bd013e 0x1a74047802f00e2 0x36010875f001a)) (q (w 0xdc00680ef0e01 0x460d188a2801b 0x229200ec0011081 0x4072401f8002) (w 0xbe00081468043 0x27ea01dc00101fd 0x408e403d8002 0x11e00081b4807f)))))) (q (q (q (q (q (w 0x222024c0011231 0x4002404b8002 0x60008038800b 0xb2002c24f0009) (w 0x1cc008852d0912 0x7b404d8210805b 0x18da01cc56105ee 0xbe0a0867d005e)) (q (w 0xca027c04504d5 0x24940294033834e 0x76c0ec810680a3 0x51400980030066) (w 0x1d7c07082bb004a 0x340274003803e 0x364da80e10006 0x3a409588b900d1))) (q (q (w 0x5140df82bb0052 0x1d7c070800d006a 0xe4001868c8027 0x4c047875f009e) (w 0x2a009c037013e 0x4c00a80450a36 0x7402180d08017 0xba00ac03d0092)) (q (w 0x52401f804b0362 0xec00a80230062 0x48401040158316 0x5409f8141008e) (w 0x18c013818b008a 0xac005c0130016 0xcf400d82088027 0x3402d802d0022)))) (q (q (q (w 0x3600580450ebe 0x7c422b80d300d1 0x262008c125008e 0x2674008809108a6) (w 0x3400580e113c2 0x14410240118ebe 0x1d7c00880070576 0xc00980050016)) (q (w 0x5aa001c0e1001a 0x3c00b899d038a 0x1c1148045028a 0xc070800b0ebe) (w 0x1609b80038022 0xa003c1950005 0x154001400b8376 0x3e0ef8002801b))) (q (q (w 0xa008c1d10005 0x45c0014013816a 0x5e4308002802b 0xa00dc20b0005) (w 0x10400140198032 0x7e4188002803b 0xa010c06b0005 0x4001402380b2)) (q (w 0xaec006875e8003 0x3628785cc8007 0x42012c2bb0031 0x74000802301e2) (w 0x76070800301c2 0x1c00f819b0021 0x14cc15d800e8023 0x5c005804d002a))))) (q (q (w 0x740028011003e 0xb42002c0e1000e 0x7400980190d0e 0x9400280e1000e) (w 0x16004800501c2 0x8400640098ec2 0x14004801b0002 0xb4403c808a8003)) (q (w 0x384000875f000e 0x400180e08003 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h92 h95 h97 h107 h112 h115 h125 h126 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2559809 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z970,(R u59 Z2173 59),(R Z3912 u115 115)⟩,⟨Z336,Z1216,(R u59 Z2603 59),Z4004⟩,⟨(R Z612 u92 92),(R Z1525 u62 62),(R u126 Z2997 126),(R Z4108 u115 115)⟩,⟨Z772,Z1898,Z3538,Z772⟩⟩,⟨⟨(R u65 Z129 65),Z1053,Z2247,Z3936⟩,⟨Z377,Z1268,Z2739,Z4032⟩,⟨Z646,(R u126 Z1546 126),Z3071,(R Z4127 u115 115)⟩,⟨Z788,Z1958,Z3618,Z788⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1107 82),(R Z2327 u125 125),Z3958⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),(R u126 Z2799 126),Z4051⟩,⟨Z667,(R u98 Z1737 98),(R u127 Z3260 127),Z4147⟩,⟨Z814,Z2021,Z3735,Z814⟩⟩,⟨⟨(R Z296 u66 66),(R Z1180 u95 95),(R u127 Z2424 127),Z3977⟩,⟨Z531,Z1418,Z2898,(R Z4073 u115 115)⟩,⟨Z713,(R u98 Z1828 98),Z3417,Z713⟩,⟨(R u82 Z901 82),Z2064,Z3866,(R u82 Z901 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z984 18),(R u59 Z2186 59),Z3916⟩,⟨Z343,Z1223,Z2690,Z4010⟩,⟨(R Z616 u92 92),(R u126 Z1530 126),Z3007,Z4112⟩,⟨(R Z776 u95 95),(R u34 Z1910 34),Z3582,(R Z776 u95 95)⟩⟩,⟨⟨Z173,Z1064,Z2276,Z3942⟩,⟨Z401,Z1280,(R Z2750 u125 125),Z4038⟩,⟨Z651,(R (R Z1630 u31 31) u64 64),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4131⟩,⟨Z792,Z1987,Z3633,Z792⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1119 82),Z2342,Z3963⟩,⟨Z460,(R u59 Z1351 59),(R u127 Z2841 127),(R Z4056 u112 112)⟩,⟨Z671,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3325,(R Z4153 u115 115)⟩,⟨(R Z825 u112 112),Z2040,Z3761,(R Z825 u112 112)⟩⟩,⟨⟨Z307,Z1185,(R (R Z2458 u47 47) u64 64),Z3983⟩,⟨Z544,(R (R Z1471 u31 31) u61 61),(R Z2910 u128 128),Z4077⟩,⟨Z721,(R u98 Z1839 98),Z3460,Z721⟩,⟨(R u82 Z910 82),(R (R Z2112 u97 97) u107 107),Z3895,(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1008 82),Z2224,Z3923⟩,⟨Z348,Z1227,(R Z2694 u115 115),Z4014⟩,⟨Z620,(R u126 Z1535 126),(R u63 (R u59 Z3024 59) 63),(R Z4117 u107 107)⟩,⟨Z780,(R u98 Z1932 98),Z3594,Z780⟩⟩,⟨⟨Z185,Z1071,Z2304,Z3949⟩,⟨Z405,Z1288,Z2782,Z4042⟩,⟨Z656,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u126 Z3221 126),(R Z4137 u112 112)⟩,⟨Z796,Z2008,Z3665,Z796⟩⟩,⟨⟨Z247,(R Z1150 u31 31),Z2362,Z3969⟩,⟨Z497,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2855 u115 115),Z4060⟩,⟨Z692,(R (R (R Z1796 u97 97) u107 107) u115 115),Z3337,Z4158⟩,⟨Z830,Z2047,Z3823,Z830⟩⟩,⟨⟨Z320,Z1192,(R (R Z2538 u97 97) u115 115),Z3988⟩,⟨(R Z560 u107 107),(R (R Z1496 u95 95) u125 125),Z2958,(R Z4091 u115 115)⟩,⟨(R (R Z747 u31 31) u47 47),Z1852,Z3465,(R (R Z747 u31 31) u47 47)⟩,⟨Z917,(R u98 Z2145 98),Z3900,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1023,Z2233,(R Z3929 u107 107)⟩,⟨Z352,Z1235,Z2727,(R Z4023 u107 107)⟩,⟨Z631,Z1540,(R u63 (R u59 Z3031 59) 63),(R Z4121 u107 107)⟩,⟨Z784,(R u98 Z1943 98),Z3603,Z784⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1082 18),Z2317,Z3954⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),Z2789,Z4046⟩,⟨Z663,(R u34 (R u1 Z1666 1) 34),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z4142 u115 115)⟩,⟨Z806,Z2013,Z3688,Z806⟩⟩,⟨⟨Z275,(R (R Z1155 u31 31) u55 55),(R u126 Z2374 126),Z3973⟩,⟨Z524,Z1399,(R (R Z2883 u55 55) u64 64),Z4067⟩,⟨Z702,(R u34 Z1810 34),Z3378,Z4163⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2059 u112 112),Z3831,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z331,Z1212,(R u98 (R u82 Z2583 82) 98),(R Z3996 u107 107)⟩,⟨Z596,Z1501,(R (R Z2964 u123 123) u125 125),Z4104⟩,⟨Z757,Z1886,Z3493,Z757⟩,⟨Z951,(R u98 Z2157 98),Z3906,Z951⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z972 18),(R u59 Z2178 59),Z3913⟩,⟨Z340,Z1217,(R u59 Z2614 59),(R Z4005 u115 115)⟩,⟨Z613,Z1527,(R u126 Z2998 126),Z4109⟩,⟨(R Z773 u95 95),(R Z1900 u97 97),Z3540,(R Z773 u95 95)⟩⟩,⟨⟨(R u65 Z130 65),Z1057,Z2265,Z3937⟩,⟨Z378,Z1273,Z2745,Z4034⟩,⟨Z647,Z1547,Z3111,Z4128⟩,⟨Z789,(R (R Z1982 u47 47) u55 55),Z3619,Z789⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1109 82),(R Z2328 u125 125),Z3959⟩,⟨(R u65 Z450 65),Z1341,Z2802,Z4053⟩,⟨Z668,(R u98 Z1739 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4148⟩,⟨Z815,Z2026,Z3745,Z815⟩⟩,⟨⟨(R Z298 u66 66),(R Z1181 u95 95),(R u127 Z2428 127),Z3978⟩,⟨Z539,Z1447,(R Z2906 u128 128),Z4074⟩,⟨Z715,(R u98 Z1829 98),Z3452,Z715⟩,⟨(R u82 Z906 82),Z2096,Z3868,(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z997 82),(R u59 Z2190 59),Z3918⟩,⟨Z344,Z1224,Z2691,Z4011⟩,⟨(R Z617 u92 92),Z1532,Z3015,(R Z4114 u107 107)⟩,⟨Z777,(R u34 Z1912 34),Z3586,Z777⟩⟩,⟨⟨Z175,Z1065,(R (R Z2299 u47 47) u61 61),Z3944⟩,⟨Z402,Z1282,(R Z2752 u125 125),(R Z4039 u107 107)⟩,⟨Z652,(R (R Z1631 u31 31) u64 64),(R (R Z3121 u92 92) u123 123),(R Z4134 u112 112)⟩,⟨Z793,Z2005,Z3635,Z793⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1120 82),Z2344,Z3964⟩,⟨Z471,Z1381,(R u127 Z2846 127),Z4057⟩,⟨Z679,Z1746,Z3327,(R Z4154 u115 115)⟩,⟨(R Z826 u112 112),Z2041,Z3762,(R Z826 u112 112)⟩⟩,⟨⟨Z308,Z1187,(R (R Z2459 u47 47) u64 64),Z3984⟩,⟨Z546,Z1478,(R Z2911 u128 128),Z4079⟩,⟨Z722,(R u98 Z1840 98),Z3462,Z722⟩,⟨(R u82 Z912 82),(R (R Z2114 u97 97) u107 107),Z3896,(R u82 Z912 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1009 82),Z2228,Z3924⟩,⟨Z349,Z1228,(R Z2696 u115 115),Z4017⟩,⟨Z621,(R u126 Z1536 126),(R u63 (R u59 Z3025 59) 63),(R (R Z4118 u107 107) u115 115)⟩,⟨Z781,(R u98 Z1936 98),Z3595,Z781⟩⟩,⟨⟨(R Z190 u66 66),Z1072,Z2306,(R Z3950 u107 107)⟩,⟨(R u1 Z415 1),(R u18 Z1290 18),Z2783,Z4043⟩,⟨Z658,(R (R Z1656 u95 95) u128 128),(R u126 Z3222 126),(R Z4138 u112 112)⟩,⟨Z797,Z2009,Z3680,Z797⟩⟩,⟨⟨Z249,(R (R Z1151 u31 31) u55 55),(R u126 Z2363 126),(R Z3970 u107 107)⟩,⟨(R Z510 u66 66),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2859,Z4061⟩,⟨Z694,(R (R (R Z1798 u97 97) u107 107) u115 115),Z3339,Z4159⟩,⟨(R u18 (R u1 Z833 1) 18),Z2053,Z3826,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z328,Z1202,(R u34 (R u18 Z2557 18) 34),Z3993⟩,⟨Z565,(R (R Z1497 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4097⟩,⟨(R (R Z748 u31 31) u47 47),Z1866,Z3467,(R (R Z748 u31 31) u47 47)⟩,⟨Z935,(R u98 Z2148 98),Z3901,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1038,Z2235,(R Z3931 u112 112)⟩,⟨Z353,Z1262,Z2732,(R Z4025 u112 112)⟩,⟨Z633,(R u126 Z1541 126),(R u63 (R u59 Z3035 59) 63),(R Z4122 u107 107)⟩,⟨Z785,(R u98 Z1944 98),Z3613,Z785⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1088 18),(R Z2323 u125 125),(R Z3955 u115 115)⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),(R u126 Z2793 126),Z4047⟩,⟨Z664,(R u34 (R Z1729 u2 2) 34),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4144⟩,⟨Z808,Z2016,Z3719,Z808⟩⟩,⟨⟨Z282,Z1156,(R u126 Z2375 126),Z3974⟩,⟨Z525,Z1401,(R (R Z2884 u55 55) u64 64),(R Z4068 u107 107)⟩,⟨Z703,(R u34 Z1814 34),Z3395,Z4165⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2061 u112 112),Z3832,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z332,Z1213,(R u98 (R u82 Z2586 82) 98),Z3997⟩,⟨Z598,Z1503,(R u126 Z2992 126),(R Z4105 u112 112)⟩,⟨Z763,Z1892,Z3495,Z763⟩,⟨Z960,(R u98 Z2158 98),(R Z3907 u107 107),Z960⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z973 18),Z2179,Z3914⟩,⟨Z341,Z1218,Z2647,(R Z4006 u115 115)⟩,⟨(R Z614 u92 92),Z1528,(R u126 Z3003 126),Z4110⟩,⟨(R Z774 u95 95),(R Z1901 u97 97),Z3542,(R Z774 u95 95)⟩⟩,⟨⟨(R Z165 u2 2),Z1058,Z2269,Z3938⟩,⟨Z383,Z1274,(R Z2747 u125 125),Z4035⟩,⟨Z648,Z1606,(R (R Z3118 u123 123) u128 128),Z4129⟩,⟨Z790,(R (R Z1983 u47 47) u55 55),Z3620,Z790⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1113 82),Z2329,Z3961⟩,⟨(R u65 Z452 65),Z1349,(R u127 Z2834 127),(R Z4054 u107 107)⟩,⟨Z669,(R u98 Z1740 98),Z3317,Z4149⟩,⟨Z817,Z2029,Z3756,Z817⟩⟩,⟨⟨Z300,Z1182,(R (R Z2430 u107 107) u112 112),Z3979⟩,⟨Z541,(R (R Z1469 u31 31) u61 61),(R Z2907 u128 128),Z4075⟩,⟨Z719,(R u98 Z1836 98),Z3456,Z719⟩,⟨(R u82 Z907 82),Z2109,Z3875,(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z999 82),(R Z2192 u47 47),Z3919⟩,⟨Z345,Z1225,Z2692,Z4012⟩,⟨Z618,(R u126 Z1533 126),(R u63 (R u59 Z3019 59) 63),(R (R Z4115 u107 107) u112 112)⟩,⟨Z778,(R u34 Z1918 34),Z3589,Z778⟩⟩,⟨⟨Z177,Z1069,(R (R Z2300 u47 47) u61 61),Z3945⟩,⟨Z403,Z1285,Z2753,Z4040⟩,⟨Z653,Z1646,(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R Z4135 u112 112) u115 115)⟩,⟨Z794,Z2006,Z3639,Z794⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1121 82),(R Z2354 u62 62),Z3965⟩,⟨(R Z483 u2 2),(R (R Z1388 u92 92) u95 95),(R u127 Z2847 127),Z4058⟩,⟨Z680,Z1763,Z3328,(R Z4155 u115 115)⟩,⟨(R Z827 u112 112),Z2043,Z3763,(R Z827 u112 112)⟩⟩,⟨⟨Z309,Z1190,(R (R Z2460 u47 47) u64 64),Z3985⟩,⟨Z550,Z1479,Z2946,(R Z4081 u107 107)⟩,⟨Z723,(R u98 Z1841 98),Z3463,Z723⟩,⟨(R u82 Z914 82),(R u34 Z2128 34),Z3897,(R u82 Z914 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1012 82),Z2229,Z3925⟩,⟨Z350,Z1230,(R Z2697 u115 115),Z4019⟩,⟨Z622,Z1538,(R u63 (R u59 Z3029 59) 63),(R Z4119 u107 107)⟩,⟨Z782,(R u98 Z1937 98),Z3596,Z782⟩⟩,⟨⟨Z194,Z1074,Z2309,Z3951⟩,⟨(R u1 Z417 1),(R u18 Z1299 18),(R u126 Z2787 126),(R Z4044 u115 115)⟩,⟨Z659,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u126 Z3223 126),(R Z4139 u112 112)⟩,⟨Z804,Z2010,Z3684,Z804⟩⟩,⟨⟨Z261,(R (R Z1153 u31 31) u55 55),Z2364,Z3971⟩,⟨Z512,(R (R Z1393 u95 95) u123 123),(R (R Z2880 u55 55) u64 64),Z4062⟩,⟨Z695,Z1799,Z3341,Z4160⟩,⟨(R u82 (R u65 Z859 65) 82),Z2056,Z3829,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z329,Z1210,(R u34 (R u18 Z2560 18) 34),Z3994⟩,⟨Z581,(R (R Z1499 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z4099⟩,⟨(R (R Z749 u31 31) u47 47),Z1877,Z3488,(R (R Z749 u31 31) u47 47)⟩,⟨Z948,(R u98 Z2151 98),Z3902,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1051,Z2240,Z3933⟩,⟨Z356,Z1264,Z2733,(R Z4028 u115 115)⟩,⟨Z634,(R u126 Z1542 126),(R u63 (R u59 Z3036 59) 63),(R Z4124 u112 112)⟩,⟨Z786,(R u98 Z1948 98),Z3614,Z786⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1093 18),(R Z2325 u125 125),Z3956⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R u126 Z2794 126),Z4048⟩,⟨Z665,(R u98 Z1735 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4145⟩,⟨Z809,Z2019,Z3726,Z809⟩⟩,⟨⟨Z287,(R Z1177 u95 95),(R Z2377 u112 112),(R Z3975 u115 115)⟩,⟨Z529,Z1407,Z2886,(R Z4070 u112 112)⟩,⟨Z704,(R u98 Z1826 98),Z3397,Z704⟩,⟨(R u18 Z890 18),(R Z2062 u112 112),Z3854,(R u18 Z890 18)⟩⟩,⟨⟨Z333,Z1214,(R u98 (R u82 Z2587 82) 98),(R Z4000 u112 112)⟩,⟨Z604,Z1512,Z2994,Z4106⟩,⟨Z768,Z1893,Z3496,Z768⟩,⟨(R Z966 u115 115),(R u98 Z2160 98),Z3908,(R Z966 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z981 18),(R u59 Z2180 59),Z3915⟩,⟨Z342,Z1222,Z2652,Z4008⟩,⟨(R Z615 u92 92),Z1529,(R u126 Z3004 126),Z4111⟩,⟨(R Z775 u95 95),(R Z1903 u97 97),Z3543,(R Z775 u95 95)⟩⟩,⟨⟨Z172,Z1063,(R (R Z2271 u107 107) u112 112),Z3940⟩,⟨Z400,Z1277,(R Z2748 u125 125),Z4036⟩,⟨Z650,(R (R Z1629 u31 31) u64 64),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4130⟩,⟨Z791,(R (R Z1984 u47 47) u55 55),Z3632,Z791⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1115 82),Z2333,Z3962⟩,⟨Z455,(R u59 Z1350 59),(R u127 Z2840 127),Z4055⟩,⟨Z670,(R u98 Z1742 98),Z3319,Z4150⟩,⟨Z820,Z2031,Z3758,Z820⟩⟩,⟨⟨Z303,Z1184,Z2446,Z3982⟩,⟨Z543,(R (R Z1470 u31 31) u61 61),(R Z2909 u128 128),Z4076⟩,⟨Z720,(R u98 Z1837 98),Z3458,Z720⟩,⟨(R u82 Z909 82),(R (R Z2111 u97 97) u107 107),Z3881,(R u82 Z909 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1000 82),Z2223,Z3921⟩,⟨Z346,Z1226,Z2693,Z4013⟩,⟨Z619,Z1534,(R u63 (R u59 Z3023 59) 63),(R Z4116 u107 107)⟩,⟨Z779,(R u34 Z1923 34),Z3591,Z779⟩⟩,⟨⟨Z184,Z1070,Z2303,Z3946⟩,⟨Z404,Z1286,(R u126 Z2781 126),(R Z4041 u112 112)⟩,⟨Z654,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z3123 u92 92) u128 128),(R Z4136 u112 112)⟩,⟨Z795,Z2007,Z3641,Z795⟩⟩,⟨⟨Z244,Z1129,(R u126 Z2361 126),Z3966⟩,⟨Z486,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u127 Z2852 127),(R Z4059 u115 115)⟩,⟨Z681,Z1765,Z3335,(R Z4156 u115 115)⟩,⟨(R Z829 u112 112),Z2044,Z3764,(R Z829 u112 112)⟩⟩,⟨⟨Z310,Z1191,(R (R Z2537 u97 97) u115 115),Z3986⟩,⟨Z555,(R (R Z1495 u95 95) u125 125),Z2948,Z4083⟩,⟨Z724,Z1850,Z3464,Z724⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2132 34),Z3899,(R u82 (R Z916 u66 66) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1021 u92 92),Z2230,Z3928⟩,⟨Z351,Z1231,Z2700,Z4022⟩,⟨Z628,(R u126 Z1539 126),(R u63 (R u59 Z3030 59) 63),(R Z4120 u107 107)⟩,⟨Z783,(R u98 Z1942 98),Z3602,Z783⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1081 18),Z2315,(R Z3952 u112 112)⟩,⟨(R u65 Z434 65),(R u18 Z1302 18),(R u126 Z2788 126),Z4045⟩,⟨Z660,(R u34 (R u1 Z1663 1) 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4141 u115 115)⟩,⟨Z805,Z2011,Z3686,Z805⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1154 u31 31) u55 55),(R u126 Z2365 126),(R Z3972 u112 112)⟩,⟨Z519,Z1395,(R (R Z2881 u55 55) u64 64),Z4063⟩,⟨Z701,(R u34 Z1801 34),Z3352,Z4162⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2058 u112 112),Z3830,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z330,Z1211,(R u98 (R u82 Z2577 82) 98),(R Z3995 u107 107)⟩,⟨Z595,Z1500,(R (R Z2961 u123 123) u125 125),(R Z4103 u107 107)⟩,⟨Z754,Z1881,Z3489,Z754⟩,⟨Z949,(R u98 Z2154 98),Z3903,Z949⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1052,Z2242,(R Z3934 u115 115)⟩,⟨Z374,Z1265,Z2736,Z4030⟩,⟨Z645,(R u126 Z1545 126),(R u63 (R u59 Z3037 59) 63),Z4125⟩,⟨Z787,(R u98 Z1950 98),Z3617,Z787⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1103 82),(R Z2326 u125 125),Z3957⟩,⟨(R u65 Z447 65),(R u82 Z1331 82),Z2795,Z4050⟩,⟨Z666,(R u98 Z1736 98),(R u126 (R Z3228 u125 125) 126),Z4146⟩,⟨Z811,Z2020,Z3733,Z811⟩⟩,⟨⟨Z288,(R Z1179 u95 95),(R u127 Z2422 127),Z3976⟩,⟨Z530,Z1412,Z2897,Z4072⟩,⟨Z706,(R u98 Z1827 98),Z3399,Z706⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2063 u112 112),Z3861,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z334,Z1215,(R u59 Z2602 59),Z4003⟩,⟨Z609,Z1514,Z2995,Z4107⟩,⟨(R Z771 u95 95),Z1894,Z3536,(R Z771 u95 95)⟩,⟨(R Z967 u115 115),(R u98 Z2163 98),(R Z3909 u112 112),(R Z967 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
