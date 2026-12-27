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
private def s2568194 : Store4 := (node (node (node (node (node (lf 1138823) (lf 16443482325) (lf 1138823) (lf 1138823)) (node (lf 120409073868939) (lf 8855504637150434525356) (lf 120409073868939) (lf 120409073868939)) (node (lf 1360113478899384334) (lf 3359055) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 106115557187741) (lf 12214517814) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 43432789811215) (lf 121510733439179) (lf 43432789811215) (lf 43432789811215)) (node (lf 35736342749201) (lf 134156727894226) (lf 35736342749201) (lf 35736342749201)) (node (lf 133603213615283) (lf 3383707) (lf 133603213615283) (lf 133603213615283)) (node (lf 1679561) (lf 12885688384) (lf 1679561) (lf 1679561))) (node (node (lf 14161207443) (lf 14967070879) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 843863) (lf 1466531) (lf 1466531)) (node (lf 100617260679318) (lf 136349643374616) (lf 100617260679318) (lf 100617260679318)) (node (lf 981897982156300426) (lf 16643981398) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 32437673631771) (lf 136905372803273) (lf 32437673631771) (lf 32437673631771)) (node (lf 129204361732267) (lf 3482023) (lf 129204361732267) (lf 129204361732267)) (node (lf 864791196094234776) (lf 10604036126) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 132505178595533) (lf 16643981414) (lf 132505178595533) (lf 132505178595533)))) (node (node (node (lf 1335435) (lf 5839151127) (lf 1335435) (lf 1335435)) (node (lf 1288047087694594070) (lf 16040943823) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 1071952929991475342) (lf 3391835) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12685107373) (lf 133053121708086) (lf 12685107373) (lf 12685107373))) (node (node (lf 113809185431691) (lf 999920078253867210) (lf 113809185431691) (lf 113809185431691)) (node (lf 53328528777241) (lf 16712114419) (lf 53328528777241) (lf 53328528777241)) (node (lf 133603213598867) (lf 100065222246416) (lf 133603213598867) (lf 133603213598867)) (node (lf 1876181) (lf 136352327729216) (lf 1876181) (lf 1876181))) (node (node (lf 1237015) (lf 1585320401323032608) (lf 1237015) (lf 1237015)) (node (lf 1482915) (lf 16712016089) (lf 1482915) (lf 1482915)) (node (lf 12953510057) (lf 105563585773596) (lf 12953510057) (lf 12953510057)) (node (lf 15906611405) (lf 136354072559706) (lf 15906611405) (lf 15906611405))) (node (node (lf 87421711769747) (lf 131407546245323) (lf 87421711769747) (lf 87421711769747)) (node (lf 8633859947400709554314) (lf 3408159) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1414163272303001626) (lf 12483584058) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 132505178595473))) (node (node (node (lf 10403045515) (lf 53332287348761) (lf 10403045515) (lf 10403045515)) (node (lf 999887088878043278) (lf 1657386792259289136) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 62125695688721) (lf 3514795) (lf 62125695688721) (lf 62125695688721)) (node (lf 12953559197) (lf 12482953274) (lf 12953559197) (lf 12953559197))) (node (node (lf 113811198697611) (lf 53332555816989) (lf 113811198697611) (lf 113811198697611)) (node (lf 53328528744465) (lf 16712114389) (lf 53328528744465) (lf 53328528744465)) (node (lf 12685058227) (lf 9664512016) (lf 12685058227) (lf 12685058227)) (node (lf 14564270279) (lf 136353267253326) (lf 14564270279) (lf 14564270279))) (node (node (lf 100615985504407) (lf 1876195) (lf 100615985504407) (lf 100615985504407)) (node (lf 1026919682631073954) (lf 15906611389) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 16711606441) (lf 10469818396) (lf 16711606441) (lf 16711606441)) (node (lf 131405666967755) (lf 16643981408) (lf 131405666967755) (lf 131405666967755))) (node (node (lf 102814874558611) (lf 1071986469458690218) (lf 102814874558611) (lf 102814874558611)) (node (lf 15906218155) (lf 3359023) (lf 15906218155) (lf 15906218155)) (node (lf 103366643826858) (lf 1335392) (lf 103366643826858) (lf 103366643826858)) (lf 1728595))) (node (node (node (lf 13624500363) (lf 1558296054712647706) (lf 13624500363) (lf 13624500363)) (node (lf 35736342749213) (lf 1085498367919390896) (lf 35736342749213) (lf 35736342749213)) (node (lf 132503030800529) (lf 3482023) (lf 132503030800529) (lf 132503030800529)) (node (lf 175926223011872) (lf 131953878499386) (lf 175926223011872) (lf 175926223011872))) (node (node (lf 7674638247921714299016) (lf 14832803997) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 88521357598865) (lf 991287) (lf 88521357598865) (lf 88521357598865)) (node (lf 16443220149) (lf 10201251864) (lf 16443220149) (lf 16443220149)) (node (lf 15638143177) (lf 835670) (lf 15638143177) (lf 15638143177))) (node (node (lf 711652314142883974) (lf 7047274567) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450153) (lf 15839494332) (lf 1450153) (lf 1450153)) (node (lf 16711590041) (lf 105563719991326) (lf 16711590041) (lf 16711590041)) (node (lf 8781650092566125297806) (lf 16644874360) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 102815008776339) (lf 1941613) (lf 102815008776339) (lf 102815008776339)) (node (lf 15906349229) (lf 3375425) (lf 15906349229) (lf 15906349229)) (node (lf 1548349) (lf 16241680498) (lf 1548349) (lf 1548349)) (lf 14564368595)))) (node (node (node (node (lf 1204359) (lf 5973401683) (lf 1204359) (lf 1204359)) (node (lf 8043492070650799079562) (lf 16175194347) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1071953480082866342) (lf 3457359) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12953559227) (lf 12214599734) (lf 12953559227) (lf 12953559227))) (node (node (lf 43433863553039) (lf 121510733439131) (lf 43433863553039) (lf 43433863553039)) (node (lf 53328528793617) (lf 134156727894194) (lf 53328528793617) (lf 53328528793617)) (node (lf 102816619585683) (lf 83572547584016) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745097) (lf 15369502784) (lf 1745097) (lf 1745097))) (node (node (lf 12013756563) (lf 14966972575) (lf 12013756563) (lf 12013756563)) (node (lf 1859747) (lf 843831) (lf 1859747) (lf 1859747)) (node (lf 12953510069) (lf 86871887822876) (lf 12953510069) (lf 12953510069)) (node (lf 14832738507) (lf 14630518874) (lf 14832738507) (lf 14832738507))) (node (node (lf 50029859676187) (lf 136905372803241) (lf 50029859676187) (lf 50029859676187)) (node (lf 129205167038635) (lf 3514795) (lf 129205167038635) (lf 129205167038635)) (node (lf 1116992775226982552) (lf 131951999451166) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 114912858316945) (lf 136355548954736) (lf 114912858316945) (lf 114912858316945)))) (node (node (node (lf 1335443) (lf 5839052823) (lf 1335443) (lf 1335443)) (node (lf 1288047087694594062) (lf 16040943791) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 1450033) (lf 3375457) (lf 1450033) (lf 1450033)) (node (lf 12685107357) (lf 136351656640566) (lf 12685107357) (lf 12685107357))) (node (node (lf 87420906365063) (lf 999920078253801626) (lf 87420906365063) (lf 87420906365063)) (node (lf 35736342732817) (lf 136905641320661) (lf 35736342732817) (lf 35736342732817)) (node (lf 6863008549520194945170) (lf 105562780467216) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 125358554317000) (lf 13825130574) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 47830836387863) (lf 1585320401054597152) (lf 47830836387863) (lf 47830836387863)) (node (lf 1417385) (lf 136905574121688) (lf 1417385) (lf 1417385)) (node (lf 12953510041) (lf 10469687324) (lf 12953510041) (lf 12953510041)) (node (lf 15906480269) (lf 1876064) (lf 15906480269) (lf 15906480269))) (node (node (lf 87421711769739) (lf 131407546245291) (lf 87421711769739) (lf 87421711769739)) (node (lf 8633913990596238000266) (lf 3473695) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1414163272302936090) (lf 12886237248) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 132505178579089))) (node (node (node (lf 13624270987) (lf 66526426882073) (lf 13624270987) (lf 13624270987)) (node (lf 999887088878010510) (lf 132507057856721) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 106114751766673) (lf 3539297) (lf 106114751766673) (lf 106114751766673)) (node (lf 12685058205) (lf 12483035194) (lf 12685058205) (lf 12685058205))) (node (node (lf 113810124955783) (lf 14832853205) (lf 113810124955783) (lf 113810124955783)) (node (lf 53330676293657) (lf 16712114357) (lf 53330676293657) (lf 53330676293657)) (node (lf 16443154611) (lf 86871619387416) (lf 16443154611) (lf 16443154611)) (node (lf 15638012103) (lf 14630469718) (lf 15638012103) (lf 15638012103))) (node (node (lf 100615582834823) (lf 1908965) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617059360903) (lf 16376496348) (lf 100617059360903) (lf 100617059360903)) (node (lf 16711606425) (lf 136349911810076) (lf 16711606425) (lf 16711606425)) (node (lf 122609439694991) (lf 1876070) (lf 122609439694991) (lf 122609439694991))) (node (node (lf 102814874558603) (lf 1071986469458493610) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685025453) (lf 3506479) (lf 12685025453) (lf 12685025453)) (node (lf 103366643826842) (lf 1876131) (lf 103366643826842) (lf 103366643826842)) (lf 133605361361107))) (node (node (node (lf 7453250302387237781643) (lf 122610379350227) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 53328528793629) (lf 1085498367650955440) (lf 53328528793629) (lf 53328528793629)) (node (lf 8855301943827497320616) (lf 3506545) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1441187618913386528) (lf 136351925076026) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 7674638256168252850312) (lf 14832738461) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 864779649611399312) (lf 942183) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1499191) (lf 10201333784) (lf 1499191) (lf 1499191)) (node (lf 129207314800843) (lf 15704342614) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 10805780631) (lf 7047274535) (lf 10805780631) (lf 10805780631)) (node (lf 1908905) (lf 134156258083004) (lf 1908905) (lf 1908905)) (node (lf 12953395353) (lf 113260301500446) (lf 12953395353) (lf 12953395353)) (node (lf 8781650092016033906830) (lf 15704342630) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 102815008776331) (lf 16175177963) (lf 102815008776331) (lf 102815008776331)) (node (lf 15906218125) (lf 3473729) (lf 15906218125) (lf 15906218125)) (node (lf 35738222026781) (lf 11677646894) (lf 35738222026781) (lf 35738222026781)) (lf 14832804051)))) (node (node (node (node (lf 1335431) (lf 5973401671) (lf 1335431) (lf 1335431)) (node (lf 1286173) (lf 16175194319) (lf 1286173) (lf 1286173)) (node (lf 1071953480082866318) (lf 3490127) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12685107381) (lf 15369420854) (lf 12685107381) (lf 12685107381))) (node (node (lf 43433863667727) (lf 122610245066955) (lf 43433863667727) (lf 43433863667727)) (node (lf 53330676293663) (lf 134156727763122) (lf 53330676293663) (lf 53330676293663)) (node (lf 133603213631667) (lf 86871082516496) (lf 133603213631667) (lf 133603213631667)) (node (lf 1876169) (lf 12885737536) (lf 1876169) (lf 1876169))) (node (node (lf 14161240211) (lf 122610177917086) (lf 14161240211) (lf 14161240211)) (node (lf 1384611) (lf 712759) (lf 1384611) (lf 1384611)) (node (lf 12282405017) (lf 10940022812) (lf 12282405017) (lf 12282405017)) (node (lf 14832771277) (lf 14630568026) (lf 14832771277) (lf 14832771277))) (node (node (lf 50031738724379) (lf 1080992018976014504) (lf 50031738724379) (lf 50031738724379)) (node (lf 129204361715851) (lf 3547567) (lf 129204361715851) (lf 129204361715851)) (node (lf 1116998272785121432) (lf 136350046027806) (lf 1116998272785121432) (lf 1116998272785121432)) (lf 132505178595529))) (node (node (node (lf 89070240874630) (lf 1777753) (lf 89070240874630) (lf 89070240874630)) (node (lf 1288047087694561294) (lf 16040714415) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 35737416622097) (lf 3473761) (lf 35737416622097) (lf 35737416622097)) (node (lf 12953559221) (lf 105565599039546) (lf 12953559221) (lf 12953559221))) (node (node (lf 96217938927759) (lf 999919527894007962) (lf 96217938927759) (lf 96217938927759)) (node (lf 53330676293661) (lf 136905641320629) (lf 53330676293661) (lf 53330676293661)) (node (lf 8929061900174174208146) (lf 9664380944) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 13423403142) (lf 15369617486) (lf 13423403142) (lf 13423403142))) (node (node (lf 100615582834835) (lf 128658163130530) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482925) (lf 16443613373) (lf 1482925) (lf 1482925)) (node (lf 16711688375) (lf 10469769244) (lf 16711688375) (lf 16711688375)) (node (lf 1695823) (lf 835680) (lf 1695823) (lf 1695823))) (node (node (lf 102815008792731) (lf 130307900334251) (lf 102815008792731) (lf 102815008792731)) (node (lf 11879686315) (lf 3490079) (lf 11879686315) (lf 11879686315)) (node (lf 103916399648939) (lf 13825761358) (lf 103916399648939) (lf 103916399648939)) (lf 132505178546321))) (node (node (node (lf 11476885643) (lf 66526963769369) (lf 11476885643) (lf 11476885643)) (node (lf 999886538786652302) (lf 1085498367919587536) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 132503030833297) (lf 3375473) (lf 132503030833297) (lf 132503030833297)) (node (lf 12684992669) (lf 15369453626) (lf 12684992669) (lf 12684992669))) (node (node (lf 113811198697607) (lf 14832853197) (lf 113811198697607) (lf 113811198697607)) (node (lf 53330676293649) (lf 991335) (lf 53330676293649) (lf 53330676293649)) (node (lf 1548469) (lf 100065759117336) (lf 1548469) (lf 1548469)) (node (lf 14564335817) (lf 786518) (lf 14564335817) (lf 14564335817))) (node (node (lf 100615985488019) (lf 1941733) (lf 100615985488019) (lf 100615985488019)) (node (lf 783718705347707014) (lf 16376496316) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12953493657) (lf 10940039198) (lf 12953493657) (lf 12953493657)) (node (lf 8191291231262545068174) (lf 16108003440) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 120407060603019) (lf 1062978719843958954) (lf 120407060603019) (lf 120407060603019)) (node (lf 15906250925) (lf 3522863) (lf 15906250925) (lf 15906250925)) (node (lf 103366643761306) (lf 1335398) (lf 103366643761306) (lf 103366643761306)) (lf 133605361344659))) (node (node (node (lf 1171471) (lf 122610379350219) (lf 1171471) (lf 1171471)) (node (lf 35736342749209) (lf 1085497268139327664) (lf 35736342749209) (lf 35736342749209)) (node (lf 1466419) (lf 3539313) (lf 1466419) (lf 1466419)) (node (lf 175926222913568) (lf 12885606464) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 10403111059) (lf 995415378645057692) (lf 10403111059) (lf 10403111059)) (node (lf 1368227) (lf 942167) (lf 1368227) (lf 1368227)) (node (lf 12282388647) (lf 10201382936) (lf 12282388647) (lf 12282388647)) (node (lf 120410416439435) (lf 16107044950) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 10268893321) (lf 6912794663) (lf 10268893321) (lf 10268893321)) (node (lf 1400875) (lf 1958111) (lf 1400875) (lf 1400875)) (node (lf 16711688361) (lf 10603905054) (lf 16711688361) (lf 16711688361)) (node (lf 1712209) (lf 16107044966) (lf 1712209) (lf 1712209))) (node (node (lf 120407194820747) (lf 15906726061) (lf 120407194820747) (lf 120407194820747)) (node (lf 1433647) (lf 3506497) (lf 1433647) (lf 1433647)) (node (lf 106115557187765) (lf 11677777966) (lf 106115557187765) (lf 106115557187765)) (lf 16443416787)))) (node (node (node (node (lf 1204363) (lf 5973401623) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 16175194287) (lf 1302559) (lf 1302559)) (node (lf 1071953480082833550) (lf 3359067) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 103916399599773) (lf 12214648886) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 87420906365067) (lf 122610245066907) (lf 87420906365067) (lf 87420906365067)) (node (lf 35736342732825) (lf 133605831098546) (lf 35736342732825) (lf 35736342732825)) (node (lf 133602945163411) (lf 10939924496) (lf 133602945163411) (lf 133602945163411)) (node (lf 1745101) (lf 133053792796736) (lf 1745101) (lf 1745101))) (node (node (lf 14161436819) (lf 1585320401323098144) (lf 14161436819) (lf 14161436819)) (node (lf 1417379) (lf 16712114409) (lf 1417379) (lf 1417379)) (node (lf 16711606453) (lf 100066027552796) (lf 16711606453) (lf 16711606453)) (node (lf 15906513101) (lf 131956025983066) (lf 15906513101) (lf 15906513101))) (node (node (lf 50031738740763) (lf 131407546245347) (lf 50031738740763) (lf 50031738740763)) (node (lf 129205167022219) (lf 3359007) (lf 129205167022219) (lf 129205167022219)) (node (lf 1414163272303001642) (lf 12215148598) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 114912858284177))) (node (node (node (lf 92919001391241) (lf 66526963769431) (lf 92919001391241) (lf 92919001391241)) (node (lf 999887088878043286) (lf 1657386792527724592) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 62126769446959) (lf 3490145) (lf 62126769446959) (lf 62126769446959)) (node (lf 12953559213) (lf 113262180548666) (lf 12953559213) (lf 12953559213))) (node (node (lf 113810124955787) (lf 1810525) (lf 113810124955787) (lf 113810124955787)) (node (lf 35736342700049) (lf 16443662517) (lf 35736342700049) (lf 35736342700049)) (node (lf 1482931) (lf 9664462864) (lf 1482931) (lf 1482931)) (node (lf 14027399367) (lf 13825261646) (lf 14027399367) (lf 14027399367))) (node (node (lf 87421443301511) (lf 133056209641634) (lf 87421443301511) (lf 87421443301511)) (node (lf 1876141) (lf 16443482301) (lf 1876141) (lf 1876141)) (node (lf 12282306713) (lf 15369207836) (lf 12282306713) (lf 12282306713)) (node (lf 1504246261309030414) (lf 16241279072) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 120407194837147) (lf 131407411962027) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992683) (lf 3522847) (lf 12684992683) (lf 12684992683)) (node (lf 103916399648923) (lf 1335382) (lf 103916399648923) (lf 103916399648923)) (lf 1080978823225868432))) (node (node (node (lf 13624369291) (lf 119311240331416) (lf 13624369291) (lf 13624369291)) (node (lf 1318945) (lf 1085498367919587504) (lf 1318945) (lf 1318945)) (node (lf 106114751733905) (lf 3457393) (lf 106114751733905) (lf 106114751733905)) (node (lf 7084401006900703232156) (lf 12483084346) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 7600842263877932630150) (lf 14832853149) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 88521357631633) (lf 991319) (lf 88521357631633) (lf 88521357631633)) (node (lf 2007221) (lf 105563317338136) (lf 2007221) (lf 2007221)) (node (lf 15638077641) (lf 1876054) (lf 15638077641) (lf 15638077641))) (node (node (lf 100615985488007) (lf 2007269) (lf 100615985488007) (lf 100615985488007)) (node (lf 1384615) (lf 16376365244) (lf 1384615) (lf 1384615)) (node (lf 16711688373) (lf 102265185058846) (lf 16711688373) (lf 16711688373)) (node (lf 8781587041621250719886) (lf 16242221170) (lf 8781587041621250719886) (lf 8781587041621250719886))) (node (node (lf 120409073885339) (lf 1071985919098699946) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992653) (lf 3359035) (lf 12684992653) (lf 12684992653)) (node (lf 102816283967642) (lf 16107462768) (lf 102816283967642) (lf 102816283967642)) (lf 119860996235410))) (node (node (node (lf 25840603766799) (lf 122610379350171) (lf 25840603766799) (lf 25840603766799)) (node (lf 53328528793625) (lf 134706483585203) (lf 53328528793625) (lf 53328528793625)) (node (lf 133602945179827) (lf 3416479) (lf 133602945179827) (lf 133602945179827)) (node (lf 106115489988768) (lf 119859653066816) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 12013723795) (lf 14967070927) (lf 12013723795) (lf 12013723795)) (node (lf 1400995) (lf 942135) (lf 1400995) (lf 1400995)) (node (lf 12282388631) (lf 131951596797976) (lf 12282388631) (lf 12282388631)) (node (lf 129206509461643) (lf 16241279062) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 1269787) (lf 66528037642343) (lf 1269787) (lf 1269787)) (node (lf 58827831894059) (lf 1949918) (lf 58827831894059) (lf 58827831894059)) (node (lf 16711688345) (lf 10603986974) (lf 16711688345) (lf 16711688345)) (node (lf 62128917192783) (lf 16241279078) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 120409073901723) (lf 16175177901) (lf 120409073901723) (lf 120409073901723)) (node (lf 1360113478899417102) (lf 3522881) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 106115557187757) (lf 105565330604086) (lf 106115557187757) (lf 106115557187757)) (lf 16443449557)))))
set_option maxRecDepth 65536 in
private def p2568194 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8e1f182b507b9 0xf960ed81af03b1 0xe2a1f3c2c10781 0xc84173438b8586) (w 0xbe21f4c2f905cf 0xfa40cd43eb8642 0xfbe01e817287db 0xbf217fc2e505fd)) (q (w 0xb8e176819d05c6 0xe2a176c2e70615 0xae41c3438b856a 0xbda15cc38b07c2) (w 0xfac17842f78642 0x78c0f381aa85e3 0xbbe17282ee83c7 0x6721c5c12502e1))) (q (q (w 0xb041cb43eb821e 0xfce15a83a487e3 0xfd615a82b70771 0xf9e1fa83e707c1) (w 0xfd605280a1065d 0x4a606081290019 0x4e082801304e5 0xb52095c12f0255)) (q (w 0xbe21fbc0ef01e2 0x6640b383f985ee 0xff613d829487f7 0x2321ffc2a90549) (w 0xe32200c19b07d2 0xb2a201c1910316 0x1441c0440584c2 0xdbc0064407811e)))) (q (q (q (w 0x102e188830e8813 0xc64181440d85fa 0xbcc18883048607 0xc1a179c101039e) (w 0xc1e18583058642 0x3218cc36b0019 0xda4006436b86e2 0xdc61b9800c86d3)) (q (w 0xbd21b3c3670019 0x8d40d542e585ca 0xedc1b780d0846b 0x95412b82d485eb) (w 0xdce12b82a286df 0xc02207c2a90545 0xaa416543018642 0x73c18182ea8643))) (q (q (w 0x5ec1a842eb811a 0xdb40064303872e 0x35605e80d486db 0x104616082bb077d) (w 0xe5c1b0806106a1 0x105617083168827 0x105e07780f904e5 0x7be0d181a703dd)) (q (w 0x106606580cd02c5 0x5ca20dc10d0339 0x66a20ec12f026a 0x6b220fc0ff05e2) (w 0x10860ed81d9035e 0x5aa075c0ed01d5 0x7940d540ed87f2 0x30c128824e82d7))))) (q (q (q (q (w 0xce0198092849f 0xb8618b82e105f5 0x8d218bc27b05a5 0x8a611482338466) (w 0x41211ac22302e9 0x5da1fcc0ef01e6 0x60c16b442380fe 0x109e15882d6884b)) (q (w 0x65a214c0cb02c9 0x4bc0b041318262 0xb2c06d82648857 0x35606b80d484cb) (w 0xa2c126442d8282 0x316062800c885f 0x502013c0270121 0x4940bb4431824a))) (q (q (w 0x10d60bf81748867 0xc6a126c2510499 0x80415043118622 0x36e06d82ca8637) (w 0xa9a21bc04b0111 0xc7c1744439824a 0xc7e03f817285d3 0x91a174c2e90611)) (q (w 0xc3a183c219060e 0x49415143098622 0xc460738432861f 0xdf61bd82c106f9) (w 0x22221dc2930595 0x77c14742ed85da 0xab408f82a2887b 0x110615482a0887f)))) (q (q (q (w 0xb7a221c2a905a5 0xa2416f44458506 0x59e08e8166888f 0x4b2126c0c30499) (w 0x2fc074412d8182 0xa0612a828081d3 0x3aa095c0c10255 0x30c21740eb817e)) (q (w 0x2f605e800c885f 0x32064c0c90019 0x2fc00640c38186 0x306060800c817f) (w 0x32063c0c70019 0xdd4006435586aa 0xde61bc800c86eb 0x321bbc3770019))) (q (q (w 0xc9c0064345868a 0x1600280d0801b 0x342004c00901a1 0x944217400b8016) (w 0x2400280c081a3 0x10be0bd8198864f 0xc6a224c01501d1 0x7f4153431b83f6)) (q (w 0x3e4140444b8546 0x11c0fb444d85ae 0x4740f882a4889f 0x114617f819883e3) (w 0x662174c2e90431 0xac04943e987d2 0x114e03f822a8057 0xac4226c44d05a5)))))) (q (q (q (q (q (w 0x115e15882d288ab 0x11660ce82e10521 0x8e611c823b0355 0x6de14c81b7052d) (w 0x47c11dc2af0545 0xff614183fc855f 0xff2228c4510625 0x5d20dac1b50372)) (q (w 0xba404441b981c6 0xba60fa82a68113 0xb5a1fec2330885 0x7140d5445b81f2) (w 0x11760928172838b 0xab615681210549 0xa8a22fc27f05a9 0x992227c2a1089e))) (q (q (w 0xb52132c1a30562 0x11540d5446184fa 0x8cc22b81aa88ab 0x118e0df81d888af) (w 0x5aa232c2ab0541 0xa1416f416b83c2 0x11a602a808e88cf 0x114210cc0650431)) (q (w 0xaec1c3446b82f6 0x3fe17880fe88db 0xe14005800906cd 0x7e415042f1800a) (w 0x7e40fb41ff83fe 0x41c075810888df 0x11c6090817081d7 0xba2178c38505e1)))) (q (q (q (w 0x5c2094c3670252 0xa621b3c1750086 0x7ec0e2447381e6 0x6bc23ac22d0456) (w 0x5ec055819a835f 0x76c0d781d88157 0xb540e4823c835f 0x3ec00d41db85ae)) (q (w 0x8dc11540fb81e2 0x6b2037c06f08ef 0x6c40d641b38366 0x6c6154830e835b) (w 0xb54110816d04e9 0xb4411a422185a6 0x9dc16e822a846b 0x9a411282de84eb))) (q (q (w 0xb5c0b78274844b 0x86c16b416f846a 0x5bc135816d05be 0x113c0958221044a) (w 0xaa415182a1008e 0x62416a416d83fe 0x4bc129832704fa 0x5b406d82cb0256)) (q (w 0xaa415182a1008e 0xd64051832a82db 0x141bc40a38742 0xda20b7c3d70012) (w 0x2c1ca8009000a 0x89611782d88443 0xc62019c2430065 0xe8c00280090016))))) (q (q (q (q (w 0x5dc0778172846b 0x9d609a817084d3 0x7da05cc0b90055 0x116c169427783f6) (w 0x42407080ea85a3 0x426097827481d7 0x892097c0d10545 0x9ec14b422584f2)) (q (w 0xde01b809484eb 0xb5214bc2830499 0x72414043698552 0x7120e4c2d505ae) (w 0x77c12441c58402 0xb540e282d88403 0xa062288248838b 0x7b40d543a38462))) (q (q (w 0x75416e81d68357 0x75e142829a83ab 0x7b610782130675 0x7b41a0821107a1) (w 0xed410a833883db 0x84e10a8332841f 0x4cc14f80470259 0x7b410783c0825b)) (q (w 0x7b614582de8267 0x110a009c0e50025 0x85c16540e5845e 0x69412b81a904a6) (w 0xc9405a835e834b 0x45c178420f87ea 0x69c10b42158226 0x83c05141a18342)))) (q (q (q (w 0x1be120806e8147 0x2e2107c00b064d 0xa0c13a404f809e 0x4e14580128173) (w 0x6ba0d4c1a904c9 0xe5411041af847e 0x8860dd81ae842f 0x11a2132c24105bd)) (q (w 0x2a41a4427580d2 0xc960c782f48537 0x6fe00081bf0841 0x5ca193c1bd035d) (w 0x2c06143418892 0x94612880050012 0x241cac00b0179 0x5d400b80828783))) (q (q (w 0x88c0fb436786ce 0x82e105808c87eb 0x11260058005017d 0x2c004800506d9) (w 0xaec1dc43ad875a 0x9740e7445b877e 0x53415f82f084bb 0x24005800506f2)) (q (w 0x94412a820f081e 0xde60ae815704fe 0x53417882c306e9 0xbc223cc15702ba) (w 0x57423dc14d0586 0x11e400283d302ae 0xf4a23cc15d02ae 0x11e4004847d8586))))))) (q (q (q (q (q (q (w 0x55c0ae814d05e2 0x2c23d83d285e3 0xbc60ab815d05e2 0xafe15f82c307bd) (w 0xafe15f846d0711 0xbc40c78369029a 0x141b542f186f2 0xde61e580090016)) (q (w 0x24005800506e9 0x2c0b7438987a6 0xf2e071838a82df 0xb2a236c10f0335) (w 0x40a23cc25704a6 0x9bc0744103827a 0x44c0cf40e981a2 0x4f606684288227))) (q (q (w 0xee2038c0710811 0x1ac01344298586 0xa40de81d8804f 0xa9c22581f680d7) (w 0x11fe14382de88f7 0x12060c9819505e9 0x102c14782250491 0x89617d82fd082a)) (q (w 0x4c2147c21b0549 0x10a41c0413181f2 0xaa409782de85f7 0x4bc0988442825f) (w 0x4c615482d6825f 0xc921c0c2b102d5 0xc6c22a4325831a 0xb5a214c1a3034e)))) (q (q (q (w 0xa0c14c44838466 0x54417a429984f6 0x7ac0d54485828e 0x121e02684088357) (w 0x70c00981d30381 0x110c07983f9043a 0x9f4070827306d2 0x9f40708271049e)) (q (w 0x4e17d82df090a 0x3cc070c3690821 0xfdc08140f581ea 0x3d420882a9081e) (w 0xee412682fb090a 0x4e1bd83e70026 0x12140ee80f30531 0x66c17e840b0492))) (q (q (w 0xda42218179045e 0xee4208827b05f6 0xecc1d1834a81e7 0x71422b848102f2) (w 0xcb40ee81eb04c6 0x43414c80b9036e 0xedc13d80f30216 0xbdc0b3840e8173)) (q (w 0x3ce0cd82f90822 0x1044154845f0909 0xfea081c17901eb 0xe4408ec40f023a) (w 0x40c1c880df0822 0xee405c83bb049a 0x8f205cc3b505f6 0xeac10681bb0352))))) (q (q (q (q (w 0x70c1178201048e 0x120413e84170886 0xaec1df8151090a 0x102c1de82fb0772) (w 0xed40bc819b05fa 0xf9c05c83bd021e 0xbea081c013073a 0x9f40704167890a)) (q (w 0x109a070c3b902ce 0x40c07041678472 0x93407940e187ce 0x43c0bc80f38772) (w 0x40e1c883bb01be 0x10a40988237089d 0xd2c20881b78552 0xee412680f302f6))) (q (q (w 0x37c1de810f076e 0x38408180f38776 0x4c1f380b9077a 0x1022009c39d0722) (w 0x101c049804f0022 0x13e028813b04ea 0x2cc19c815307cd 0xe741da82fb0026)) (q (w 0xefc07282008027 0x121415d840b04fa 0x24e17d819b05fa 0x24c0bc82250339) (w 0xee408781df07ce 0xa241bd83bd0756 0x1202049c28b0506 0x80205cc2fb02a2)))) (q (q (q (w 0x1044097822f08a2 0xeac1dc81790172 0xed416e83e7051a 0x4c14383bd073a) (w 0x3861db81b68173 0x8bc1a5846b0401 0x2e422d813101c2 0x34414683bd0756)) (q (w 0xed40498391050e 0x2e61ce801307ce 0x93420881790239 0xdec06f83e70772) (w 0x24c1dd83910172 0x3861ce83b50026 0xbec1dc80f501e5 0x2e41bd80e10722))) (q (q (w 0xe741da809307ce 0x13c19640938026 0x2d41ae834b0672 0x25c05280ad0166) (w 0xed400982dd0126 0xba2009c39d05f6 0xc94089404f824e 0x4c0a1814905ea)) (q (w 0x824176409385f6 0x22205cc307048e 0x22605c8203040e 0xbbc180820b039d) (w 0xbaa05cc3130616 0x2e41258207040a 0xb0415e83de8173 0x43400f840081c3)))))) (q (q (q (q (q (w 0xb14160838681cb 0x3d6012808c81e7 0x113a081c0090891 0xd9c139411d8552) (w 0x8fc16e80e304fa 0x6141bc41278486 0x464107412f8312 0x6240934115822a)) (q (w 0xb4410f81748233 0x5c2093c18901e2 0xa3c22141438682 0xf5c0b741498552) (w 0x5d60c481b882df 0x8e0868023083d 0x8020dbc10f0879 0x2220dcc1b70612))) (q (q (w 0xb04198408980ce 0x70e16083c48383 0xe920e7c2c1075d 0x5ec1f441d38582) (w 0x104407083b883d7 0x3ce07982fa8407 0x3ca102c0c308f5 0x1cc038420782a6)) (q (w 0x1ce10383e680e3 0xda2104c1890795 0xeba105c27d032a 0xb041e6421f856a) (w 0xd1211ec3b5044b 0x93e00480050016 0x9c61ae82c106c1 0x24002800b06ed)))) (q (q (q (w 0x9d61b4820284e7 0x6e611782790371 0xe9a143c4030691 0xfcc1d4428b8576) (w 0x26e04d8348851f 0x6360c7818d04a1 0x11ea0afc15f0571 0x4e41514299841e)) (q (w 0xe3c01283568273 0x44e0bf8112857b 0x5fe052809f066d 0xba605280b30665) (w 0xe72036c06d0839 0x94414c42eb83a6 0x5341f3400b8016 0x9ce1ea8272829b))) (q (q (w 0xec214cc14d05d5 0x40c0b8421f843e 0x2c419642ed841e 0x70c1d943078672) (w 0xc26108833c8387 0xf4a192c20f081d 0x141ca42b5856a 0x63c23040098012)) (q (w 0xc0412e8100831f 0x40618e831505ca 0xeea127c34f049d 0xef212ec3db0582) (w 0xd2a172c3dd0582 0xaa180c3510582 0xbc04a402b80ae 0x9e05b8026862b))))) (q (q (q (q (w 0x6fa01fc03f07dd 0x28407241bf8512 0x15c02a80be8143 0xc76078810281cb) (w 0xca133c2670499 0x444198403380ae 0x7c410c411187ba 0x5a617b830502d2)) (q (w 0x7c60bf82e906b1 0x10c210cc0b10655 0x2dc23440d581aa 0x11ec167822a85d3) (w 0x5dc1268019061e 0x2ea17bc31102e6 0x49417b402d805a 0x1c02c42f7800e))) (q (q (w 0xb6e13c82da860b 0xcda195c12508f5 0x26c1ac42198432 0xcce23582488137) (w 0x26c05680a50685 0xe9405283608137 0x96412d82f2814b 0x3e0078038815b)) (q (w 0x5e00b80110841 0xe60218045054d 0x96605a80b30645 0x1ae14281e900d5) (w 0x2ae06f80ed0155 0x722076c07d0629 0x1440b2425b832e 0x31405e80c10282)))) (q (q (q (w 0x95414a40c18192 0xbc23140c984a6 0xcec057832e84a7 0x3dc16a40af84b2) (w 0xd3404c835e81ef 0xd8a04dc09b0742 0xf6212cc35b03be 0x8641d042b5856a)) (q (w 0x63c12640af815e 0x1960328168831f 0xb6047802d0129 0xe2a047c2510649) (w 0xa9200ac45d002a 0x25615581fb0856 0x11ca10cc0010609 0xb2414a42ab84fe))) (q (q (w 0x6dc0bc82da8593 0xc3417f84150336 0x77c087824b0626 0x48c01e81768337) (w 0x19c0318286807b 0x98c06c81d680c7 0x5bc15d83888247 0xb2c13f81230566)) (q (w 0x48e1428321052a 0xe2420782bb02dd 0x3240b7c251041e 0x5de142812304c6) (w 0x5dc15582c708bd 0xafa0bbc2850246 0xa1e0bb81d7828e 0x4c404a823903b5)))))))) (q (q (q (q (q (q (q (w 0x4d40a38483050e 0x98c0bb82b302b2 0xa14064812304c2 0xc2c0b4828a812b) (w 0x6240318249071a 0xe941cf83490742 0x5e40518359046a 0x19415d83ce80c7)) (q (w 0xf0c1e6834d0726 0xbf42058249025e 0x28c031819905f2 0x5ac22b82b102f2) (w 0x7840f281dd08f2 0xb2a031c09503d2 0xde2032c293059a 0x18c0ca82350502))) (q (q (w 0x28c032817903ba 0x712031c09503d2 0x1960f280cf04fe 0x85a067c36f05d9) (w 0xc4c17f80cf085e 0x8d41bc824f0492 0x7a405181dd00ca 0xc84149836880cb)) (q (w 0x7940b3816a8147 0x254031806506de 0x54419082be80c7 0x75a031c06304c6) (w 0x25403181350146 0x19612b838080c7 0x8bc032843b05a5 0xb7a031c09500c6)))) (q (q (q (w 0x10da032c2850486 0x25c0494095813a 0xce405483b48127 0xd72051c34b02b6) (w 0x2a404f834b00da 0x24c0aa8339076a 0x67c0c080a280db 0x44c03682f5022e)) (q (w 0xce2036c0970126 0xe741da80b300e6 0x52c17d406d80da 0xed405a8307073a) (w 0xda2036c06d065a 0x9407f409381e2 0x92a04fc10f07d6 0xe41fa40a383be))) (q (q (w 0x7da05ac173054e 0x33e0fd8223008a 0xa0c14b81390285 0x9ca078c121019a) (w 0x3fe1f1814702a2 0x31606380c50235 0x19e1e380670731 0x6da063c17f0741)) (q (w 0xf92089c46d05c2 0x121a08bc1bb0512 0x274063411b80a6 0x2760f8833b06be) (w 0x113a063c1530349 0x48618d82a10436 0x48e06b841d0205 0xeaa00bc28d002d))))) (q (q (q (q (w 0x2d416c412f8582 0x112c0c4827f016b 0x4e616f8297024a 0x52e1d68151043d) (w 0xa1423f80f10272 0x82412840f185be 0x3bc01f41098212 0x9441b94139807a)) (q (w 0x49421980ef0246 0x2fa077c13501ae 0x10e201fc38b007e 0xf4020813901d2) (w 0x3bc22e403d800e 0x352077c1250282 0xf4077803901a2 0x9bc08440398006))) (q (q (w 0x50406b82df049a 0x624002403d824a 0x35c151813704ae 0xb62068c1250282) (w 0xe2c18e8439019e 0x50406b80ef01a2 0x494151813704ae 0xf040c4801481a3)) (q (w 0xb7c01c80d1017a 0x4dc12b814101ae 0xf6092803d0546 0x2f621982f7017d) (w 0x2f403d807f0409 0xf401c812500ae 0x78c01d40bd85be 0x264200800d003a)))) (q (q (q (w 0x43c050805b00ba 0x1dc1be80c5068a 0xdb4225847b051a 0xddc1b883550186) (w 0x124092814d0632 0x942006c03900b2 0x34040847b029e 0x6240bc803900b2)) (q (w 0x4d405e80f1007a 0x162006c12505be 0xa8c12b8103029e 0x10cc05f8311049a) (w 0xf40c48039001a 0x49416f8135017a 0xee0a883e6801b 0x9341518257000a))) (q (q (w 0x16e092814b0512 0x176146812f075d 0x624006813500b5 0x17416f400d85be) (w 0x9ac22580b480b7 0x494065814301d2 0x8ea02ec38b002a 0x1de09e816501d2)) (q (w 0x24c0a184470759 0x16c02e8077028e 0x541c5803f00a6 0x49416f803d001a) (w 0x95418e400d829a 0xf603780ba802b 0x114a01fc23f00d5 0x8fc076405b8482)))))) (q (q (q (q (q (w 0x1ae144825280bb 0x1aa037c06905d1 0x400b406b8486 0x4341f6808a802f) (w 0x33c152401f803e 0x1de0c18173084a 0x2060c4818504a1 0x83a049c2c106e9)) (q (w 0x103c098844301f2 0x4c407c84428133 0x2d605b802a8143 0x4e009814d05f5) (w 0x2de13e841706d1 0xffa05dc1df0731 0x36a021c0450086 0xa2411040bd8552))) (q (q (w 0x11e409a808e8187 0xd32047c131017a 0x6c40cb40a7814e 0x2f615780a10262) (w 0x11c2047c0a1011d 0x57410740c582fa 0x1de1548077018a 0x53404b80330139)) (q (w 0x3160fe844c8067 0x8fc006c00d0405 0x73400640d1839a 0x934195820281b7) (w 0x20a074c0d10006 0x141e58269030e 0x31c1018125028e 0xf9c001800102a2)))) (q (q (q (w 0x34406d824301d2 0x3ac06380048107 0xd406980010106 0x34c08380d9051a) (w 0xd60a3828d006a 0xd8c0338095067d 0x18c13f82c880cf 0x5340a38151000a)) (q (w 0x18e03282850192 0xc4c17f841b0381 0x4c14c806303d2 0xcc01a837d0106) (w 0xb0419e409582a6 0x25412582110193 0x4c03181dd044a 0x18e0a980330106))) (q (q (w 0x25600981530611 0x102c123822f0141 0xb0417e8389012a 0x20c172801307d6) (w 0x80c0a8814700c6 0xa6401a837d047a 0xd40a98032806b 0xb5c16881968067)) (q (w 0x11402080ee806b 0x116092843908f6 0x18e1f5840d0145 0xbea041c08f0405) (w 0xf32047c13b058a 0x62c1c540958612 0x32606483388147 0x346067829f0849))))) (q (q (q (q (w 0x1062069c14d057d 0x3a60a683f70552 0x63a075c14d02bd 0x58c06884410552) (w 0x5c421a80cb019a 0x60c06980eb01d2 0x9b403b40cd829a 0xaa41b481c902da)) (q (w 0x3340c1836f029a 0xffc101407785e2 0x1dc0398160819b 0x8cc22a83e080ef) (w 0x69c1dc81bf056e 0xa411f83d30346 0xc8407040d1807e 0x6b40d983b907ce))) (q (q (w 0x3440f181d50002 0xebc01481bd07a6 0x34e109836481a3 0x80a070c11f0405) (w 0xaa410140e98546 0x3b60f9820281d7 0x80a078c1f50405 0xc4410140f9824a)) (q (w 0x41e22182028207 0x80a084c4310405 0x7fc101410d8636 0x48e0d88202823f) (w 0x80a092c1290405 0xc3c1014129881e 0x4d61c58202825f 0x80a09bc2ad0405)))) (q (q (q (w 0x4c4101413987fa 0x4ee21f82028263 0x80a09ec1490405 0x13c10140d581aa) (w 0x5061058202809f 0x80a0a1c2090405 0x2c10141498866 0x47608e82028017)) (q (w 0x80a0a5c4410405 0x3bc10141218242 0xe601c820281df 0x80a0aac4650405) (w 0x10c10140a18142 0x2de05b82028087 0x80a04cc0990405 0x2f410140a38146))) (q (q (w 0x1160228202817b 0x4ea03bc0770405 0x8c41994159849a 0xe6c1e883a906a6) (w 0x8540ab82b882b7 0xca41a38191033e 0x2cc05880a906fe 0x1cc19a8383012e)) (q (w 0x2c6162806c8153 0xe82053c0b3014d 0x29e06480a70536 0x4e407581b50809) (w 0x31c15a413984f6 0x55e1178200818f 0x31e063847d0709 0xf9c126813f0251))))))) (q (q (q (q (q (q (w 0x16401983e682bf 0x24c08d41618082 0x46e020816100a6 0x1ce08d80730431) (w 0x36c009411b81e6 0x7da0b0c11b0486 0xf220b1c0c7064e 0x58404182b702b6)) (q (w 0x7ec0fc80db03ba 0x5341218027014e 0x78c076811b00a2 0x1f40b140db818e) (w 0x10406d81ef03ee 0x79c01e40db8236 0x90c03e809108ea 0x69c062403d818e))) (q (q (w 0x74401e81f704ee 0x53402080db0512 0x24a01ec11b00a2 0x58408d80570082) (w 0x104017803c8083 0x1ac0af402f8236 0x194020811b005e 0x8ca017c0f30236)) (q (w 0x31c002403d818e 0x10606381ae800b 0x5aa02bc0c70451 0x31c08a4065818e) (w 0x24606381aa80d7 0x22005c0c70015 0x31c0b74009818e 0x26606380988127)))) (q (q (q (w 0x4e2061c0c70185 0x3b40aa40c5818e 0x36e1608012818f 0x1bc05a80270631) (w 0x4560a88004816b 0xbaa08dc2e30115 0x3ca09cc23d0166 0x534079415582a2)) (q (w 0x57e08f811c82b7 0x1c001806f006d 0x452001c05500d2 0x2541dc4007828e) (w 0x4940278408806f 0x15616082c30026 0x4a01cc03905bd 0x8fc08b406980e2))) (q (q (w 0x2560a680b480e3 0x2f205ac14d0255 0x53406040bd829a 0x174017822c8183) (w 0xbe0de823f00fa 0xc0c19880ab07b5 0xd4406881bf0222 0x5340e68397074a)) (q (w 0xdf4008807500be 0x4c160823f002e 0x5e11f81cd001a 0x5c142806503b1) (w 0x3b40de823f0022 0x5ec00f81c0802f 0x4c18083f100c2 0x4c04d81d304e2))))) (q (q (q (q (w 0xc411b801f86fa 0x53401f82850082 0x8ac01781cd001a 0x11da01fc23f037a) (w 0x7a02ec23f037a 0x734006814d0062 0x3ec07b801a803f 0x4b4070825b07ee)) (q (w 0x104061828d085a 0x734006814d0002 0x6f411f822d00e6 0x7a000c03f005e) (w 0x8fc02e80010052 0x52c1f34001805e 0x5c0088071049a 0x400b80570002))) (q (q (w 0x607981bd047e 0x4608080ad0521 0xda00bc0a50799 0x7e19c801b8582) (w 0x560a380150269 0x1dc20e80cf026d 0x48404082d5002a 0xa605b824c802b)) (q (w 0x4c0ba80690231 0xc60758014805f 0x5440a382f50142 0x7c10882fb0026) (w 0x6c1da401f8266 0xc4041401b803e 0x3bc0038058803f 0x4f411380f1024e)))) (q (q (q (w 0x3e41f380eb019a 0x932018c2fb0026 0x1141228033005e 0xf9c0098485010e) (w 0xbe043803105f6 0xdf2018c14707cd 0x117c082806707d6 0x2340bc810b003a)) (q (w 0xbfc1778199033a 0xde1fb808705ba 0xdc18982470799 0x6c07580a1045e) (w 0xbac018800b07ce 0x55401782c10096 0x10c237402f87ce 0x2c134801f019a))) (q (q (w 0x3e41f381550062 0x51c049401f805e 0xa4090402f87ce 0xec01780a1043a) (w 0x7c1f382dd01d6 0x10bc1cb401f81e6 0xb0417f830105d6 0x93400983130282)) (q (w 0x8bc0908015048e 0xf9c00d80eb0142 0x5540a3800b002b 0xba005c23d07ce) (w 0xa61f3801b82a2 0xd7c01480cb0029 0x3cc00f800b0482 0x81c064815b0272)))))) (q (q (q (q (q (w 0x56222800b87ce 0xb7a00fc00b03d9 0x2c23f40298016 0xc60058466805f) (w 0xe3a01bc1eb0115 0x9340af403b8176 0x2241178083062e 0xf9c075801307e2)) (q (w 0x106017837c807f 0xdf201fc03f0385 0x43c0084043803e 0xe641c78087057a) (w 0x461cb803b0086 0xdf4106819b05c9 0x8bc075801f0106 0x4400981cf0112))) (q (q (w 0x262008c03f07ce 0x36c1cb403b82a2 0x8bc0af8082807f 0x93401f80130112) (w 0x460e183e70022 0x44025c0db0799 0xd4420980368023 0x114201bc237010e)) (q (w 0x8bc11b82010606 0x52c00f824c80af 0x68406c800e80bb 0x113404c81cb038e) (w 0x15c169824d0106 0xbc0758147003e 0x2e400e80210662 0x4c17282c103be)))) (q (q (q (w 0x3e1f38011005e 0x93405e81930075 0x3ac062803705ae 0xb0405c81df05ca) (w 0xdf4009803f004a 0x3e00883e7001e 0x12c00780db075d 0x4605880a8801f)) (q (w 0x4a40a580470169 0x9d40ae818c803b 0xae416f801d04ce 0x111a00ec00b029a) (w 0x2c013401f8016 0x9e005802a8043 0xb2015c00b00dd 0x2c006402d8016))) (q (q (w 0xbe0058094801b 0xe2001c00b0005 0x3f406a400b8016 0xb6016837c806f) (w 0xdf2001c0fd0005 0x35c004403980ba 0x102c0ab81068013 0x11b408982fd04f2)) (q (w 0x4c40dc8274807f 0xd3201fc03f02f2 0x86057836b0042 0xdd202bc11f0351) (w 0xcc000804f00aa 0x7c12683e701e6 0x7406d83a48003 0xf9c02b811c8067))))) (q (q (q (q (w 0x600f8001049a 0x7e23782770105 0xca000c0310001 0x9c40798001001e) (w 0x8dc111802c801f 0x4fc0a981510132 0x9340748047003e 0x10c07581470072)) (q (w 0xf9c079800f003a 0xfc00081ce805b 0xb400983e70066 0x5a016c04b05ca) (w 0xb4036801d0582 0xbc0598020802f 0x32405380850056 0x8604b802702a6))) (q (q (w 0x740108153015d 0x5c010c08f0152 0x10400bc02d07ce 0x2a40a9809c804f) (w 0x23c00e83e7001e 0x4ec11b803a801f 0xa7413f80928057 0xf4035826102a2)) (q (w 0x24409d80bd0252 0xc0c0118331018e 0xe5c1d780df0056 0xa5c009825d0582) (w 0x5400082650082 0x3c010801701e6 0x52a009c03307ce 0x4c00a824d003e)))) (q (q (q (w 0x9c001801707ce 0x6079800f0002 0xd414b810d0239 0x56400e80eb0052) (w 0x3cc00b83e7002a 0x38c000c0130002 0x3e07380008007 0x2009c07f0001)) (q (w 0x1e4000401780f6 0x7e07c8000803b 0x2010c1030001 0x48c00040238212) (w 0xa60978000804f 0x2015c0370001 0x16c000402d8292 0x360068000805f))) (q (q (w 0x2018c0ef0001 0x1140004033863e 0xde0a18000806b 0x201cc4230001) (w 0x2c000403b8146 0x93401383e68003 0x9e07980430017 0xaa01ec24d0069)) (q (w 0xdc000800700b2 0xae4000c0f3004e 0xd7c0698062800f 0x37402f802c8057) (w 0xac012809f0236 0xf8c013810f001a 0xc2015c09d051e 0x3d4045804900be))))))))) (q (q (q (w 0x9c012800d004e 0x540154025801a 0x9a000c001000e 0x4005400787d6) (w 0xbe4003400181e6 0x6a003c02505ce 0x394018401b806e 0x9600f80130072)) (q (w 0xbc167824d0051 0xe401980210032 0x7c0008013004a 0x6c1f3400181e6) (w 0x4079803d01e6 0x660a9800182b6 0x1162003c007051d 0xd9412c810f04be))) (q (q (w 0x1c1ac835f06c2 0x73401b801901fe 0x5401380f3001a 0x2fa006c011000f) (w 0x46000804d00a6 0x4401181450011 0x401d800f0006 0xe003809b001a)) (q (w 0xe001800b01e5 0x1401a80370499 0x4c00e814f0182 0xc40a98145002e) (w 0x400180f300a2 0x2b6 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568194 : (runProg 5 (evenMask 217) (s2568194,get4 s2568194 0) p2568194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h59 h92 h95 h97 h107 h112 h115 h125 h126 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u66 := Z3894
  have good : Claims4 f s2568194 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z2160 98),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z664,Z2802,Z664,Z664⟩,⟨(R (R Z1154 u31 31) u55 55),Z3680,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1529,(R Z4039 u107 107),Z1529,Z1529⟩⟩,⟨⟨Z309,Z2307,Z309,Z309⟩,⟨Z785,(R (R Z2959 u123 123) u125 125),Z785,Z785⟩,⟨Z1268,Z3881,Z1268,Z1268⟩,⟨(R u98 Z1735 98),(R Z4070 u112 112),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z447 65),(R u127 Z2424 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u63 (R u59 Z3035 59) 63),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3938,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R Z1900 u97 97),(R Z4122 u107 107),(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨Z621,Z2690,Z621,Z621⟩,⟨Z1053,Z3335,Z1053,Z1053⟩,⟨(R u92 Z1441 92),(R Z3975 u115 115),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2040,(R Z4156 u115 115),Z2040,Z2040⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u59 Z2186 59),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 Z2846 127),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R Z1181 u95 95),Z3735,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u126 Z1535 126),Z4047,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨Z330,(R Z2323 u125 125),Z330,Z330⟩,⟨Z790,(R u126 Z2992 126),Z790,Z790⟩,⟨Z1280,Z3901,Z1280,Z1280⟩,⟨(R u98 Z1742 98),Z4077,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z512,(R (R Z2459 u47 47) u64 64),Z512,Z512⟩,⟨(R u82 Z903 82),(R u92 Z3117 92),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u92 Z1425 92),Z3946,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u98 Z1948 98),Z4131,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z645,Z2729,Z645,Z645⟩,⟨Z1072,Z3462,Z1072,Z1072⟩,⟨(R (R Z1470 u31 31) u61 61),Z3986,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2047⟩⟩,⟨⟨⟨(R u65 Z231 65),Z2230,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z774 u95 95),(R (R Z2884 u55 55) u64 64),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1192,Z3763,Z1192,Z1192⟩,⟨(R u126 Z1542 126),(R Z4054 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨Z342,Z2333,Z342,Z342⟩,⟨Z795,(R u126 Z3003 126),Z795,Z795⟩,⟨(R u82 Z1319 82),(R Z3912 u115 115),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1827 98),Z4112,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z544,(R u98 (R u82 Z2577 82) 98),Z544,Z544⟩,⟨(R u82 (R Z916 u66 66) 82),(R u126 Z3223 126),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u92 Z1429 92),(R Z3955 u115 115),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z1987,(R Z4139 u112 112),Z1987,Z1987⟩⟩,⟨⟨Z650,(R Z2748 u125 125),Z650,Z650⟩,⟨(R u82 Z1109 82),Z3536,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4000 u112 112),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2064⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z2299 u47 47) u61 61),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z780,(R Z2909 u128 128),Z780,Z780⟩,⟨Z1227,Z3830,Z1227,Z1227⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z4061,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩⟩,⟨⟨Z402,(R u126 Z2374 126),Z402,Z402⟩,⟨Z808,(R u63 (R u59 Z3025 59) 63),Z808,Z808⟩,⟨(R u82 Z1332 82),(R Z3929 u107 107),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1839 98),(R (R Z4118 u107 107) u115 115),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R Z560 u107 107),(R u59 Z2602 59),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u92 (R u82 Z1007 82) 92),(R u92 (R u82 Z1007 82) 92)⟩,⟨(R u92 Z1436 92),Z3966,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2008,Z4150,Z2008,Z2008⟩⟩,⟨⟨Z656,Z2753,Z656,Z656⟩,⟨(R u82 Z1120 82),Z3614,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1500,Z4012,Z1500,Z1500⟩,(R u98 Z2145 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u59 Z2173 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z666,(R u127 Z2834 127),Z666,Z666⟩,⟨(R Z1177 u95 95),Z3684,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u126 Z1530 126),(R Z4041 u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩,⟨⟨Z310,Z2309,Z310,Z310⟩,⟨Z786,(R (R Z2960 u123 123) u125 125),Z786,Z786⟩,⟨Z1273,Z3895,Z1273,Z1273⟩,⟨(R u98 Z1736 98),Z4072,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z449 65),(R u127 Z2428 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u63 (R u59 Z3036 59) 63),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u92 Z1421 92),Z3940,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u98 Z1936 98),(R Z4124 u112 112),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z622,Z2691,Z622,Z622⟩,⟨Z1058,Z3337,Z1058,Z1058⟩,⟨(R u92 Z1444 92),Z3977,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2041,Z4163,Z2041,Z2041⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u59 Z2190 59),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 Z2847 127),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨Z1182,Z3758,Z1182,Z1182⟩,⟨(R u126 Z1536 126),Z4048,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨Z331,(R Z2326 u125 125),Z331,Z331⟩,⟨Z791,Z2994,Z791,Z791⟩,⟨Z1282,Z3903,Z1282,Z1282⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z4103 u107 107),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z519,(R (R Z2460 u47 47) u64 64),Z519,Z519⟩,⟨(R u82 Z906 82),(R (R Z3118 u123 123) u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u92 Z1426 92),(R Z3950 u107 107),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u98 Z1950 98),(R Z4134 u112 112),(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨Z646,Z2730,Z646,Z646⟩,⟨Z1074,Z3464,Z1074,Z1074⟩,⟨(R (R Z1471 u31 31) u61 61),Z3988,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,Z2053⟩⟩,⟨⟨⟨(R u65 Z233 65),Z2233,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z775 u95 95),Z2897,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1222,Z3764,Z1222,Z1222⟩,⟨(R u126 Z1545 126),(R Z4056 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩,⟨⟨Z344,(R u126 Z2361 126),Z344,Z344⟩,⟨Z796,(R u126 Z3004 126),Z796,Z796⟩,⟨(R u82 Z1323 82),Z3919,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1828 98),(R Z4114 u107 107),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z546,(R u98 (R u82 Z2583 82) 98),Z546,Z546⟩,⟨Z960,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z960,Z960⟩,⟨(R u92 Z1430 92),Z3959,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z1999,(R Z4142 u115 115),Z1999,Z1999⟩⟩,⟨⟨Z652,(R Z2750 u125 125),Z652,Z652⟩,⟨(R u82 Z1113 82),Z3542,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z4004,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2096⟩⟩,⟨⟨⟨Z244,Z2303,Z244,Z244⟩,⟨Z781,(R Z2910 u128 128),Z781,Z781⟩,⟨Z1230,Z3831,Z1230,Z1230⟩,⟨(R (R Z1630 u31 31) u64 64),Z4063,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨Z404,(R u126 Z2375 126),Z404,Z404⟩,⟨(R Z829 u112 112),(R u63 (R u59 Z3029 59) 63),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1341,(R Z3931 u112 112),Z1341,Z1341⟩,⟨Z1892,(R Z4119 u107 107),Z1892,Z1892⟩⟩,⟨⟨(R u92 Z597 92),(R u59 Z2603 59),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u126 (R Z3228 u125 125) 126),(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u92 Z1437 92),Z3969,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2010,(R Z4153 u115 115),Z2010,Z2010⟩⟩,⟨⟨Z658,(R u126 Z2781 126),Z658,Z658⟩,⟨(R u82 Z1121 82),Z3617,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1503,(R Z4023 u107 107),Z1503,Z1503⟩,(R u98 Z2148 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u59 Z2178 59),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z671,(R u127 Z2840 127),Z671,Z671⟩,⟨(R Z1179 u95 95),Z3686,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u126 Z1533 126),Z4043,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨Z320,Z2313,Z320,Z320⟩,⟨Z787,(R (R Z2961 u123 123) u125 125),Z787,Z787⟩,⟨Z1274,Z3897,Z1274,Z1274⟩,⟨(R u98 Z1737 98),(R Z4073 u115 115),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2430 u107 107) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z901 82),(R u63 (R u59 Z3037 59) 63),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u92 Z1423 92),Z3942,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u98 Z1942 98),(R Z4127 u115 115),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z628,(R Z2696 u115 115),Z628,Z628⟩,⟨Z1065,Z3339,Z1065,Z1065⟩,⟨(R u92 Z1446 92),Z3979,(R u92 Z1446 92),(R u92 Z1446 92)⟩,Z2043⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2223,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 Z2852 127),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨Z1190,Z3761,Z1190,Z1190⟩,⟨(R u126 Z1539 126),Z4050,(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩,⟨⟨Z334,(R Z2328 u125 125),Z334,Z334⟩,⟨Z793,Z2995,Z793,Z793⟩,⟨Z1286,(R Z3907 u107 107),Z1286,Z1286⟩,⟨(R (R (R Z1796 u97 97) u107 107) u115 115),Z4107,(R (R (R Z1796 u97 97) u107 107) u115 115),(R (R (R Z1796 u97 97) u107 107) u115 115)⟩⟩,⟨⟨Z541,(R (R Z2537 u97 97) u115 115),Z541,Z541⟩,⟨(R u82 Z910 82),(R u126 Z3221 126),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u92 Z1427 92),(R Z3952 u112 112),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z1958,(R (R Z4135 u112 112) u115 115),Z1958,Z1958⟩⟩,⟨⟨Z647,Z2733,Z647,Z647⟩,⟨(R u82 Z1103 82),Z3465,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1478,Z3994,Z1478,Z1478⟩,Z2056⟩⟩,⟨⟨⟨(R u65 Z237 65),Z2242,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z776 u95 95),(R Z2906 u128 128),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1224,Z3826,Z1224,Z1224⟩,⟨(R u126 Z1546 126),Z4058,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨Z345,(R u126 Z2363 126),Z345,Z345⟩,⟨Z797,(R u63 (R u59 Z3023 59) 63),Z797,Z797⟩,⟨(R u92 (R u82 Z1325 82) 92),Z3923,(R u92 (R u82 Z1325 82) 92),(R u92 (R u82 Z1325 82) 92)⟩,⟨(R u98 Z1836 98),(R (R Z4115 u107 107) u112 112),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z550,(R u98 (R u82 Z2586 82) 98),Z550,Z550⟩,⟨(R Z966 u115 115),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u92 Z1432 92),Z3962,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2006,Z4146,Z2006,Z2006⟩⟩,⟨⟨Z653,(R Z2751 u125 125),Z653,Z653⟩,⟨(R u82 Z1115 82),Z3543,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4006 u115 115),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2109⟩⟩,⟨⟨⟨Z300,Z2304,Z300,Z300⟩,⟨Z783,(R Z2911 u128 128),Z783,Z783⟩,⟨Z1235,Z3832,Z1235,Z1235⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z4068 u107 107),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2377 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u63 (R u59 Z3030 59) 63),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u92 Z1369 92),(R Z3934 u115 115),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z1893,(R Z4120 u107 107),Z1893,Z1893⟩⟩,⟨⟨(R u92 Z599 92),(R u59 Z2614 59),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1023,(R u127 Z3260 127),Z1023,Z1023⟩,⟨(R u92 Z1438 92),(R Z3970 u107 107),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2011,(R Z4154 u115 115),Z2011,Z2011⟩⟩,⟨⟨Z659,(R u126 Z2788 126),Z659,Z659⟩,⟨Z1129,Z3618,Z1129,Z1129⟩,⟨Z1527,(R Z4028 u115 115),Z1527,Z1527⟩,(R u98 Z2151 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u59 Z2180 59),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z724,(R u127 Z2841 127),Z724,Z724⟩,⟨(R Z1180 u95 95),Z3733,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1534,(R Z4044 u115 115),Z1534,Z1534⟩⟩,⟨⟨Z328,Z2315,Z328,Z328⟩,⟨Z789,(R (R Z2964 u123 123) u125 125),Z789,Z789⟩,⟨Z1277,Z3899,Z1277,Z1277⟩,⟨(R u98 Z1739 98),Z4076,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2458 u47 47) u64 64),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z902 82),(R u92 Z3112 92),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u92 Z1424 92),Z3944,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u98 Z1943 98),Z4129,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨Z634,Z2727,Z634,Z634⟩,⟨Z1069,Z3460,Z1069,Z1069⟩,⟨(R (R Z1469 u31 31) u61 61),Z3984,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,Z2044⟩⟩,⟨⟨⟨Z184,Z2229,Z184,Z184⟩,⟨(R Z773 u95 95),(R (R Z2883 u55 55) u64 64),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1191,Z3762,Z1191,Z1191⟩,⟨(R u126 Z1541 126),Z4053,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨Z341,Z2329,Z341,Z341⟩,⟨Z794,(R u126 Z2998 126),Z794,Z794⟩,⟨(R u92 (R u82 Z1316 82) 92),(R Z3909 u112 112),(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩,⟨(R u98 Z1826 98),(R Z4108 u115 115),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z543,(R (R Z2538 u97 97) u115 115),Z543,Z543⟩,⟨(R u82 Z912 82),(R u126 Z3222 126),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u92 Z1428 92),Z3954,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z4138 u112 112),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨Z648,Z2739,Z648,Z648⟩,⟨(R u82 Z1107 82),Z3467,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1479,(R Z3996 u107 107),Z1479,Z1479⟩,(R Z2063 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z2271 u107 107) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z777,(R Z2907 u128 128),Z777,Z777⟩,⟨Z1225,Z3829,Z1225,Z1225⟩,⟨Z1547,(R Z4059 u115 115),Z1547,Z1547⟩⟩,⟨⟨Z349,(R u126 Z2365 126),Z349,Z349⟩,⟨Z805,(R u63 (R u59 Z3024 59) 63),Z805,Z805⟩,⟨(R u92 (R u82 Z1329 82) 92),Z3925,(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩,⟨(R u98 Z1837 98),(R Z4117 u107 107),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z555,(R u98 (R u82 Z2587 82) 98),Z555,Z555⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,⟨(R u92 Z1433 92),Z3965,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2007,Z4148,Z2007,Z2007⟩⟩,⟨⟨Z654,(R Z2752 u125 125),Z654,Z654⟩,⟨(R u82 Z1119 82),Z3589,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z4010,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R Z2112 u97 97) u107 107)⟩⟩,⟨⟨⟨Z308,Z2306,Z308,Z308⟩,⟨Z784,Z2948,Z784,Z784⟩,⟨Z1265,Z3875,Z1265,Z1265⟩,⟨(R (R Z1656 u95 95) u128 128),Z4069,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R u127 Z2422 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u63 (R u59 Z3031 59) 63),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u92 Z1370 92),Z3936,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z1894,(R Z4121 u107 107),Z1894,Z1894⟩⟩,⟨⟨Z618,Z2652,Z618,Z618⟩,⟨Z1038,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1038,Z1038⟩,⟨(R u92 Z1439 92),(R Z3972 u112 112),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2019,(R Z4155 u115 115),Z2019,Z2019⟩⟩,⟨⟨Z660,(R u126 Z2794 126),Z660,Z660⟩,⟨(R (R Z1153 u31 31) u55 55),Z3619,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1528,Z4035,Z1528,Z1528⟩,(R u98 Z2157 98)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568194 ok2568194)
