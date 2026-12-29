import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 95667980976156) (lf 155655) (lf 155655)) (lf 15637749897) (lf 827469) (lf 68727329415221)) (node (node (lf 1171471) (lf 12885450816) (lf 1171471) (lf 1171471)) (lf 35737416622125) (lf 999913480378728590) (lf 1056833)) (node (lf 1677910035) (lf 12416622771) (lf 1585337443753263136) (lf 3522875)) (node (lf 4362346525) (lf 1126003273486450842) (lf 132507057873069) (lf 3482023))) (node (node (node (lf 9597689991) (lf 12482723875) (lf 9597689991) (lf 9597689991)) (lf 129204227498123) (lf 7047028745) (lf 8389615731)) (node (node (lf 113811198713999) (lf 15369617486) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 114912858316945) (lf 3244301)) (node (lf 3959660571) (lf 65424767508503) (lf 2007269) (lf 3211591)) (node (lf 1859747) (lf 106115557187765) (lf 7449960495) (lf 3187075))) (node (node (node (lf 2885787659) (lf 16912449571) (lf 2885787659) (lf 2885787659)) (lf 7315234829) (lf 5436448843) (lf 1135045111048913082)) (node (node (lf 97317584773261) (lf 133057014022256) (lf 97317584773261) (lf 97317584773261)) (lf 8855301943827363070096) (lf 1728663) (lf 3178789)) (node (lf 51131384569883) (lf 100617260679318) (lf 16175145129) (lf 3473755)) (node (lf 1368103) (lf 7084401006900703232156) (lf 132506990739664) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 113261912113206) (lf 13624500363) (lf 13624500363)) (lf 61026184060943) (lf 1695823) (lf 1139548160517701820)) (node (lf 10134659219) (lf 133603213631667) (lf 761941) (lf 3457327)) (node (lf 157232310468622) (lf 1531963) (lf 1126029664987136202) (lf 3211625)) (node (lf 3288670247) (lf 106115288670369) (lf 111830139851395168316571698) (lf 286744)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 1867980) (lf 16443662517)) (node (node (lf 5301739535) (lf 128655746220096) (lf 5301739535) (lf 5301739535)) (lf 35737416622097) (lf 5436465229) (lf 3227907)) (node (lf 3691175943) (lf 12685090997) (lf 13060772240729089523746) (lf 3350935)) (node (lf 4362346513) (lf 35738222026805) (lf 139104396091597) (lf 3391859))) (node (node (node (lf 11208351879) (lf 548899) (lf 11208351879) (lf 11208351879)) (lf 129205167022219) (lf 7181295691) (lf 8255332459)) (node (node (lf 927820697673220230) (lf 138552290541646) (lf 927820697673220230) (lf 927820697673220230)) (lf 106114751766673) (lf 131955422773392) (lf 3522833)) (node (lf 221203) (lf 11437512781245968695334) (lf 15571108038) (lf 3342667)) (node (lf 827437) (lf 103916399665309) (lf 62129856946257) (lf 3416479))) (node (node (node (lf 5033287691) (lf 105564793733166) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 7315496973) (lf 114852675792889672658419772)) (node (lf 7674566190327676371080) (lf 32439284424723) (lf 14967005383) (lf 3309861)) (node (lf 121508719730843) (lf 35737953558553) (lf 59930564976683) (lf 3375457)) (node (lf 10846928731713944436742) (lf 9298010295745849426076) (lf 132506722107568) (lf 100065222246416))) (node (node (node (lf 9887797121270329483274) (lf 131953610063926) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11142328842871013457934) (lf 43435743043599) (lf 1056879)) (node (lf 10403111059) (lf 8929061901273753084066) (lf 8389369885) (lf 3162419)) (node (lf 2214830105) (lf 11585104750433446281258) (lf 9224435015574619766954) (lf 3391851)) (node (lf 7046832169) (lf 106115221553312) (lf 134706483716275) (lf 12482723864)))) (node (node (node (node (lf 1335443) (lf 128653330300956) (lf 1335443) (lf 1335443)) (lf 90067113590792198824411146) (lf 1695943) (lf 7986896951)) (node (node (lf 3154239495) (lf 13825065027) (lf 3154239495) (lf 3154239495)) (lf 62126769446953) (lf 62127843434513) (lf 3350935)) (node (lf 100065692762246) (lf 16443154581) (lf 1876069) (lf 3506497)) (node (lf 12886220944) (lf 68723570860085) (lf 9298240007368016167084) (lf 3539315))) (node (node (node (lf 13356032135) (lf 1876003) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 129206509478091) (lf 8255266875)) (node (node (lf 1187857) (lf 16108003440) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 7718199315) (lf 3391773)) (node (lf 102814874558611) (lf 101717107957927) (lf 15570878630) (lf 3490127)) (node (lf 1482915) (lf 139100906021021) (lf 111225898279995991999184976) (lf 3359103))) (node (node (node (lf 10403029131) (lf 15369355310) (lf 10403029131) (lf 10403029131)) (lf 15906349229) (lf 13758980237) (lf 139105067245757)) (node (lf 7674638256168252833928) (lf 92487031301390908245950482) (lf 6241738779) (lf 3309863)) (node (lf 6936696433977169445004) (lf 106115288719541) (lf 109412288176133265261609002) (lf 3490145)) (node (lf 12282306727) (lf 35738221944865) (lf 65428794531891) (lf 113259361976336))) (node (node (node (lf 112709673787531) (lf 12482797626) (lf 112709673787531) (lf 112709673787531)) (lf 97318524510351) (lf 12322920481182758551566) (lf 1720445434587955310)) (node (lf 14161436819) (lf 1482805) (lf 139103053652125) (lf 3424567)) (node (lf 2214797329) (lf 103916399648939) (lf 62129722712109) (lf 3244397)) (node (lf 12416524455) (lf 680003) (lf 133605898215603) (lf 827416)))) (node (node (node (node (lf 2617368583) (lf 11677319203) (lf 2617368583) (lf 2617368583)) (lf 96218878664843) (lf 5436416071) (lf 2007225)) (node (node (lf 96216999387275) (lf 16107044931) (lf 96216999387275) (lf 96216999387275)) (lf 97318524526737) (lf 5436416017) (lf 3547567)) (node (lf 10330428900450345598996) (lf 31339772796951) (lf 958565) (lf 3195205)) (node (lf 811043) (lf 68723839311917) (lf 7584211051) (lf 3252619))) (node (node (node (lf 9740205152083120300038) (lf 16107044899) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315234859) (lf 113263389532298) (lf 16980598971)) (node (node (lf 88520417992845) (lf 16913309820) (lf 88520417992845) (lf 88520417992845)) (lf 8855301943827497320616) (lf 7852433491) (lf 3440927)) (node (lf 102265051635850) (lf 101167352135846) (lf 1621353596925313064) (lf 3162451)) (node (lf 1482925) (lf 139101174472877) (lf 111225898279994892218925104) (lf 3473791))) (node (node (node (lf 11476787339) (lf 138550143057966) (lf 11476787339) (lf 11476787339)) (lf 26941189349415) (lf 15906611405) (lf 139104127525053)) (node (lf 3422740499) (lf 102816485367955) (lf 1558312547454173210) (lf 3309867)) (node (lf 8117414157133615890572) (lf 12416639145) (lf 130307900334251) (lf 3195235)) (node (lf 11745419399) (lf 11806492703664302850080) (lf 65428660052019) (lf 131951059927056))) (node (node (node (lf 112710479126669) (lf 128655343566906) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688270) (lf 114912858267791) (lf 1056893)) (node (lf 99516339626131) (lf 4094107701) (lf 1827023) (lf 3359035)) (node (lf 270353) (lf 138001260109995) (lf 110016824868412175078228012) (lf 3342703)) (node (lf 11879653513) (lf 696387) (lf 1099011914909499570) (lf 16241279000))))) (node (node (node (node (node (lf 548871) (lf 100066027552796) (lf 548871) (lf 548871)) (lf 8560118009301034123400) (lf 827477) (lf 13724904574675183108148)) (node (node (lf 1140973579) (lf 113262583201856) (lf 1140973579) (lf 1140973579)) (lf 62125695688749) (lf 999913480378695822) (lf 3162371)) (node (lf 1677910023) (lf 12685058227) (lf 193522637078560) (lf 3178813)) (node (lf 35736342700049) (lf 1126003273486385306) (lf 139104127639757) (lf 3506545))) (node (node (node (lf 11208302727) (lf 12483584058) (lf 11208302727) (lf 11208302727)) (lf 102816082649227) (lf 12101532530700077023240) (lf 8389615723)) (node (node (lf 113811198697611) (lf 128656685744206) (lf 113811198697611) (lf 113811198697611)) (lf 106114751783057) (lf 132505178595473) (lf 3326221)) (node (lf 237595) (lf 65424633258023) (lf 15638225063) (lf 3342663)) (node (lf 368681) (lf 106115557187757) (lf 7449731119) (lf 3219847))) (node (node (node (lf 5033271307) (lf 16912769148) (lf 5033271307) (lf 5033271307)) (lf 11879686315) (lf 7315497035) (lf 2072701)) (node (node (lf 114909770817677) (lf 138554572243056) (lf 114909770817677) (lf 114909770817677)) (lf 1466419) (lf 1827015) (lf 3195173)) (node (lf 85837127663781805736280084) (lf 1515577) (lf 1925227) (lf 3490139)) (node (lf 30239724216359) (lf 9298023808194401697964) (lf 132506990739632) (lf 9663963152))) (node (node (node (lf 7453250302387237781643) (lf 12214640694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 61026049810471) (lf 61028331806795) (lf 1139544861982818492)) (node (lf 10403094675) (lf 133602945163411) (lf 761933) (lf 3506479)) (node (lf 157232310435854) (lf 33539064487963) (lf 1126029664987136170) (lf 3309929)) (node (lf 3825541159) (lf 106115490054320) (lf 138005152948451) (lf 1335320)))) (node (node (node (node (lf 1335431) (lf 113260167282716) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 1630279) (lf 139104664576181)) (node (node (lf 43433863553039) (lf 131954281152576) (lf 43433863553039) (lf 43433863553039)) (lf 62126769446959) (lf 5436465225) (lf 3260675)) (node (lf 10256632912558071889926) (lf 12416622741) (lf 13060808269526108487714) (lf 3375425)) (node (lf 106113677893777) (lf 35738222026797) (lf 139104396091565) (lf 3424627))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (lf 6862972516324592599178) (lf 5302214667) (lf 1007731)) (node (node (lf 927837190414786698) (lf 15704342629) (lf 927837190414786698) (lf 927837190414786698)) (lf 132504104607917) (lf 131955422757008) (lf 3277077)) (node (lf 3959644171) (lf 11437512781245968695318) (lf 15571108006) (lf 3359055)) (node (lf 827445) (lf 139100906021045) (lf 62129856946225) (lf 3473789))) (node (node (node (lf 2885902347) (lf 11677491246) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 14027432139) (lf 114852675792889672658288700)) (node (lf 7674638247921714299016) (lf 63225878470707) (lf 14966907031) (lf 3326245)) (node (lf 121506840682637) (lf 35737953542169) (lf 61030076801067) (lf 3408225)) (node (lf 100617059377319) (lf 9298023808193998979228) (lf 1990771) (lf 102264245534736))) (node (node (node (lf 9887797121271134789642) (lf 133053121708086) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11142328842871013425166) (lf 61028197556239) (lf 1007735)) (node (lf 12013723795) (lf 8929043885775664726162) (lf 8389369941) (lf 3309875)) (node (lf 2214830097) (lf 11585104750433446281242) (lf 1126029114627145898) (lf 3457387)) (node (lf 7046897705) (lf 869298094524989600) (lf 138005018599635) (lf 12885426200)))) (node (node (node (node (lf 89070240874630) (lf 131951865233436) (lf 89070240874630) (lf 89070240874630)) (lf 90068884478223274941366282) (lf 13893165191) (lf 205616661282870)) (node (node (lf 5301723143) (lf 827459) (lf 5301723143) (lf 5301723143)) (lf 62126769446929) (lf 7583965261) (lf 3449251)) (node (lf 31337759301653) (lf 9002857885867424759956) (lf 827491) (lf 3522881)) (node (lf 319523) (lf 68723570860061) (lf 8855504637150434525356) (lf 3342709))) (node (node (node (lf 13745036271623) (lf 1335397) (lf 13745036271623) (lf 13745036271623)) (lf 3288703019) (lf 113813212455051) (lf 1007675)) (node (node (lf 82209907429036952849072140) (lf 16241279077) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030800529) (lf 12470512450370236071954) (lf 3522845)) (node (lf 102814874558603) (lf 101717107957911) (lf 15168225446) (lf 3539279)) (node (lf 1417385) (lf 106115557138589) (lf 111225898279995991999184944) (lf 3383707))) (node (node (node (lf 11476770955) (lf 128654538260526) (lf 11476770955) (lf 11476770955)) (lf 15906218125) (lf 14832771277) (lf 139105067180253)) (node (lf 1204243) (lf 102816619602099) (lf 5570650139) (lf 3162411)) (node (lf 8117414157133615939732) (lf 12416639157) (lf 109412288176133265261412394) (lf 3514795)) (node (lf 11342766215) (lf 11806492703664571351088) (lf 64329148555347) (lf 9664503824))) (node (node (node (lf 112710479093899) (lf 113262180548666) (lf 112710479093899) (lf 112710479093899)) (lf 97318524477583) (lf 12322920481182758518798) (lf 2056415)) (node (lf 7748434236364146507923) (lf 3825639475) (lf 16913244364) (lf 3506487)) (node (lf 4362346521) (lf 103916399648923) (lf 68726792478765) (lf 3342701)) (node (lf 11342766217) (lf 811075) (lf 1126034063570518226) (lf 1875992)))) (node (node (node (node (lf 4764852231) (lf 11678277678) (lf 4764852231) (lf 4764852231)) (lf 129204361732267) (lf 7047028807) (lf 1908921)) (node (node (lf 113809185431691) (lf 16241279043) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849709) (lf 7583965201) (lf 3383707)) (node (lf 10330428900450345598984) (lf 65424767508531) (lf 1876195) (lf 3227973)) (node (lf 1368227) (lf 68723839311901) (lf 7584211023) (lf 3309943))) (node (node (node (lf 11275411590) (lf 16107462768) (lf 11275411590) (lf 11275411590)) (lf 4094042157) (lf 128656552321162) (lf 16846315755)) (node (node (lf 97317584773263) (lf 131957099724906) (lf 97317584773263) (lf 97317584773263)) (lf 8855234388183685070992) (lf 7852499029) (lf 3473695)) (node (lf 102264984453258) (lf 101167352135830) (lf 1974505) (lf 3277139)) (node (lf 1876141) (lf 139101174472861) (lf 132507057856689) (lf 3506559))) (node (node (node (lf 13624270987) (lf 102266795671606) (lf 13624270987) (lf 13624270987)) (lf 26941189349391) (lf 14832738445) (lf 1139548161054703836)) (node (lf 5570224147) (lf 133603213615283) (lf 1558312547454107674) (lf 3326251)) (node (lf 2214813711) (lf 12953526453) (lf 130307900137643) (lf 3309923)) (node (lf 12282290311) (lf 106115557171377) (lf 63228563054643) (lf 133050571571216))) (node (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (lf 96768768655502) (lf 122609439662223) (lf 8658067521)) (node (lf 10470203538) (lf 7852204085) (lf 193522637176912) (lf 3391803)) (node (lf 532513) (lf 138001260044443) (lf 110016824881924623227781164) (lf 3375473)) (node (lf 15637815465) (lf 630857) (lf 1126033512673722546) (lf 16912449560))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102265050841116) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 11953940565911115726914) (lf 13724936101521842143284)) (node (node (lf 1140973575) (lf 12885729344) (lf 1140973575) (lf 1140973575)) (lf 35737416622121) (lf 999912930287337614) (lf 3187075)) (node (lf 3691192343) (lf 12148170901) (lf 1585337443753263136) (lf 3244349)) (node (lf 2214797329) (lf 1126002723126591642) (lf 139104127639725) (lf 3539313))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (lf 129205167055019) (lf 1663051) (lf 1024123)) (node (node (lf 113811198697607) (lf 131955220676686) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607919) (lf 132505178579089) (lf 3244303)) (node (lf 3959660571) (lf 65424633159703) (lf 15637995687) (lf 3424585)) (node (lf 434217) (lf 106115557187741) (lf 13503521126143666798638) (lf 3375485))) (node (node (node (lf 1812062219) (lf 100067235512366) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 5167996941) (lf 68726792364093)) (node (node (lf 114910844690577) (lf 138554706460786) (lf 114910844690577) (lf 114910844690577)) (lf 32439284441139) (lf 1826967) (lf 3227941)) (node (lf 85837127663781805736280076) (lf 35737953558581) (lf 61030211084363) (lf 3539291)) (node (lf 30239724199943) (lf 9298023808194401697948) (lf 1085497268139327664) (lf 10939924496))) (node (node (node (lf 1155085) (lf 15369420854) (lf 1155085) (lf 1155085)) (lf 61026049810447) (lf 44535523139599) (lf 1056891)) (node (lf 12013707411) (lf 133603213598867) (lf 1024093) (lf 3522863)) (node (lf 157231907782670) (lf 33539064422427) (lf 1062978719843958954) (lf 3342697)) (node (lf 7046766631) (lf 106115490054304) (lf 138005152948403) (lf 11677319192)))) (node (node (node (node (lf 1204363) (lf 10469810204) (lf 1204363) (lf 1204363)) (lf 58827831894059) (lf 43435608825863) (lf 16980549813)) (node (node (lf 3154239499) (lf 133053792796736) (lf 3154239499) (lf 3154239499)) (lf 62125695688721) (lf 7583965263) (lf 3293443)) (node (lf 12282159251) (lf 16443187381) (lf 16309379299) (lf 3408193)) (node (lf 10805805200) (lf 35738222026781) (lf 132507057627309) (lf 3473779))) (node (node (node (lf 11208417415) (lf 13825064995) (lf 11208417415) (lf 11208417415)) (lf 8633859947400709554314) (lf 7181262859) (lf 8255332411)) (node (node (lf 927837190414786694) (lf 15705350250) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833297) (lf 1728595) (lf 3277079)) (node (lf 221195) (lf 11437512781245968597014) (lf 127558517047462) (lf 3408207)) (node (lf 10773348927599370633250) (lf 103916399599773) (lf 62129856716849) (lf 3506557))) (node (node (node (lf 5033385995) (lf 113261375242286) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 14832738507) (lf 114852675792889672121417788)) (node (lf 7674638256168252850316) (lf 63225610002451) (lf 122059885166742) (lf 3162407)) (node (lf 121508719763613) (lf 35737953443865) (lf 61030076604459) (lf 3440993)) (node (lf 11745435815) (lf 1581121) (lf 65428794531939) (lf 105562780467216))) (node (node (node (lf 86321394720907) (lf 138550679928886) (lf 86321394720907) (lf 86321394720907)) (lf 11142328842320922066958) (lf 12322920481182758551622) (lf 1007727)) (node (lf 12013756563) (lf 8929061900174174208146) (lf 8389369933) (lf 3326259)) (node (lf 4362346525) (lf 11585104750433446215706) (lf 1941613) (lf 3506539)) (node (lf 7046766601) (lf 581699) (lf 138005018599603) (lf 548888)))) (node (node (node (node (lf 1105927) (lf 133051376877596) (lf 1105927) (lf 1105927)) (lf 90068884532266470469812234) (lf 13893165191) (lf 2007273)) (node (node (lf 5301985295) (lf 1876035) (lf 5301985295) (lf 5301985295)) (lf 91882494582086001678942224) (lf 5436448785) (lf 3482023)) (node (lf 31337759301641) (lf 1499191) (lf 860261) (lf 3547567)) (node (lf 352291) (lf 68723839311925) (lf 9298226494919463764140) (lf 3162487))) (node (node (node (lf 40133852209159) (lf 15704342563) (lf 40133852209159) (lf 40133852209159)) (lf 4094009387) (lf 129206509461643) (lf 16980599027)) (node (node (lf 82209907429036952849072136) (lf 16242221170) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607889) (lf 16309182611) (lf 3359007)) (node (lf 85772310036618) (lf 101717107859607) (lf 1908841) (lf 3211601)) (node (lf 1482921) (lf 139101174472885) (lf 111225898279995991998988336) (lf 3408255))) (node (node (node (lf 13624254603) (lf 131953073193006) (lf 13624254603) (lf 13624254603)) (lf 8707709976289488486540) (lf 15906513101) (lf 139105067180221)) (node (lf 1812111379) (lf 100617462112403) (lf 8255004699) (lf 3195179)) (node (lf 8117414157133615939724) (lf 106115288719529) (lf 109412288176132714901618730) (lf 3539297)) (node (lf 100617059360903) (lf 11806492703664571351072) (lf 64329148424243) (lf 15369109520))) (node (node (node (lf 112711552835723) (lf 12483076154) (lf 112711552835723) (lf 112711552835723)) (lf 96218744414351) (lf 12322920480632667160590) (lf 2048222)) (node (lf 1220629) (lf 4094074931) (lf 14832730268) (lf 3522871)) (node (lf 270361) (lf 138001394393259) (lf 68727060930605) (lf 3162479)) (node (lf 15637749927) (lf 598083) (lf 1126034063570518194) (lf 15704342552)))) (node (node (node (node (lf 2617434119) (lf 12214255651) (lf 2617434119) (lf 2617434119)) (lf 102815948431499) (lf 4899528713) (lf 16376463544)) (node (node (lf 96216999387271) (lf 16912449603) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783081) (lf 101553901283135817486237712) (lf 3178761)) (node (lf 10330428900450345582600) (lf 31339772698647) (lf 1908965) (lf 3293509)) (node (lf 1400995) (lf 95509714816837451367415836) (lf 7584210991) (lf 3342711))) (node (node (node (lf 1138699) (lf 16241279011) (lf 1138699) (lf 1138699)) (lf 7315267629) (lf 128656686538890) (lf 16846315707)) (node (node (lf 114909770817679) (lf 133056611369066) (lf 114909770817679) (lf 114909770817679)) (lf 8855301943827497320592) (lf 1827027) (lf 3490079)) (node (lf 1286173) (lf 828762948696850582) (lf 16175145129) (lf 3359067)) (node (lf 1876149) (lf 139100905971869) (lf 132507057660081) (lf 3539327))) (node (node (node (lf 11476885643) (lf 105565330604086) (lf 11476885643) (lf 11476885643)) (lf 61026184060971) (lf 15906480269) (lf 1139548161054703804)) (node (lf 3422773267) (lf 133602810945683) (lf 1558312546783019034) (lf 3359023)) (node (lf 1812127759) (lf 12953526441) (lf 138004481728715) (lf 3342691)) (node (lf 6715398561535624495238) (lf 106115557171361) (lf 111830139851395719213367378) (lf 138548129792016))) (node (node (node (lf 918820095555379338) (lf 133053390143546) (lf 918820095555379338) (lf 918820095555379338)) (lf 96218677297294) (lf 999913480378728646) (lf 1056881)) (node (lf 12080816274) (lf 4094074901) (lf 193520221159456) (lf 3440955)) (node (lf 35736342732825) (lf 846779546229620890) (lf 139104396091627) (lf 3408241)) (node (lf 12416524425) (lf 696393) (lf 2007157) (lf 10469269532))))) (node (node (node (node (node (lf 1138823) (lf 105563585773596) (lf 1138823) (lf 1138823)) (lf 32438747504683) (lf 1876173) (lf 16980549875)) (node (node (lf 3154255887) (lf 15369502784) (lf 3154255887) (lf 3154255887)) (lf 62125695688745) (lf 1712209) (lf 3195139)) (node (lf 3691175955) (lf 16443154611) (lf 1859683) (lf 3277117)) (node (lf 4362346521) (lf 1548349) (lf 130307900154029) (lf 3359091))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (lf 129204361715851) (lf 5302231115) (lf 8389615675)) (node (node (lf 783705509597364358) (lf 133054732320846) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030849681) (lf 114912791199888) (lf 3490065)) (node (lf 3959644179) (lf 11437233557518980268054) (lf 15235342503) (lf 3293515)) (node (lf 827433) (lf 139101174472891) (lf 1974385) (lf 3391869))) (node (node (node (lf 2885804043) (lf 102266258800686) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 7315628109) (lf 114852675792889672658419804)) (node (lf 6493974569610265067656) (lf 63225610018867) (lf 1630359) (lf 3260709)) (node (lf 121506840682651) (lf 35737953558569) (lf 61030211084331) (lf 3318163)) (node (lf 10846892702916925472774) (lf 9298023808194401632412) (lf 132506990543024) (lf 95667175669776))) (node (node (node (lf 42333143965709) (lf 128655075131446) (lf 42333143965709) (lf 42333143965709)) (lf 11142328842871013457958) (lf 61028331806735) (lf 1056887)) (node (lf 14161191059) (lf 6863008549520194945170) (lf 761885) (lf 3211569)) (node (lf 1318945) (lf 67624059232283) (lf 1126029664986939562) (lf 3359083)) (node (lf 3825606697) (lf 106115489988768) (lf 134706483716307) (lf 12214255640)))) (node (node (node (node (lf 1335435) (lf 15369207836) (lf 1335435) (lf 1335435)) (lf 58827026554891) (lf 1468213065706651654) (lf 1135041812513980596)) (node (node (lf 5301723147) (lf 138551351017536) (lf 5301723147) (lf 5301723147)) (lf 62126769446957) (lf 5436465169) (lf 3326211)) (node (lf 12282159239) (lf 16443220149) (lf 1089999767986790562) (lf 3473729)) (node (lf 12886220956) (lf 68723839311931) (lf 139104127393965) (lf 3506547))) (node (node (node (lf 13355901063) (lf 13825761358) (lf 13355901063) (lf 13355901063)) (lf 8633913990596238000266) (lf 99740291179273090748661770) (lf 1007723)) (node (node (lf 927837190347636870) (lf 16107044965) (lf 927837190347636870) (lf 927837190347636870)) (lf 106114751733905) (lf 7718215763) (lf 3522841)) (node (lf 483355) (lf 11437512780695877238806) (lf 127558517047462) (lf 3457359)) (node (lf 1417379) (lf 139100906021037) (lf 62129722499121) (lf 3539325))) (node (node (node (lf 9597722763) (lf 11677769774) (lf 9597722763) (lf 9597722763)) (lf 15906250925) (lf 15906480331) (lf 139105067245805)) (node (lf 7674638256168252850312) (lf 63225878437907) (lf 8255152203) (lf 3211559)) (node (lf 121508719730829) (lf 11511025036863824265240) (lf 109412288176133265261609034) (lf 3473761)) (node (lf 100616656707719) (lf 35738222010417) (lf 65428794531923) (lf 9664225296))) (node (node (node (lf 95117487743115) (lf 105565599039546) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510375) (lf 12322785372643846045710) (lf 974959)) (node (lf 14161240211) (lf 8929061901273685835922) (lf 8389369885) (lf 3359031)) (node (lf 270365) (lf 11585104749883086422042) (lf 68727060930667) (lf 3539307)) (node (lf 11879653543) (lf 614467) (lf 138005018468531) (lf 13825064984)))) (node (node (node (node (lf 1543626759) (lf 138548935098396) (lf 1543626759) (lf 1543626759)) (lf 102816082665643) (lf 1630343) (lf 16443580601)) (node (node (lf 81605370723237347941498886) (lf 15704342595) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 106114751783085) (lf 7583965257) (lf 3514795)) (node (lf 10330320810210796666888) (lf 31339772796967) (lf 893029) (lf 3178821)) (node (lf 417827) (lf 35738221912093) (lf 9298240007367613317292) (lf 3211639))) (node (node (node (lf 40133852274697) (lf 15704809578) (lf 40133852274697) (lf 40133852274697)) (lf 3020251149) (lf 128656686547147) (lf 16980599019)) (node (node (lf 82209907429036952849055752) (lf 16912449637) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7084346957107568115856) (lf 16242073746) (lf 3408159)) (node (lf 102265051635858) (lf 100617327796375) (lf 62129453998121) (lf 3244369)) (node (lf 1876137) (lf 106115557073053) (lf 111225898279995991730552880) (lf 3441023))) (node (node (node (lf 10403045515) (lf 133052584837166) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 14027432077) (lf 139104664527037)) (node (lf 1812127763) (lf 133602945179827) (lf 1558312547454173258) (lf 3244331)) (node (lf 8117414155484147122316) (lf 12953526455) (lf 138004616012003) (lf 3162467)) (node (lf 12282355879) (lf 11806492703664571285536) (lf 65428660183123) (lf 128652524994576))) (node (node (node (lf 95118293082253) (lf 15369453626) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 114912858300559) (lf 8658067569)) (node (lf 10182981059645553156114) (lf 7852171315) (lf 16913244316) (lf 3211577)) (node (lf 4362346513) (lf 102816351084699) (lf 110016382146554406048989228) (lf 3285391)) (node (lf 12416589993) (lf 630851) (lf 1126034063570387122) (lf 16107044888)))) (node (node (node (node (lf 4764917767) (lf 12215148598) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 7047094345) (lf 2056315)) (node (node (lf 113809185431687) (lf 13825253454) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 132505178595533) (lf 3195149)) (node (lf 1269787) (lf 65424767508519) (lf 1941733) (lf 3342661)) (node (lf 1466531) (lf 95509714830349899516968988) (lf 7449960527) (lf 3449251))) (node (node (node (lf 1812045835) (lf 16241680498) (lf 1812045835) (lf 1812045835)) (lf 7315365933) (lf 1679437) (lf 16846250171)) (node (node (lf 114910844559503) (lf 138554169589866) (lf 114910844559503) (lf 114910844559503)) (lf 8855301943827497287824) (lf 1728711) (lf 3522847)) (node (lf 33537051025429) (lf 101167352037526) (lf 1908905) (lf 3391835)) (node (lf 1026919682631073954) (lf 139100905906333) (lf 132506789224625) (lf 9663873040))) (node (node (node (lf 13624369291) (lf 12214362166) (lf 13624369291) (lf 13624369291)) (lf 26941189316623) (lf 8707854109071898132620) (lf 1139548161054572732)) (node (lf 5570256915) (lf 102816619585683) (lf 1810525) (lf 3408175)) (node (lf 157232310468630) (lf 864792845495992488) (lf 138004481728683) (lf 3178857)) (node (lf 1384489) (lf 106115557105825) (lf 111830139851395719213367346) (lf 10469212184))) (node (node (node (lf 918828892453707914) (lf 138550948364346) (lf 918828892453707914) (lf 918828892453707914)) (lf 1450033) (lf 936862535504150670) (lf 8657969217)) (node (lf 1237015) (lf 7852236853) (lf 193522637176864) (lf 3506491)) (node (lf 2214830105) (lf 1126003273486450858) (lf 132507057873101) (lf 3457393)) (node (lf 15637881001) (lf 827465) (lf 68727329415253) (lf 10940022812))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2122463c5170af1 0x1f32464c28d0526 0x232646487c70516 0x232e246859b08d9) (w 0x1ad2466c08704d1 0x233e38586b58f66 0x1ecc38548d182be 0x235602c80a691a7)) (q (w 0x28446bc4a10901 0x1c4e34c871291b3 0x1af41ec86970e21 0x237608f838091b7) (w 0x1b7246fc50d0a51 0x5ec28148e18f66 0x239635a874891c7 0x1ec433848e782c6))) (q (q (w 0x1ecc3a448e98d36 0x1d243d987b091d7 0x140c477c67111db 0x1be63d986f891e3) (w 0x1b72479c1890a05 0xd0c19d48f591a6 0x23e6225840891ef 0x1ecc3bd48fb8906)) (q (w 0x23fe250840891fb 0x1dc2480c6990d7d 0x10142bc871b0f32 0x1a9e3a986a68af3) (w 0xe0a481c22504f9 0xa2c1ec4905840a 0x24262738812920f 0x1ef23ddc7bb0ce1)))) (q (q (q (w 0x1afe35f86710d32 0x242e37087810d75 0xcea486c38d1025 0x614281490f81fe) (w 0x4bc0b049118936 0x121248ac17b1227 0x74443448fb91f6 0x24661068268922f)) (q (w 0x246e0cf82e50025 0xb4436087a10dd1 0x10cc23e46e9835a 0x24761c783d28867) (w 0x10ca011c0230075 0x16c2b344338ce6 0x242c0b0491f84f2 0x5841c388dc9243))) (q (q (w 0x1a5438586bb07aa 0x237636e86e10d36 0x248e0ba810502c5 0x1972492c30105cd) (w 0x1c2a493c2450492 0x15f42e049298df2 0x24b629d85c29257 0x17da497c1d70a55)) (q (w 0x233c0b149318c0e 0xe9443f493387ae 0xec44374935911e 0x1d2a49ac9350776) (w 0x1d4249bc7a70f52 0x24ee38889398ea6 0x1e04397493d8a02 0x1cc63a987308e5f))))) (q (q (q (q (w 0x1a4c378493f8dc6 0x1bc647285008d27 0x25063d387a90e19 0x1d244a1c7b30e79) (w 0x251e312887e928b 0x1bea4a4c6970dfd 0x253635b894b8f52 0x21ba4a4c9490e85)) (q (w 0x250c3d2494f8d02 0x254e421801292a3 0x4a413c8270025 0x1a4438f48239046) (w 0x11f24aac6cb080a 0x1edc33849578822 0x25660eb82768f6f 0x9ac370c6950dc1))) (q (q (w 0x1b74135495b8e1e 0x3409b46dd8d36 0x1ecc37741378272 0xb0c1b541398e16) (w 0xcb434b86f28ddf 0x148432d46f38d7a 0x1a4c35c495d8a3e 0x16dc34c878492bf)) (q (w 0x207e40f801292c3 0xf9a4b1c6990dc9 0x259e1dc8965852e 0x1e9a4b4c1d70681) (w 0x1a5c35e47a78f52 0x1a5c3a885008d7b 0x25ae14b81be8d2f 0x10124b6c6210c95)))) (q (q (q (w 0x148432e496f8e2e 0x210c0df49718a3e 0x166c44148439172 0x1a4436549739116) (w 0x15c13e4691835a 0x3b419880130d97 0x25d610b838306fe 0xdfa4b5c29d12d5)) (q (w 0x25de1d183e30486 0x146c4bcc5210be9 0xe0402e837e92f7 0x9ac470874892fb) (w 0x260649d83d692ff 0x17024c1c22504ed 0x8942b349858b12 0xa941f149878c7e))) (q (q (w 0x262e30385f49313 0xf5a4c6c50d0ac5 0x75c13d498f92b6 0x264e3d9872a9323) (w 0x1ea439f49958e92 0x266629d88c2932f 0x1aea4cdc4110905 0x267e239899d8e5e)) (q (w 0xf9a4d0c53b10a9 0x67c19c49a38556 0x267c0b149a58336 0x16c05349a7914a) (w 0xce24d4c48308fa 0x18cc43c49ab8606 0x26ac4b549ad8c5e 0x14c24b5c9a503ae)))))) (q (q (q (q (q (w 0x75c13e49a583ae 0xe3c1c688169357 0xf5c46987b0935f 0xe3443e49b18ce2) (w 0xe6c45f49b3902a 0x168c44149b59022 0x58a4dcc849136f 0x1b2c1c148db91b6)) (q (w 0x4a365c6730446 0x20bc00949bb9036 0x146c29085f2905f 0x26fe1118278937b) (w 0x242c0b149c18146 0xefc0ab49c384d6 0x179417649c589e2 0x1afc0b149c7860e))) (q (q (w 0xe84169837e9393 0x1474290861c9397 0x121422584aa939b 0x1a543bf49cf8906) (w 0x22ec2d0885493a3 0x16742cc885293a7 0x159c28749d393a6 0x9442b349d580be)) (q (w 0x11542cb49d7848a 0x1ecc3b349d98a3e 0x277614483d893b7 0x1e2a4efc95b07b1) (w 0x1ecc3c3478b8f3e 0x1ece16f83808f0f 0x16524f0c1f7056d 0xc241c049e38a3e)))) (q (q (q (w 0x24a41b549e58602 0x1e8434149e787aa 0x6b400286c113d3 0x83e104820f13d7) (w 0x9b23c4c7a90f11 0x23d41eb49ed841a 0x1a0c00249ef84d2 0x1d9c2a946838d0a)) (q (w 0x1d9e3d3877c8d0b 0x120a342c69b0d09 0x90c117469b805e 0x1bec3d486de8efb) (w 0x24a6494836c8df7 0x1c024f8c34910b5 0x1be43d246998d32 0x17402f856a8e03))) (q (q (w 0x27d625385c693e7 0x27de02c805b0ad5 0x16dc395c8fd0e55 0x1a5634a870e91fb) (w 0x1dfa4fcc20504f9 0x15f432d46958d2a 0x27ee16585e08eff 0x4e61ea81390655)) (q (w 0x196a4fec7810ed5 0x9e24ffc661061e 0x9e2500c2450496 0xb2c1b54a0383de) (w 0x281e1068552940b 0x164a3b4c7a90ed1 0x15b43304a098b7a 0x1a641b44a0b870e))))) (q (q (q (q (w 0x1c5c3d08738941b 0x283e1d3865e8e73 0x222a508c27f0b69 0xa243ec4a138b92) (w 0x95c1458a1590aa 0x28564648a14942f 0x133250cc56f0c99 0x15bc2da4a1b8822)) (q (w 0x287e2088484943b 0xb02510c393100d 0x92c1e04a238372 0x289e20984cc944b) (w 0xaf2514c20d10dd 0x154a15ec2bf0366 0x18fc2b042bf93fa 0x1b964b086e49457))) (q (q (w 0xf9a3f1c7e30025 0x1c5a4b0c3e90612 0x1c5e202800513d2 0xb1616282c913d5) (w 0xe12164c2e10681 0xe8c1c149e985c2 0x25564aa81ac945b 0x28be1f4824b07c9)) (q (w 0x28c633c8681111d 0x140a519c98109fd 0x1d4c3c14a358936 0x19ac3328138946f) (w 0x28e647284fe8273 0xb842fd4a3b82be 0x1ea435b4a3d8c7a 0x23be47784fe947f)))) (q (q (q (w 0x135c520c9970f69 0x10ac38b4a438ce2 0x257c0b14427884e 0xe6c1ea4a458656) (w 0x11642ca4a478cf6 0x292615885c28b2b 0x1234238899509f5 0x15bc2a74a4b8b36)) (q (w 0xea526c6230b32 0x14ec2e44025804a 0x2946097815e949f 0x294439fca3f0e7d) (w 0x136a51fc12f09b6 0x294e31784290246 0x17242e0824f0b29 0x1dac3c087408b2b))) (q (q (w 0x1e062c684088ed7 0x11542b24a558b86 0x12da52bc8f90812 0xc3c1bf4a598c76) (w 0x23942814a5b860e 0x123c52fc16114bb 0x4840af4a618112 0x299631e867494c7)) (q (w 0xea533c6350cb5 0x8606880cd0042 0x136a50dc4f91435 0x9f2534c62509ca) (w 0xa44d44a039406 0x15c2404a6b8906 0x251427f4a6d80be 0x1e3a538c4d914df))))))) (q (q (q (q (q (q (w 0x29ce3a185dd0ea6 0x10bc34787090e51 0x28dc3a84729800a 0x28de17085f48ea3) (w 0x17da53ac16707a9 0x26542364a778586 0x29da53dc50314f3 0x29740af4a778bfa)) (q (w 0x29fe24685b094fb 0x2a060e8853d0a55 0xf92541c48d10a9 0x1d2c27f4a858776) (w 0x1ed63da8670950f 0x2002544c4ef11dd 0x13944774a8b8762 0x1c7e38f8404951b))) (q (q (w 0x2a32547c7a50c91 0x25043264a8d8c4a 0xe3c0c383d51523 0x1ec447584fa9527) (w 0x23ae114891a8f63 0x2a56173800d0455 0xdbc54bc6990f79 0x1c4c5234a998ce2)) (q (w 0x1c5437a4a9b8eaa 0x19c419587bd0deb 0x2a7e243847c953b 0xdaa550c18711dd) (w 0x1d4427d4aa38726 0x1cac2d84aa58b62 0x582553c48d1196 0x16d2554c50111ca)))) (q (q (q (w 0x12345524aab891a 0x7444758a94955b 0x14fc294852b0062 0x17ec2b58307037e) (w 0x113c2c3850d0be6 0x18ec428881b0812 0x2a564a2850091d7 0x2ab2557c1f7067d)) (q (w 0x13e4294884d0a6a 0x7442954aad8992 0x17d2559c53f1563 0x102255ac60905ae) (w 0x1c6c2024ab78b06 0x2ae631d86748e37 0x13e4556859b1099 0x2ae442a850d0ada))) (q (q (w 0x23ac55b885909ca 0x1d9c32348eb90a2 0x10542994aad8b62 0x2af62bf84089577) (w 0x2162475c85111d6 0x21444758ab70cf2 0x2afe1ab833e91d7 0x299a560c12f108d)) (q (w 0x186419d4ac38c0e 0x2b1e097836e958b 0x17da564c1890f8d 0x136a565c60905ae) (w 0x1c742024acd825e 0x2b3e31286708e3b 0x19c2568c5070be5 0x265428047b18f62))))) (q (q (q (q (w 0x211a569c08908e2 0x2a2e09781231516 0x1d0a39cc7390809 0x2a5c33847438ea6) (w 0x1cf6469873c8ea7 0x10e2469ca9b09fd 0x2a5e2b1856100c2 0x21623a9c75306d5)) (q (w 0x2a6e26f84e50cb6 0x139456788ed0a01 0x2b3e1c383e291db 0x29063388a4109b1) (w 0x8aa56ac3a50701 0x192a56bc371048a 0x21241c783690e02 0x90c10f83e3108e))) (q (q (w 0x206c29f8617037e 0xb0c2fe820510a2 0x130c2944ad9860e 0x2164272862515b2) (w 0x18456b85f30cc2 0x113440d898d0bf6 0x14342b088510812 0x18ec33a863b11d6)) (q (w 0x2b6e29d85c095b3 0x198442c867710aa 0x2144204844d0896 0x206c2fd806115ae) (w 0x14344c6856115b2 0x58240dc8eb0c76 0xd241ec4ad78112 0xcec016833895b3)))) (q (q (q (w 0x2244cf816095bb 0x8e0f98022933f 0x772176c19f05d9 0x148430741dd8336) (w 0x143e0d0850e8c1f 0x8aa175c19f05d5 0x674117422b833a 0x8b60ce822c845f)) (q (w 0xba2177c19f05dd 0x67c17342e9833e 0x164e28f859285cf 0x16422cbc51f0b2d) (w 0x67c49245918a3e 0x271e0cf89c6924b 0x28524abc4f912ad 0x6743be4a15879a))) (q (q (w 0x263631d898c8efb 0x238a109c1950425 0xfb420748e38d02 0x10be1f7842e881f) (w 0x14e210ac1950429 0x146430245398a2a 0x180e28c86028c0b 0x15ea168c19705a1)) (q (w 0x145c2bb457b8a2e 0x12ce1f884b28aef 0x722108c1950421 0x64c0e341c98326) (w 0x142e0cc850a838f 0x2712284c1990a11 0x13e451349c580f6 0x282628f8a08944f)))))) (q (q (q (q (q (w 0x28d2488c67d1221 0x65c3744a358cfa 0xf6e1ed896a8dd3 0x2a9a4b5c67d1495) (w 0x18cc51f4a4b8cfa 0x1ca61f78728947f 0x83a4eac1a113a9 0xfbc213420f832a)) (q (w 0x28ce3408a32884f 0x25d2552c67d1549 0x1a340024975835e 0x1a3e34780048d1b) (w 0x12343c6870009 0x1a2c00246898d12 0x1a2e36081ac800b 0x6b2360c6c30359))) (q (q (w 0x1b1c0d646c38d8a 0x6b636481ac8d8b 0x108a202c7190809 0x1de42d244238e4a) (w 0x16963ba85a48d8f 0x184a364c7970c25 0x1e7430947198f36 0x184e3ca86128e4b)) (q (w 0x19c23bac7bd0ce1 0x1ea435846718f72 0x108e3cf84228d63 0x1aba354c7150d51) (w 0x1c5435946af8e2a 0x1c563d087568d67 0x1b4a366c7a10d99 0x1e842d246d38f42)))) (q (q (q (w 0x184e3d086128b4b 0x1a7a3abc7a30eb1 0x1e8c36a469f8f46 0x1a1e3d186868dab) (w 0x1012360c7a30d81 0x1e6434444058f46 0x1b0e3cc86c28d13 0x1238dc7990e35)) (q (w 0x1ddc36240058eee 0x1c9e3a387268d8b 0x1c72346c7470d19 0x1c24351471d8e8e) (w 0x1b6e38486da8d47 0x1a3a376c7090dd9 0x66c009468f8e12 0x6c60d880128337))) (q (q (w 0x4a0d0c1a10025 0x67c009419d833a 0x6be0d78012833f 0x4a384c82b0025) (w 0x20fc00947479066 0x1dde41d80128eb3 0x4a3bcc7ff0025 0x1f140094795906e)) (q (w 0x2e00581be8027 0x6fa007c00f037d 0xfcc28540118022 0x14261f98508837f) (w 0x14220dfc513037d 0x146c28745098a26 0x143e22a8a088a17 0x292a3cbc67b1239))))) (q (q (q (q (w 0x1744ea47998b36 0x1e760bc8a608f37 0x23b23cfc6791519 0x189c54947a18cf2) (w 0x1ea64cb872c8f47 0x24923dcc1251545 0x2c0cf47bd8666 0x17411647c5801e)) (q (w 0xe04122822c8fff 0x23a4385482b870a 0x20de38983d69067 0x58241dc3650aa5) (w 0x1a34375483f8e7e 0x70419f46eb85a2 0x24764ce816091db 0x16c21d492588ea))) (q (q (w 0x278a4eac48308fa 0x28262e085c9049e 0x2934525c9fd0ce1 0x2986429885513a6) (w 0xf9a546c3990d21 0x13a45294a93876e 0x2a9e2568ad09547 0x1932548ca9107ad)) (q (w 0x20cc1ec4ad1870e 0x10a44ab884c9067 0x2c4dd4adf884a 0x17da570c00f0022) (w 0x2b961618ae3895a 0x124448ec91d08e1 0x14ec2ca4ae78112 0x23de16188f695d3)))) (q (q (q (w 0x17242b6827f1521 0x1982548c53b0b82 0xd0c5674aeb874e 0x43408789ba959f) (w 0x2bbe20b84cc95db 0x2bc63dd86bd02bd 0x2bce13f838707cd 0x11b257ac4b1084d)) (q (w 0x1c4c1ea4af78816 0xd6c1ae8ae095f3 0x175426c4afb90a2 0x284257ec64b0f72) (w 0xec432f4a118ada 0x196c2b685b095ff 0x2c0e014819a9603 0xaea487c2c3121d))) (q (q (w 0x2c161f483e50496 0x2c1e15583a307cd 0x25b2584c56f0b61 0x17642e787b90e02) (w 0x170a380c4e90c56 0x49457e47b98b02 0x1a542db4afd89d2 0x13a426c4b0b87b2)) (q (w 0xc3c3304b0d8246 0x18ac53984d6961f 0x55407180fc94e7 0xac2664b1182b2) (w 0x2c560ba87e49627 0x10a4066808108e1 0x214c424827f142a 0x160c22a83bb0b6a)))))))) (q (q (q (q (q (q (q (w 0x197c400856d08ba 0x13ec26f84e71536 0x23a439889390ef6 0x2154246859b0f76) (w 0x2c662268560962f 0x9fc2528ac907ad 0x23ca564c5c30b82 0x129438887c71272)) (q (w 0x2b82479c5c11592 0x121c4794ac990a2 0x2124564853d0b82 0x182c1c383bb077e) (w 0x137c2c48a9b0cc2 0x28ca479c4e71002 0xed44248ae18302 0x14f413f824b1592))) (q (q (w 0xe1c2e085c71002 0x299c32e845309e2 0x1ce42594b1b8b12 0x167c2148a428e73) (w 0x2c7600d840e9487 0x12342cd84711196 0x166c24687b0963f 0x6c34787228f63)) (q (w 0x11c458f84b1008a 0x18ac26b84db1196 0x13c42044b1f891a 0xeec591c6611643) (w 0x5bc0bd88011092 0x2c8c4004b2590a2 0x2a2e42881231516 0x12b42b0842509ad)))) (q (q (q (w 0x1dca593c81b0a1a 0x2a2c26d4b298d22 0x2cae27d87491286 0x191a596c18707a9) (w 0x1dc42bb4b2f8ade 0x2cce15a83e69663 0x2c762388b1d08d9 0x2c7259ac2b50b91)) (q (w 0x1cec39084b307fa 0x6c06f80050d0e 0x11c426d84d7008a 0x1d244c9894308da) (w 0x14342b040df89f6 0x2c7630585f48e43 0x1c7259bc1d1067d 0x43c5774b398916))) (q (q (w 0x2cf634887649677 0x192c59fc93709fd 0x2d0e49d84fe9683 0x3fc5a2c90102bd) (w 0x2d261d38382968f 0x2a5a570c38d15c1 0x2d2e2868721089a 0xe0c5a6c30305d5)) (q (w 0x1bc40af4b4f870a 0x2d4e161832a96a3 0x8a45aac1330705 0x2d661c789b096af) (w 0x1ffa5adc83b09b5 0xe0a5aec3810486 0xb8419c4b5f843e 0x2d8e348879296c3))))) (q (q (q (q (w 0x18725b2c2b507d1 0xf5432583430bfa 0x1d543a587130f4e 0x2a4654884870a02) (w 0x2d9e36186d70425 0x2002548c53b1521 0x1a5c3dd4a85950a 0x2da61ab83e28d2f)) (q (w 0x14ac294803103b9 0xcfc18082ec8063 0xd0c1ec4b6b8682 0x2dbe1a1861c96db) (w 0x2db25b8c57f0ac1 0x114c2044b6d8e26 0x2dd62bf85c096e7 0x2dde2c289d70cc1))) (q (q (w 0x1eec49c8b150a05 0x21225bcc59b091a 0x140c5248755106e 0x9fc12584871592) (w 0x17043068b25070e 0x1dfc29d86610b86 0xe3c1ea48378afa 0x2dee292833e964b)) (q (w 0xcf25bec38f07ad 0x18545804b7f8586 0xd4c30e4b018a6a 0x1a343684b818c1a) (w 0x16141d786608da3 0x18341d5865e9707 0xe0c07682ea970b 0x2040654b8786fe)))) (q (q (q (w 0x2e2e2d7864c9713 0x1b4e34586d30421 0x26ea5c6c5350a51 0xb7c1a047b38f66) (w 0xea41698380971f 0x2e4e1df86609723 0x26825cac6370b0a 0x174c55649a18b36)) (q (w 0x2154530848d0ade 0x139452184290b3e 0x14ec42988570c56 0x276c52645d38a6a) (w 0x16c4556877b0b9a 0x14ec42a848d0ade 0x215c31585350ba6 0x139442984290b3e))) (q (q (w 0xef41df8ac88ba7 0x2ab6097821094c3 0x1704294848715ed 0xfc38b4af790aa) (w 0x11bc0598033083a 0x12bc2588089016a 0x212c4278a6909ae 0x2144204843f1032)) (q (w 0x215c31587e5030a 0x250c4c987550d52 0xfe27284fb0e92 0x2b0238bc4af15e9) (w 0x2bd642888f91456 0x17842ff80dd084d 0x109e38b862b0bba 0x1364213850715e9)))))) (q (q (q (q (q (w 0x2d401980370e2e 0x250c3c3803f08d6 0x1d543a481850d52 0x129413f84fb0f8e) (w 0x15fc2e085c3090e 0x2064427859f10a6 0x10243d888550a76 0x18ac27287e510a2)) (q (w 0x129459a403390ae 0x61c0c288490f8e 0x10243f280330f3e 0x21443d888550a76) (w 0xce27288570c56 0x46c08b82f901ed 0xde07f812302b6 0x56c0ae83cf0235))) (q (q (w 0x25b41c383e31092 0x11b458f85cf083a 0x212c4b58a6909ae 0x1abc337862b1032) (w 0x1d244a189930eaa 0x123427d874b0f4e 0x57a01fc27f09ca 0x2dec26640f781fe)) (q (w 0x45c0ba80f6822f 0x19d208dc4ad09a6 0x1364560815b8c7e 0x46e42b862b0236) (w 0x1584213c523067d 0x109408d8673098a 0x250c4e885b7007e 0x1d243a7856d1202)))) (q (q (q (w 0x123427d8aa50eaa 0x186c2e9853b10aa 0x211433784e50a6a 0x215c01987e50c22) (w 0x25bc20e8036807f 0x1a0c266896d0d56 0x173c25784b1000a 0x102c00d8045095a)) (q (w 0x11b42388a6909ae 0x1abc4c989430f4e 0x13ec3aa87490e96 0x18ac40c884b109e) (w 0xcea01bc66f09ca 0x14a442384c705a6 0x142c519838f06a6 0x15fc13f82b31592))) (q (q (w 0x10242e085c9055a 0x2cd4424818710a2 0x21543e3811b8fca 0x174e243848d091e) (w 0x25b41c38b570f65 0x47c2e78801108e 0x142c0ed8123025e 0x14a42988a6909ae)) (q (w 0x18ac01b86730986 0x250c42b8611108a 0x13ec3a587a70e92 0x14dc211403789ca) (w 0x1c6c3618035081a 0xe4410986d70d12 0x191c4b6836f0aea 0x12bc25885d909a6))))) (q (q (q (q (w 0x2064425884f0b9e 0xd621584290c56 0x13621c8c38f1465 0x18ac01a840d825e) (w 0x1f944288409087e 0x1d5434c874d10ae 0x1d2c3d387491286 0x2942211c4e509f6)) (q (w 0x2b24183833b01fe 0xd5c52482ab0c3a 0x1f1c0c28b7d1092 0x170c2e0827f094a) (w 0x211c21188550afe 0x1d54480871302b6 0xdc214885309f6 0x139430888450ba6))) (q (q (w 0x102421f87e5007e 0x108e019885110ae 0xcec0e882d31591 0x8a410f8aed067e) (w 0xe0c2b68ad08857 0xd4c56444d38ace 0x159c215c21f0856 0xd432388470ada)) (q (w 0x1844422862b0b9e 0xd62148853084a 0x4bc423842b09a5 0x129408d442b823e) (w 0x2b5c01a87c710aa 0x7440ba842b09b2 0x108c33984c30a62 0xdc212842910a6)))) (q (q (q (w 0x240434c89430f4e 0x1d543a4874b0e9a 0x1f9401f85d309f6 0x18444228409087e) (w 0x18ac42884e50066 0x18dc33a403390ae 0x155436c8aac806b 0x11425885d70d1a)) (q (w 0x11b426d84d70036 0x1d244c9894313b6 0x25ac55284fb0ae2 0x19bc31588191096) (w 0x59c0644037891a 0x244428180810f8e 0x264c49c802308e2 0x102c3bd87830a66))) (q (q (w 0x117422a87990b62 0x200453086630ada 0x142c01b84df09ce 0x2154246803510a6) (w 0x14d430a853b0a7e 0x1024337803310b2 0xde42b87e510a2 0xfe019803510b1)) (q (w 0x14a4205817514f5 0x215208dc66f0fca 0x46c243848d130a 0x216401b803f0a16) (w 0xde42884090066 0x2c0426f84591655 0x1234281874f13a2 0x2144204853b10aa))))))) (q (q (q (q (q (q (w 0x139c5ca8800807f 0x251426d411b89be 0x2a2c08d84ff0847 0x142c0e885831592) (w 0xfc5c085290a62 0xdc33984c3162a 0x19bc01988590c56 0x21442048611108a)) (q (w 0xd4429403790ae 0xcc42c80370852 0x46e30d8426807f 0x91c5b980af0195) (w 0x2b245bb82430442 0x14c401181d103b6 0x1e743e3811b1702 0xfc26184c51516))) (q (q (w 0x160c31b85610ace 0xdc212842910a6 0x214430888450812 0xcc42c885708c2) (w 0x20045308662806f 0x16c426f84e70ada 0x21543bd848d0f62 0x268429d853f11d2)) (q (w 0x215c31585350c2a 0x2de201fc03310b2 0x20da110c8570c56 0x88442a892b16e6) (w 0x216431b803f10a2 0x163c57b42218066 0x2acc2058ac91196 0x21442048b810a52)))) (q (q (q (w 0x1cc401f803310b2 0xce42b862b0f76 0x11b442a84870b91 0xc420581ef1196) (w 0x1cc401985290a56 0x214c285859f0f76 0xfc42b862b0442 0x10a411088528067)) (q (w 0x13ea019c0370066 0x21544cb848d0e96 0x23ac31d853b164e 0xfe33584e5006f) (w 0x88646f84bf1035 0x882213cac50be9 0x171a01fc033007e 0xfc42c442b890e))) (q (q (w 0x23ac54d8036807f 0x181c110863b0cd6 0x2a0a01bc033007e 0x206442580df0a76) (w 0x2a9201fc66b0cde 0x130419d44d38ade 0xcc2e5803e8a6f 0x15c642984e50852)) (q (w 0x18243aa8b6d0c39 0xacc0c38ac909fe 0x1724424827f055a 0x123c42a87c7166a) (w 0x212c06f8487091a 0x19bc01985cb1032 0x10a43f280df8cd6 0x15c62b884e510a6))))) (q (q (q (q (w 0x21622e9c38f1521 0x20022b8c0370ae2 0x137c273865f14c2 0xfe01f853f0baf) (w 0xf542eec93b0a05 0xeec2468849030e 0x197c4008855070e 0xd0c26f84e711e6)) (q (w 0x1f9401f861d01be 0x10a42e588510812 0xcc31a860710a6 0x14e201bc0370ae2) (w 0x57a01fc60307fa 0xb841c040df820a 0x21245b287c687fb 0x1e7c0b38187030a))) (q (q (w 0x1f94110861b1342 0x15c60ba879e8443 0x1f9411088530b3e 0x13943d888550066) (w 0x2c22110c0370c4a 0xb6c2fb45ff891a 0x88442c46ab8c12 0x2b0c22687208443)) (q (w 0x18d442884090b06 0x1ec236bc0330442 0x14ec29f88550bae 0x88431a8607006e) (w 0x1b5c429862f0066 0x1ec458d88548e9b 0x88431a8607006e 0x29d442447878066)))) (q (q (q (w 0x197c1ae8b17070e 0x1e1c26f85d711e6 0x181c3a6861d0686 0x1c2c01982210c6a) (w 0x214c2cf862f11d2 0x214420480370dae 0x87c4eb83828067 0x19741d884f4806f)) (q (w 0x88631a86071586 0x255a2ebc3a307c5 0xe4c57e46d78862 0x18fc48988468e9b) (w 0x240447d80810cea 0x1f1c3aa8411030a 0x1b5c24384a109f6 0x213442884090fca))) (q (q (w 0x3c44dd47878066 0x2bb40ed8a1b0676 0x211420884330a66 0x215c2b884338c22) (w 0x213433a850b10b2 0x134c42a47998066 0x1f943cc8487093e 0xcc42688510812)) (q (w 0x214c30d853510b2 0x14ec4e944d38f0e 0x134e3c384d30f33 0x14a23d9c0811225) (w 0xcc426881b8822 0x134e26987870a16 0x10cc226844f0cb5 0x1764538443392ae)))))) (q (q (q (q (q (w 0x2004423812506d6 0x29840c286390d32 0x1f1c32d8755070e 0x128422a84fb0cc6) (w 0x142c219848716e6 0xcc426853f006a 0x102442b862b09a6 0x185430d87e510a2)) (q (w 0x5fc5428848906f 0x196a46fc167030e 0x1b5c31b858316e6 0x20dc46f88ef0f32) (w 0xcc426861b0c2a 0x102442b862b09a6 0x2dda3ccc7e510a2 0x7444ab8ac916e6))) (q (q (w 0x142c29886370862 0x211440d84111702 0x214420488570c22 0xcc36b884c906f) (w 0x1b5c4c289d28daf 0x274a36bc17511de 0x23bc36b849f006a 0x1f943cc883702ea)) (q (w 0xcc42688510812 0x134e42b862b09a6 0xa5614a86c10dcd 0x14d429d8b0910a9) (w 0x160415685c68daf 0x1e6607583808dcf 0x5923f2c7510b69 0x3fc0b148df825e)))) (q (q (q (w 0x2dc2479c08111d7 0xed456449858862 0xa4434849a18772 0x47c0b049bb851e) (w 0x2a0e4d0865e94eb 0x772542c4310811 0x14c41ae83570052 0x121424386d70c3a)) (q (w 0x2d6c212841115be 0x18f4423838f1092 0x135a36bc56f0c46 0x2a2e3118a4d154e) (w 0x1a443b28793007d 0x16c42da81e90476 0x1094545403f85fe 0x213c01f848712ae))) (q (q (w 0x276c4a185cb1032 0x19343a789d10e92 0x1d2c3d386470bfa 0x250c36b86230ade) (w 0x1d3c4e8874913b6 0x1e9c32385fd0c9a 0x214c311856f0e96 0xbfe0c583e4807f)) (q (w 0x2164019803f1099 0x1b5e1ab83e4807f 0x274c01f8b1509fd 0xfe42a84d30f0e) (w 0x214450d88f311f5 0x18d433a47878822 0xfe269803f1033 0x2942269c44d0811))))) (q (q (q (q (w 0x204240484f9202 0x2a2e5b1860291e7 0x170246bc43111ad 0x14ec4ab8a9b889e) (w 0x2a9e2048aa5893e 0xfc019884d10a2 0x2ab6218847c807f 0x2752560c49f0811)) (q (w 0xc0c1734ac58822 0x2a6e54d8a0895a3 0xfa56fc53d1491 0xfe019884d09f2) (w 0x16c4576c7510a05 0x2bde29d881a95eb 0x216257ec1db1575 0x10ca580c03f09ca))) (q (q (w 0x2984285866308aa 0x186c30a853f006a 0x215c42888370812 0x1ecc241443389f2) (w 0x1d2435e8503090e 0x274c42388e90f76 0xcc42686370c72 0x13e425b87868f67)) (q (w 0x1d544808033109a 0x20de54289568f0f 0x2c26019884d10a2 0x102447d84a1014d) (w 0x2c2420884f910a2 0x21343c38009001a 0x121c41b47878066 0x213442887870a06)))) (q (q (q (w 0x113c33047878066 0x140c2438957158a 0x23a40fa874914c2 0x142c4e985330a52) (w 0x215c31587b30f0e 0x139c400843309f2 0x104401f84df1602 0x14c2219c033109a)) (q (w 0x14f42e1878783de 0x15f431b866114c2 0x20de2858af68f67 0x2c0426f84330f66) (w 0x104401f84e71002 0x286a01fc033109a 0x772219c0ef01d2 0x115420447b383de))) (q (q (w 0x2c0440c803e94c3 0xce019884d09f2 0x28d401fc7510b6d 0x2c540194ac58936) (w 0x2bde48d83808067 0xf92580c94906d9 0x17040fd861b1342 0x2bec1f24b098b8e)) (q (w 0x2c26584858b0caa 0x17041ef86150cc5 0x16ec1f14b158b8e 0x162c32a8afb0c3a) (w 0x250c26d464f8c9e 0x13f44008749024a 0x2c5426f840909e2 0x19944288b0902ce))))))))) (q (q (q (q (q (q (q (q (w 0x21643278639108e 0x215434088490cf2 0xad43e3848f0cfa 0x214c214864f0b8e) (w 0x215434088490c6e 0x13f633c88590cfa 0x19562a086151505 0x26843e3c60d0cbd)) (q (w 0x17242c582b11592 0x1972400c6550b82 0x185420489a108b2 0x1022423c8510a82) (w 0x211c2e088538b12 0x2124400c8511002 0x216433e88550d02 0x198227ec4fd0cf2))) (q (q (w 0x26841f1484790a6 0x2a0e2df861b0a82 0x2b24584c60d0cc5 0x170c52482ab1342) (w 0x193c4288b731506 0x198452489a09507 0x21445b9865510a6 0x19f442a86811092)) (q (w 0x2a0c27e867910b2 0x1a04424884d09fa 0x19e442c867d10aa 0x2b24306861c89fb) (w 0x195615582b115f6 0x19724d0c1051489 0x20fc5514a458c16 0x2bee34c836c9507)))) (q (q (q (w 0x170227ec4fd0065 0x2b6a58ac40908b2 0x1a0442488010c9e 0x19f442a867910b2) (w 0x19f442a88511582 0x14a2019c4fd0066 0x18542e044fd8a76 0x1972327c5890cb6)) (q (w 0x9fc1f14801849e 0x2156307861c90a3 0x1f9624d87e51469 0x19d242cc30f0c39) (w 0x14d42db4b1789f2 0x2c7e0ec827a9637 0xe42593c62f10cd 0x89c2b3439189ca))) (q (q (w 0x2d6e11183829657 0x28ca469c4ef11a5 0xe125b1c39b09de 0x24f45be4b6d844a) (w 0x14342b5493d89ca 0x28762cc8a1c96e3 0x287250cc6231431 0x4ac3474b798d2a)) (q (w 0xbec3254b7b824e 0x1a2a5cbc39507aa 0x2df25ccc281050a 0x2e6e1c786271252) (w 0x1a32566c6331599 0x2b825cec129025a 0xd2c1ea4ae189ce 0xa140d64b9f8712))))) (q (q (q (q (w 0x10c446c4ba18502 0xe0c18183849747 0x44007881e974b 0x21942044ba790ca) (w 0xa413987b29753 0x2eae4ab88608f67 0x1ecc2e2844f13a9 0x11f42cc88690a62)) (q (w 0x219c2cf88610906 0x219c2cc88690a76 0x27562738a708b8b 0x167c43084f90b89) (w 0x2c5d345c590ce 0x2e362838b8c974f 0x219429d8b750811 0x2eb627c886096eb))) (q (q (w 0x19825bacb750b89 0x166c5d64baf8762 0x2eb633a8b7510d2 0x2eb43398a8508f9) (w 0x2dd4434859b10c2 0x9ea2e2c5c510ca 0x4bc3ce4a85813a 0x21a425287c90cd2)) (q (w 0x112c4c3885b0b36 0x168c42285c508aa 0xe0a5bac8650812 0xa2449e4bad844a) (w 0x108c27d4bb18312 0x13e447d4bb3825e 0x240442d89130102 0x28d44228755130e)))) (q (q (q (w 0x21a43e4859d02f2 0x23e424f84550942 0x21842e288650812 0x219456048f996ea) (w 0x21a42e2859f10c2 0x171647c88670b32 0x23e629185bf04f5 0x12125bac29b04f1)) (q (w 0x10442e24bb58146 0x2ede181865e8b8b 0x1df613d877d04f9 0xe1c43686370cc1) (w 0x1d5438983d716fa 0x217442d81890a06 0x9fc15289870f92 0x121c5b9844b094a))) (q (q (w 0x19a42bf8adb0b86 0x21a429d85a3108a 0x21842cf88670b36 0x219420488650b8a) (w 0x2ee60b383e68b8b 0x10ea5ddc1cd0a55 0x251426b4bbd8896 0x10e25e0c4ff177f)) (q (w 0x2f0e2b58563089e 0x2d625e2c99508e1 0x21945d34b598c4e 0x2a4e1548a92974f) (w 0x54a5e3c2e50701 0xecc1f24bc98262 0x3340fc80249797 0xecc5d34bcd8192)))))) (q (q (q (q (q (w 0x3e45e44bcf876e 0x554071815881f3 0x344100802081c7 0x2f2612786608043) (w 0x26c40f4bd18496 0x18242fa4bd3813e 0x73413b4bd585b6 0xe8c1d08ba697af)) (q (w 0xe0c076837e97b3 0x2f76091816097b7 0x9aa5efc38707ad 0xc1c1754be18382) (w 0x1b96372826a97c7 0xf5a5f2c44b094d 0xc0c1e549299252 0x3ac0cf43cb8496))) (q (q (w 0x2ef65de848297cf 0x2d3a5f4c23513d5 0x2de45be4beb8446 0x75c19f4b798526) (w 0x6740cd827c97db 0x2fc612485c297df 0x14a429981f503b9 0x2fd620b853297e7)) (q (w 0x14ca37dc6fb06d1 0x10445f94bf78822 0x2fee25b84cc97f3 0x141650e87510a09) (w 0x19745fec45909e9 0x114c2554bff8cbe 0x300e4b182669803 0x206a602c2cb0651)))) (q (q (q (w 0x2b62603c51b0a3a 0x104447d4ad98516 0x23d647a82669813 0x14c2605c2ab0bad) (w 0x1a840344c0d8822 0x9442cb4c0f8d12 0xa401585329823 0x305624d88c09827)) (q (w 0x10ea60bc53b0a55 0x163c330443b8aba 0x18e43038a369833 0x15a41b882e69837) (w 0x299c32e844d0606 0x3c420485698b06 0x299e30385f50be6 0x6f428f822105cd))) (q (q (w 0x17cc078856914ce 0x15aa110c6070bea 0x267a2b4c563089e 0x21cc3e5859b0922) (w 0x25404387d0933f 0x307624885b694cf 0x2bd633e848d15e9 0x140a60fc0951391)) (q (w 0x2f1633e848d178a 0x202a610c1790f99 0x2bd2611c8730242 0x4844094af58b36) (w 0x13bc27f4c2590f6 0x17cc25e8ab8984f 0x30ae08288da9853 0x3082616c5810ac5))))) (q (q (q (q (w 0x19fc4614c2182f6 0x30c633b85b0985f 0x220a619c48d08e1 0x16cc2468c358516) (w 0x19f453f4c378b62 0x158c608838294ff 0x28343ba4c118ad2 0x30e6313838f141b)) (q (w 0x9f261dc0951105 0x1a3436c4c3d844e 0xa8c4464c3f8422 0x18e45754c418fb6) (w 0x3c005875895d7 0xa5c0054c43916a 0xa5c6214c45853a 0xa5c3e24c47853a))) (q (q (w 0x2c4114c49853a 0x11c2625c877001e 0x66c13b47a98f52 0x3136007800b033a) (w 0x9e413b80571605 0x312e0088c4a9607 0xe0c1be863d05d5 0x31465ed8b02989f)) (q (w 0xe0a626c0111899 0x314e10b8c5198a2 0x2c0078011104d 0xa6c5814c55910e) (w 0x172422a89e298af 0x9141c04c598b86 0x14342954c5b870a 0x317e184837e98bb)))) (q (q (q (w 0x31860fb81f104ed 0x2e1a631c40b0a65 0x16142b14c65875e 0x317a633c6370436) (w 0x126c4524c5f8602 0x139c40b4c69891e 0x139c4024c6b89ca 0x31be4c9847098db)) (q (w 0x11b2638c57d0b85 0x10a42384c738852 0x1f5c14c87c498eb 0x7541a04c77915a) (w 0xd6c1ae800a98f3 0x31f631f8bc298f7 0x117a63fc61b1035 0x18f45e34c8189ee))) (q (q (w 0x2fee31e8bfa978f 0x1972641c63f0459 0x3ac6274c858c0e 0x115c03f4c8786fa) (w 0x164a644c0c7019e 0x19741128c8b88b2 0x32361868c5f0cbe 0x2b8a63ec22518f9)) (q (w 0x8946304ae38bfa 0x32461ae83e8991f 0xe84649c35b07c9 0x1974645865e992b) (w 0x18e464683e49917 0x304c58f4c8d8742 0x18f4285852a992f 0xb413d4c998c7e))))))) (q (q (q (q (q (q (w 0x32765f38c9b804e 0x327e590845309e9 0x9da650c59d0b6d 0x1402651c249049e) (w 0x1641174ca5891a 0x6cc6308ca784f6 0xf8a654c1f703e2 0x2c3c3bf4cab874e)) (q (w 0x327c330477f8afa 0x327e125892c961f 0x18e430683ab0cb9 0x32be1ae8caa995b) (w 0x1972658c1f10a55 0xc2430e4cb38afa 0x136a65ac60d0cc6 0xef432f4cb78852))) (q (q (w 0x32ee10685509973 0x19c265ec53f0a55 0x249c4c64cbf8c4e 0x330e26f86609983) (w 0xf1a662c05f0275 0x175a1e2c3c50372 0xefc33143c786ae 0x18d44c54cc79642)) (q (w 0x1a041a488329317 0xd541f44cc9830e 0x333621488be9997 0xf8a667c3070671) (w 0x9da668c2970772 0x3ac1764cd380b2 0x266a66ac33f0672 0x89c48f4cd78146)))) (q (q (q (w 0x334e669827a923f 0x31625d8c6791761 0x18ec6144cd9957a 0x7ec0fa827a9853) (w 0x33762a08c5899b7 0x1e5206fc16901bd 0x22b463d800f0022 0x32120b4c35d06b6)) (q (w 0x7346264c858c6a 0x88c5f34cdf8a36 0x722670c3810706 0x1d8436684050006) (w 0x14540f285390ebe 0xac41558ba68007 0x21a4246886099c7 0x15602a807e99cb))) (q (q (w 0xc4a673c09510c1 0x192c07a82c30bfa 0x252c3d3814306d6 0x33a631383930d62) (w 0x143a48cc5a11231 0x18ec390450f849e 0x2e1631c8b848e43 0x19d250fc4f9143d)) (q (w 0x18fc5ab4ceb8c72 0x2df633d8b7c96af 0x28725c1c6371705 0x166c53f4a1d8cee) (w 0x3e61d480f894ff 0x2f523e2c0110f89 0x18d41104bd58c7a 0x286633b8a188443))))) (q (q (q (q (w 0x31e23bfc6370efd 0x146c3cd4c79821e 0x2dde31b8b768f37 0x2fea619c59b1865) (w 0x19f46524bfb8ce6 0x2af628f8abc994b 0x32ea60ec59b1839 0x1a045964cbb8c62)) (q (w 0x1e8e33c87a299db 0x17fa39cc3f10e71 0x166c5e245ff8cfa 0x2de633f8b78978b) (w 0x30fa677c4f91811 0x6e46464c3f832a 0x2d8e0c08b62991b 0x3372663c1bb198d))) (q (q (w 0x6ec52a4cf18366 0x1ec633e87b094ab 0x1c02521c62f1485 0x18ec5a547018cce) (w 0x1f9633e87e49697 0x30da5cbc67b172d 0x19dc2824c378cfa 0x2a863408aa08a0b)) (q (w 0x2b23a6c62b0e99 0x2d22055c0ab000e 0x189458640ad8c72 0x2d262d08cba961b) (w 0x2e6a2ffc59f0bfd 0x13e466b4b9b8cf6 0x2fae0068bea9977 0x2b9a56cc67f15b1)))) (q (q (q (w 0xe4c3804ae78b36 0x24f6340893c8e03 0x30da32ac2a50ca9 0x19ec5ac4c378b3a) (w 0x30e633d8c3896b3 0x2a422e9c6810ba5 0x1a9404b4a918d02 0xc341f140978d12)) (q (w 0x312e43b8c4a8d4b 0x170a589c0271625 0x11542534cd78c36 0x33d61da83e299e7) (w 0x33de454848f0fb9 0x33e63e0848f1015 0x9dc6698249045d 0x33ee1a883e2845f))) (q (q (w 0xcea67ec44b0871 0x147c54b4cff8606 0x146c681c4071a03 0x147428f85c29a0b) (w 0x3426013833e9a0f 0xc3c685c53b0c39 0x343e0eb83389a1b 0xb8c62a8219035d)) (q (w 0x3c0cd4d1185ae 0x345602e8b029a27 0x8aa68bc55f0a15 0x34662b1856100c2) (w 0x1a6a59ecb3d0a71 0xb5419c4d1b814a 0x1874183833a9a3b 0x34861a88bec9a3f)))))) (q (q (q (q (q (w 0x165e2b185690b2d 0x3c691c01117dd 0x311614b829d188a 0x2c72692c4290aa9) (w 0x11745044b1d8c6a 0x8946284a098b82 0x34a607481349a4f 0x9ec66980270151)) (q (w 0x34b610d82769a57 0x1fa697c5410b91 0x284065407f88ba 0x34ce02b80a89a63) (w 0x34d61d183a11899 0xe0269bc2ab078d 0x34074837d1906 0x272c3ff83809907))) (q (q (w 0x2baa69cc3a10372 0x18f41bf4d3b8afa 0x34fe124837e9a7b 0x2c00780110341) (w 0xb4c3e24d418a36 0x3516008819a9a87 0xa5c2eb4d47801e 0x352e27488149a93)) (q (w 0xf8a383c6c50e0d 0x353e1ae8d4d853a 0x2f6c1c1805f0269 0x15bc4c388669aa3) (w 0x18fc6934d538ada 0x12026abc8671aab 0x149c23f4d5989f2 0x142c40d4d5b93b2)))) (q (q (q (w 0x357e081868e9abb 0x28726b0c1d11a85 0x9e23b3ca190ece 0xeb46a14d63854e) (w 0x9f26b2c3850706 0x10942b34d67813a 0xaa41578d429ad3 0x35b6087833e9ad7)) (q (w 0xf9a6b7c2e11a79 0x4c41be4d718316 0x35d6086833a9ae7 0xb845b0802d0675) (w 0x73c6a1833a9aef 0x26ec38f41cf805a 0x35ee31c865c9af3 0x142c6bec4c70a65))) (q (q (w 0x360631f85629aff 0x34226c1c4170a61 0x131c2974d098052 0xb84169860e9b0b) (w 0xe1402b8a009b0f 0x362e0ea827c9b13 0x334a6c4cd8906fd 0xb7c6ba4d8d8496)) (q (w 0xdf4074833a9b1f 0x93c2b14d9185be 0x75c5b04d938b2e 0xcec6b0833e9b2b) (w 0x1364571864a9ac3 0x365e2a0885495c7 0x21526ccc29d17ad 0x36626cdc35d0a7e))))) (q (q (q (q (w 0xd7430e4d99844a 0x367e165832a9b3b 0x368662f8c611a81 0x18746ce835b1a81) (w 0xd4c1ac8d409b3b 0x18e41d583809b47 0x3c00887e29b4b 0x1f8e3f9800b0fe6)) (q (w 0x44007800b0f29 0x85c5ed4da7915a 0x44005819c9b53 0x3c005882e9b57) (w 0xf8a6d6c8a10022 0xce46714daf8562 0x36ce31c837e9b63 0xc546dac53b0061))) (q (q (w 0xaac0cd8d411b62 0x1f14008800f0016 0x262468585210c1a 0x36be1f182ab1b5e) (w 0xc546d8c2571b69 0x2b2415282769b6f 0x66c6a0819d1b6e 0x2734008800f0016)) (q (w 0x36de6d783b50772 0x66c6db8339174d 0x3c3e280110016 0x36bc1da83b9139a) (w 0x187432b8ade9b6f 0x195e6db8daf0a82 0xdb26d7c6070c39 0x10a451f4db78c62)))) (q (q (q (w 0x2b2432a82769b73 0x3c005819d0336 0xd6c28f858b0022 0x195629d865706ba) (w 0xc26d9c3a71b65 0x350429d865504ae 0xd741ab835b0b16 0xe9c6bd46558cae)) (q (w 0x35041ab8db09b77 0x36c632b835b06ba 0x2b241528d071899 0x195c1ae835b1b62) (w 0x2b2610282768caf 0x21e26d8c08b114d 0x24b2314c62d0c52 0x195432b8dbd8556))) (q (q (w 0x2c27387788cab 0x31ca32bc00f0022 0x48c4024c738b3e 0x219c63a88609b7f) (w 0x9a448589129b83 0x4e00780129b87 0x310a6e2c3b507c9 0x24fc2384c438022)) (q (w 0x21c6e14dc784d2 0x300e60187749b93 0x168410681791b91 0x373625185c89b97) (w 0x373e652809511cd 0x37a65fc677197d 0xa2c1eb4dd18242 0x2cb61a48b2c9ba7)))))))) (q (q (q (q (q (q (q (w 0xce26eac1e50a71 0x131419d4dd786ae 0x168c04a89c29bb3 0x3776046868c9bb7) (w 0x377e144808711b5 0xb4430186ed0f25 0x232444542d185ee 0x1e5c44442f7942e)) (q (w 0x30bc1e946ed917e 0x168445143d38f2e 0x7dc15c48c98b46 0x30be15183e6942f) (w 0x37861bf833104ed 0xf9a6f1c2e10bed 0x2c0426d4de58552 0x75c6514b018c66))) (q (q (w 0x4bc04381609bcf 0x16841068dc89bd3 0x37ae3898cec9b93 0x2a326f6c4eb0e39) (w 0x9446284a8d872a 0x37c64dd87929bdf 0x1c7a5c5cb8b0d2d 0x180a275c4ed09d6)) (q (w 0x37b217dc2fb1be2 0x1bec13344ed89da 0x37b62e58cd48df7 0x72255dc1d91575) (w 0x37c613382690032 0x191a0e3c01d038d 0x88c6c44df389da 0x1e9c2728a189b13)))) (q (q (q (w 0x2b326fac3d70e1a 0x1b346f84df7884a 0x111c2bc4df98d16 0x15e61138278888f) (w 0x15424dfc099137d 0x13942804dfb93fa 0x37fe05182789bfb 0x1a3c700c723081d)) (q (w 0x38160f780309c07 0x32f2703c12b0d05 0x38262868cbd839a 0x1202598c6c31661) (w 0x92462c4e0b8ab6 0x37ec65f4e0d925a 0x32fe31385990ade 0x159a57dcafb0ee9))) (q (q (w 0x136a6fdc57f0862 0x2b8a2a4c64d0a92 0x9ea571c7a7132e 0x329c5eb4e0f8102) (w 0x19dc24d8dfc994f 0x384e08486829c23 0xdac37f893909fd 0x189c1c9812109de)) (q (w 0x13945a84e158cf2 0x262270bc679025e 0x31c270cc3030602 0x162c5914e1b8a7a) (w 0x14042b68cc29647 0x1c444e889390b6a 0x124c6bc4cc38e1e 0x387639f8a529af3))))) (q (q (q (q (w 0x1a2a302c4b90c09 0x15f449646cd8d9a 0x388604082789c3f 0x197a502c62d1409) (w 0xdaa711c6350c0e 0x2812712c3d50636 0x1202713c70b0df2 0x1afc56b4c019802)) (q (w 0x121c56d4e298b36 0xc8c1b44e2b8ada 0x38b647086f904ce 0x1e5c18d831f0df5) (w 0xe3c3138e2d0e16 0x1bee22c84088637 0x18ec5b84e2d8b8e 0x38be15a8dcc96e3))) (q (q (w 0x1a2c093c1271c0d 0x384e0838e129c0f 0x2832718c4e50c95 0x1782506c5a1041a) (w 0x1424302c5df0c0a 0x1a4438a85098f26 0x143411047158d16 0x38ce13f826a8443)) (q (w 0xb9a6eec0911bb9 0x1d742844e3581e2 0x16cc20f85388a13 0x38de11d823f0b6a) (w 0x9a271cc57d0b8d 0x4bc5714e3b9216 0x4bc377862709ca 0x10a45664e3d8c4e)))) (q (q (q (w 0x390610d85669c7f 0x390e121824f0acd 0x1a041c7828b1be9 0x1e063c085c69beb) (w 0x1e04722c4a50811 0xce46698c9c9c8f 0x39260eb8c9d97da 0x1be4528890f06d5)) (q (w 0x4bc1eb870b0d6a 0xc34184865c9c97 0x393e5908e229c9b 0x2c72558c1ff1561) (w 0x15ea58ec50d05ae 0xc2419c457b9652 0xa2c5ac4b298606 0x2544894e518b3a))) (q (q (w 0x18cc2148a069ca7 0x72c66a4a078b46 0x25364a689129cab 0x58c0e080ff067d) (w 0x396602d8e429caf 0x19e42728a391bd1 0x336666c85c29cb7 0x303a344c6890d41)) (q (w 0x40c22480410482 0x5141b6864d0202 0x1acc34c87a714c6 0x189c3aa874b1202) (w 0x229a120c1210726 0x223a350c8bd0b3e 0xeb45d34c0f8f3e 0x85c62c4e5d8752)))))) (q (q (q (q (q (w 0x239e47385029cbf 0x19cc5aac22316a9 0x398e20585309cc3 0x2c007819b0681) (w 0x3732732cd430022 0x242c1364dcd8a7a 0xe0a734c1631ccf 0x39b61288e6b8492)) (q (w 0xca571c62515c5 0x70412f8e6f84f6 0x2c7a738c27f0102 0x1c1c1ce4b1f814a) (w 0x1c1e0518a02873b 0x1394501c6250c95 0x24ce04389329ce7 0x336273ac39b1015))) (q (q (w 0x39e61598e778a82 0x359a73dc3450d15 0x94464f4d67844a 0x39f6052827c993f) (w 0x307a499c2891265 0x16644524e7f8b46 0x14ec4344e818b3e 0x39de1588e769d07)) (q (w 0x31a43e8848d0fb1 0x3a1e29d8c589d0b 0x19cc2eb82431459 0x7d60fa833e945b) (w 0x3a26312862b1189 0x25f251dc1231475 0x14fc298497d8ce6 0x2242cf89c89d17)))) (q (q (q (w 0x3a3e27284fe9d1b 0x3a462a082b30b91 0x3a4e10b829904f1 0x342a731c1c11cc5) (w 0x2540b14d879b0e 0xa7c0e5827a9d2b 0x72c557827a9d2f 0x3a6e14589b09d33)) (q (w 0x35ea6d5c00f1b55 0x4d274ec5210a3e 0x22f274fc011001e 0x1f12750c62b0c5e) (w 0x34fa751c2ad0566 0x28ea69fc673075e 0x26f445a4a3b89ce 0xdfc4be822c9d4b))) (q (q (w 0x22d46214ea78ce6 0x35046d585629887 0xebc5af4ea98ce6 0xebc7354b5f8ce6) (w 0x18bc4514e6b8ce6 0x90c58787809d57 0x19cc1d78e6b0706 0x168c2ce88a49cd7)) (q (w 0x2aae1458aaa9d5b 0x3c757c19b0671 0x22c3e64eb18016 0x13d44ae4eb39106) (w 0x3ade33984071d6b 0x3ae655587511949 0x3aee652875114fd 0x329275ec28b1875))))) (q (q (q (q (w 0x29a201fc48d007e 0x13943ee4ebf8852 0x39b63398e6c9d83 0x3b0e409839b1185) (w 0x241a762c1231025 0x24b2763cca51276 0xe12736ce6d055a 0x29d2764c7c51b56)) (q (w 0x123c3d04a759202 0x387670e8bdc9d97 0x19cc6d58e9f0709 0x3b3e26f85009d9b) (w 0x2bc2768c90117b9 0xf5a769c12f0c66 0x252c385836d04ba 0x97633686b70d6a))) (q (q (w 0x3352679ccf31259 0x9945cd4ed583a2 0x4bc12e891304c2 0x96c489425d871e) (w 0x1eec5ac8afb0d7a 0x18cc097838f04ba 0x7041a1833e84bb 0xdb2132c26b07b2)) (q (w 0x1c4437f83d704b6 0x38e41568ea884b7 0x8741c14ed78afa 0x2e463398b909db3) (w 0x3b6e00380090269 0x3b761ea89071d85 0x3b7e0078d431b49 0x36b2766c7c51d99)))) (q (q (q (w 0x22843398d65043a 0xeb476c4ee19722 0x14fc1014ed98ce6 0x2a342754ee38382) (w 0x2c00880129dcb 0x3b9e33989308027 0x19cc1d583af1d91 0x3bae18387c49dd3)) (q (w 0x3bb600380090275 0x3062777c12f10b5 0x30661df867309e2 0x3aba758c7c51d61) (w 0x4cc7704eaf833e 0xc846ed4ee1905e 0xc9436e4ef1863e 0x14345fa46dd8e16))) (q (q (w 0x252c3858e2497eb 0x3732712c6b70d6a 0x2b740ce4dcd8566 0x3bce339837f12fa) (w 0x3a6a12ec67b04b9 0x10e42b34e9b8cfe 0x7fc6584ef58b0a 0x184416587529963)) (q (w 0x2f0e3398bc29def 0x1c5e26d871709b1 0x3be6312862f117d 0x229277dc62f1175) (w 0x36b277ec8a30ade 0x1de277fc80b0752 0x1de6007800b0022 0x344067804f00fd))))))) (q (q (q (q (q (q (w 0x273473c407f8b8e 0x39e61068db6819f 0x3c00580110eed 0x3c0e0c0880a9e03) (w 0x20e4457889912a9 0x170c1288c5892ab 0x3c1e27288be9e0b 0x1f32784c6091a15)) (q (w 0x121c24785c7055a 0x3c36304861c9e17 0x2b1a787c16f100d 0x139c4034f11841a) (w 0x3c562c48ada9e27 0x1234445858b1e15 0x3c5e2738a529e17 0x18bc096842d09b9))) (q (q (w 0x3c6e4a886469e33 0x7ec78ec2431b55 0x4430887589e3f 0x3c865d3800b001e) (w 0x5bc791c12102c1 0x3c9e76887449e4b 0x22ea794cf1702de 0x2302795c8bf0caa)) (q (w 0x48c5734f2d8caa 0x37a43e84ae78852 0x204404a8f249e5f 0x3502792c8791146) (w 0xed46a04f318556 0x1bc45ee4f338772 0x14fc7994f3589ce 0x5bc0bc87c09e67)))) (q (q (q (w 0x6e41da8c8a9e6f 0x3cee31388789e73 0x3cf61558c9f07c5 0x3cfe318862310fd) (w 0x3d0633e86791185 0x3d0e43d820d1175 0x2a8a7a2c91310fd 0x447584f279e4e)) (q (w 0x6d40dc82ba9d63 0x3b3e76786609e8f 0x308a7a4c09510e5 0xa343e84f4b812a) (w 0x18b477b4f4d914a 0x251e31989469def 0x2012531c16f14c5 0x3d464898f4f97ba))) (q (q (w 0x3d4e62586271085 0x3d5631686271189 0x3d5443f862110f9 0x3d5e31288a89eab) (w 0x19cc5e18d031b55 0xe8c6f24d039a82 0xee41da8eb09eb3 0x396e0bc8e5a9eb7)) (q (w 0x3d763fb81871115 0x3d7e315863310f9 0x3d860bd81750fd5 0x3d8e3f78e530fd1) (w 0x216a7b2c62b0ff1 0xaa43f14f678c66 0x3da60bc81750f7e 0x74429f8daf19a9))))) (q (q (q (q (w 0x25f4694833a9ed7 0xf940c68d6b0702 0x1f7a7b6c67307c6 0x3c027b7c17502de) (w 0x48452f4f019162 0x1fbc3f48095091a 0x2ffa7b8c7df0fee 0xaa41578eb10c1a)) (q (w 0x19cc1f283e3031a 0x3d6a7b9c3571d6e 0x3dcc1d383b51ed6 0x3ab27adceb706ae) (w 0x18bc65b4f738caa 0x37960c58de49eeb 0x37942c582ab13e9 0x9aa4fac3bb1832))) (q (q (w 0x37964b189011cae 0x27d41278e851d9d 0xaea4fac3bb0ce6 0x1d544fa82570caa) (w 0xeec1f183e50316 0xac4742850293eb 0x299c6f2875513ea 0xf941f1818b04fe)) (q (w 0x3dcc7ad83bb06ae 0xd441aa8f6893eb 0x395e0b383e507ce 0x27d67ad83bb13ea) (w 0x3154767cc190811 0x12345094f5b910e 0x244c4374a13890e 0xd641a98f5a9ed3)))) (q (q (q (w 0x3b3a7adc4f913ea 0x3b3e27c89f5110e 0x58408f8b911ed1 0x13fc26f87c69ed3) (w 0x1ad43a48f738ce6 0x3d8461d83bd1ed2 0x24127bbc4f913ea 0x244c136886f126a)) (q (w 0x3fc08f833f0382 0x258c480816302c2 0x14f450949358ce6 0x123c44587cd0566) (w 0x3d844418503091a 0x3ddc62a89350eaa 0x26e43218f5b1d9e 0x13e44fa8f611876))) (q (q (w 0x3c2c79a493584ae 0x48473c4ecf9ec2 0x222c3bf886f1112 0x123426f83870756) (w 0x252c28184ff1ee6 0x2f7435a87490d6e 0x30ec7b08935100e 0x39e627c89f51106)) (q (w 0xacc509820100fd 0x1234247888b0f9a 0x39e462a8f35090e 0x24d4403818f1d9e) (w 0x27d44418c3b1ec2 0x36ac6d9407f89f2 0x4e3ea8012926b 0x1de63f1817f0ef1)))))) (q (q (q (q (q (w 0x1c865b882490e41 0x36b24fac4f910e5 0x3d247a74a1389f2 0x244c2d188729cf3) (w 0x9fc53389011bca 0x33da767c4f90eaa 0x3c2e28184ff09ca 0x3792767cecf09f2)) (q (w 0x62c7674f4f8b46 0xd5c1f183e502ce 0x3d6e63584fe9d9f 0x202c454882d0481) (w 0xfc43aa89011ca6 0x3d8c73c812f09b2 0x1d54480894718d6 0x13e4120c7491286))) (q (q (w 0x3b3c0c680b11eb6 0x3b3e1ab83e502ce 0x3db44508ca51161 0x3c2c0c582b518d6) (w 0x13e41f183e51d9e 0xaa415a8f009ec7 0x3d8e1ab8f629ee7 0x3db61f2818b1ed9)) (q (w 0x3db445080951bc9 0xf8c13f82b51d5a 0x29d653a8b909bcb 0x9fc1558f4f1b59) (w 0x7046b6819e9e9f 0x28b413582df0266 0x3d3c15d8ead12ee 0x3794533818d14ea)))) (q (q (q (w 0xf944b182570ce6 0xd5c27c83e304fe 0x29d67678f630eaa 0x7bc0fd8b6110a9) (w 0x6d41aa83e31adb 0x29d672b8ecf14ea 0x3c926f2c3031bb1 0x136c106842513ae)) (q (w 0x250c73c812f06da 0x1d543a489010d32 0xedc63589471eb6 0x19cc4e68de51d62) (w 0x379627c8a75070e 0xe841d189cd1d61 0x37961ab8a751bca 0xecc1db81750fc5))) (q (q (w 0x379653a8de51ede 0x395e157818b1921 0xd5430e84c503e9 0x1e9c7188f4483eb) (w 0x251c3aa874b1202 0x299c0fa85fd1e16 0xe946f283871cae 0x62c1f44e7994ea)) (q (w 0x39e2792c2af1d9f 0x6d46b64e7989f2 0x3fc6b04d6d86aa 0x3d6e73c8f5a9e9f) (w 0x205c454809517b9 0x24043d38a031ec7 0x17f47ad87550e96 0x39e41c38c6b03ea))))) (q (q (q (q (w 0x7d627c8a751bca 0x280e0bc81750f7d 0xd540fa8f6f1e4a 0x3bf445441f59bca) (w 0x1fdc0bf881294eb 0x1f8c0bf880e9bcb 0x3bf432647798ef2 0x1d247474e799152)) (q (w 0x223c61d8f690d6a 0x13e403f81f51ec2 0xcec35b80f69e4b 0xb0c1a9812119d2) (w 0x3c9440384ef1c2a 0x7d47b0886f111e 0x1b9c3e640f780fe 0x2224243848f1116))) (q (q (w 0x1d2465b8501194a 0x394c35b86b5132e 0x13e4441812f09ca 0x3d84447886f0c4e) (w 0x3c941e280f68dcf 0x1fc0fa86e718aa 0x10a4390888881ef 0x2f7440343c5884a)) (q (w 0x13e461d8a391ed2 0x7d47b0888f09ca 0x139444746e780fe 0x9b40f081c88e43) (w 0xe0c367820504d2 0x47c0968687075a 0x58406b8103100e 0x258c480816317ba)))) (q (q (q (w 0x209418a84ff0eaa 0x1c8427c89b91102 0x95c33987eb1ec2 0x13e461d807f03ea) (w 0x1fc0fa86e718aa 0x3f40a840f781ee 0x139451c8a508d0f 0x222c06787cc8dcf)) (q (w 0x1d242808ca5091e 0x139472983590d6a 0x223c7b084f91106 0x7d443780f70366) (w 0x3d3c0b140cf80fe 0x221c27f87551202 0x30ec1ac888f09ca 0x1fc0fa8f6109f2))) (q (q (w 0x1fe06780f70366 0x33e15482ab1d09 0xfaa07bc9cd0f89 0xfae0c581f58552) (w 0x2d9265bcf3f1e75 0x1b9c4394b658316 0x2cce0c58b328dcf 0x239e5338e8511cd)) (q (w 0x262a792c3bb05fd 0x308c5784f3b8f8a 0x18c443d4c239cfe 0x15f468c4f4f9176) (w 0x3cfc65b88be9eb7 0x3b560da8ed4996f 0x3cfe0b18f4b02bd 0x6327a5c48d11e1)))))))))) (q (q (q (q (q (q (w 0xf241f283e3055e 0x55a7b4c1b3036a 0x3db61db83e3049a 0x3dde1e6807f0ce9) (w 0x14da1f5c3b707d5 0x148c2fc45378bde 0xedc42845ef8c3a 0x2c14533818d1386)) (q (w 0x1854294485184ae 0x17bc2f184c71ef3 0x178e29b833b1bae 0x45c2f7c3371af9) (w 0x178c2f685e50c3a 0x3ddc1e6807f0a6e 0x3b3c7b4411786ae 0x4bc43f4537855e))) (q (q (w 0x179670b8c4a8bc7 0x62c1f283b31a25 0x47c0ab43eb87d6 0x17962f288428bdb) (w 0x1f2a549c18b1525 0x43c0d04d13825e 0x1b9c4544d7d821a 0x2da413f8ddb0dcf)) (q (w 0x14ec6858855061e 0xecc67d4ecf86ae 0x6e458282bb031a 0x1b9e0ba86e69ed3) (w 0x38543d385d11c61 0x21ec40986b70726 0x373c7a888c31182 0x31ac61186e7012a)))) (q (q (q (w 0x17922e8cead02ea 0xfac74288511ed2 0x95c7678ead0ba2 0xd5c4e6811702ea) (w 0x114c7b645d18382 0x12ac0c6800f01fa 0x26c02b8b051ed2 0x66c21a8957143e)) (q (w 0x187c6ba85d1154e 0x27341e6807f0cea 0x17461ab82571bae 0x3dda2f2c4c709f9) (w 0x375c01685d10c82 0x32022e8c0ff022e 0x3da403880c50316 0x6c4204855d0aae))) (q (q (w 0xd5c4e685331a16 0x95c08784c70cea 0x13fa038c3cd00fe 0x2c40c58c6b0482) (w 0x95c6858bf71ed2 0x1c428586d706ae 0xc0c1838b690dae 0x1744075833705da)) (q (w 0x1332038c11702ea 0x2154176852501e2 0x149452c84cc8483 0xcec19f82d51a3e) (w 0xcfc120867506ae 0x2152120c3570676 0x1f6a2e8c3571a3e 0x19d2373c8a7091e))))) (q (q (q (q (w 0xf3403f82410c82 0x214679788728483 0x22fa52cc0951789 0x902611c87f041a) (w 0x3b52038c11700e2 0x1c608b807106aa 0xd5c6c385e50675 0xf3403f815b0a16)) (q (w 0x34e2640c071022e 0x35ac1e34d3985a6 0x48c40543c79a86 0x24040b1815f012a) (w 0xfac63584ff0eaa 0x43c08683c71bae 0xd5c4e680ff11ce 0xb7c5fd8674878f))) (q (q (w 0x174419d833f0a4a 0x115c2f64bfb86ae 0xe9453e80fd08a6 0x29ac0c684870956) (w 0x120a07ecb051ed2 0x24040b1808111fe 0xfac63584ff0eaa 0x2fdc087810d01fa)) (q (w 0x2fec07f83c70822 0xd5c4e6815b0a16 0x3f61e6807f04ae 0x3204038811702ea) (w 0xf1e0da8d9680e3 0x6d46cd43eb86aa 0x1c608b80710957 0x17b63a4848f18dd)))) (q (q (q (w 0x29ae007800b1a89 0x202a5fdc65500e1 0x31be484848d1476 0x32061e6807f1031) (w 0x58c0af812f1e91 0xeec1dc86569a8b 0x320664080708caf 0x140a400c8011915)) (q (w 0x1ad43a484ff18de 0x3fc4738f251e7e 0x2fec038817506ae 0xc4c79280fa91cf) (w 0x13fa637c3b51ed2 0x9fc3a48b690cae 0x2040b189c30d6a 0xcdc7bc8c6f1812))) (q (q (w 0x10440868bf70382 0x95c4e980ff139a 0x1fc33a86370a16 0x239c1ab8ed5079a) (w 0x32045fd807102ea 0x239e07884b68caf 0x1b5c4e282a90319 0x194407680e516d2)) (q (w 0x2e0430e82ed0f8a 0x239c26684090a4a 0xcfc19d8ed50cea 0x1c41e6807f139a) (w 0x19461ab86571902 0x195e1e6807f19d5 0xcec19f81ef1a85 0x239e1d38e9d1956)))))) (q (q (q (w 0x1c603886570ca1 0x19460d982b119b9 0x2fee008819b1bad 0x375c30e85e91b09) (w 0x31be0e8853f067e 0x14dc3f183b31edd 0xf941f4824b0f7e 0xa344bf453782ce)) (q (w 0x25fe2ce8087146a 0xaea640c48d0fdd 0x2d1c3aa42bb849e 0x4bc29b84ff0482) (w 0x1fa43fd84e51cb6 0x1742120c11700e2 0x14de27e853b098e 0x9022e8c49b1439))) (q (w 0x2d1e32a824186ae 0x9041dd87f31c9d 0x7044bf4cdd80e2 0x1efc7a38cdd19aa) (w 0xf941f18f2502ce 0xeec5a387f704ae 0x25fe1ab80710482 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3874194599633979097127),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(16,8597119583838905966732),(17,1368201),(18,13356040329),(24,1044959370579132584),(25,1425454),(26,16980467934),(27,9224430493830433054874),(31,316946806270213584808546009120),(42,918845935957803149),(56,869295341986766873),(63,1004403330808021039),(75,1582191371073917348503010435743750),(85,113261375783055),(86,1139516821147566234),(103,927847637990088785),(111,1288059731944095769),(113,8117414157133615882380),(123,828761299496566952),(124,8117409665079062012051),(126,41875590804618490128397990109649428512),(139,1094480824605081647),(141,128108339847318),(147,14351864159359312551942),(155,12483526811),(156,304552896922633806013477945366),(173,15772401851),(180,1053948428093325418),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(214,14905419600110310195234),(215,95117554827398),(216,99515601338502),(223,23757471843),(227,1324083581899038743),(228,1324087979945549830),(231,68915671629080378624761991),(238,819750800968704134),(250,7121289990348513476753),(263,2170465435547780508135207559380998),(264,10994520702001000833034),(265,10994736874783114616842),(266,10994736881380184383498),(272,139104530292918),(277,837765199746654346),(278,1053937981860438154),(279,8744810635517526139046),(288,9298028310144559874095),(301,71116294224999283458244494836470333455),(302,4612217478921505333280),(306,435611611727694491977047722018722520760334),(330,2271877479334687806636249575604240),(349,8855504605810728960144),(350,1080969475564880016),(351,128452869835063674763034666),(354,16616688732438838669006218255830958086),(356,1094477526070509718),(360,4317051569788667977746),(371,837769598330101906),(372,1089973376620331187),(373,1089971177462849682),(374,1089973376486105234),(375,1089973376620322962),(379,8855301942176215605295),(381,2373324208112046637570628149190690),(383,869298094524833937),(397,2535595863433667105373334754680874),(456,562985691509030944),(462,2515266397298923014271456770277404),(482,8965982406064355237952),(483,1135040163179069609),(485,9298023808193931911324),(489,792357796324009019919118565424),(493,8412584596255769239727),(501,9298249016763542331561),(510,9224466514930870706330),(514,14499591248083033849922),(518,1558312547454173243),(519,179225227747334),(529,1589837744845701146),(531,9224466535821323157654),(533,132506990280785),(535,12175328513094859710474),(537,13892804755),(541,1130528314731618442),(547,2515288693821595332952751874785324),(597,138554707026089),(601,1522279351851835410),(617,15302631627),(629,15053106169082238533698),(630,14942425704639981224002),(638,16175087814),(642,37783101309053563100856352),(644,8276139231400154659469378485387314),(645,16242262243),(647,130307833077937),(667,9298249016765757006007),(668,197919140020264),(676,63145347830456800931305318374967697434),(692,1126029114627170474),(696,68727396483097),(699,13429734148749316948012),(700,1058442681200525451),(701,2515296122368525333366585419956258),(712,1135039063399415980),(713,1080994218401956012),(714,76171219020335037466517712),(715,76171551088751611135492266),(722,14352071353534306172974),(738,12214722614),(744,13577366650333239312401),(745,72842392867289571600588832),(747,869297544769175725),(750,176480206848032),(753,138550948364315),(754,16175087767),(758,13023896755433629687822),(759,124257096327319),(767,13577366650333239771215),(769,1675403390463148084),(770,7545972485668694524207276902219826),(775,138554908754100),(777,213862998491190),(788,128655343706227),(807,9335178533709792542925),(808,1135039612953567401),(810,16980517057),(811,9334921798841734791215),(824,1909596618937516142),(833,14351864145614343323654),(834,124826092376219787238916138),(835,56826155070416369027793036),(836,9924645567924050935814),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,3449143),(842,3023169),(843,38690127764707354065109024),(844,3547451),(845,8191291231259122057351),(847,3219725),(848,1089999766509469807),(849,3350797),(850,1103488024195801264),(851,3514641),(852,3547409),(853,1126033511599792309),(855,3547417),(856,3416349),(857,3547421),(858,3383583),(862,3514655),(863,1292603469987758190),(864,14499591230488700059682),(865,14647165183078376472610),(866,14794739135668052885538),(867,15053047628335269134382),(868,215512265932854),(869,8228094636420488282251),(870,10884029392041627942946),(872,10883876259756947619846),(873,2028384577127457100133599765872650),(874,3219755),(875,106115490046112),(877,3350827),(878,794793474822879092290225365006),(880,3481903),(882,2596428236965589632691370880974862),(883,1089984369185931345),(884,282280554095039643588122443794),(885,2312358119223893354409706884513798),(886,792357796103220073476047437872),(887,11585361489697134043162),(888,1292603467974180896),(889,10588962553855329222678),(890,3547447),(892,3383611),(893,15906668765),(896,4612222010010534109213),(899,932341341543014539),(900,80273610948675),(905,3547457),(906,4125806662055278611473432932578596793771950114),(907,57491585556425692582565939395768303622),(908,222109335699510),(909,14647165200672710262850),(910,14942313105852063088706),(911,15052993570294320398402),(912,138551350763584),(914,224308358955062),(915,3318091),(916,262466865186225991416331452422),(917,3023183),(919,3481935),(920,3514703),(924,34458075586179676921987090),(926,2842945),(927,2842911),(929,3514715),(931,80273610948709),(934,940939013525417482116043071517),(936,3023201),(937,316949526648482626907777941530),(939,3219811),(940,1089951383434608754),(947,37783101309053563100954672),(948,3416427),(949,2974043),(954,1945625415956480110),(955,1080944184179867760),(956,810742502202245153),(958,8633913992245169733770),(959,1139543212648267957),(960,1085492868481941677),(963,127556637827241),(964,3416435),(965,3449203),(970,1053922586415644778),(971,11806479192865622130736),(972,9224218816399394660499),(973,9224462037722206527627),(974,70374045990929),(975,68727396483104),(976,563014831989981216),(977,37782916774043986778587161),(979,3416445),(980,12802535827099206893582),(984,549504033309294671),(985,100067437764751),(986,1873567821918552174),(987,1891582220428034158),(988,1085496718383251629),(989,1927611017446998126),(990,837771247530205330),(994,1026919683100868776),(995,1139548159443697845),(1009,98967590600728),(1010,4169459615994218807313),(1023,1053937981860438171),(1024,76473782561672416254722225),(1036,16980533470),(1037,15571108047),(1039,819735405792378934),(1041,837749804301860922),(1043,864771402066083904),(1045,75566497644411818020651146),(1047,927821796849270862),(1049,316949526648482629656355668000),(1051,133057082114255),(1053,7342534367140935344304050072412187),(1055,190767415115790),(1057,1135006073687965820),(1059,9335178533710329512124),(1063,238048227098646),(1064,86445796998753055089745952),(1065,139104396091620),(1066,1135040162575089844),(1068,127556033904821),(1123,13429788191944845393964),(1124,128656685785135),(1125,1504264403250921542),(1126,11142328842871013457937),(1127,2629919),(1128,176473763954710),(1129,4722929468560952786973),(1130,783720353071489158),(1131,8670969627573977489550),(1132,8191286726563405881489),(1133,38688024556625685391785998),(1134,6146189136449948512964111409348622),(1135,157234122375182),(1136,3383599),(1137,23622975553),(1138,2892063),(1139,76471679376112044857458838),(1140,1860057023036440686),(1141,157240296472590),(1142,101167351906343),(1143,4722915986902753181728),(1144,4722915986902753083424),(1145,999913480378728463),(1146,11843305117671976419366),(1147,100615380738099),(1148,8892380107049778143374),(1149,1026942774724313230),(1150,101252260268175301039226928),(1151,125358353014929),(1152,3547423),(1153,1058448728514674830),(1154,1126003273486254123),(1155,96718788444595699400957984),(1156,131951865233501),(1157,2482463),(1158,8855139778499468304443),(1159,101167351095319),(1160,193521629995025),(1161,157234122457102),(1162,157234525331470),(1163,1080956830509563958),(1164,11142315338119512449038),(1165,1094477525801844870),(1166,33248411874279150472871950),(1167,9224435015571264102539),(1168,166578159304718),(1169,157233853964302),(1170,33248374958270805893660686),(1171,1139548161054187691),(1172,2596450506284257890817661898850330),(1173,1139543212648366288),(1174,16175169712),(1175,127558516924591),(1176,1139548160987381938),(1177,38688024574639534145454097),(1178,626466575771405937512113602728),(1179,3121505),(1180,3514721),(1181,2892097),(1182,4612046342135665262624),(1183,2744623),(1184,3121473),(1185,3383643),(1186,2892123),(1187,16912957563),(1188,2842939),(1189,3416379),(1190,173177041059854),(1191,105565599572026),(1192,3121499),(1193,1134987379708313724),(1194,594245071879327059109264850984),(1195,13960339658),(1196,100617126535338),(1197,11843305117671976386574),(1198,139105000005852),(1199,2547999),(1200,106115020226720),(1201,3547439),(1202,869298093920985248),(1203,1139516820342284448),(1204,100617260753046),(1205,508957340729950222),(1206,114852675792886374056296508),(1207,14315123807345938333762),(1208,139105000005820),(1209,1080977173152391232),(1210,619026846056127575136268558470),(1211,9224241334399545000109),(1212,1126033512875180210),(1213,137455262802098),(1214,1004406083547447435),(1215,7121280982598428917807),(1216,13023977812529401692192),(1217,1058448728581857446),(1218,9224457533572756660429),(1219,1062978718233223343),(1220,1085473625686343855),(1221,139104530219186),(1222,133606502391978),(1223,2596420795723314992150918394544142),(1224,100617126535310),(1225,3383631),(1226,2892111),(1227,3416411),(1228,138554102481008),(1229,122059751022734),(1230,2744607),(1231,510087516549359991988106297370),(1232,35665377961693285567373326),(1233,1085473625686253728),(1234,127556637876399),(1235,4868288370026568071652886985228302),(1236,67103057766500568564629638),(1237,100617059385486),(1238,15704998011),(1239,1134992872366907451),(1240,316949526648482629656624103456),(1241,8929061886975671803965),(1242,9298212941231439749181),(1243,927847083804196911),(1244,927847088032440384),(1245,123616834470152191827386402),(1246,137455262802130),(1247,842269899086766219),(1248,932347939015483531),(1249,33247231138523453776379918),(1250,9334975834338937225364),(1251,1130538209128112274),(1252,38690127764707350038102030),(1253,9224241334399477915818),(1254,1876152),(1255,8855437068310603235470),(1256,3481969),(1257,131957100232815),(1258,4722915967106308874266),(1259,1126029113016426669),(1260,1135039063399211180),(1261,3383659),(1262,96718788228417968880746513),(1263,2596420795723167418198328718131214),(1264,7084382987553988771984),(1265,1135037413930401964),(1266,1126002723596443802),(1267,2596450506284257890822060482232346),(1268,9224466514380846350490),(1269,2028404384168011861222355525255174),(1270,91277958146518317667762190),(1271,2596420795723314992150918662979598),(1272,6863008486290155315225),(1273,1126029114626760843),(1274,122608029384762),(1275,1126029114626662539),(1276,96218408665131),(1277,916112505662629218849355423799),(1278,3481963),(1279,1139548160517701813),(1280,103915594293390),(1281,1179681),(1282,11585073225236054728730),(1283,13355929156954645553199),(1284,9298244509318241714317),(1285,1139548159443050557),(1286,316949526648469116108895830063),(1287,9335178535359059861691),(1288,111229919958444332773392464),(1289,1004401684494221390),(1290,1080959577744744497),(1291,8855301948225745174700),(1292,14020088508102268911676),(1293,14094557334),(1294,13577366650333239574576),(1295,13893189774),(1296,7084252354570109820987),(1297,8855301946026721869968),(1298,7084401006900703273116),(1299,115462613680263),(1300,7084387452663326171179),(1301,1062978719843958971),(1302,8228117154419229171866),(1303,106115221528736),(1304,16913006721),(1305,414366903872913440),(1306,193521630052369),(1307,9224471048769685119159),(1308,157788509274144),(1309,70370891898902),(1310,1094498968359362743),(1311,414371851607998486),(1312,38690127764707354065125402),(1313,4722897966455721705551),(1314,9335178534810377748661),(1315,11806479192865420607517),(1316,1085497268139204777),(1317,1634877041667915886),(1318,13356005721448725102666),(1319,16174940336),(1320,157234122457110),(1321,1558304301116940317),(1322,132506721845421),(1323,1058471271925948586),(1324,508950193568604192),(1325,1126034609567867050),(1326,157788509175840),(1327,576504734916231182),(1328,15906668753),(1329,157234122432534),(1330,16309272763),(1331,113259361722383),(1332,190223900819482),(1333,1026919682631073959),(1334,999913480378343563),(1335,190773858107424),(1336,4722915972607222480922),(1337,35667591841224500661862474),(1338,9298240005716868702286),(1339,1126033511599218739),(1340,13023896755983721513030),(1341,38689684871695755557519392),(1342,576504734916231190),(1343,1657386792527921231),(1344,132506319249577),(1345,37782879821990900248297486),(1346,792729752825897095),(1347,228707009265696),(1348,38690238463190594085978141),(1349,289712427268365146958739079202),(1350,123617277192009961460531234),(1351,124524082349806706056069180),(1352,72842392867289571600597024),(1353,106114483200145),(1354,1562819445616410656),(1355,9224435015574619799756),(1356,316949526648482626357418082330),(1357,9298244509318241714379),(1358,316949526648482624708486250518),(1359,999912930287337553),(1360,4501537039220474388505),(1361,1558314197728223261),(1362,16174932173),(1363,16175104207),(1364,4722780858017976107022),(1365,911162558709727166455645478959),(1366,8670969628123868012742),(1367,824256049930616982),(1368,124257230577833),(1369,15168102569),(1370,1126033512673501365),(1371,139104127639780),(1372,16309379294),(1373,124258706907271),(1374,16175177963),(1375,106115154362518),(1376,132506453680335),(1377,139104530301148),(1378,38689795687281928786149393),(1379,1414197357163462698),(1380,96768768655403),(1381,1126033511599759541),(1382,190221686227003),(1383,106114683740217),(1384,851282596369686674),(1385,316945898911657993644902973457),(1386,9224241334399142174874),(1387,1288072926284955665),(1388,96718234826095207838384153),(1389,16175169744),(1390,101167352135815),(1391,132506990420137),(1392,35738087718941),(1393,8458383848191200415931894266822682),(1394,1126034063569346611),(1395,4169446089251344326673),(1396,9298244509317973385424),(1397,1139540462862344379),(1398,202868485914656),(1399,122059884773511),(1400,38690127764707350038134806),(1401,106113609998385),(1402,508966138500735008),(1403,75566829690313690879967366),(1404,15975456864322930016288),(1405,316949526648482626907777875994),(1406,124258706972807),(1407,9335178535359059812509),(1408,3394534208924291514394),(1409,792729753094414482),(1410,72542670448848202592682128),(1411,1085473625619144864),(1412,1139540462862303413),(1413,2596428236965589632700717333872672),(1414,190223900885021),(1415,9335178530961550352572),(1416,8117414168128933568652),(1417,122059884716167),(1418,1085495068847743184),(1419,2048207),(1420,9224435015574619922637),(1421,111229772163807114817044528),(1422,1139544312159592629),(1423,113811266068615),(1424,139103523545245),(1425,76473782548155017215713437),(1426,96718788498638895130804256),(1427,128655075270710),(1428,103916131229862),(1429,9224435015573008933003),(1430,11806492703664571342873),(1431,940873120095352198418110701660),(1432,2271899778577775211286597128749090),(1433,1085473625686122641),(1434,1085495067505336465),(1435,101167352062102),(1436,122407428963142850071593026),(1437,122059885043847),(1438,31737992437986521172475938),(1439,209465555779616),(1440,38690238463189493366620192),(1441,176480206946336),(1442,238046415110166),(1443,8892199940522949738543),(1444,13355929156955920621615),(1445,1094504467595501774),(1446,1089975025887764626),(1447,75566792792319196128297106),(1448,4722780858017976107030),(1449,11437787534908165906454),(1450,9224218816400803995787),(1451,1058449279075721355),(1452,37783285789990254262222880),(1453,9224218816400803971211),(1454,619040748739955635969806680235),(1455,9335110969817562456218),(1456,1094477526137757862),(1457,68723839205405),(1458,1085473625417687185),(1459,2150183021712667094620374800023562),(1460,106115490046128),(1461,8929061901822569136274),(1462,9224430485583491883162),(1463,16376463417),(1464,133606435012778),(1465,15302631633),(1466,1085463729074946190),(1467,1139539913106604205),(1468,309519165923712737481087778833),(1469,15089733922307694616582),(1470,11806479192865622065184),(1471,828762947891413043),(1472,139103791669429),(1473,1139539913106481325),(1474,139102986395829),(1475,75566792796825545340256426),(1476,7674638247921580048399),(1477,517250467903362316611821438228493549051936),(1478,13288415331),(1479,842273746773524627),(1480,8228090130622240235674),(1481,9335178530961013186717),(1482,1139539913106366621),(1483,940931148534693687421135396896),(1484,117269494144196338226946082),(1485,37781330205425513064038426),(1486,1823994135250690054),(1487,96718788228419618550841369),(1488,122105197422654854925770786),(1489,8670969627573977735313),(1490,1126002723327918234),(1491,819754099772031030),(1492,13691699254),(1493,936859785381920822),(1494,9224430486133851676826),(1495,9335178530961013301405),(1496,4612046342135665254417),(1497,4722915972607088607291),(1498,8191286724913870004363),(1499,9335178535359059763379),(1500,106115489988641),(1501,127558516859049),(1502,70730351734181270345859210),(1503,1589837744845766730),(1504,4722915972607222824992),(1505,8670987650768647307402),(1506,508950193568481294),(1507,1094478076094660755),(1508,9335178522162772713645),(1509,869295895300276381),(1510,7674741838959682371724),(1511,7121294492848293650486),(1512,1139548159443607725),(1513,7637771781922016583734),(1514,133605830910133),(1515,96768768688297),(1516,7121294495598012334134),(1517,1126003273486385299),(1518,157232310493198),(1519,11806767457876792705056),(1520,11142585582134701187086),(1521,1103514961828012178),(1522,114912791191696),(1523,98416425255046),(1524,16616688737389691836617105506075492358),(1525,75566792792319196463841419),(1526,101167352111254),(1527,788210208669253766),(1528,1085495065357689003),(1529,1017922379652120710),(1530,133606434717831),(1531,15168299174),(1532,1017927327454445702),(1533,4624867289802742890417207483908230),(1534,15906611356),(1535,1139548161054310556),(1536,72543740526655808182812814),(1537,316949526648482620309902802982),(1538,93696104969681552993083430),(1539,1876175),(1540,125359225430158),(1541,1085473625619234989),(1542,15570952358),(1543,9298023769156637687840),(1544,623997346519053198422959276186),(1545,15167774855),(1546,1090003058870067217),(1547,16175087782),(1548,1139533315029967005),(1549,1139544311555645623),(1550,111225898279992691517685777),(1551,316949526648482637352332951574),(1552,12886081569),(1553,9298212957725321977899),(1554,1080966175620202523),(1555,1585337445967462429),(1556,134156727967970),(1557,316932297167909148723666690062),(1558,9224457533572756381866),(1559,869298093920878737),(1560,111225787599531549741875280),(1561,1504264403250921486),(1562,7600923311624432263215),(1563,111228776327857510518947887),(1564,37783285789990254262239274),(1565,927847080649941007),(1566,1058442130840731787),(1567,163425616307353245215308726278),(1568,8929021365024385925136),(1569,1089970077414260850),(1570,8412584591307564245134),(1571,73147133340642768407642226),(1572,68915892971992665942253714),(1573,837768498281513018),(1574,8412526042313250930856),(1575,56826413423925238221193362),(1576,9224218816400871252138),(1577,9224218816400871252141),(1578,864790096045736000),(1579,8892118868581959295122),(1580,9298244509318241452204),(1581,1126002723126616218),(1582,133606435258534),(1583,1126002723596443818),(1584,101716571013289),(1585,15167963207),(1586,626473226671194738295756398762),(1587,1139539913509036205),(1588,131955220422673),(1589,16912711773),(1590,102265051127866),(1591,1094480824672641193),(1592,1139543212648366256),(1593,1504261104783188038),(1594,12322920496026232676366),(1595,4746529559774594979481672800354320),(1596,100617260753031),(1597,1026926830329102471),(1598,8670987641421523443850),(1599,15168299193),(1600,113257281626136),(1601,56826413405907541311021203),(1602,139104530301116),(1603,56826413423925238221193367),(1604,435806883542358030672054009992),(1605,76473782561672416254722220),(1606,76473413397078220452782240),(1607,1058448729185837225),(1608,106114684625056),(1609,106115490029728),(1610,106115422920864),(1611,124256626532487),(1612,138004280074406),(1613,96768768532615),(1614,828762948562706598),(1615,16174784685),(1616,111225898279992691584794671),(1617,130303873360038),(1618,1585329197416046624),(1619,70729023428980979902259366),(1620,1053944579802652841),(1621,1139516821147680944),(1622,139104060137653),(1623,1139516821147615401),(1624,15168118953),(1625,9335178535360469491900),(1626,1139540463667871925),(1627,138554170097787),(1628,9335178535359059763357),(1629,114363102257291),(1630,15168037033),(1631,37783285803524145505853482),(1632,76473782561674065656766637),(1633,53340405399526317151969992075144200224),(1634,111612913737874),(1635,1139544861982433437),(1636,36876591425279282112757785),(1637,869295345208991904),(1638,1135035757279961163),(1639,1103483076057931942),(1640,1139516820946280621),(1641,96768768655499),(1642,8929061902373466046630),(1643,132506990354608),(1644,9298244508218461388972),(1645,128104850071694),(1647,8375632554165831827623),(1648,75564800543955386132258950),(1649,8892199938323725557814),(1650,1080977172481056822),(1651,927841582420713487),(1652,567622228614437842636289078378078121730074),(1653,16980361403),(1654,1441187618913452057),(1655,15302516878),(1656,1135039612953428137),(1657,1085482422987260048),(1658,1139516820946329776),(1659,1135020365459718225),(1660,927827294809628700),(1661,869298094457921712),(1662,114912791191690),(1663,851281496925184150),(1664,9224430508676457545932),(1665,71032620078056829302931594),(1666,137454725931214),(1667,16175112368),(1668,101167351849095),(1669,16376537272),(1670,132503836229813),(1671,101167352135855),(1672,4929100957977402469016370397888576),(1673,102264245280784),(1674,792729752087707787),(1675,138004951490731),(1676,75566571647587284057178284),(1677,8191291231260732743815),(1678,828762948898177171),(1679,1044936280902115478),(1680,869295345544585366),(1681,564555066033151200969620537478),(1682,109412288176132714901659690),(1683,9224430486133851685039),(1684,85772310077578),(1685,7600851288121161212048),(1686,1058442681200779430),(1687,132505111232681),(1688,62871780364736984255660168),(1689,927826745054322822),(1690,68915893012529460567990440),(1691,1085473625619226797),(1692,75566497671438364191400110),(1693,9335137998014611202235),(1694,1094478076094857386),(1695,9335119977016817238189),(1696,124806650757288),(1697,8412557571359201657000),(1698,10552465453942837608470),(1699,8412526040113757872262),(1700,869297544769167533),(1701,1089956880120168541),(1702,869298094524981417),(1703,106115489980585),(1704,9224286370945775779996),(1705,500184299868763656465291255862),(1706,1058449279075877039),(1707,56826413423923039533088822),(1708,114363102478478),(1709,5111761502976308495699086725669006),(1710,133056612335823),(1711,123615100178949695544115210),(1712,8412557571909225906326),(1713,1085463728873414798),(1714,619038935314314707081465405594),(1715,8670811983992216232071),(1716,1126029664986677323),(1717,68915893003520062491336849),(1718,9298028310694316089513),(1719,1094478076094898346),(1720,869298093987963025),(1721,6936818042713054355603),(1722,101167352135827),(1723,1094477526137757831),(1724,18777373889420711876228171802628988962),(1725,1139544861982556347),(1726,124806851911818),(1727,133056611795095),(1728,1062978719843836074),(1729,15570616455),(1732,9224214307853374431371),(1733,824254950485901447),(1734,851276548451647627),(1735,102816686727315),(1736,6936818046012461760659),(1737,76171551088751611135533226),(1738,1094477526137757871),(1739,9298249016762938327209),(1740,1058452027854938281),(1742,1099005867662516396),(1743,93696104969681552993083414),(1744,75566239389998634444882090),(1745,124806986391724),(1746,1139513522210095258),(1747,1053941280395296874),(1748,9224218816400804126867),(1749,1026919682631098536),(1750,927840490828922958),(1751,139104530268344),(1752,8929151935873978343439),(1753,1139516821147631786),(1754,1085491767225467048),(1755,11585037196439035658266),(1756,3948017606374231113750),(1757,1139544861982597307),(1758,132506990420141),(1759,102265050841115),(1760,827014676003959753418360668174),(1761,33247636971401623487381518),(1762,1139516820946329760),(1763,272370990074094809471269552142),(1764,3947868970543292350481),(1765,481917598943272977),(1766,132505044066449),(1767,4169378535257940426774),(1768,1288061932712206361),(1769,96718788444595699669393440),(1770,197919140020263),(1771,106115154460838),(1772,122607896027314),(1773,2914801762269296590870),(1774,14942159963120948363279),(1775,38688024556625135635972113),(1776,619026846056127575136335683754),(1777,9224471048768611377335),(1778,131951865233441),(1779,130304410247341),(1780,1288061932175360017),(1781,1950094376806318105),(1782,6863017558368784269427),(1783,75566608324875160833597610),(1784,747804643834638278270824824872),(1785,67299874919211187190964670840311447618),(1786,37783101309038718284587040),(1787,190229135458363),(1788,411079378153810380064225570703699037454370),(1789,9224457533571481575594),(1790,1585337445967855648),(1791,932341891634380939),(1792,224305204486150),(1793,21763284487978060213207046),(1794,8560307163784455504039),(1795,2028404386283927211470834052063238),(1796,133606434791593),(1797,71637525781794902469075086),(1798,9298244509318241452203),(1799,96768768655375),(1800,1585335795894714385),(1801,14351864157160289263626),(1802,562982392370036765),(1803,562993937846108182),(1804,1085473625216540847),(1805,1139543212647907497),(1806,3948017606372419149838),(1807,139104396075184),(1808,96768768688143),(1809,139104530170044),(1810,47688650799306461881351643828224000026),(1811,11843327642267988451354),(1812,316949526648496148150208380945),(1813,16174129233),(1814,1085492869354619056),(1815,1085495067438227601),(1817,11142630618130907709454),(1818,950361788171845811),(1819,911232676960680649056250601512),(1820,1139543212648169648),(1821,10588926520659726909454),(1822,1032536902665313379597444153403),(1823,1558304301116940347),(1824,9224435015573008933037),(1825,1126029113016328365),(1826,132506453680273),(1827,1085492866334433425),(1828,101167352119471),(1829,3732416491816413333175991125016608),(1830,1139548160517415093),(1832,37783285803501053144326176),(1833,1288072928097067040),(1834,73146875104243433854066857),(1835,106114214764689),(1836,9224430480085597937803),(1838,6973711533059362496566),(1839,623994626214584604382704558251),(1840,8228094636420488208523),(1841,15569838119),(1842,68915671624575129729958038),(1843,10588926520109635518478),(1844,33247194222517308220424206),(1845,76473450448212146441789594),(1846,8892335049060855791761),(1847,96768164479022),(1848,3288653839),(1849,1711438235534524476),(1850,7600761188634916823101),(1851,9298244506017089290409),(1852,63143441561285572801942744025963020348),(1853,960671696029278924051612762146),(1854,932341341542989959),(1855,38690127764690308614586390),(1856,131955220668523),(1857,128105319366710),(1858,131955220938833),(1859,1135039612953428140),(1860,16913416315),(1861,13288939686),(1862,316949526648469126552444125201),(1863,193522637447200),(1864,132505111175313),(1865,842269349196734606),(1866,1288072927291637782),(1867,824254950418817166),(1868,824254950418858126),(1869,302093037066771010991564382240),(1870,139103590383803),(1871,8412526040113757782171),(1872,16242262139),(1873,8892357563211104788625),(1874,137454323122290),(1875,70730388542092227409985708),(1876,71335294353921087464898728),(1877,128656685883470),(1878,131955220668463),(1879,828762946549137542),(1880,8412544060560386654376),(1881,7600923328665922953231),(1882,1139548160047808668),(1883,139103590670492),(1884,2596428236965737260704199724097568),(1885,4169450606598893985824),(1886,7600923311622486089743),(1887,1558314197728223258),(1888,138548129538064),(1889,9298239962829606625341),(1890,131951865233435),(1891,316946805606018193319367401504),(1892,75566276283484032883556506),(1893,4612217503661859012625),(1894,68916999808162835327156380),(1896,238046415134734),(1897,4722897968102774145046),(1898,1089973376754573481),(1899,5132046387855612792625309716643985),(1900,8228090125123071459467),(1901,10470252679),(1902,6490995067489639504846907622416416),(1903,626466575550026989830371754123),(1904,4523487429434542413219445949382734),(1905,828759099801927719),(1906,2535548816574497813508442351271970),(1907,1139544311354507442),(1908,76472970810329540158881946),(1909,1103507265045233832),(1910,12483518599),(1911,102266795638811),(1912,35968457975834282608156704),(1913,67404551261561588951695506),(1914,626473226413025901750900834442),(1915,38689869474234035106930714),(1916,16913350779),(1917,131957099815024),(1918,8855491110951476633678),(1919,62266653421680964301078556),(1920,1080962878159519856),(1921,927827290380312609),(1922,9298244509318241558704),(1923,138554169442397),(1924,133606837518517),(1925,12987642848256984088608),(1926,133606233538741),(1927,105563585773601),(1928,11585104776271969533999),(1929,105563586011200),(1930,139104395854029),(1931,190222692900893),(1932,190222692925451),(1933,104879037781068981967093852),(1934,1026919682966642856),(1935,1049464069583937707),(1936,73148424621736776397291639),(1937,1288061931168702478),(1938,1139516820946133137),(1939,4612167947020373565454),(1940,58829173923854),(1941,1053948423999193194),(1942,1139543759584641136),(1944,8892353066758370107560),(1945,1139538814064664765),(1946,576504734916255758),(1947,10470162465),(1948,76473782561672416254763189),(1949,76473524235190090077667496),(1950,132504104665261),(1951,86445796998759650079014934),(1952,16913399937),(1953,8855491099955487432747),(1954,10552672619530864033806),(1955,1080963428250927248),(1956,927843781712404495),(1957,38690127764709004540502048),(1958,8855364976073895190575),(1959,1080992565912625264),(1960,1288131758478589966),(1961,9297996781647895527547),(1962,138554706968699),(1963,138552290533454),(1964,869297544030847121),(1965,626473226634517447120109551788),(1966,131954281152545),(1967,16241868923),(1968,1572897),(1969,86447494189286429072678944),(1970,16241352728),(1971,102266796204086),(1973,9334890271995076182185),(1974,66498041350774506225090708),(1975,1277985),(1976,594273485399584112687798550552),(1977,7121253957702868148336),(1978,1558304301116940314),(1980,16443523270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63405d8c091ee1 0xf3403f83e507c6 0x2d1c4bf8f6f0fe6 0xed43f1497f80e2) (w 0x90476a897f0772 0x45e1ab8071022e 0x1f8a120c28d1589 0xb846378d3912ee)) (q (w 0x25fe0ad83570c7a 0x142c29b8ab301f9 0x1c408b897f02b6 0x1c612b83cd00fe) (w 0x59c7b783a50dad 0x14aa038c11700e2 0x9a207ec1d103f6 0xe8c0fa45379242))) (q (q (w 0x45c32b807083eb 0x31e01d80c680e3 0x1f6a08bc3b71345 0x80401d46579b62) (w 0x80631e8de28077 0x3b6217bc25705ed 0x13e47ab497f8266 0x2d1e1578f729347)) (q (w 0x301251bc63d146d 0x18f43554c058c22 0x30261a98d1e8d57 0x367a637c0eb1905) (w 0x19fc4834c838c22 0x337631b8f5a920f 0x33fa1f5c65507d5 0x145459e4cff8612)))) (q (q (q (w 0x1b4e0ca86d2967b 0x2cc2506c6311419 0x145c2234b318a2e 0xc6e337831a888f) (w 0xfa68fc1bb1cd5 0x168c555403f8b36 0x24ce0bb89329557 0x3daa6c2c1771bbd)) (q (w 0x18bc7884d8786b2 0x2b9e0b58ae69b37 0x30422bdc5170af5 0x168c6e34c118c7e) (w 0x2b1633e8ac49b3f 0x38da6d8c16f1c29 0x65c1624dc78346 0x1e060dd8780858b))) (q (q (w 0x3ae26efc1bb1c8d 0x1a047634de38b36 0x234e33c88d29c2b 0x2c8a718c35710a9) (w 0x195473b4b238376 0x174e31385d29c6f 0x152266ccd0719b1 0x19e451c45498c46)) (q (w 0x1c5e31587169473 0x17ca661c67d1985 0x39ca723c50d0c76 0x19f401f4e4f8cf2) (w 0x2aae33f8aaa807f 0x38b26c3c1b51b0d 0xab46ef4e2d9a0e 0x378e33f8de29bbf))))) (q (q (q (q (w 0x234a51dc16f1475 0x5bc79a48d38302 0x2c8e1df8b229cb7 0x38f271bc1b71c6d) (w 0x123c2384e3d8cf2 0x39ce27387c09cd7 0x24d273bc2491b55 0x4944ea49358f8a)) (q (w 0xed47a38cfa93ab 0x3b1e121822c9d73 0x3712665c2af1995 0xe846214dc586a2) (w 0x3b546214ecf8746 0x2c0078bfa9db3 0xe846b68bfb81ee 0x35b61258357139a))) (q (q (w 0x165a788c3571a19 0x72c4c1459784a2 0x3cd616f819e9e5f 0x3b024b2c3b712c9) (w 0x8141b64f578936 0x39560da8e549eb7 0xedc7b4c29707c5 0x3dce090836a9ee3)) (q (w 0x39226e4c27f1b91 0x29f27bbc355053a 0x2f2a7bdce85025e 0x40e44bcb86a2) (w 0x65c36086e90d9e 0x144c28b8b488003 0x8ec17a81e10002 0x24646cd8db704da)))) (q (q (q (w 0x252c3b486e1041a 0x4bc2d086b70d76 0x65e1da8cfa8003 0x3dd20e4c62d10f5) (w 0x139c11dcca5128a 0x472946cf824a 0x5e451a4cfb812a 0x3df635e8de89b6f)) (q (w 0x3dfe19c826f06fd 0x3dfa7c0c2171b55 0xb4c6244f7f9a86 0x75c19c8e4905be) (w 0x15e604c85789f07 0x3e1613c8247018d 0x3af61338ebd04d9 0x3e1e43781870fd1))) (q (q (w 0x393a7c4c38706f9 0x2daa59fc4e5167e 0x31ca7c5c34101e2 0xebc76f4f8d891a) (w 0x3b7a7c7c6390706 0x67276fcf8f043a 0x3e3e1c1838105be 0xf5a7c8c62b114d)) (q (w 0x2bb465048f591ea 0x3e560868b8e9f27 0x220a787c17b1e1d 0x18f44f44f9782f6) (w 0xe3c2728b8a93d3 0x2e2e47487a516b2 0x2a7a7ccc0991ac5 0x72c13b4a9f884a)))))) (q (q (q (q (q (w 0x2d6c7c74f9b8542 0x2ede1838bb696b7 0x10e27cecac108f9 0x5ec443447788ee) (w 0x252c1c78e3c9f3f 0xf5447b836a9f43 0x1df247bc7110dfe 0x3e027d1c1d5014a)) (q (w 0x3e9613d827d03ee 0x3e9e10f85870acd 0x289e00484b7144d 0x17c4298861b0679) (w 0x147c2e0433d97ee 0xd428545f18a3a 0x3eae08287f49f53 0x1a12564c27f1591))) (q (q (w 0x3fc5774685840a 0x3eb6106855495df 0x60e3ec81830fed 0x6f40db835f1399) (w 0x3ec60f78cf09f5f 0x3ece6da853b0a56 0x10227dac2930f95 0x31ec1f24fb79162)) (q (w 0x3ee62be8a9698f7 0x3eee45f8f751151 0x22ea21bc44d086d 0x1b127dece810b36) (w 0x8cc28c873b03ce 0x12e42598b7d172e 0x1fca259c3d50c96 0x1f72362c865020a)))) (q (q (q (w 0x1cfc206473b8112 0x372c3e84fbf94a2 0x8346e14dcb9146 0x324e1d98c929b87) (w 0x22227e0c1051b71 0x6243e84fc382f6 0x3643744fc59106 0x79c14782f30642)) (q (w 0x2df41ea8a5106d6 0x1ebc38989010d32 0x2e2c097838f1cf2 0x228c45288831d02) (w 0x286206cca31113e 0x1e942da82f395e6 0x1fda374c56f0ef6 0x250c7ba4af382ea))) (q (q (w 0x15ec1a687fa9717 0xf647dd83650aa6 0xe24389894313b6 0x28cc3aa87490716) (w 0xd9642088bf09fe 0xe44445848d0a09 0x12e42b98a8a9f8f 0x19340f38839115e)) (q (w 0x2e5c5928a191c9e 0x15bc41d4a8b871e 0x3f1c545888b1432 0x1c4c7ba842909ae) (w 0x1d244ed89430eaa 0x20ee27f874b0f4e 0x22a44418f970721 0x2df471f88889517))))) (q (q (q (q (w 0x1d543a487131286 0x28c431d8f6109fe 0x3f1e31a827f1516 0x167c214817b06c9) (w 0x2a2c7e388bf111e 0x137c2d38e2d04fe 0x114c21f863b0c3e 0xd9631a8a3109e6)) (q (w 0x3664548f9701b1 0xe3c1b680db0965 0x22240978a51081a 0x250c3d3883b106a) (w 0x1d2c38989010d32 0x36e27f87550e92 0x1234566894509f5 0x10a40bd888b0967))) (q (q (w 0x12ca06dc0db1f86 0x36c45f88c30852 0x28c41b280d91f7a 0x18d430f85cb09be) (w 0xd6c6d640d98c76 0x7dc13f8505019e 0x39e41c383e507ce 0x3d0427f874b0f4e)) (q (w 0x33e45188a51152 0x114c203863b15d1 0x21821b2c63509e6 0x16d4082827f16d2) (w 0x3a143f789d11c2e 0x13fc0a6818b0e9e 0x3d0427b84df019e 0x3a0445288a91dfa)))) (q (q (q (w 0x5d43f740cf9146 0x248a067c0cf029b 0x250c71f44b38112 0x20ee26f84ff0e92) (w 0x336151818b0199 0x2b5c01980810fae 0x20ec0978e531226 0x137c27f87551202)) (q (w 0x1e9c1798a1c9077 0x13ec3a7874b13a2 0xbce0b38af3091a 0x20ec17981750fe9) (w 0x12345d942f389be 0xbcc45f88c30852 0x3641b28f41019e 0x13dc279845308b6))) (q (q (w 0x18ec31a861f09be 0x21dc5b98ae881b3 0x18f406c86350c76 0x9fc342827885e7) (w 0x141401980810e92 0x12346f1896b194a 0xbcc43d856f02f6 0x21fc30f84df10de)) (q (w 0x21e42cf84290c6a 0x18f406c88730c76 0xcc06687ca86cb 0x25ac0408f490112) (w 0x21ec27b84f308b6 0x2dcc214836505e6 0x36443b887310f2 0x18f431d863509be))))))) (q (q (q (q (q (q (w 0x244c39f8acc819b 0xbce08288d081b3 0x146c6804365965a 0x22c2f685008a0b) (w 0xac464845ed891e 0x220c2cf88888d0b 0x2a2e39f8f749077 0x2ece5a5845909e5)) (q (w 0x340624786f115ad 0xad41528dcb0065 0xad44b04dcb84fe 0x3a047de88a29c5b) (w 0x3f1e2058c729c7f 0x153c2ff840b1719 0x264c4ed89d118e6 0x15bc24687a50f56))) (q (q (w 0x1ef23d5c4291432 0x3c6c7ba47bd81d6 0x25447ba4b8d8ade 0x252c71e49519432) (w 0x373a7e4c6b71e37 0x1f5a7e5c175020a 0x250c0978d011eea 0x62c74285010e92)) (q (w 0x5d43fd4fcd82ce 0x3eec4a18749194a 0x38fc06d4fcf9152 0x3e5c7d08a8681b7) (w 0x33433a4a879106 0x1a7e34f87609fa3 0x21845b48dcb019d 0x38f40af8387020a)))) (q (q (q (w 0x1d543a589010d32 0x1fbc0ba812f09fe 0x19e41b0894709be 0x114c2038ae8819f) (w 0x23bc3d88af29b97 0x3f564de8ae89fa7 0x172c51880db150d 0x293206dc361128e)) (q (w 0x5d47e04a878852 0x3f5e3fb88bb10d2 0x1f5c1f28a9302d1 0x38f43ce8f75070e) (w 0x1d2c34c8943025e 0x123427d87550e92 0xca71ecfcd1fae 0x38f41ab807f17da))) (q (q (w 0x33c27b84c5079a 0x26f45b98fd501b6 0x3347e884df097a 0x2b32067cbb30cf2) (w 0x3f3a06dc17b14de 0x12f47ea88c3025e 0x2ecc06684df0cea 0x33e06788b916e6)) (q (w 0x146c0db851d0061 0x3f36153827a9c7b 0x14a2379c6f302bd 0x146c28e89bd0992) (w 0x2d2e5fe8b4a9f9f 0x222a5fec6330819 0x3efa7eac67d0d02 0x1a5461b4fbf8c66))))) (q (q (q (q (w 0x4147344695920e 0x18cc097836a986f 0x30be0c58c2e9faf 0x222a781cf031105) (w 0x114c56d490d921a 0x3d727ecc4f508b2 0x13fc27d8f03091a 0x2b9426c4f039faa)) (q (w 0x1d5434c812f1fae 0x3f6478187491286 0x2ffc1c38361135a 0x137c06680cf0c0e) (w 0x3c0e29f8d9c95cb 0x12f477385f30f8a 0x195479c83b90cea 0x2ffc27a840715ca))) (q (q (w 0x2b9606680cf0c0e 0x3b9e1ae853f1b5d 0x135c4438deb0e89 0xd0c21483870776) (w 0x22b43f98971095a 0x2c8445089bd139a 0x33426f89ad15ca 0x32424dec0cf06c2)) (q (w 0x2d2c4de4ae5855e 0x13c42828b209bd7 0x33406789bd1bd6 0x141673a88a8819f) (w 0x22a440b8a53117d 0x37ae586880a937b 0x374a73acbdd1015 0x3b145414f5d9282)))) (q (q (q (w 0x3b8c61b4a839176 0x17b261bc7f710d2 0x85c3e245ed8852 0x123c5694ee385b6) (w 0x2bde5aa8af695a7 0xe026e5cdcb09e5 0x2a12771c3831dc6 0x2a2c3eb4a8583b2)) (q (w 0x1f327eccd0102c2 0x232444188890bda 0x2a2e54581608bdb 0x8b2415c91b1055) (w 0xb22116c06d00ee 0x6727edc1db021e 0x35bc1fe805d0262 0x109e26084269fbb))) (q (q (w 0x22a2260ca0311dd 0x26744914fdf8cf2 0x1d044fe8a869fc3 0x3f9609881a09fc7) (w 0x22ea7f3cb5515ee 0xf4450e4fe9891a 0x276c49c877b194a 0x1dea1e8c48d0eda)) (q (w 0x84450e804b1716 0x6fc3ae86db1376 0xe541e88a4d0aa6 0x1eac2b7848d0732) (w 0x21fc437887b0852 0x2084439887910ea 0x1b4a108c2571c7e 0x15441cc8291085a)))))) (q (q (q (q (q (w 0x2e5c1ea83d9149a 0x1d2c38989db0f4e 0xd2427f87550e92 0x229443087ef030e) (w 0x22a444188a31dfa 0x1b4e5188e3f113e 0x22a44518efd0aa1 0x2047ec475d9c7e)) (q (w 0xa6408f827d1842 0x3504771821704aa 0x3f9c0ec8d830a7e 0x7347454b8b8a36) (w 0x35bc5c586d29d17 0x3a2c6a083ad042e 0x130c22c845b0d56 0x146c33a8409097a))) (q (q (w 0x84412b8a310a0e 0x14ca369c4df0b96 0xdfa5c5c41703b2 0x3f6648d8131033a) (w 0x3b2257bcb5515ee 0x2bdc0a483ad197a 0x2f5427984071716 0x172c26f82110da6)) (q (w 0x13dc6e58ef9019e 0xf443b34211819a 0xcc543828b091a 0x21e443f886f10f6) (w 0x2d0c56c43d190e6 0x229443087ef030e 0x2b643fa46d39106 0x349444488671176)))) (q (q (q (w 0x1d2438989db0ecf 0x8140b384ff0eaa 0x68409983830d0e 0x3f925a1c5071462) (w 0x10a47f44fe58266 0x1fd27f3c47508e6 0x3f2e43388bb1f96 0xb6c0298b430da5)) (q (w 0x2f1c1c083830342 0x28c471f8fdd1fca 0x3f2e7ba8fca9687 0x47c1c182050ecd) (w 0x1c4c4a189db1f96 0x3d8427f87550e92 0xcc5a18fdb0da6 0xf445188e3f1df2))) (q (q (w 0x33427b82110a0e 0x1d9e26f80cf1b96 0x1ebc3898f971ba5 0x220c452884d1cf2) (w 0x74419c484d9462 0x22fa5a1c2e11b46 0x8142fe8d251682 0x1d244ed83850bee)) (q (w 0x102c7f34fe989fe 0x44403184cd0102 0x3fa4172891b06e2 0x13fc3a48993070e) (w 0x22246e988ba9237 0x246c2568bc10852 0x3d8427f87550e26 0x246e1c385071c7e))))) (q (q (q (q (w 0x3fae4478dd31185 0x14c42f481f10c39 0x12f42618f611fd2 0x10dc77c86d31236) (w 0x5241c38a311c7e 0x2d0c019853f029e 0x1d9c1d683a91a82 0x33427b850707a2)) (q (w 0x84426f80cf1b96 0x105c0e985308293 0x350429f8149029f 0xf443b383a9075a) (w 0x372c06784df0a0e 0x378a0a4c21109ee 0x21ec019856f1f0e 0x21cc43c887f10de))) (q (q (w 0x4cc098882e83a7 0x10de7ae8a1887a3 0x3f623b3cfdb1fb9 0x26042f6491b8266) (w 0x25fc00745ed8a02 0x20ae48d882a9ebb 0x1fdc7ecc1051d29 0xc7c6fc4fe990d2)) (q (w 0x374c28a82f9047e 0xa2c01f8e151bc6 0x3f1c4444fed8326 0x3af40e08fed0a5e) (w 0x24044c98fe9091a 0x1d543a4871312c6 0x77c29f8fd309fe 0x81410e81671b56)))) (q (q (q (w 0x246c00683830d0e 0x1b4c5ea8e3f1056 0x14be5188fdd0066 0x3d8427f89451f95) (w 0x37024a2c6d3023e 0x2546e78fc7864a 0x241475e4dcf891a 0x24044c98fe91b9e)) (q (w 0x13fc3aa874912c6 0x251434381671fa6 0x247ed80330da6 0x28c471f84df0a5e) (w 0x14be5ea845b080e 0x3fa46e98a191111 0x1c4c48087a71fd6 0x3d8427f87550e96))) (q (q (w 0x3be44268a310066 0xb842138a3c8da7 0x74c29783870da6 0x137c108814909e6) (w 0x3be427b80cf019a 0x5e456941499b96 0xe1c61787cb03a7 0x84633b84290f56)) (q (w 0xcc4398f4912d5 0x21fc43d84290422 0x84671f887310f2 0x3b8c0a3896518f5) (w 0x19d46a78af71f9e 0x3d343f24427874a 0x22a477e88a50fa2 0x3f1c74a44f39c7e)))))))) (q (q (q (q (q (q (q (w 0x258c480899304da 0x130428087550e92 0x3a147a084c194ce 0x1a1c0b3818b09e6) (w 0xe04102805305b6 0x246c4158383178e 0x14e01983a51c7e 0x13cc0c58f5918f5)) (q (w 0xe9445087ef02ea 0x3a1410284c089e7 0x59c0a3818b0706 0x13061d28e3f09be) (w 0x14be5338a0302c1 0x12340b48a1d1085 0x27442978b471eb2 0x3f2c3a287411202))) (q (q (w 0x5a61ad81f704fe 0x5a408f8ec70705 0x3d0426083e707ca 0x137c029800709e6) (w 0x109c3b38033074a 0x52426f8211074a 0x3be427b80cf019a 0x88c0ce40539b96)) (q (w 0x5a649187e88293 0xf5413f838718a1 0x116422689868423 0xa2c7a48268884f) (w 0x13ce1138d7c8983 0x3c5a029cbb300a5 0x137c402818114de 0x14c590894f10de)))) (q (q (q (w 0x33c43c887310ee 0x3c5c0b78a948a5f 0x19f443c84df100a 0x14c32a887b091a) (w 0x14bc59080cf10e6 0x884067887700a6 0x387444446d380a6 0xa4c46d4767900e)) (q (w 0xf62426c0891057 0x18bc3fa42118422 0x3cdc74285ec920b 0x7f406882f71faa) (w 0xcc29f8daf142e 0x350479d41fd831e 0x130c74581fc8bdb 0x114c22d8ecd15b6))) (q (q (w 0xe1c32c83ab075e 0x33426f8bff09ea 0x1b4c7e88eb70c0e 0x15042e041fd80a6) (w 0x7f65a581fc9237 0x36ec4a2c9710df5 0x1b4c06681fd074e 0x2c820fec0530c0e)) (q (w 0x1b4c0fe83b112e2 0x135a0fec053019a 0x1b4e31784290f52 0x1ea61fe805d1add) (w 0x2c82297cb4b0a5d 0x14c067852f10ee 0xebc5a18d408a5f 0x3f6c0d087a90756))))) (q (q (q (q (w 0x181c10084b51836 0xcc7bb8c4a92d7 0x321403883b50772 0x21ec20484590cfa) (w 0x25ac43b852f0caa 0x33c066805303fa 0x22a42cf88be80a7 0x11ac2318aa8819b)) (q (w 0x5842338500819f 0x1d144a189010e92 0x672067c0cf09b6 0x7f61a08c79021a) (w 0xd041a182c313cd 0x183a231c1d717da 0x119e4968d0b0b16 0x39946a18c5f0675))) (q (q (w 0x318419f452f8ce6 0x9f2297c52f0396 0xb7c19b819f004e 0x25ae0138d8a8e8b) (w 0x1eea4f3cd8d0d95 0x19544624a178e86 0x28f633e86791182 0x8be0e08581045d)) (q (w 0xca537cfa50065 0x16044964a9584f2 0x15041ae88549553 0x2b0a569c655036a) (w 0x2d1e31a895d10a6 0x1e025a5c2d701ed 0x38744024bb38556 0x31325eac87310f2)))) (q (q (q (w 0x219a60dc35d06b6 0x29446df4c4b8852 0x3a7c7644c7b82be 0xf8c4e68d349b17) (w 0xe9c1ad8b869b1b 0x3e026ddccab0c72 0x32bc6dd835b12e2 0x58a6dfccab074e)) (q (w 0x8fc59e4dcb8112 0x28ea6e7c5b70b6a 0x20543fc81050cce 0x23fc4ab4e1d8316) (w 0x3b2647289229d6f 0x14cc225843b0ce9 0x289c013802d0906 0x10ee003841109f2))) (q (q (w 0x2843ed81051055 0xd24460850b17e6 0x2a942188081030e 0x22d42048cef0ff2) (w 0x10ec18a84110cce 0x3b3627288c49057 0x36340c683bb0c81 0x9cc1f483e30cea)) (q (w 0x2fdc65e8c7f0142 0x33bc218850b17e6 0x104427c88b50812 0xc5421d882b111a) (w 0x1f6c76489108877 0x3e743fc84a11182 0x104427c88b50812 0x10ec50f808112ae)))))) (q (q (q (q (q (w 0x241c36e88da8877 0x3bc433786670516 0x389236ec0950516 0x3192415c66b0cce) (w 0x260428049118c72 0x24b453085c89303 0x236c29d827f17e7 0x22d436e80951182)) (q (w 0x41421d88a70cce 0x31963fc81730692 0x22d429d82a717e5 0x20525f9cc650066) (w 0xe1c07a813f02ae 0x1c4c3578b2d0232 0x140c22b811f0eaa 0x22d42048b7314fa))) (q (q (w 0x5cc1a481050cce 0x24e447140f58ff2 0x3196246813f8e22 0x24c17e80d513d5) (w 0x1abc4918119011e 0x29f428187551202 0x319459681050cce 0x226c459828f0522)) (q (w 0x5cc1a48667107a 0x10ec453848d0ff2 0x35409f83d881ab 0x1fe40b983490cce) (w 0x230421d88a7091a 0x3d42e440d597e6 0x236c460827f0a76 0x1f6c3738089109a)))) (q (q (q (w 0x199c1a4817301aa 0x1fe4082843b114e 0x199c2478dfc81ab 0x3d6462843b114e) (w 0x3d208cc40b08e5 0x5c40b186b50e92 0x41421d88a70112 0x391459a40f58ff2)) (q (w 0x14ec32a80f50fb6 0x3e1460d40f5916a 0xcc62083e9150a 0x223445a8081012a) (w 0x139c40a413f8fb6 0x73470e813e909b 0x2040198c4104f6 0x1d5448089231d2a))) (q (q (w 0x1f6c0ba848d0a06 0x41421d88a70cce 0x223407a88c10ff2 0x1244281413f81aa) (w 0x58c35a87490cce 0x2243fc810502e2 0x223407a88c1027e 0x35621d88a701aa)) (q (w 0x3d6214820d1b3d 0x14ec31f8fb11931 0x9ac7318472827f 0x27ae72480328877) (w 0x27aa59ac34304fe 0xf524f5c27f051a 0x2cd61eb8dd3166a 0x277a5f9c50b0a65))))) (q (q (q (q (w 0x120a4efc66f0cce 0x266c4534c658136 0x35d263fc081012a 0xa2c4464d8d85aa) (w 0x354435866700e2 0x387645a8cee9bfb 0x11ca712c1290d05 0x128c5274e63812a)) (q (w 0x122427185009e6f 0x2b1629a8ac49e77 0x1b5c18381670c3a 0x9fc62083db19aa) (w 0x75c7248f830672 0x1c4019866f116a 0x21ac44683570cce 0xd5c7244f4d81aa))) (q (q (w 0x23047cec2a51f03 0x223403880331e9a 0x3d3606a886b0cce 0x29727d8c10d0eb1) (w 0x26405181630dce 0x30ca7e3c6670102 0x43c7d84fcb933a 0x3f3e06a886b1f63)) (q (w 0x35fa7e8c4c71349 0x75c7e389ab044e 0x3fc7e78f4d02f6 0x21ac5f680d510d6) (w 0x22d42044fc781aa 0x3f4e2c5892c9f9f 0x33b438586f91ee5 0x3f3c4e288151366)))) (q (q (q (w 0xb0c17680ed01ca 0x310c1a18f4d0cd6 0x3f1c3fc835906a6 0x3fae43e80d510d6) (w 0x3544358fb10681 0x21ac7f58fef83ae 0x330c1ec4feb81aa 0x9e404e87da9987)) (q (w 0x1234661827f0526 0x1d644608e7d114e 0xe0c6d4833118ae 0x85c1d7863906fe) (w 0xd0c33786671fd6 0x61c1ac83531886 0x3544358fc70ff2 0x18e44ba409d9e9a))) (q (q (w 0xd4c6218007075e 0x3544358fc706b2 0x396c343881498af 0x26402786e70322) (w 0x3d341e686670102 0x3544358fc706a6 0x26ac4354cc3801a 0x15c6614da981aa)) (q (w 0x27410c8da90146 0x3f1c1ac83531886 0x3c8a661c0d510d6 0x1c2c35a89ab0102) (w 0xe1c1df8ced102a 0x86462b887d1986 0xd4c6218343013a 0x3f1c3fc818706b2))))))) (q (q (q (q (q (q (w 0x2767a680d510d6 0xd4c62182191355 0x3544358fc706b2 0x20541c386868433) (w 0x61c3338a4707aa 0x1b9c2ee8f4d0ff2 0x28c02b804f0322 0x199c00682190132)) (q (w 0x61c1a98343079a 0x3544358fc70ff2 0x86604e88c51e9a 0x121c460829b0f01) (w 0xd4c62188e3146a 0x3f1c3fc818706b2 0x24e47a680d510d6 0x1c622eec7db0e22))) (q (q (w 0x238c27f848b09da 0x226c45980a1114e 0x24e47a681870cce 0x1fe404e88c50e22) (w 0x35ca276c5dd01aa 0xa413b45dd85be 0xe1c10b85dd0eb2 0xf5413f881510fa)) (q (w 0x13b41ec8a47164a 0xd4c62183430cce 0x3f1c3fc818706b2 0x23147a680d510d6) (w 0xa66d48219013a 0x1be41b482c31fdd 0x21f41c78b250e16 0x8640148205042e)))) (q (q (q (w 0x19ac333809d118a 0xd641a98c430686 0x21ac7e387f9030e 0x3952014cf4d01aa) (w 0xa9c3ed409d83ee 0x13b671d81628433 0x333c68545dd810e 0x5ec7a6478186a6)) (q (w 0x11fe23f88a6948f 0x297674a848d14b9 0x3f3a62bc1e304cd 0x215c04a88a70942) (w 0x229c27c8c7f0052 0x12860148857012a 0x120c661c4870a05 0x199c27c809b0822))) (q (q (w 0x1d2406a886b1f62 0x3fc25081630d6a 0x199c2814ccf948e 0x36a606a87189ae7) (w 0x13fc6d484e10e39 0x229c6b9848b0912 0x199c44d88b3199e 0x12840b186b50e92)) (q (w 0x1c7a250ca4701fe 0x13fc24c8ccf89c2 0xbe4348889b0a06 0x20f46c289c303c6) (w 0x19bc14485dd046a 0x22cc3338f4d1266 0x21c0b186b50e92 0xa442b84a10fb6))))) (q (q (q (q (w 0x140a499ca4701fe 0x1ad43a48933092a 0x12843ed808702c6 0x215c33380ff148e) (w 0x78c5f444a18052 0x9a406b804b003a 0x258c0b1816104d6 0xd3a499c2f91202)) (q (w 0x1b0434186f70202 0x20f444d88b30d16 0x23b4133434f81aa 0x21ac33782350d83) (w 0x1284014885701aa 0x23b61a687f88def 0x3d34389866707b2 0x1a2c7128a7c948f))) (q (q (w 0x23437b8a47069e 0xd0c17c89330122 0x226c45983d907ae 0x215c7a6866f107a) (w 0x1d544b187130052 0x3e221a7c6670a06 0xd0c13683d5040a 0xb7c5c7833b0382)) (q (w 0x26c0b08759023e 0x19bc3338081013e 0x128401488571e9a 0x22d467780d510d6) (w 0xa442b82890fb6 0x20448a409f9e9a 0x3d3404f887d1c3a 0x47420e8038813f)))) (q (q (q (w 0x42c1a583d505fa 0x1434e8b990d5a 0x35c00f804d0d06 0x3a54731847102c2) (w 0xa1404f88a7012a 0x1abc4c9834f0512 0x1d2438989631202 0x226c45985030eaa)) (q (w 0x3543378667107a 0x1601488571e9a 0x1401cc487149d 0x9fc527409f84fe) (w 0xbe43488cce8217 0x3d3433383d907ae 0x476459889b107a 0x21f217ec8ed1e99))) (q (q (w 0xbf408e838b1ac2 0x22d41ec83d70686 0x3d3406a886b0cce 0x1a3c667411d8942) (w 0x9a406b801d0096 0x238474a816104d6 0x162c08e870b0d6a 0x19bc41e889b1166)) (q (w 0x4760148857012a 0x35c00e804b0d1d 0x3a540b0826b04d2 0x7604a86b511c2) (w 0x1224245811d1d99 0x47604f8005114e 0xcec75182d5138d 0x198433186390b8e)))))) (q (q (q (q (q (w 0xf5c1a183871d9a 0x21ac33388b507b2 0x137c2508f4d01aa 0x1c2c00e8cce85fb) (w 0x226c459811d05fa 0x1b9c243866f107a 0x1224245802910ae 0x47604f8005114e)) (q (w 0x1d54389893307b1 0x27c08e84ff1466 0x226c45988a7012a 0x3d343378667107a) (w 0x231204fc02910ae 0x358443e8b7d10a6 0x22d456d8a4f049e 0xd0c25080d510d6))) (q (q (w 0x121c7a6866707b2 0x162c621411d800a 0x15746fd840885fb 0x7041028bf70a16) (w 0x31fc4ab826b04d2 0x215c33788b509f2 0x47438588e10052 0x42c04f8005090e)) (q (w 0x293a04fc005090e 0x231a08ecadb049e 0xfec1a7c20d16fa 0x2cf46fc887d0ee2) (w 0x7ac11f8d610d86 0xf641eb834305f2 0x1f943aa871312c6 0x22cc45a8a350482)))) (q (q (q (w 0x21ac3378667107a 0x37f42508f4d01aa 0xa442b809f1182 0x95403280b6883b) (w 0x37e46e782050842 0xf5c17c81eb070e 0x258c35489d107b2 0x1d543a7856d0e26)) (q (w 0x126c51a82410fca 0x1f6c15e841d0462 0x19bc333883d1166 0x37f47a683cd01aa) (w 0xa442b809f1182 0x1a760f58b3c883b 0x9ac356c08119dd 0xd0c19f81c10d5f))) (q (q (w 0x37f4250866f116a 0x1234453802910ae 0x21ac04f88c1000a 0x4cc76f46f781aa) (w 0x139427388c5102a 0xcfc6c881db0eb2 0x35443584a1116a 0x22d40f286ae8ee3)) (q (w 0x12344538dfd0cde 0x215c04f88c1000a 0x138420241e58052 0x22cc0f285390ec2) (w 0x1424984971136 0x241c388893909fe 0xa442b809f1182 0x19820f2c6671e9a))))) (q (q (q (q (w 0x191446286af8c72 0x1d8626f83870ada 0x13fc3b081e50b65 0x1bdc48387111272) (w 0x37f47a6866f0cce 0x27c460802910ae 0x99c102877083cb 0x358419f81b30382)) (q (w 0x24e41ec84ff0686 0x7943c287830e26 0x3d343378667116a 0xa442b8dfd0942) (w 0x21ac1c3809f1182 0x8c459e41e581aa 0xbe42d98d6103d6 0x13fc1ec87610686))) (q (q (w 0x238449c870b0ef6 0x20f445a81e50dc6 0x354435866f0cce 0x215c6fe84a11e9a) (w 0x230400284970052 0x366c45e41e5813e 0x1bde161887d172a 0xcec37b860d1db1)) (q (w 0x1a742d9856d0cc6 0x252c38583d90686 0x199c41e86df11c2 0x3d3406a886b0cde) (w 0x27c4608dfd0942 0x319237bc02910ae 0x197c3ac85250ce6 0x76c18382d51702)))) (q (q (q (w 0x3b5419f833b1886 0x1dc625080d510d6 0x2e5445e820d0d81 0x354435866f0ee2) (w 0xa442b8dfd0942 0x1ab448c44a190fa 0xd646218b95117a 0x22d437b84a106a6)) (q (w 0x215c6fe80d510d6 0x125c243841d0052 0x2304002848d114e 0xe2c4d98387013e) (w 0x21f41c788c50712 0x1b0626f8f4d03ca 0x198237bcc571bf1 0x83445e8637156e))) (q (q (w 0x1c4c4b183d90dee 0x22d426f86c10f0a 0x19bc333883d1166 0xa442b8dfd01aa) (w 0xe2c1c3809f1182 0x21f41c788c50712 0x1282360cf4d03ca 0x258c1ec83431642)) (q (w 0x1b0427f87550e26 0x21f44d9838f118a 0x199c45a838703ca 0xa442b8dfd1e9a) (w 0x12344538487083a 0x79604f88c1000a 0x226c32184e1088d 0x10741c888c4883b))))))))) (q (q (q (q (q (q (q (q (w 0x27c4608dfd1e9a 0x10760148857041a 0x20545c08b951885 0x77c1c88ae1118a) (w 0x10742d98535167a 0x199c41e820d117a 0x3d3406a886b0cde 0x125c01488571bfa)) (q (w 0x137c04f88c1000a 0x37400c86ea888f 0xda447a89ef008a 0x20f444d844706da) (w 0x28cc06a866b0cde 0x274438586f91bfa 0x23047a68dd30e1e 0x199c0148857013e))) (q (q (w 0x37400c86d0888f 0x23d44f78df1008a 0x1d7a00cc36d06d2 0x10742d985390c26) (w 0x226c22381a50032 0x354335866f107a 0x37f45198005092e 0x274438586f911c2)) (q (w 0x23047a68dd30e1e 0x199c0148857013e 0x68c103801881bb 0x19bc41e889b01ba) (w 0x23846fe80d50cd6 0x3d346e9870b0df2 0xa442b809f1182 0x18e458b40198cce)))) (q (q (q (w 0x6443e8ecd01bb 0x123445381e51466 0x23046fe8f4d000a 0x160148857013e) (w 0x1c4c1ec893307ad 0x1c4c4b182648033 0x3d340bd80048053 0x27e0ba87f8800b)) (q (w 0x159a0d1c6bf02c9 0x1e9c3da41a588aa 0x9960068d1483cb 0x11ca20ec5830acd) (w 0x111e2468503132a 0x11da250c39b1ba5 0x386c62144778896 0x38e458783ab075e))) (q (q (w 0x9fc14588c10afa 0x3a84744861f116a 0xec440a46c19ebe 0x140458784e70da3) (w 0x310a375c8b5090e 0x38e415982ad195a 0x10c420e46eb8dd6 0x2dcc4ab441d8c6e)) (q (w 0x22d4306865b0e1f 0x231e45a870e8ee3 0x604273828b1465 0x261c446881510ae) (w 0x23b61c38aeb0762 0x734745847b04f5 0x167442b829d0cea 0x20541e0812515f6))))) (q (q (q (q (w 0xe1c0d980050c6e 0x1044745493390fa 0x167404f8e9a93df 0x310c44689ef10ae) (w 0x198430683870776 0x27be00286370cb6 0x8143b889331885 0x160c20e866113de)) (q (w 0x2ddc31b8f5f1f9e 0x23b433047718cfa 0x1c3e45a870f0c6e 0x24aa476c8b5156d) (w 0x310c460853f1582 0x159c656870f043e 0x1c3e45a863711da 0x23b62be8ac115b5))) (q (q (w 0x230438788c70ee1 0x3a6a387c8b511da 0x10c438747718b3a 0xa34466470f9f9e) (w 0x22d459048c78b3a 0x2aac00c8784919b 0x22cc27c88a7012a 0x19b4332883d1136)) (q (w 0x23b63fc818710ae 0xcfa499c4e509ad 0x28c0cf49ef86b2 0x12125bbce7d148f) (w 0x396413e4bbd977a 0x88c19b8d4304ee 0x3f8c5514be98c7e 0x315e08788269547)))) (q (q (q (w 0xcec0ea82df0335 0x18fc5b641d5867e 0x333e395847098ff 0x2c3a68ac1d70a65) (w 0x3f5456d8673110e 0x2dcc4ff4d739462 0x130c2984d858ce6 0x170c6d4c1ef1b23)) (q (w 0x3f526e7cfd50a82 0x31526b9cd73193e 0x28c46c28d731b9e 0x1a047ea8adb110e) (w 0x20404a8a6e9ae7 0x162428f840894df 0x28c46b98fd51b0b 0x1cfe39f84dc9ae7))) (q (q (w 0xca6e7c44d0871 0x2c6914df184d6 0x2fc45ba4d23801e 0x1a0462a4bf18536) (w 0x6f40db81bb1bf3 0x2a9e7ea8aa71bf7 0x2fce139881917e5 0x4d65ed8a6d0269)) (q (w 0x2e1a6fec6811111 0xb2c43d4e2598be 0x396631a85f29c77 0x220a74dc7431ee9) (w 0x2b6a751caa70d02 0x37ec7ea8a3110a6 0x2a9c3408eb29dab 0x18dc07a8dfc9d67)))))) (q (q (q (q (q (w 0x33aa07acea31462 0x19d26feca311ae6 0x35cc6fe894f01ea 0x3d676a827f090e) (w 0x3b547ea8dfb1c89 0x2a9c07a8cf3129f 0x3aca07aced51faa 0x3b547ea80f51c8a)) (q (w 0xa6c6fc40f59bf6 0x14ec4968cbd196a 0x11547d48fd51462 0xcc4a784a7168e) (w 0x37ec76a8b7301ea 0x2a9c5188d731faa 0x14cc205847481eb 0x28c60748826929f))) (q (q (w 0x2b5a553c92f0065 0x2e4a6b9c471133a 0x267423a4b938b16 0x4bc39f89129bf3) (w 0x37f62be8b0e9bf7 0x2a5e2b0844b152d 0xd92751c29b18a5 0x72c64e436582e6)) (q (w 0xa2c5854c9d86b2 0x8941084eb39d5a 0x3b6614983d69dab 0x9ea76fc6771151) (w 0x263477e4f4d988a 0x19cc62d4f898ada 0xc3c18185f698b7 0xd546a64fb18ce6)))) (q (q (q (w 0x35347bf83e29a9b 0x6f41d08d490ce6 0x37e09180de9a9b 0x30ba0b5c16b1c51) (w 0x7646b34f7f874a 0x3f5625185c69f8f 0x1dd21fec63d07f9 0x3b540194af995f2)) (q (w 0xf3407a863f13ba 0x16fc29182769fc7 0xafe15f86709fd7 0x74e214859f03a5) (w 0x2f527f7c0190ee9 0xe941c14c6d98da 0x216618488589fe3 0x258c1ec831f04cd))) (q (q (w 0xc7e33786670e26 0x3bc446d832513bd 0xae2778c667012a 0x3b8a7f9c1b50372) (w 0xc841c3815f023e 0x1c4c48083d907ae 0x31427fac63d0cce 0x314610b83a3052e)) (q (w 0x582786c35b1e19 0x327c7514ff7812a 0x19dc4748a8e9ff3 0x14c2547c6230ade) (w 0x7ec04081198232 0x3fee0e68bd704fa 0xbaa738ce710659 0x126c2804ffd81e2))))) (q (q (q (q (w 0x40060918af09fff 0x136a801c48d0a05 0x76473e500589ce 0xc1c6a78daaa00f) (w 0x322a804c2171916 0x1742645c1b90c1a 0x11e429645d18526 0x35ea805c27b0b92)) (q (w 0x403631c83ab14b6 0x37be2e18def18b1 0x120a807c60f1a15 0x10a415f50118f66) (w 0xdfa15fc59f0c5e 0x170a3ffc3810ffe 0x15046d781f710a6 0x37be72f8deea027))) (q (q (w 0x397e1d683a91899 0x22320f2c1e50c99 0x2246b950158c56 0xf940fb8f1c9ae7) (w 0x1954436501787ce 0x40160929004a033 0x3d2a80dc62d11d1 0x189c0f24f4b8b36)) (q (w 0x12644b741e5871e 0x28bc07a4495892a 0x2f0e2868bc2945f 0x3d280ecf4707c5) (w 0x4cc3bb501f86ae 0x92c78050218262 0x408e184827718c2 0x40965f6822303ae)))) (q (q (q (w 0x1c2c2148993129d 0xf6445d850b1c7e 0x2d6c44581770c7e 0x9fc62488a50fb2) (w 0x204051809900ae 0xb24458827d04ee 0xb4c1a1800d000e 0x88c5f690250682)) (q (w 0x5de5f6901f03ae 0x26aa4a7c1d7157d 0x85c164850b1826 0xb4c5f683591e02) (w 0x75c0bb82df0eee 0x3f8c4678ad6957f 0x2eb43ec8183023e 0x2afc31f8d672046))) (q (q (w 0x3c0410b8e7d114a 0x222c5f6834306b2 0xb7c1698777129e 0x5de4b4817703ae) (w 0x334c13e80990581 0x3c025adc223157f 0xf526b3c35306b2 0x15c69448d191a2)) (q (w 0x408c4b5837d2042 0xccc19a88b11f4a 0x359c10b81b902ee 0x9f402b87448667) (w 0x43c3bb4335866e 0x359e0bb8745821a 0x39f60bb84c71d15 0x39f46a1824b1c91))))))) (q (q (q (q (q (q (w 0x39f619983391162 0x60c2148df91b95 0x102c4528e3f0fb2 0x222c04080a30132) (w 0x142c7c189ab0a66 0x39f4365815b1176 0x88c0bb80ff1162 0x75c1998b611ace)) (q (w 0x60e1c78b0082ef 0x2042199ca4b0aa9 0x2b3440246cb8246 0x2c06097887a9497) (w 0x359e30882cb1531 0xfa26fcc28b04cd 0x35b61ab86d71ada 0x353273ec2a117ad))) (q (q (w 0xe8c6f04d4d86a2 0x19cc6a48297042e 0xfcc2a788969a93 0x12ec3014de187de) (w 0x1e941c781e50c92 0x2a7c5a8460391d2 0x58254fc12f147e 0xd141a3838b1c0e)) (q (w 0x20cc4d889010212 0xf3407a87751392 0x3e961a487f89c0f 0x384c1b583890d15) (w 0x49c73d4fe382ba 0xb147f18af1153a 0xf3407a87750d32 0x10d4113856a824f)))) (q (q (q (w 0x23c04981269cf7 0xf64703838b068e 0x3d4474870b07ae 0x48440a4fe3879a) (w 0x333e66785b4a047 0x310a3ccc0e90f31 0x3b4a812c2ab0562 0xc346215027820a)) (q (w 0x40a61f383e503ee 0x40ae71c81fb1255 0x11c2816c62b1885 0x19b43328501099e) (w 0x367e1028d9e899f 0x18ac7c886e7099d 0x6439987550dd6 0x19b4332861f0d82))) (q (q (w 0x22cc44d883d1ebe 0x15f47c880950c56 0x4052267ce891d42 0x133e74484cf0caa) (w 0x264c0b084d51865 0x32943aa87491202 0x25431584cf1182 0xd2461544cf9f22)) (q (w 0x2054091853689ab 0x81409a80ac8dd7 0x187c40a81230a6e 0x3d7c1d3809f0cda) (w 0x7bc48141359d12 0x362a615c22504f2 0x349c1d883af17ae 0x89445a8e890c3e))))) (q (q (q (q (w 0x35826c5cf5f1d42 0xe0c1bf8b87066a 0x126c72d88150762 0xa8414f88c10fb6) (w 0x199430f8c4318c2 0x3a8411288b51d12 0xebc5e4502f9ebe 0x3a2430f8d8b205e)) (q (w 0x3d7c7448b851ebe 0x3d7c5c28e889793 0x348c4d589109b17 0x2f240408c2b1b16) (w 0x3a8411288b51d12 0x6044c04bc99ebe 0x40ac40a848709ce 0x198462183870762))) (q (q (w 0x199430f857d1706 0x1b047508e891ebe 0x23024c0cbc90066 0x362e2b6857d0b6a) (w 0x27441eb83870d5e 0x14043aa874f0e26 0x1b047508e891ebe 0x19945e4803309ce)) (q (w 0x3872817c17b0cda 0x5ec51950318102 0x29b43ac503389ce 0xe1c1c18bdb1db6) (w 0x13e481784872066 0x187c09e84e7099e 0x2f2401986c11ebe 0x19946c5502f82f6)))) (q (q (q (w 0x362e7508e890cda 0x15f446088ed02b5 0x1b0475086af0ada 0x3a241d88bc90066) (w 0x40bc476c8151ebe 0x1abc0408e0aa05f 0x28cc3aa83870032 0x5ec336866509fe)) (q (w 0x382c27388ec9c17 0x23042468f9109f2 0x20f47508e891ebe 0xcc36088b31136) (w 0x23b6243902f1792 0x3a84744877f1301 0x1aba476c8ed1303 0x14046c584e70da2))) (q (q (w 0x3d7c33287550f0a 0x2f2401986c11d12 0x1202368c8ed02f6 0x1abc27c855b11fe) (w 0x2541c387db1f22 0x641eb88c70102 0x2304368871312c6 0x5ec81782051302)) (q (w 0x19945e480330d82 0x3a847448f5f0cda 0x22d4459889b107a 0x19945768d8a8da3) (w 0x40a40b38aeb11db 0x2e0c1d3861f141e 0x3a2475086d1202a 0xd5c47349819ebe)))))) (q (q (q (q (q (w 0x57c06f80ff10d6 0x62c40a8f650246 0x23044c0849b0fb6 0x283c81481671a76) (w 0x40545c183a70c3e 0x3d7c7448ea10da2 0x123458b8f9091cf 0x239c35d89d10b6a)) (q (w 0x2bac2b6866d0cca 0x405430f8d3b1182 0x3d7c7448ea10da2 0x26066578c4291cf) (w 0x239c13f83e3061a 0x40541d38a0f1706 0x3a247af861f0da2 0x3747af430d9d42))) (q (q (w 0x38e4460848d1f22 0x1b467508e89090e 0x2f5c62148e784fe 0x89469383ab075e) (w 0x2bb606f8814941f 0xf9c1f189e5028e 0x3d944c0827f074e 0x1c44358e25043e)) (q (w 0x1b0480a83a707c6 0x1d544808a0f0066 0x187c13f88e70a02 0x3a847448f5f0cca) (w 0x3d7a360c30d09be 0x23b2473ce89195e 0x233437548ed8d82 0x121c27c84810102)))) (q (q (q (w 0x23046f18f9111da 0x19b42b6857d0ab6 0xc3426f8ea11d12 0x1bae10280330d82) (w 0x2c3c22688f30a6d 0x13e440a84f50246 0x22d433684cf119a 0x81401986c109be)) (q (w 0x1bac1868e890c3e 0x3a2450788e7202a 0x239e7508f5f0c3e 0x3a2450786eb1959) (w 0x87c4738dab0c3e 0x1bae45a8ea11ebe 0xf8c36888ed1c99 0x239c6d586eb202a))) (q (q (w 0x87c45a8e890c3e 0x4052368cea11ebe 0xec41d388152066 0x3a2436086d1070e) (w 0x10747e746d19ebe 0x12347c88ea11d12 0x3a842438e391182 0x159a375c6d11d12)) (q (w 0x187c37588ed09a6 0x1b4418688b51d42 0x1bae27c815a8da3 0x2ec27c8d510901) (w 0x126c24687db1f22 0x23b40a388c1090e 0x389480683e50afa 0xc34750861f170e))))) (q (q (q (q (w 0x3a2405683a70da2 0x215a473cf5f202a 0x239c03889cb188e 0x1b44332861f17b6) (w 0x3a247af9015074e 0x195c27c803491cf 0x3ffc3aa896304d2 0x36ac46082af0fb6)) (q (w 0x137c45a866d204a 0x3a2436886c1061a 0x894019821f040a 0x19947af8ea111ce) (w 0x32b47444657a02a 0x4d232bc6571ebe 0x13e42408081119a 0x23b4243848d1f22))) (q (q (w 0xc3474486570ab6 0x89401990150d82 0x3cb47af8ea111ce 0x133a09ace89202a) (w 0x137c7508f5f0dd6 0x28ca267c033061a 0xc3426f81350d82 0xa6c806902c826b)) (q (w 0x894744857d0542 0x1d622adcf5f1d42 0x261c3cd8dcf200e 0x3e4232bc2251b02) (w 0x195c476848d0e1e 0x2eb45ed855b1182 0x133c1128135070e 0x3a847448f5f0c3e)))) (q (q (q (w 0x4d604f86d1061a 0xc36112829f17ad 0x133e1f28301202d 0x156e1a481731341) (w 0x11d223bc05b08ed 0x256c4ee4657812a 0x19b43328289010e 0x1b461ac8d608d83)) (q (w 0x22a209ac62b0269 0x131c298462b9866 0x1c3e14d87c48dd7 0x23361698f9b04ee) (w 0xaec0c681470d5d 0x19545168cab160a 0x51e6558d6b075e 0x239e1eb89411c9d))) (q (q (w 0x152476c28b1439 0x112c0d2405588a2 0x23ce1c38382834b 0x30b24adc2231199) (w 0x2a2c45d49818c7e 0x283e33e807093bb 0x17ba582c21d04a9 0x14ca2f7c2e10a16)) (q (w 0x13140ad4b838996 0x3b0c1eb45ef8bde 0x12844414bc99116 0x1286452880b1152) (w 0x30b6461828b111d 0x195a619cc351149 0x239a61ace95133a 0x229445488830516)))))))) (q (q (q (q (q (q (w 0x287c21a850a91cf 0x27cc6084a1f97ee 0x31a608c6730452 0x365a037c00700de) (w 0x327c3e24c4786b2 0xe0c17082d3188e 0x166339805900ae 0x16468380bf0be1)) (q (w 0x14aa02cc4f90156 0x2fe28d80ab8a3a 0x16fc1c1879b0a55 0x874339824b049e) (w 0x18c1b98b049a4f 0x129c5f2858d00ea 0x164693818f00de 0x2fc7ae87c5043a))) (q (q (w 0x403c27c833106ae 0x47416982e1188e 0x403c19880bf0f8a 0x16617082d3188e) (w 0x18e20384a70be1 0x3e6403181d712b5 0x16627c80590446 0x2d6a031c1d713cd)) (q (w 0x14744e68e310662 0x88c031852f036e 0x18e2f782d305c2 0xd646d180ab0f89) (w 0x17bc1698075867e 0x2fe4e68d608157 0x2ae2f780ab0662 0x14121b9c0f500fd)))) (q (q (q (w 0x38fc4c786e5091a 0x202a297c28b01ea 0x14bc04a88a916c6 0x2544ee452f8516) (w 0x31ac29788a51d8a 0xcc29a83730066 0xb4c17088551e1e 0x175c6b5818c8a5f)) (q (w 0x148c608852f1ada 0xb840e0833110aa 0x25fc0dd84f905a6 0x14be02c80630156) (w 0x16367878edd06e5 0x141447385cf1bd5 0x329476245d79152 0x175c6358a6f02c2))) (q (q (w 0x4d4474800506e6 0x1c4435a89431272 0xcc756858d0e16 0xd0c1ab901f1e1e) (w 0x6ec4bf852f067e 0x13e402c80630156 0x1662f782d305c2 0x17bc16986d10f89)) (q (w 0xcc7a0807080c7 0x14be6a48d370157 0x6ec0d98357028d 0x36020a3c52f1a92) (w 0x1636456852f844a 0x51c1ab89cd00c5 0x35340e58eb0828f 0x8a463781b08baf))))) (q (q (q (q (w 0x3ac44e583a11a72 0xd5c4e685d70ce6 0xcec56e81d10baf 0x51c6eb867312ee) (w 0xa94683414786ae 0x19cc58b80528da3 0x3a1437881628dcb 0x256e61e80a30102)) (q (w 0x272e24385c71d09 0x1404454848d1185 0xa5c7c0464b8c96 0x2b76214891c94df) (w 0x392235fc6bf1225 0x13940e94b058546 0x30462628d2096b7 0xd5c4e68f771d61))) (q (q (w 0x2cda537cc1114de 0x27347588b37898a 0xd5c79e4c1186ae 0x3df43714c479822) (w 0x335404381c104d6 0x93c1548c850fb2 0x21ec1dc8b6904fe 0x19a45078c471e82)) (q (w 0xcc0388a2f02ce 0x30441ab814714de 0x131429d8c08941f 0x38b45014c11941e) (w 0x19547ef4c4782ce 0x3c942c184f498df 0x322c75c865d0cbe 0x19cc7a083b50c1a)))) (q (q (q (w 0x3044507835114de 0xa2c2b78888941f 0x3d465085b1185a 0x204c04a8a829a43) (w 0x582541c8a51186 0x2d82000c12f0002 0x34e61ac8d2783a2 0x34a64b48d891a51)) (q (w 0x1a7269dc49108e5 0xd4c784441f883e 0x106420d85b09a93 0x1b5c1d38d6c8833) (w 0x1b5c0b38f7a8b63 0x27341518c491652 0x375c07580ff06ae 0xd5c43981d71c92))) (q (q (w 0x10444e74c49929e 0x273c0138a46939f 0xa8c0eb8dd701d6 0x253e4a78c491f02) (w 0x273e242844b0905 0x2ee5b480bb0dad 0x291e31a86071001 0x332c181824b01ed)) (q (w 0x31261ab86d707d2 0x1bfc35e86ad02c1 0x353603880329997 0x38407d494f929e) (w 0x3ee30683b50626 0x354615782a91a8d 0xf8c1dc81d11a8d 0x3d0479280fb1aa2)))))) (q (q (q (q (q (w 0x27346eb833b005a 0x22926a8c94f06ae 0x2ec062867d1336 0x31247a08303032e) (w 0x2da205dc94f1aa2 0x1f120cbc3b90552 0x65c1ab89cd0176 0x2ee4a78d511e82)) (q (w 0x21ec6128ccb06d5 0xb0c4e68665114a 0x3544624818b02ce 0x2ec15783e3070e) (w 0x253c33e894f06ae 0xd540da8f6a8177 0x309676f88a486ab 0x31264a783551e81))) (q (q (w 0x33445b48dc90065 0x2fda665c3570772 0x20642858eb903ae 0x59c6654d51806a) (w 0x22ec6a88f01145e 0x1f6443d8357006a 0x2ec4a788a51e82 0x2ee4a7867d1892)) (q (w 0x3ac4a7c9c71a15 0x19d41ab8dd7067e 0xc1c68549c78176 0x131c4d44c4986ae) (w 0xb41ab89cd1582 0xd5c15a8c490676 0x31246868b689893 0x327c6a34c4986ae)))) (q (q (q (w 0x3da665c33b005a 0x27345b48ccb193e 0xaac53540f786ae 0x31241ab89cd01ee) (w 0x33c207bc0bb138e 0x3dc1588ad31572 0x3de05d86550176 0xcc07b8c6f00e1)) (q (w 0x175472740f78176 0x1e9c1b5840d0bab 0x4bc35b894b132e 0x396a206c4e51226) (w 0x171c4e3c081090e 0x243c3a94ad39016 0x3e7407b475395e2 0x28424140bb8176))) (q (q (w 0x2f2c0c5901c81ef 0x35321a8c3510766 0x2ee05d8a6f141e 0x2ec31c81470ce9) (w 0xd5c4e68f830156 0x27347c140ab8176 0x17bc19f490f86ae 0x31261ab8dd71797)) (q (w 0x51e05d814714c9 0x175c0ad850b0bc9 0x73c19d814707d6 0x27346248d3700c6) (w 0x2ae05580bb06ae 0x1c3205dc2490b8d 0x434266414795c6 0x25e21f5c411096a))))) (q (q (q (q (w 0x1e640ce45d79a82 0x43c2f2c63d1ade 0x6e448847998f52 0x7443758d609223) (w 0x1bae1ac81b30a7e 0x17224bcced90fb5 0x2f2c19c4ae3854e 0x1ffc1a98d949797)) (q (w 0x31be0dc8ea10c3e 0x31be63783ab1df1 0x3a841228d391b4d 0x3fc4684ccb98de) (w 0x7c43fa82c902fa 0x27a408f86650686 0x369c4088d271d42 0xe9c1d783b11112))) (q (q (w 0x31bc7508ccb1df2 0xd646d3417d870e 0x35bc63782171b2a 0x1e62468cea102fa) (w 0x5823cccea10c3e 0x405c04a81671cce 0x332e102866d0156 0x22ec04a8fd51145)) (q (w 0x34363368df904da 0x241c4518fd51175 0x238446e870b012a 0x187c36087d71a1a) (w 0x22241a18fc30cca 0xff408f88ad1996 0x7043d48ec7040a 0x35bc12487990592)))) (q (w 0x2344019861f0ffe 0xb267508c6f02fa 0xb246bb85e50675 0x3a8430f817d0f52) (w 0x17d8c5e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34458333727990773306359822),(1,3874194599633979097127),(2,16241320050),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(12,589390329386310641731746420243551037423630),(14,8377647834508650248384997518229536),(16,8597119583838905966732),(17,1368201),(18,13356040329),(20,71948177324236741347024346671300739086),(24,1044959370579132584),(25,1425454),(26,16980467934),(27,9224430493830433054874),(28,16174678097),(29,15637487750),(31,4169432585602442068000),(41,16309264590),(42,111611974221965),(44,9298163418683137220747),(49,1026923531660058796),(55,53199119393185895252344971),(56,106115154051119),(58,6752319077328457351318),(63,1004403330808021039),(75,1582191371073917348503010435743750),(78,8929061901823307538601),(79,16241279009),(85,12953509966),(86,1139516821147566234),(93,1085481871218155691),(95,842274297670369430),(99,53198934889708114599313542),(102,1135035762783256687),(103,38690127733172260196057114),(106,133048893849655),(108,414371851607998478),(109,576511334804889659),(110,16980238523),(111,157233853997081),(113,8117414157133615882380),(122,1572993),(123,8191291231262276444305),(124,8117409665079062012051),(125,76471679362599596372230295),(126,124257096310953),(133,16174940209),(139,1085473624679514269),(140,100953865974729753972301838),(141,128108339847318),(142,16174940333),(147,747946132074413630464809678271474394627033466932473970694),(154,1982587),(155,12483526811),(156,304552896922633806013477945366),(159,1135045110981419177),(163,6511272526240640055232958143365146),(164,842269349062525062),(166,13825064993),(167,15570641031),(173,15772401851),(180,1288131751902109710),(181,316949526648496148150007054353),(187,1080966727188471920),(190,1053945129424273531),(193,37782326397168834780151834),(203,1139516820879155345),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,38690127764707349635448846),(210,1126029113486319786),(214,14905419600110310195234),(215,95117554827398),(216,99515601338502),(223,23757471843),(227,1324083581899038743),(228,1080966173405634672),(231,68915671629080378624761991),(233,576519582350172177),(234,6899911046515867697290),(238,819750800968704134),(242,316950433342847364270152753211),(250,7121285486748886106257),(254,6752310067930112245898),(256,1099011913835569335),(263,2170465435547780508135207559380998),(264,6490990099711916418892591993913376),(265,10994736874783114616842),(266,10994736881380184383498),(268,8929309596504143314960),(272,139104530292918),(277,837765199746654346),(278,8633859946850014077069),(279,72846525226238645563138087),(285,4169446096401324048410),(288,38689795687281928719040529),(301,71116294224999283458244494836470333455),(302,4612217478921505333280),(306,96768768565387),(330,2271877479334687806636249575604240),(349,8855504605810728960144),(350,1080969475564880016),(351,4722897967006484127786),(354,2028404386284037923462673126735878),(360,4317051569788667977746),(371,837769598330101906),(372,1089973376620331187),(373,1089971177462849682),(374,1089973376486105234),(375,1089973376620322962),(377,1445685719103389721),(379,1080969473349263407),(381,2373324208112046637570628149190690),(382,76473487400254785128300658),(383,869298094524833937),(390,1058448728514699409),(397,309520977762821076142776508458),(399,1072092041962597307233769701408),(409,316949526648482652748918636586),(410,56524034381555443589931159),(414,73450028999941814593306774),(423,495504297567688632768814535452146192965664),(424,8855306450726129352861),(426,1139516821080563881),(434,4722659249834464329753),(441,1004408282301333551),(456,562985691509030944),(462,2515266397298923014271456770277404),(482,8965982406064355237952),(483,1135040163179069609),(485,9298023808193931911324),(488,7600900817820719300686),(489,792357796324009019919118565424),(493,8412584596255769239727),(501,1094496769134747795),(514,14499591248083033849922),(518,37783433386458093296287758),(519,179225227747334),(524,111225898279995991998931015),(526,1139539912234213546),(527,3874181078388394262562),(529,1589837744845701146),(531,1058467422225785007),(533,132506990280785),(535,12175328513094859710474),(537,13892804755),(539,2596457948433337581045924848066592),(541,6775072593525142472960533355421710),(547,38689795687268186367197198),(561,30409640196681291548138848826433994778),(563,8929309600352770064557),(571,14027415695),(575,73147686842055714153578574),(586,14315123807346273828881),(592,53174231592890240758044158692931526688),(597,138554707026089),(601,1288072927828451345),(608,6125797787818210116377940341415978),(615,8412584595705744941216),(617,15302631627),(618,38688024552122085764440078),(629,15053106169082238533698),(630,33247231138525652799635470),(633,8670992132375961755799),(638,16175087814),(642,9298086840439994327101),(644,8276139231400154659469378485387314),(645,16242262243),(647,130307833077937),(663,1062978719843836079),(667,33247231138525652799668238),(668,197919140020264),(676,7708172342585058639872488351555610),(685,4353724365611158675470),(692,1126029114627170474),(696,68727396483097),(699,13429734148749316948012),(700,1058442681200550027),(701,307042983687456028022492430370),(710,8707894651362940936298),(712,1135039063399415980),(713,1080994218401956012),(714,76171219020335037466517712),(715,623997346519062210572633743530),(722,14352071353534306172974),(728,106115422937248),(738,12214722614),(744,13577366650333239451665),(745,8891893644063322628128),(746,14020088509200169664563),(747,75566829874957428922351784),(750,33247231138525652799635473),(753,138550948364315),(758,9335147001362890719400),(759,102816619585687),(760,16175112400),(767,13577366650333239771215),(769,506361432161892285781030344287620814037044),(770,7545972485668694524207276902219826),(775,138554908754100),(777,213862998491190),(788,128655343706227),(789,100954604024644386245132302),(805,517287688863402494366217726312803450978336),(807,9335178533709792542925),(808,1135039612953567401),(810,16980517057),(811,12322920480632667160623),(824,1909596618937516142),(833,14351864145614343323654),(834,132504104542368),(835,56826155070416369027793036),(836,9924645567924050935814),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,3449143),(842,4178651781483469062601989610135584),(843,38690127764707354065109024),(844,3547451),(845,8191291231259122057351),(846,3874140545991747928098),(847,2957581),(848,1089999766509469807),(849,3350797),(850,1103488024195801264),(851,3514641),(852,3547409),(853,133604757168309),(854,15302516751),(855,1139540462862303419),(856,3416349),(857,3547421),(858,3383583),(862,3514655),(863,38690127764707351850123278),(865,14647165183078376472610),(866,15369420823),(867,15053047628335269134382),(868,215512265932854),(869,128653330300955),(870,10884029392041627942946),(871,4169446089253156290589),(872,132506520658095),(873,33249408057010327212646414),(874,3219755),(875,106115490046112),(877,3350827),(878,35969712453515984687718432),(880,3481903),(882,16309280989),(883,1089984369185931345),(884,68459156684156175036682227190847995984),(885,125356876423337),(886,792357796103220073476047437872),(887,11585361489697134043162),(888,1292603467974180896),(889,35665377961686688497614870),(890,3547447),(891,411079378153817808309071771250501725012002),(892,3383611),(893,15906668765),(896,4612222010010534109213),(899,932341341543014539),(900,80273610948675),(903,72846193157825370428661928),(905,3547457),(906,4125806662055278611473432932578596793771950114),(907,7017998479299053651248222931468294),(908,222109335699510),(909,14647165200672710262850),(910,14942313105852063088706),(911,15052993570294320398402),(912,138551350763584),(914,224308358955062),(915,3318091),(916,262466865186225991416331452422),(917,3023183),(919,3481935),(920,3514703),(924,34458075586179676921987090),(925,1134986279256711183),(926,2842945),(927,1292600168768159770),(929,3514715),(930,1080964526017429616),(931,80273610948709),(934,940939013525417482116043071517),(936,3023201),(937,30575955900960059980957771641211060250),(939,3219811),(940,1089951383434608754),(942,7342856270845887706040300701597738),(944,8929066367485219676221),(947,579413972580697996451278749710),(948,3416427),(949,2974043),(952,36876591438790081330405408),(954,1945625415956480110),(955,1080944184179867760),(956,810742502202245153),(958,8633913992245169733770),(959,1139543212648267957),(960,132503433552038),(963,127556637827241),(964,3416435),(965,3449203),(970,1053922586415644778),(971,11806479192865622130736),(973,9224462037722206527627),(974,70374045990929),(975,68727396483104),(976,563014831989981216),(977,37782916774043986778587161),(979,3416445),(981,309521886228302930362025762876),(984,549504033309294671),(985,100067437764751),(986,1873567821918552174),(987,1891582220428034158),(988,1085496718383251629),(989,1927611017446998126),(990,102266997989527),(994,1026919683100868776),(995,1139548159443697845),(1009,98967590600728),(1010,4169459615994218807313),(1023,75566497648920365718945964),(1024,76473782561672416254722225),(1036,16980533470),(1037,15571108047),(1039,819735405792378934),(1041,837749804301860922),(1043,864771402066083904),(1045,710613550491288791009213022234),(1047,927821796849270862),(1049,316949526648482629656355668000),(1051,133057082114255),(1053,1053955575388168256),(1055,190767415115790),(1057,1135006073687965820),(1059,9335178533710329512124),(1062,133051376877661),(1063,238048227098646),(1064,86445796998753055089745952),(1065,139104396091620),(1066,1135040162575089844),(1068,15570804917),(1123,1360149213027319825),(1124,128656685785135),(1125,1504264403250921542),(1126,596756014607177867081553363110),(1127,2629919),(1129,68723839270941),(1130,783720353071489158),(1131,8670969627573977489550),(1132,8191286726563405881489),(1133,38688024556625685391785998),(1135,157234122375182),(1136,3383599),(1137,23622975553),(1138,2892063),(1139,41875550155619055745178788509365166112),(1140,1860057023036440686),(1141,157240296472590),(1142,111225787599529898595065903),(1143,4722915986902753181728),(1144,4722915986902753083424),(1145,1126002722589589565),(1146,2596420795723314992150918663028768),(1147,71117409826871169369181331625529835546),(1148,8892380107049778143374),(1149,1026942774724313230),(1150,101252260268175301039226928),(1151,125358353014929),(1152,3547423),(1153,1058448728514674830),(1154,15704481816),(1155,11806425149669892284448),(1156,131951865233501),(1157,2482463),(1158,8855301932278463569979),(1159,106115422937263),(1160,9335142475223409205418),(1161,157234122457102),(1162,157234525331470),(1163,1080956830509563958),(1164,11142315338119512449038),(1165,132506990543017),(1166,33248411874279150472871950),(1167,9224435015571264102539),(1168,166578159304718),(1169,157233853964302),(1170,33248374958270805893660686),(1171,1139548161054187691),(1172,2596450506284257890817661898850330),(1173,1139543212648366288),(1174,16175169712),(1175,127558516924591),(1176,1139548160987381938),(1177,1558314198734880842),(1178,76472970675220451356410024),(1179,3121505),(1180,3514721),(1181,2892097),(1182,4612046342135665262624),(1183,2744623),(1184,3121473),(1185,3383643),(1186,1139548160584818876),(1187,16912957563),(1188,2842939),(1189,3416379),(1190,173177041059854),(1191,9261350994779322081426),(1192,37783101309053563033845786),(1193,1134987379708313724),(1194,594245071879327059109264850984),(1195,13960339658),(1196,100617126535338),(1197,39881606673133523814349306689380155414),(1198,139105000005852),(1199,2547999),(1200,106115020226720),(1201,3547439),(1202,869290946961080477),(1203,1139516820342284448),(1204,100617260753046),(1205,824254950485975175),(1206,114852675792886374056296508),(1207,14315123807345938333762),(1208,139105000005820),(1209,1080977173152391232),(1210,619026846056127575136268558470),(1211,9224241334399545000109),(1212,6490970279673601045798175812059168),(1213,137455262802098),(1214,1004406083547447435),(1215,1004405532851937419),(1216,8892389113697800659114),(1217,1058448728581857446),(1218,9224457533572756660429),(1219,1062978718233223343),(1220,1085473625686343855),(1221,139104530219186),(1222,133606502391978),(1223,2596420795723314992150918394544142),(1224,100617126535310),(1225,3383631),(1226,2892111),(1227,3416411),(1228,138554102481008),(1229,122059751022734),(1230,2744607),(1231,510087516549359991988106297370),(1232,35665377961693285567373326),(1233,138553431384142),(1234,127556637876399),(1235,4868288370026568071652886985228302),(1236,67103057766500568564629638),(1237,100617059385486),(1238,15704998011),(1239,1134992872366907451),(1240,316949526648482629656624103456),(1241,8929061886975671803965),(1242,9298212941231439749181),(1243,927847083804196911),(1244,927847088032440384),(1245,123616834470152191827386402),(1246,104581381609634146198454364),(1247,842269899086766219),(1248,932347939015483531),(1249,33247231138523453776379918),(1250,9334975834338937225364),(1251,114908562718749),(1252,38690127764707350038102030),(1253,1062962773569437777),(1254,1876152),(1255,999912930488664206),(1256,3481969),(1257,131957100232815),(1258,4722915967108120838173),(1259,1126029113016426669),(1260,1135039063399211180),(1261,3383659),(1262,594281945149915034867814580238),(1263,294649376460740778028737757198),(1264,7084382987553988771984),(1265,1135037413930401964),(1266,1126002723596443802),(1267,8228090126223656927371),(1268,1094477526070542490),(1269,828762944333815825),(1270,91277958146518317667762190),(1271,100616656699542),(1272,6863008486290155315225),(1273,1126029114626760843),(1274,122608029384762),(1275,1126029114626662539),(1276,96218408665131),(1277,916112505662629218849355423799),(1278,3481963),(1279,1139548160517701813),(1280,103915594293390),(1281,1179681),(1282,11585073225236054728730),(1283,13355929156954645553199),(1284,9298244509318241714317),(1285,1139548159443050557),(1286,38689980141187678482087983),(1287,122608500007041),(1288,111229919958444332773392464),(1289,1004401684494221390),(1290,1080959577744744497),(1291,1562819447629987950),(1292,14020088508102268911676),(1293,14094557334),(1294,13577366650333239574576),(1295,1089984920418369675),(1296,7084252354570109820987),(1297,8855301946026721869968),(1298,7084401006900703273116),(1299,133054799724679),(1300,7084387452663326171179),(1301,1062978719843958971),(1302,8228117154419229171866),(1303,101166680899713),(1304,7084247865269100265536),(1305,414366903872913440),(1306,193521630052369),(1307,1099011914909311159),(1308,157788307947552),(1309,8590172182),(1310,133053860028530),(1311,414371851607998486),(1312,38690127764707354065125402),(1313,4722897966455721705551),(1314,9335178534810377748661),(1315,9335147007963584495793),(1316,1085497268139204777),(1317,12765984654305782218780),(1318,13356005721448725102666),(1319,16174940336),(1320,157234122457110),(1321,1558304301116940317),(1322,132506721845421),(1323,1058471271925948586),(1324,508950193568604192),(1325,1126034609567867050),(1326,4722875433061401755670),(1327,576504734916231182),(1328,15906668753),(1329,157234122432534),(1330,16309272763),(1331,113259361722383),(1332,190223900819482),(1333,1026919682631073959),(1334,999913480378343563),(1335,122608500007087),(1336,4722915972607222480922),(1337,35667591841224500661862474),(1338,9298240005716868702286),(1339,1126033511599218739),(1340,13023896755983721513030),(1341,38689684871695755557519392),(1342,576504734916231190),(1343,1657386792527921231),(1344,132506319249577),(1345,623994323983012590088373002272),(1346,96768768483463),(1347,13356005721448725102671),(1348,38690238463190594085978141),(1349,3948017606372419125262),(1350,123617277192009961460531234),(1351,37783285817038243728547900),(1352,72842392867289571600597024),(1353,106114483200145),(1354,96768432914478),(1355,9224435015574619824334),(1356,316949526648482626357418082330),(1357,9298244509318241714379),(1358,316949526648482624708486250518),(1359,549707946659361063637782626326),(1360,4501537039220474388505),(1361,4612194984015730171933),(1362,16174932173),(1363,127558516924462),(1364,132506923172013),(1365,13577312604387052888111),(1366,8670969628123868012742),(1367,824256049930616982),(1368,124257230577833),(1369,15168102569),(1370,1126033512673501365),(1371,139104127639780),(1372,16309379294),(1373,124258706907271),(1374,16175177963),(1375,594269253753459172555980325003),(1376,132506453680335),(1377,139104530301148),(1378,8596691705582904934417),(1379,1414197357163462698),(1380,96218407903275),(1381,1126033511599759541),(1382,190221686227003),(1383,106114683740217),(1384,851282596369686674),(1385,596758433159761833296942596174),(1386,9224241334399142174874),(1387,1288072926284955665),(1388,96718234826095207838384153),(1389,16175169744),(1390,33249408002965479195099150),(1391,132506990420137),(1392,35738087718941),(1393,1085495067505189009),(1394,106114214789265),(1395,508965587066789905),(1396,9298244509317973385424),(1397,1139540462862344379),(1398,10552627567041245011993),(1399,122059884650519),(1400,38690127764707350038134806),(1401,16107044897),(1402,508966138500735008),(1403,75566829690313692289409158),(1404,316949526648482629656624168992),(1405,316949526648482626907777875994),(1406,124258706972807),(1407,9335178535359059812509),(1408,131953878499355),(1409,792729753094414482),(1410,869295895434616977),(1411,1085473625619144864),(1412,1139540462862303413),(1413,2596428236965589632700717333872672),(1414,190223900885021),(1415,9335178530961550352572),(1416,8117414168128933568652),(1417,122059884716167),(1418,1085495068847743184),(1419,2048207),(1420,9224435015574619922637),(1421,111229772163807114817044528),(1422,1139544312159592629),(1423,113811266068615),(1424,139103523545245),(1425,1139548160852861085),(1426,96718788498638895130804256),(1427,128655075270710),(1428,103916131229862),(1429,9224435015573008933003),(1430,11806492703664571342873),(1431,940873120095352198418110701660),(1432,277331515939561726010775109666),(1433,1085473625686122641),(1434,96720817654024190745346080),(1435,122607896027305),(1436,122407428963142850071593026),(1437,122059885043847),(1438,3874140543242431954978),(1439,576529479565279264),(1440,38690238463189493366620192),(1441,8966140039754874716329),(1442,238046415110166),(1443,139104530342108),(1444,13355929156955920621615),(1445,8965946382771606093992),(1446,1089975025887764626),(1447,75566792792319196128297106),(1448,4722780858017976107030),(1449,11437787534908165906454),(1450,9224218816400803995787),(1451,1058449279075721355),(1452,37783285789990254262222880),(1453,576529478961455121),(1454,619040748739955635969806680235),(1455,9335110969817562456218),(1456,1094477526137757862),(1457,68723839205405),(1458,1085473625417687185),(1459,2150183021712667094620374800023562),(1460,106115490046128),(1461,8929061901822569136274),(1462,9224430485583491883162),(1463,16376463417),(1464,133606435012778),(1465,15302631633),(1466,1085463729074946190),(1467,62568515887658852229988495),(1468,309519165923712737481087778833),(1469,15089733922307694616582),(1470,11806479192865622065184),(1471,828762947891413043),(1472,139103791669429),(1473,124259780575383),(1474,139102986395829),(1475,75566792796825545340256426),(1476,7674638247921580048399),(1477,15168036999),(1478,2596457951153752811170851329794074),(1479,842273746773524627),(1480,8228090130622240235674),(1481,9335178533709792256157),(1482,1139539913106366621),(1483,940931148534693687421135396896),(1484,117269494144196338226946082),(1485,37781330205425513064038426),(1486,1823994135250690054),(1487,96718788228419618550841369),(1488,122105197422654854925770786),(1489,8670969627573977735313),(1490,1126002723327918234),(1491,819754099772031030),(1492,13691699254),(1493,936859785381920822),(1494,9224430486133851676826),(1495,9335178530961013301405),(1496,4612046342135665254417),(1497,132505111371949),(1498,8191286724913870004363),(1499,1139548159443640499),(1500,106115489988641),(1501,127558516859049),(1502,8634076139426088599690),(1503,1589837744845766730),(1504,4722915972607222824992),(1505,8966176088344646467722),(1506,508950193568481294),(1507,1094478076094660755),(1508,6490995067490967796555642650886176),(1509,102816686727334),(1510,7674741838959682371724),(1511,7121294492848293650486),(1512,1139548159443607725),(1513,7637771781922016583734),(1514,579418204928159529598537957390),(1515,96768768688297),(1516,7121294495598012334134),(1517,1126003273486385299),(1518,157232310493198),(1519,11806767457876792705056),(1520,11142585582134701187086),(1521,1103514961828012178),(1522,114912791191696),(1523,98416425255046),(1524,4766930814040091064588401508540555),(1525,75566792792319196463841419),(1526,101167352111254),(1527,788210208669253766),(1528,1085495065290580110),(1529,76473192166759772177424527),(1530,133606434717831),(1531,15168299174),(1532,1017927327454445702),(1533,68915892990009263676293288),(1534,190221686292539),(1535,1139548161054310556),(1536,72543740526655808182812814),(1537,316949526648482620309902802982),(1538,11437499272096421175334),(1539,1876175),(1540,127555631227030),(1541,1085473625619234989),(1542,15570952358),(1543,9298023769156637687840),(1544,132506118004919),(1545,15167774855),(1546,1090003058870067217),(1547,16175087782),(1548,1139533315029967005),(1549,8412584594056276205740),(1550,111225898279992691517685777),(1551,316949526648482637352332951574),(1552,12886081569),(1553,9298212957725321977899),(1554,1135039061318180942),(1555,1585337445967462429),(1556,134156727967970),(1557,1058448728514699406),(1558,9298239982621621100591),(1559,869298093920854161),(1560,111225787599531549741875280),(1561,8855365002462174257199),(1562,33248374958270806900342806),(1563,2676339901889235614355314927876623118861860878),(1564,37783285789990254262239274),(1565,927847080649941007),(1566,1058442130840731787),(1567,163425616307353245215308726278),(1568,8929021365024385925136),(1569,1089970077414260850),(1570,8412584591307564245134),(1571,132504104640545),(1572,106115422937254),(1573,1053942373665038390),(1574,8412526042313250930856),(1575,56826413423925238221193362),(1576,1126006022265495725),(1577,9224218816400871252141),(1578,864790096045736000),(1579,7084373966059203543104),(1580,9298244509318241452204),(1581,1004405533187612826),(1582,133606435258534),(1583,1126002723596443818),(1584,101716571013289),(1585,15167963207),(1586,8191291231262276198539),(1587,1139539913509036205),(1588,131955220422673),(1589,16912711773),(1590,70729761343769471546032142),(1592,1139543212648366256),(1593,1504261104783188038),(1594,12322920496026232676366),(1595,4746529559774594979481672800354320),(1596,100617260753031),(1597,1288131758478589974),(1598,8670987641421523443850),(1599,1058448728716075162),(1600,113257281626136),(1601,11437499272096421175318),(1602,139104530301116),(1603,56826413423925238221193367),(1604,435806883542358030672054009992),(1605,9335178533160976089269),(1606,76473413397078220452782240),(1607,1058448729185837225),(1608,106114684625056),(1609,106115020095645),(1610,106115422920864),(1611,124256626532487),(1612,138004280074406),(1613,96768768532615),(1614,100617126535337),(1615,16174784685),(1616,111225898279992691584794671),(1617,130303873360038),(1618,1585329197416046624),(1619,70729023428980979902259366),(1620,1053944579802652841),(1621,1139516821147680944),(1622,139104060137653),(1623,1139516821147615401),(1624,15168118953),(1625,9335178535360469491900),(1626,1139540463667871925),(1627,138554170097787),(1628,9335178535359059763357),(1629,114363102257291),(1630,15168037033),(1631,37783285803524145505853482),(1632,76473782561674065656766637),(1633,193528073289760),(1634,111612913737874),(1635,1139544861982433437),(1636,36876591425279282112757785),(1638,1135035757279961163),(1639,2596428236965737206661004799639566),(1640,1139516820946280621),(1641,96768768655499),(1642,8929061902373466046630),(1643,132506990354608),(1644,1135039612819210412),(1645,128104850071694),(1646,76473450479738993033724076),(1647,8375632554165831827623),(1648,75564800543955386132258950),(1649,8892199938323725557814),(1650,1080977172481056822),(1651,927841582420713487),(1652,567622228614437842636289078378078121730074),(1653,16980361403),(1654,1441187618913452057),(1655,15302516878),(1656,1135039612953428137),(1657,1085482422987260048),(1658,1139516820946329776),(1659,1135020365459718225),(1660,927827294809628700),(1661,34458333818065515102724128),(1662,114912791191690),(1663,103916131229846),(1664,4722780857468220293137),(1665,71032620078056829302931594),(1666,137454725931214),(1667,16175112368),(1668,101167351849095),(1669,16376537272),(1671,101167352135855),(1672,4929100957977402469016370397888576),(1673,102264245280784),(1674,124258102993071),(1675,138004951490731),(1676,75566571647587284057178284),(1677,8191291231260732743815),(1678,828762948898177171),(1679,9335137991415326679194),(1680,61149599567608198476010638781000056879),(1681,8412526041763293757582),(1682,109412288176132714901659690),(1684,619026543677067189293726007451),(1685,7600851288121161212048),(1686,1058442681200779430),(1687,132505111232681),(1688,62871780364736984255660168),(1689,927826745054322822),(1690,68915893012529460567990440),(1691,1085473625619226797),(1693,100949475397421588864442382),(1694,1094478076094857386),(1695,9335119977016817238189),(1696,124806650757288),(1697,8412557571359201657000),(1698,10552465453942837608470),(1700,133606837510325),(1701,1089956880120168541),(1702,106115154428032),(1703,106115489980585),(1705,500184299868763656465291255862),(1706,1058449279075877039),(1707,56826413423923039533088822),(1708,114363102478478),(1709,5111761502976308495699086725669006),(1710,133056612335823),(1711,123615100178949695544115210),(1713,1085463728873414798),(1714,619038935314314707081465405594),(1715,316949526537802161915496316954),(1716,1126029664986677323),(1720,869298093987963025),(1721,33248411874279150472871953),(1722,101167352135827),(1724,18777373889420711876228171802628988962),(1725,1139544861982556347),(1726,124806851911818),(1727,133056611795095),(1729,15570616455),(1730,16980517101),(1731,139100704661673),(1732,9224214307853374431371),(1734,101167352160403),(1735,102816686727315),(1736,15571083430),(1737,76171551088751611135533226),(1740,1058452027854938281),(1741,1414189110826254383),(1742,1099005867662516396),(1743,51684530623402246461054990),(1744,75566239389998634444882090),(1745,124806986391724),(1746,1139513522210095258),(1747,1053941280395296874),(1748,127558315548841),(1749,1026919682631098536),(1750,927840490828922958),(1751,139104530268344),(1752,68723436568605),(1753,1139516821147631786),(1754,1085491767225467048),(1755,23623245841),(1756,3948017606374231113750),(1757,76473487184054515358105770),(1758,132506990420141),(1759,626473226671221762642433933487),(1760,827014676003959753418360668174),(1761,33249407908372845596770318),(1762,1139516820879220896),(1763,111234457636801837042999341),(1765,1288072926284922897),(1766,132505044066449),(1767,121509860958346),(1768,1288061932712206361),(1769,96718788444595699669393440),(1770,197919140020263),(1771,106115154460838),(1772,122607896027314),(1773,2914801762269296590870),(1774,14942159963120948363279),(1775,16174653585),(1776,13356496618756112220227),(1778,131951865233441),(1779,130304410247341),(1780,1288061932175360017),(1782,6863017558368784269427),(1783,623997346555942186269285941423),(1784,11142617107332092706830),(1785,67299874919211187190964670840311447618),(1786,37783101309038718284587040),(1787,190229135458363),(1788,91278068840496857342099494),(1789,4501374889840464887822),(1790,76473782548158868191060156),(1791,932341891634380939),(1792,224305204486150),(1793,21763284487978060213207046),(1794,8560307163784455504039),(1795,1360506088666468041019124354118458729010823182),(1796,133606434791593),(1798,9298244509318241452203),(1799,96768768655375),(1800,1585335795894714385),(1801,14351864157160289263626),(1802,34155548960842945191600160),(1803,562993937846108182),(1804,1085473625216540847),(1805,1139543212647907497),(1806,133054799659122),(1807,139104396075184),(1808,96768768688143),(1809,139104530170044),(1810,75566792796825545541599402),(1811,11843327642267988451354),(1812,316949526648496148150208380945),(1813,16174129233),(1815,1085495067438227601),(1817,11142630618130907709454),(1818,950361788171845811),(1819,132504104566953),(1820,1139543212648169648),(1821,8855274888140710928435),(1822,15369420974),(1823,131957100494959),(1824,9224435015573008933037),(1825,1126029113016328365),(1826,132506453680273),(1827,134156727967954),(1828,101167352119471),(1829,3732416491816413333175991125016608),(1831,208915598835772),(1832,37783285803501053144326176),(1833,1288072928097067040),(1834,8929061902373466005673),(1835,106114214764689),(1836,1139544862452629714),(1837,70374113124366),(1838,6973711533059362496566),(1839,68915745429563624255717533),(1840,8228094636420488208523),(1841,12322920481182758518831),(1842,68915671624575129729958038),(1844,33247194222517308220424206),(1845,12322920480632666726414),(1846,8892335049060855791761),(1847,96768164479022),(1848,93696104703966975484936207),(1849,85771571404816),(1850,10552465437452243566606),(1851,1067478468093370536),(1852,63143441561285572801942744025963020348),(1853,9224430507025914781835),(1854,132502896591017),(1855,38690127764690308614586390),(1856,131955220668523),(1857,128105319366710),(1858,131955220938833),(1859,1135039612953428140),(1861,13288988841),(1862,316949526648469126552444125201),(1863,193522637447200),(1864,132505111175313),(1865,842269349196734606),(1866,1288072927291637782),(1867,824254950418817166),(1868,824254950418858126),(1869,1932103070188691482),(1870,139103590383803),(1871,8412526040113757782171),(1872,16242262139),(1873,9224457507731615899821),(1874,137454323122290),(1875,70730388542092227409985708),(1876,71335294353921087464898728),(1877,128656685883470),(1878,131955220668463),(1879,828762946549137542),(1881,39881018366872634479966099630199267360),(1882,1139548160047808668),(1883,125358218756241),(1884,76473413397076021429518480),(1885,4169450606598893985824),(1886,747778050492138530980223074342),(1887,1558314197728223258),(1888,138548129538064),(1889,9298239962829606625341),(1890,131951865233435),(1891,1053939631262097546),(1892,194067493494798),(1893,4612217503661859012625),(1894,138554706378845),(1895,8929093430319905046642),(1896,238046415134734),(1897,4722897968102774145046),(1898,6490990114219468998643909256478752),(1899,5132046387855612792625309716643985),(1901,10470252679),(1904,4523487429434542413219445949382734),(1905,619043470298793803329509327002),(1906,2535548816574497813508442351271970),(1907,139104529948841),(1908,76472970810329540158881946),(1909,1103507265045233832),(1910,12483518599),(1911,102266795638811),(1912,35968458011863079627120672),(1913,67404551261561588951695506),(1914,626473226413025901750900834442),(1915,38689869474234035106930714),(1916,16913350779),(1917,131957099815024),(1918,8855491110951476633678),(1919,62266653421680964301078556),(1920,1080962878159519856),(1921,1099003116601573545),(1922,9298244509318241558704),(1923,138554169442397),(1925,12987642848256984088608),(1926,133606233612469),(1927,12886179873),(1928,1085473625753444533),(1929,105563586011200),(1930,139104395854029),(1931,190222692900893),(1932,190222692925451),(1933,15385710590979660546107),(1934,1026919682966642856),(1935,1049464069583937707),(1936,73148424621736776397291639),(1937,1288061931168702478),(1938,1139516820946133137),(1939,4612167947020373565454),(1940,58829173923854),(1941,1053948423999193194),(1943,8670811988390934077609),(1944,8892353066758370107560),(1945,1139538814064664765),(1946,842273747645841542),(1947,132505044123793),(1948,76473782561672416254763189),(1949,1585337442880823328),(1951,86445796998759650079014934),(1952,16913399937),(1953,8855491099955487432747),(1954,10552672619530864033806),(1955,1080963428250927248),(1956,927843781712404495),(1957,4722915986902954401824),(1958,8412584591307429953678),(1959,1080992565912625264),(1960,1288131758478589966),(1961,9297996781647895527547),(1962,138554706968699),(1963,1134986278518628433),(1964,869297544030847121),(1965,11585325460900115079194),(1966,68916999808162835058630795),(1968,1572897),(1969,86447494189286429072678944),(1971,102266796204086),(1972,869298094524981421),(1974,66498041350774506225090708),(1975,1277985),(1976,869295894897729693),(1977,11585104750433446281245),(1978,1558304301116940314),(1979,106115154436265),(1980,16443523270),(1983,869297544165040273),(1986,435807790716392139002450395270),(1987,105565598990369),(1988,73451098906579093064360014),(1989,8929174493463661822102),(1990,1504264405130010694),(1991,75564800543959784178663558),(1993,38689795660247136882516000),(1994,102816619479187),(1995,113262583201825),(1999,15369502753),(2000,15385710590979660587067),(2001,70729798237272470224715911),(2002,1089933786348986423),(2003,9224430495480707244205),(2004,139104463118558),(2005,128649974439959),(2006,896305464738879200474060775471),(2007,15369502902),(2008,1094497319091937461),(2009,9298244509317838848174),(2010,6862837375893064073265),(2011,16107798640),(2012,76473782548158868056817868),(2013,104581381609634144050708506),(2014,1080992567254704207),(2015,414376249654509590),(2016,32342160231417702827425817),(2017,128655746220065),(2018,927847086018904097),(2019,1058448728514502791),(2020,10589557131815177125947),(2021,1292595220764508174),(2022,1085463728604979342),(2024,127555631177879),(2025,139104395591853),(2026,1085497266461343889),(2027,172627352576050),(2028,10551893424772149936153),(2029,133603213631623),(2030,75566829690313692826280070),(2031,138552290582606),(2032,184171888844814),(2033,1360506088666468073205867828372196665936068640),(2034,1022419930287661190),(2035,100954161428879707919138830),(2036,86447051359318076710838304),(2037,8892380107049778143402),(2038,239480015531109440801263798633532165793746940516950048),(2039,1427413770109361549520324436728334742414688270),(2040,9224241334398605303962),(2041,1080969475833340078),(2042,589409439432289817642181112206950402490400),(2043,1288072927291637786),(2044,1126032410544562349),(2045,100951763063952187199193167),(2046,1089987120515678387),(2047,12987084350772409008145),(2048,38690127764707350038159382),(2049,1585337445162541088),(2050,1558312546246025245),(2051,113811198918791),(2052,344407298567215733376642814433437431488683),(2053,72846340938958936059797670),(2056,67103057766500569101770919),(2057,1139544312562614441),(2059,8412584595705812050080),(2060,1085473625283199030),(2061,15237587130515297517627),(2064,8855279414832968810608),(2065,1089956879381520411),(2067,38689980154697927339802649),(2069,1139543212648169641),(2072,133054799429647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36aa164c51f1ced 0x31944d443fd8bae 0x17961458f428baf 0x3f0a0bec17d1359) (w 0xa9464646c18c5e 0xe0402e8ec7202e 0xe9c6d983e71d3a 0x26b40b3861f0d82)) (q (w 0x11847de405d9df2 0x35630880d48d83 0x3d23ccca3d01e9 0x18fc5d647a9941e) (w 0x23763038e5891a3 0x26024d4c6371965 0x19e46134981843e 0x28f631f8fa6941f))) (q (q (w 0x374a592c67b1649 0x168c7314bad8cfe 0x319633e8ffe984f 0x4012637c6791d1d) (w 0x168c32b4c8d8c66 0x32ce2cd8d3a8caf 0x2cfa665c67d2005 0x18f457b4b3f8cf2)) (q (w 0x343631e8fdc95ef 0x3492693c63d1dc5 0x167c3694d258c5e 0x4fe31c813e8da7) (w 0x135269cc6331bf5 0x6cc037417382e6 0x13562f8859480df 0x3b5a2cac971161d)))) (q (q (q (w 0x19f412045f1a056 0x275631989d48483 0x2d02587c67d1f25 0x5e46804b418cf2) (w 0x36e34080da9a03 0x10da340c6c11fcd 0x18dc7dc44378cee 0x111e2cd84468d83)) (q (w 0x333a5b3c19516cd 0xddc19a4ccf8b36 0x175e00385d6866b 0x2a2269dcc251cf1) (w 0x19fc5854a898cf2 0x2e363178b8c9617 0x297234ac3cd0d29 0x19fc59a4a5d8cfa))) (q (q (w 0x128661284a0966b 0x10325e4c0f51791 0x6cc7c2440d8c5a 0xcf619e8a1a9a8f) (w 0x1302067c669019d 0x19dc37444c18b3a 0xd3e11c834e8dd3 0x7233fc67f1d65)) (q (w 0x18fc76a401d8b46 0x3ee1ad80fa9aa3 0x1eaa6b0c6331c95 0x89480447ab8c5e) (w 0x239e61288e69ad7 0x1592612cfed1bf1 0x2dd402d85c30a46 0xa6c10d82770b02))))) (q (q (q (q (w 0xf3407a83d68acb 0x58c35a870b1adb 0x35de11282789adf 0x37e2692c59f1a49) (w 0x6cc71b4d818b3a 0x9062ce82409b17 0x119a5a1cb431565 0x19f422344678372)) (q (w 0x79633d81e4888f 0x3d2a33dc599151d 0x167475e4a8f8cfa 0x2e3633b8b8c9b2b) (w 0x36fa6cbc6371bf9 0xa646a34dbf8c72 0xcf6208833c9a8f 0x404a374c5990dd1))) (q (q (w 0x13943d54dc9836e 0x35ae31c8d6a8f57 0x33626e9c0950065 0x18bc4444de38a76) (w 0x37e649c8cca9bd7 0x18c644b863110e1 0x37ee1d783ab1a81 0x37f632f84591909)) (q (w 0x2d42705cfcb02c5 0x37ec32f4e2d890e 0x38de13f8e0e9c63 0x37aa725c62f1021) (w 0x19941c383a706ca 0x10244828dfd135a 0x25ec77c8b270c0e 0x37f6750861f02fa)))) (q (q (q (w 0x37f408f861f0701 0x304c6774e4d935a 0x29842404e5997f2 0x398e6e48efa94c3) (w 0x1747318df90e21 0xeac08f838507fa 0x3aac75083af0c3e 0x3be44d68e4d09f2)) (q (w 0xd2448243fd9bfa 0xe9c6f5817d164e 0x2c9e77c89ad1c9a 0x199459383fd07a9) (w 0xe9c6f5838700ba 0x19d477c89ad1c9a 0xb844d6405d8c3e 0x3a7449a417d82fa))) (q (q (w 0x341400743fd874e 0x2f2a49ac6731a06 0x27345fd4b278382 0xd561aa8bfb86ae) (w 0x75c0194dc59b8a 0x37f604587d89bd7 0xca726c0890155 0x39343ec8095160a)) (q (w 0xd52582c3570156 0x3caa726c35719a2 0x2ac3d480351e52 0x2c1633e8b050c86) (w 0x19a413f82971be1 0x2c165828f409be3 0x16c45178dc51e81 0x75c75c4a2f86ae)))))) (q (q (q (q (q (w 0x10c344806a9cc7 0x1cc40598471088a 0x376c08181010d4e 0x3dc46f880330dc6) (w 0x9fc0f78bfb0462 0x22473183bb07c6 0x1fdc3ec8f41091e 0x204c44c88390316)) (q (w 0x70451781670cfa 0x2c1433483570156 0xf8c15d8c848d13 0xee4668819719aa) (w 0x31241ab81b90366 0xd566248355032f 0xd541a88a8f1025 0x2c1433386650156))) (q (q (w 0x3d040cb8dc502ce 0x35fa0cbc6891892 0xd5c19f8dd705ae 0x3d040cb80351c9a) (w 0x65e3448c490f52 0x25ac299855f0ef9 0xd560cb8d4c86a3 0x2f9c684802f06a1)) (q (w 0x343c5f68c490cea 0xd54537835703ae 0x117c26f895a86a3 0x157461e8409009e) (w 0x131c299850b0aae 0x2d2c36b84a902ce 0x19d414b83db0546 0xd545378e491eee)))) (q (q (q (w 0x11846eb833f01fe 0x65c1ab89cd0156 0x75c6a6435186a2 0x31620cbc19706a2) (w 0x2ac29d8ddb04fe 0x2f2c0e08c1102b6 0xcec07f85b102ce 0x65c32a8d3700c6)) (q (w 0x243c0198357139a 0xd4664f8de280c7 0xd565b481970caa 0x3d12038c67900e1) (w 0x25413586e30d7a 0x3c4436b816700e2 0x9fc15582b117f6 0x65c32a81c106aa))) (q (q (w 0x1c605585a300c6 0x3ac608894f0ce9 0x1c46eb8357067e 0x3922031c19700c6) (w 0x65c0318033054a 0x327c1e4406386ae 0x43c08681ae80e3 0x220c78987668157)) (q (w 0x3eec33c84fe821f 0x1adc35a89970e92 0x65e0978c6b1226 0x31ac0d7cf6f17aa) (w 0x28ec7d5886686ab 0x1d244a1835794a6 0x44c0a143db89fe 0x22241cd88d30227))))) (q (q (q (q (w 0x294c0918a3b0fea 0x1d5435983db00c6 0x3dbc27f87491286 0x9447d88da68287) (w 0x388c0198e97095a 0x2243eb84d91586 0x48c4de8081012a 0x1d544808bdd14a6)) (q (w 0x13e40be87491286 0x50c1ab8f6f0dca 0x3dbc27f87491286 0x2540498c3e8287) (w 0x34942a789230472 0x17cc10085071006 0x2f04094812d095a 0x10a47ba8a4b159a))) (q (q (w 0x202440887df1c96 0x1d5448086730286 0x13fc3a489db1286 0x167c36541439ede) (w 0x1c620bec66d019e 0x5c080842d0d1a 0x37c0918a3b09b6 0x1fbc40588ef1cea)) (q (w 0x228c7558891105a 0x240427c85cb0286 0x13fc3a489430eaa 0x269443041439ede) (w 0x1fbc40584c301be 0x23240be853b0066 0x240427c81431c7e 0x50e7b784ff0eaa)))) (q (q (q (w 0x8063368123019d 0x102449a821b0ad1 0x13e4682850d1c12 0x1f1211cc6090ce6) (w 0x93c6c98357976e 0x27dc4c68279157a 0x14cc0cf81cd044e 0x12d426485f51716)) (q (w 0x34143728e470a1a 0x8e41edc67309f2 0x171c67e85668473 0x160410d85650536) (w 0x168c11c8032885b 0x5bc4b288108473 0x314a2a7c1671f86 0x5f40978879075a))) (q (q (w 0xa6c2cf866d019e 0x155e71f85a30066 0x3c1c2738b231021 0x168c019854f0aae) (w 0x33c22a7c59f1c7e 0x14f415085c310a6 0x3f0c27382008aaf 0x197c1de83b51022)) (q (w 0x349a2aec59f0c16 0x47c09788790752 0xcc33680cf02fa 0x5f62cf88ad0b46) (w 0x3c1c0be8c471f85 0x153c2ab8da70aba 0xcc11c8e3f115a 0x1b9433985a30b3e))))))) (q (q (q (q (q (q (w 0x311c7cb417d89f2 0x38fc1528e868473 0x13622aec8c90066 0x3bfc693455f907e) (w 0x1596450811f0246 0x38fa2d8cf1b0e19 0x2df232fc4f91d0e 0xf5a2d8c38f0b62)) (q (w 0x14ec6c14147828e 0x14141bf8af704de 0xb6c2b28147070e 0x197c13f85b110e6) (w 0x334272855d1106 0x36b411c86690ce6 0x232401988a10aae 0x157627c817d1c7e))) (q (q (w 0x2edc32fc4bd0bed 0x36b42ae86898c16 0x22842ab86e50ce6 0x23240198e3f02fa) (w 0x20472d455789f2 0x171c4e38a008abb 0x2c8c2c5880b0cc2 0x2ec13c46a78536)) (q (w 0x244c2808081090e 0x2ee14d86b70e96 0x15141b78a770c8d 0x2ff456684ad0a9a) (w 0x2ec4a589970f4e 0x19b43348673025e 0x94456940bb89ca 0x85c6298279075a)))) (q (q (q (w 0x45c405454d8536 0x2ec0b38f9702de 0x1a9c066854d10e6 0x232445180330aae) (w 0x19a437286731c7e 0x1fba05dc4f902fa 0x153603188611ba2 0xd0c18c833b10c1)) (q (w 0x3fc2a6888307aa 0x3c6c38686b714a2 0x19cc6d883930586 0x157466d431982de) (w 0xa848158c71090e 0xc64454877f126a 0xdb218cc673085a 0xeec1028fc5129a))) (q (q (w 0x19842b38e45070e 0x153609788a10afa 0x155e1c78fc91229 0x1d241c38bb90a01) (w 0x19cc35b86b51e36 0x248c3f7455d89ca 0xa94430855d0d4f 0x22a42ab888300c6)) (q (w 0x19cc24384770a9a 0x1a9c43044778102 0x38643e2454d80c6 0x17f41f185f703fe) (w 0x2ff43238387095a 0x1adc4cb87a71e36 0x17242e3856d0a9a 0x13942ab8883054a))))) (q (q (q (q (w 0x1536339842d1142 0x22a43bf902b1269 0x10b404084770a9a 0x73413d44778ce6) (w 0x19cc21689350542 0x21cc18c880b08ee 0x19a4336817d0176 0x17da2a6c4f90dca)) (q (w 0xb0c25688830d4a 0xdbc5fe8387071e 0x1d2c34c89431e36 0x139409787550e92) (w 0x157613c820518de 0x9fc15285b11105 0x1dfc11c88a90aba 0xc6440584770a9a))) (q (q (w 0x19a4372867310e6 0x2ec27c817d0cda 0x2c0c13f81468633 0xe1c1d084b51106) (w 0x31fc1bf85f709ca 0xb6c52d85651152 0x1b940da877f0472 0x13e4216817d0cd2)) (q (w 0x2ec18c82250ce6 0x8e673e8934828f 0x10b418c8225028e 0x51e05d84f90ce6) (w 0x2f0c10d8e091b55 0x2ec27c817d1142 0x27dc6c982788633 0x14343398319044e)))) (q (q (q (w 0x14ca0a3c0bb028e 0x319c49a81cd0986 0x2ec27c850d028e 0x51e05d83db0c12) (w 0x17d416d8abd1a31 0x3ab433981b90c12 0x13e40a380330a1a 0x3c7c2e043198176)) (q (w 0x15a42bf8a970b8e 0x143418c840908ef 0x2ec0a380331d5a 0x13e4339817d1142) (w 0x51e2f18fba8177 0x4ec09b805102b1 0x22fc67d887e80a3 0x13e40d741379152))) (q (q (w 0x12f430a85f28277 0x5f626186730a52 0x6be5dd81fb17ad 0x1aba18cce930065) (w 0x1f722a6c3af1a7e 0x15763e587cd127a 0x21ca2b2c12f10e5 0x31ac09d45698b62)) (q (w 0x28041db813b8102 0x59c6488f608d4b 0x21ec2ab888a8d4f 0x7bc55746cb9186) (w 0x3e5c6fa88a48daf 0x2547a488a31152 0x21e42ab88888e33 0x209c2ab88228ecf)))))) (q (q (q (q (q (w 0x20fe040809912a6 0x1ad43d387490c95 0x34054464b8d6e 0x333431548d38012) (w 0x1e82315c8a91186 0x3d02487c7d102f2 0x1f224a6c0f51b16 0x253e430886d1d96)) (q (w 0x1a9e53581ef0d4d 0x256e3308a1107c5 0x1afa4dec4e711dd 0x11dc36046bf8c66) (w 0x27de246891c938f 0x3b02508c6bd02c1 0x108c2804a2f9ae6 0x3084211c429145e))) (q (q (w 0x3c1c6804a2f81ea 0x3d41728a2f18ee 0x3fd43c24a2f9df2 0x229444187a10b6a) (w 0x28bc43088a91f12 0x9fc170851b1d0a 0x350414c8c2101ea 0x314c6288ea30a1a)) (q (w 0x38c46a080bb09f2 0x47c372817d0bd2 0x5f23c2c6730706 0x3d0452f4a2f8a1a) (w 0x292e5338a031d0a 0x29be35a874918dd 0x22a43f7810502be 0x13944ee4a7790c2)))) (q (q (q (w 0x25452f848d1186 0x277627c8f4114ee 0x27740b38f591ec1 0x29524eec4f91496) (w 0x342c29d835f0556 0x1e140198a2f13ba 0xb846a08383023e 0x1b940be85e91c62)) (q (w 0x3fa43ae435f8ce6 0x3294272862a8f0b 0x1af439889391fd2 0x186c516462b812a) (w 0x14d405d848d1a42 0x277469288ba93bb 0x9b40e085310eda 0x25431586e30f06))) (q (q (w 0x31ba315c4f90176 0x1d743b689dd9272 0x3be427c862b1152 0x3d847ac8a028c57) (w 0x105c496862b02ce 0x3c7410e819d0066 0x87c10b824906ee 0x146c283835f040a)) (q (w 0x38c417082e51a82 0x19cc372817d0bd2 0x31ac07a8142843b 0x19cc37285e91c62) (w 0x350410e83a3075a 0x8760be850d02fa 0x3be43258ff711cd 0xbdc29b42e581ea))))) (q (q (q (q (w 0x91c78e80c714ce 0x25f41bf80af040a 0x50c2fe82e5070e 0x13e43398033031e) (w 0x28bc08f851b0176 0x1b942a68c6b01ea 0x350410e8c5b1db6 0x192c0b040af82fa)) (q (w 0x12d404085f70bfa 0xdfc0d083871402 0x19cc05782171b12 0x28bc77c811f09f2) (w 0x1b942a68c6b01ea 0x350410e8c5b1db6 0x3c7452a40af82fa 0x19cc64f853b06fe))) (q (q (w 0x276c6ca8784818f 0x1d240e089631202 0x185428185310eaa 0x12f422f85f7090e) (w 0x92412380330812 0xdfc20b8205042e 0x25fc1d68fe5087a 0x19cc07a80c7015e)) (q (w 0x316c28d850709f2 0x350410e854d1df2 0x2be0be8a2f0dca 0x31e33986190cbd) (w 0x87433980af12ee 0xdfa057c17d1a82 0x3d8433983a3202e 0x87428d80af02ce)))) (q (q (q (w 0x2a0a057c17d1a82 0x14046528487023a 0x2540b086b50e92 0x2a4445242e598d6) (w 0x228c4548505086e 0x34a4019837305ca 0x3f6c7f28c6b1e1e 0x19cc05780630f52)) (q (w 0x3be462d811f09f2 0x1b946a0821d0a9a 0x3da2057c17d145e 0x350405786a5018e) (w 0x3f043e540c782fa 0x8763e487bf0fae 0x34040e9812f10f1 0x178c6b9421d843a))) (q (q (w 0x1394760842919ee 0x31a172c21d1e0e 0x1d72063c17d0a1a 0x2d24692856d1b7a) (w 0x4146a2435f841a 0x394c21bc8610fde 0x18c1af876f1202 0x2a4c172435f928e)) (q (w 0x21fc7a4867918da 0x65a21ec06310e6 0x25433c821d1526 0xd7c45188bf1e0e) (w 0x65e2838063087a 0x1afc35e816910b5 0x14340cb41698f76 0x13e4063835f8066)))))))) (q (q (q (q (q (q (q (w 0x2bc0be8d410176 0x3dbc5498a02818f 0x5f46a080c7087b 0x5f421e8d40818f) (w 0x2fc47a08142887b 0x143409d8f4d0a46 0x5f42f48d410a36 0xd7c63580c7015e)) (q (w 0x5f46a080bb09f2 0x65a09dc43d015e 0x9e421c80330ace 0xf84123825300f6) (w 0x54c0ab8f6d11a6 0x10f409d83b71526 0xb9c00680ed01ca 0x1b9427c8673018e))) (q (q (w 0x2bc0be8d410176 0xee471140c780c6 0x5f46a086e5018e 0x388c1288ac2818f) (w 0x22a42b488828277 0x15bc2148cce832f 0x157404486cb0ece 0x30840cb80f51d0a)) (q (w 0x22240978422848f 0x30844d680f510de 0x178c21188be85cf 0x3d4742824706bf) (w 0xa646108197135a 0x220a123c27f0536 0x108a21cc8731f42 0x21e2211c1d31a26)))) (q (q (q (w 0x10e417384231f42 0x3d427285010e96 0xd7c45442e7935a 0x272c4d680f505ce) (w 0x1e9c326814685cf 0x31b44d786b7132e 0x3d4635810f1ea2 0x2c0c343410f935a)) (q (w 0x9e404088d3021e 0x15b412882c904a6 0xb920a3c50d05ce 0x65c2868a0301ea) (w 0x5f405d84f90ce6 0xd7e0638a03015e 0xb9c12882531621 0x2ec372867306aa))) (q (q (w 0x280c057817d1a82 0x13e4533827f0322 0x5f428680c706be 0xb9c0a3803285cf) (w 0x280c0c8835f04fe 0x350405d84f90ce6 0x51e06380af02fa 0x14e43d38df30ec5)) (q (w 0x333428a81e90836 0x2bd4223874b07de 0x29da0f4cccb178a 0x17dc2fe81e90aca) (w 0x251c07a84f901ca 0xb9e33986cb096a 0x17dc2fe81e914ed 0xb9c0ab811f01da))))) (q (q (q (q (w 0x38c05e85c90d96 0x251c07a86e5021e 0x148c12982510ada 0x9e441f84b51946) (w 0x2a1405780c70592 0x350414c84f90a1a 0x7a6339814702fa 0x333c66684290ecd)) (q (w 0x172436580f5091a 0x7a40718197017a 0x9e4291883f021e 0x94416482531946) (w 0x2bc37286730ada 0x13e42868a85018e 0x51c0be8d410532 0x67405e80e2821f))) (q (q (w 0x3fac47c8cd3048a 0x170c2e380770a46 0x1de14c8a8506aa 0x22a42f18ccd13ed) (w 0x276c543843881c7 0x220a0cbc7490e96 0x65c65288730aae 0x7a6071876709ca)) (q (w 0x19cc08780770d96 0x2bc28380bb0dca 0x51c6a0850d018e 0xd9203bc4f902fa) (w 0x21cc44187ef071e 0x43e07a88610aca 0x1fd2129c1051c2d 0x1eac43342e78f56)))) (q (q (q (w 0x12341c782e704a6 0x13940cb8ca485cf 0x94c3f5419790f2 0x12340cb82e710ba) (w 0x213c3b742e7821e 0x22fc3fd8d25020a 0xd56454886d10fe 0x22ec08284e51b71)) (q (w 0xb9c43d88690fee 0x8145f88355021e 0x20413d82790a46 0x141c05d867300ee) (w 0xa6428680af018e 0x5f427c81471a82 0xb9e611835480ef 0x2540f48ddf0d95))) (q (q (w 0x141c28682e7021e 0x51c03b80331ec2 0x350405d84f90ce6 0x31c7b080af02fa) (w 0x5f46a086e50276 0x51e372813a80ef 0x20438c89910065 0x174c2d8855704fe)) (q (w 0x383c54543558ce6 0xcc09781d7048e 0xd541b988831112 0x2ec27c84e50ce6) (w 0x21ec6ef87ca86ab 0x21cc43c819716b6 0x141c27c867306aa 0x230a0cbc50d01ea)))))) (q (q (q (q (q (w 0x9ec496808101c6 0xcc6f381d7048e 0x19cc2e58197026e 0x143418a80bb09f2) (w 0x31c03b81471ec2 0x1de0be8d41015e 0x1f3443780890d7d 0x1fea057c0f51106)) (q (w 0x27ba063c86d02e6 0x4de262807703a2 0x21844338cfb10b5 0x1dc29f8d90828f) (w 0x10dc4678ad8832f 0x3322123c8a50fde 0x381a1aac28b1de2 0x1f843f680950dba))) (q (q (w 0xa2c1aa87e90fe2 0x3d0c04a8c3686ab 0x7c40f781f306aa 0x1dc05d8247032e) (w 0x4dc7b08147135a 0x65e2e584f9145e 0x1fac08284291c15 0x222461d82479116)) (q (w 0x172c0a381971106 0x3d8409b8a2f09f2 0xd562618e8a832f 0x65e03b81970066) (w 0x1a021afc35500ed 0x108e2238fe9133a 0x91e42e82471111 0x1fc43f089051fdd)))) (q (q (q (w 0x10de14581730dba 0x218c6e080190e65 0x12341458437103a 0x91c07a80bb09f2) (w 0xb0c75344379ec2 0x2cb412c8387064e 0x1da4349870b1a4a 0xd2435b86b90d6a)) (q (w 0x21a47f4810502e6 0x91c21b88bb0fee 0x6cc283842307da 0x5f451780f500ee) (w 0xd7c0198f61032e 0xa2c0b94327826e 0x218444188a50fde 0x4dc07a84f9064e))) (q (q (w 0x1d72193c35f0066 0x108e7118383040a 0x34ec21bc4e51151 0x47c21183870762) (w 0x1e9c06f815f1016 0x1c2c38686b513b6 0x3aac3f78ad9020a 0x1b94339809510c2)) (q (w 0x108e27c8c3b1ec2 0x108c21cc0951149 0x65c1af8033064e 0x28bc0be850709f2) (w 0x36a46784137826e 0x372409b41978a7a 0x28bc09b819700ee 0x362c03b413780ee))))) (q (q (q (q (w 0x337c6534197826e 0x1da14ec29d0366 0x2cfa193c1371dce 0x14c40f783e3070e) (w 0xd7430e84c30bfa 0xcc03182e70a7e 0x1dc14e850709f2 0xa76193813702fa)) (q (w 0xa745018e571edd 0x3d8a14ec077026e 0xe946358b410c96 0xcc3ff86a7070e) (w 0xd542fe85e90a62 0x14fc1ae861d0986 0x25340d9851b0ce6 0x65c193829d1df2))) (q (q (w 0x13e40be8077026e 0x4de040892280ef 0x1de0be850d00ed 0x1dc37286730d11) (w 0x5f44cc8f0c82fb 0x65e33e867900ee 0x28ec3ee818b102d 0xf942f181050f3a)) (q (w 0x12f47d886ab0ff6 0x5f41ad886d1152 0xa760cb807709f2 0x2292173c60900ed) (w 0x8747428efd0b72 0x342c72381430316 0x1394637874f13a2 0x59c3558f0d0a6a)))) (q (q (q (w 0x3ec41f1827f07ca 0xa74173835b097a 0x65e03b84f9032e 0x3d40a184bd1c8d) (w 0x31ac03b8609032e 0xe6c43f414382fa 0x2fd20bec9af100a 0x1aec370826d0382)) (q (w 0xcc7b0809502c2 0x4c410282250362 0x25f41c0837f023e 0x19cc4a389a30752) (w 0x50c0cb80770176 0x182c65c421d80ba 0x251c16d821c853b 0x1b9403b8143053a))) (q (q (w 0x1324299421d8ce6 0xd7e2868e4705cf 0xb9e33982e70be5 0x7a4211cd0b0d95) (w 0xc1c1af82e70a0e 0xb6c0cb80950602 0x1b9403b8143053a 0xb9e33984f90176)) (q (w 0x91c36586dd02d1 0x30c0a389e30b8e 0x2f0c0c880c100f2 0x3bb4115815302ae) (w 0x25417381dd000e 0x2ec27c85cb04ae 0x65c07a81b9036a 0x19cc3728143053a))))))) (q (q (q (q (q (q (w 0xc0c18282db043a 0x12b436940c180ee 0x141c3b384e50be6 0x108c0f480e3091a) (w 0x164422f84088187 0x99466282a7018a 0xb94036815902ae 0x6f40dc80bb09f2)) (q (w 0x1b940a1829d01ea 0xb74181830505b6 0x304019867300ee 0x7643be406d832e) (w 0x30c040806d0362 0x50c14e80bb09f2 0xb7418082db0dca 0x30401983db0ce6))) (q (q (w 0x1b603b8307032e 0x65c27c810f1151 0x19cc3728143053a 0x54a05dc07705b6) (w 0x1b405d405180a2 0xc0c16e805102ce 0x50c03b82db060a 0x4143fb40518dca)) (q (w 0x19cc028865e80db 0x2b2a028c0770c12 0x19cc03b8051097a 0x1de150870e80a3) (w 0x9f205dc62f1159 0xc9c67540c196ee 0x26b402e82db1df2 0x123453a40c3826a)))) (q (q (q (w 0x15aa062c5b70b66 0x80a071c5610592 0x23120a1c1cd0542 0x18b443541479a96) (w 0xd6c67a416990b6 0x2dcc58a41978546 0x7a6319887683bb 0x4d44d680630441)) (q (w 0x87658e82208407 0x7a459082030781 0x330409a89ad043a 0x4d430f8607135a) (w 0x7a45908bff0cb2 0x80e09a861f0c0e 0x876445848d1105 0x21ea101c203128d))) (q (q (w 0xa84697422b891a 0x9962bf891a848f 0x4d216ec6091851 0x257420442e580a2) (w 0x2b0c4d685830c3e 0x80e1018135128e 0x13aa173c227157d 0xc9e27f85030916)) (q (w 0x19345cb823d0d15 0xd7e1eb83d503ce 0xda4025823316cd 0x2c84423404b86d6) (w 0xf6e07582ee8783 0x108e2e0865309a9 0x7721f5c05107d5 0x2b9c433443d8a76))))) (q (q (q (q (w 0x117e43488030f92 0x12f643d859910f1 0x2042264c56f1861 0x16c6e744d58b3e) (w 0x48c097880489d7 0x15766e785668a9b 0x220a26ac4d51015 0x2a522b4c80b071a)) (q (w 0x28122b5c081012a 0x1adc4a58c83159e 0x369a2c8c6b90d26 0x16c66d689350b3e) (w 0x17a60048edb169d 0xaf22f9c28b0b69 0x1812126c24d0192 0x2041cf8e070a96))) (q (q (w 0x9f413f87930e0a 0x78c13b86910d86 0x81410580330382 0x366c641832f05f2) (w 0x1e243498fd706de 0x31ec35b86b91296 0x187c3fe880d1012 0x20442a680d50c86)) (q (w 0x18d440a82cb0c6e 0x3fac2b140d5900a 0x78e33985c30b8e 0x23bc47884e719f1) (w 0x3a8416d805c857b 0x24b422a8a4e85b7 0x223c04a80c68a97 0x3cc2063c0f51152)))) (q (q (q (w 0x1e5c7c346058ca2 0x1e5a315c0f507b2 0x2834601870b062e 0xe3c106831b11d2) (w 0x15f458c86c0862f 0x7bc6da431b8c6e 0x380a325cc17125a 0x135c00d80450962)) (q (w 0x250c63a846d1eea 0x2ed200dc4291326 0x365c4954045886a 0x194e31a872089af) (w 0x1966247818511e1 0x6232fc12f09b9 0x226c3ed8687810e 0x1a1e14486868d13))) (q (q (w 0x350a352c0870fb1 0x147419f834103fe 0x35f419e8a268d4f 0xcf657e81db000e) (w 0x1b0659288cf14a1 0x222a34dc0270d35 0x3e8a361c7cd146a 0xa2c58746cb800e)) (q (w 0x4d451b81e88da7 0x299236ec51b0a42 0x1b96101813500a2 0x3caa382c4351655) (w 0x792387c0f50cf2 0x1c665ac86970b5e 0x1c86145859d1065 0x16a632685a90a01)))))) (q (q (q (q (q (w 0x158a0dac1b51445 0x24dc28045978b2e 0x19e42d585ad0c9a 0x16b67998d9c8b57) (w 0xa346508dd504d5 0x10223aec66f0cce 0x10223b3caa5180e 0x305a3c2cd070a96)) (q (w 0x22223c4ca6b1a82 0x43c04a8ef11b86 0xc543378f61018e 0x1812063c03306c2) (w 0x9fc28680c71e1a 0x38f40ee8b470ece 0x184400287850a76 0x381429540c7862a))) (q (q (w 0x1e1429d80c7021f 0x12fc2fc40c7862a 0x17ac33a45f98a52 0x74c44145eb80a2) (w 0xf6437686530f9a 0x24e478546538cce 0x17dc33386530e22 0xc042fc850d0bd6)) (q (w 0x2d1c3048d0b0686 0x280c7d781dd0f12 0xa9c150829b054a 0x1e1413f8767018e) (w 0x184400283150a76 0x2fdc2df9010818f 0x20aa2f5c4111036 0x134c23e45f7871e)))) (q (q (q (w 0x2b04029841100a2 0x12d4568447d80a6 0x181c31a88dd0bea 0x17d60828a5089a7) (w 0x209a269c4d31c45 0x254c3bb87951bea 0x194e6038e588bf3 0x1044376cc0711f5)) (q (w 0xecc1db80108f53 0x20413981188f57 0x9ce3958c1c8233 0x6540cc8d251069) (w 0x1f040e988108e57 0x13f423c84a683a7 0x2dd47fc863d0a16 0x2c1c5ba80bd042e))) (q (q (w 0x172462c8455042e 0x9d45de40bd8b86 0x2f223ccbf70822 0x180a05ec6430a76) (w 0x3c5a2e1c9bb0f26 0x4d40028799142e 0xd7462145c98b3e 0x165c6c98d548c07)) (q (w 0x1fe22cbc63f044a 0x2040d18793820a 0x764453827d0b36 0x231433b8005200e) (w 0x11fa0d1c06310d6 0x30f44ec852702d6 0x205402b805f0f36 0x4d40d18fe50342))))) (q (q (q (q (w 0x2f6c1c18c41023e 0x31446cc8ecf1aaa 0x231433b8005079a 0x165c31f82251182) (w 0x68e818816082d7 0x166c38588a70d6a 0x3d400289b107ae 0x4142ee447f911a)) (q (w 0x1e4c09a8e7e8bbb 0x59c031886b000a 0x215c70e88a70f32 0x19de004800d014e) (w 0xf941d384ab1d9d 0x21ac00289a10686 0x19dc04f87f900c6 0xb0c42b87db010e))) (q (q (w 0x7d45728c428cef 0x7d47ac860283eb 0x39fc50d88a683eb 0x1fe40828857000a) (w 0x4d43cc806310d6 0x3c433b81f502ce 0x1dd20fac0eb05b2 0x342c460859d0cfa)) (q (w 0x180e42b80051202 0x21c3ed818b15d9 0x4145f1860302c6 0x21ac42b83e502ce) (w 0x7d41758301169a 0x22f20fac13500c6 0x1d62175c5a102b6 0x7d43fc4415882a)))) (q (q (q (w 0x180e2858fb283eb 0x1408281351391 0x16743fc806310d6 0x27c3cc88571182) (w 0x8b418581508cef 0xdf431f901707ca 0xe94578811f0702 0x1dd448080df102a)) (q (w 0x16740fa8005116a 0x18c43581051182 0x19dc04f80870fb6 0x1e6409a87f910ae) (w 0x1e6409a900083eb 0x27c0fa818b102a 0x19dc04381050fb6 0x215c00288c10b3a))) (q (q (w 0x7d63fc806310d6 0x38ba116c3a51665 0x13e417546778a76 0x1404381051392) (w 0x4d43fc806310d6 0x7d442b86770fb6 0x7d60fa86771406 0x27c2d18105183d)) (q (w 0x1409a81f5114e 0x1fe4031886b10ae 0x22f42d0877483eb 0x7d2175c0051d42) (w 0x19dc46041f58f32 0x323440a46778b3a 0x19dc81886be8f27 0x215c4538005013e))))))))) (q (q (q (q (q (q (q (q (w 0x19de0fa887d0f32 0x2a7a3ffc4f9114d 0x41420880351d9a 0x229c031886b0ff2) (w 0x5e46f4890105d6 0x215c33b87db0ffe 0x19de3cc81f510fa 0x7d443e809f1ca5)) (q (w 0x19dc2d187bb0d7a 0x4d4002879910ae 0x373417e8fd483eb 0x229c12c82be85fb) (w 0xbc417a82fd0652 0x9fc1408285073a 0x168437a8cc915f2 0x15b42be88bd05d6))) (q (q (w 0xd8431c83b10cc2 0x205426f88b3107a 0x230427288c509ce 0x1442b83490e42) (w 0x7d407a888d030e 0x1c7424588f085d7 0x332457c83891742 0xbd61a481870b46)) (q (w 0x38e445e85a1204d 0xd2439088c10946 0x3d4446800510ae 0x1dfc45e42fd83ea) (w 0xab46648c430b42 0x229c17e827f0566 0x2314175887d05ea 0x137c27284e109c6)))) (q (q (q (w 0x2304459889b107a 0x1442b83490e42 0x7d407a888d030e 0xbd600288ee85d7) (w 0x7d407a888d030e 0xbf609a87f905d6 0x24041ec82611245 0xbf427f87550e26)) (q (w 0x3d442b834905d6 0x7d444687f9030e 0x191c46242eb826a 0x342c495856d0bfa) (w 0xf641a1853b15b6 0x1d2c38987a70216 0x61c07a84ff0eaa 0x42e09a81f5111a))) (q (q (w 0x23143bf85f10069 0x22d408584df09ca 0x4745c08c428217 0x16843cf88c50a76) (w 0x42c28588bd1502 0x22340c38857000a 0x3602085c4a303ea 0xe2c11a887d164e)) (q (w 0x1b8424b871f0d22 0xd341a584e109c6 0x23bc33888f10686 0x23042ce87210ee2) (w 0x22cc44d883d0216 0x61c07a8857000a 0x1fe409a81f5111a 0x31ba085c2eb10d6))))) (q (q (q (q (w 0x162c2e342fd830e 0x9fc17e88c51c8a 0xd4c1ac83d91886 0x22340c388b50686) (w 0x23a438587bb1272 0xbf60fa80f5000a 0x168c17e84671885 0x21ac42b810b114e)) (q (w 0x19de3fc813505d6 0x1504638850b1501 0x281c1ce454184fe 0x26a447788bd09ce) (w 0x19dc178860d0af6 0x22cc41e83870a82 0x3cec2d3867113fa 0x61c00287bb1272))) (q (q (w 0x42c45385a301ea 0x1fe409a82eb10d6 0xa14140827f118a 0x15060fa888d10ae) (w 0x23bc47884e11671 0x15041ea834b1742 0x1c2c459889b107a 0x1eec49c8f3b11d2)) (q (w 0x1409a88570b46 0x229c44687f9030e 0x15060fa80f50216 0x8d443e8b2704cd) (w 0x7d444688570716 0x1384245871e8cef 0x24e479d88ef11e2 0x19dc4d848178f76)))) (q (q (q (w 0x1b8444688570502 0x140fa80f50ce2 0x33b454685408cef 0x20f4348834b07b2) (w 0x22cc40b88e90e16 0x1417e86771136 0x42c45385a301ea 0x4d4175886b10ae)) (q (w 0x7d444687f9030e 0xa141a6883285d7 0xbac54788c085fb 0x42c45385a305fa) (w 0x3d442b8005026a 0x7d444687f9030e 0x126c09a88f08217 0x61c07a80050b3a))) (q (q (w 0x223408587db0ff2 0x1dd2175c85703ea 0x14459883d0d12 0x1f6c144818701ea) (w 0x150642b81f5111a 0x24ac4f083c7056d 0x2b04527853b023a 0x215c45a85a1117a)) (q (w 0xbac460810b03ea 0x4d42a042b7914e 0xade08587f9056e 0x1409a85a30cb1) (w 0x1f6c0fa80f510ae 0x42e3fc810b056e 0x21f20fac1231029 0xd8c19542b791a2)))))) (q (q (q (q (q (w 0x1dd437a810515e2 0x20413f8d6e85d7 0x18c6158f2f111a 0x31fc5a7838717d2) (w 0x3407f88b511a2 0xd8e31f810b0446 0x139c5da8201114d 0x240c40a8af10a4e)) (q (w 0x17c02b8133026a 0x18fc1b1811f13e6 0x3fc04f810b000a 0x38b4536405f8f32) (w 0x2bc440a86a109ce 0x27c002811f0266 0x23021b1cea10f32 0x42c2cc89ab0bd6))) (q (q (w 0x2c6a1e3c8bd0a16 0x32ec40d88c1090e 0x1dec13f850b0bd6 0x37fc05183c711d2) (w 0x143cc810b0446 0xdf22a0c05f1d42 0x18c19b888d17be 0xf1c474870b0a82)) (q (w 0x37fc051827f04fa 0x88c3cc809f000a 0x17c1b18ea10216 0x1d841eb433781fe) (w 0x3104652848d0b6a 0x358c4df88c104fe 0x1c2c3a4877b0102 0x3a3447489c90fb6)))) (q (q (q (w 0x1419b88a70d42 0x88c3cc80ff013e 0x17c45e8ea10216 0xcde1eb888c80bf) (w 0x2f9c1be83871d9e 0x9f413f81ef005a 0x1c2c08f808104f2 0x144748af11392)) (q (w 0x2a421b1c0ff0216 0x3b3c462888d09ca 0xe141be8639070e 0x1d645f38e7d01d2) (w 0x1a842cc90071182 0x3a843cc810b06c6 0xa848054363917a 0x2f21e3c53d039a))) (q (q (w 0x11e435040bd854a 0x42c04f83630a16 0x143cf447980be 0x7d22a0c479013e) (w 0x231431c8ce10762 0x3a423c8af10a82 0x3fc08580050eb2 0x27c02f8ea10f32)) (q (w 0x329415388c088f3 0x121c68d88a70dce 0x1d2404f810b0d2e 0x1506002879911d2) (w 0x1a6c29685bf1181 0x22f428586a10b32 0x42c64d802d005e 0x1d6c0df8332805f))))) (q (q (q (q (w 0x226c41e8b9d09a2 0x3a840028799117a 0x326c0178af10a82 0x42c0028479002a) (w 0x814750879901fe 0xbe04f805f06c6 0x9e01680271205 0x1d645f380e918fd)) (q (w 0x42c02f802f004e 0x2b6c13781a4804f 0x2302016c57f0a96 0x1a846218599078e) (w 0x89410b850b117a 0x18fc5c3402f8216 0x1af46e887f880bf 0x75c1b6886b0dfe))) (q (q (w 0x42c13c827b040a 0x23147aa81210726 0x33a21b1c87d102a 0x31141f083df09d2) (w 0x22d43da8b59111a 0x48413f810b000a 0x86446043c782ce 0x3874453847f15ae)) (q (w 0xf341eb870b0d6a 0x9fc09083930216 0x166c70e88a68433 0x86444682a51182) (w 0x59c0858363078e 0x20547aa8799118a 0x51c632421990fa 0x1b6c3b9436382ce)))) (q (q (q (w 0x19c2a382130aee 0x51432682370082 0x1f6c1b184e900cf 0x1e9c35882570142) (w 0x252c1b686b50e92 0x1eec1c981210d6e 0x143cc8f230d7a 0x231440a80810216)) (q (w 0x1a8c3b9436382ce 0x10422480690aee 0x5143268067046e 0x229c2cd859f028e) (w 0x1e9c358825706c6 0x48435b894b06da 0x1af43dd88c50726 0x20540b380811e46))) (q (q (w 0x86408580050f32 0xcda020c87d1eaa 0x296a033c27f054a 0x51611280698c7e) (w 0x9fc1528b9b1119 0x306c4c441478216 0xdb41c3838f111a 0x42c45a86b71296)) (q (w 0x2040b082198c4e 0xcde0408160846f 0xd0c7248fa510d5 0x1be4385836387aa) (w 0x2e6c1c7827f06da 0xf1e3cc86270216 0x62c1ebcad70fb5 0xf5c45343df8082))))))) (q (q (q (q (q (q (w 0x7c411b827a87af 0xf9c45a81170f56 0x45e085814707d2 0x13bc128842b0a01) (w 0x1d6408b88150792 0x25841eb8579150a 0x23040a383df07ce 0x1a842cd86bd1272)) (q (w 0x141b68afb0dfe 0x1e6431383610216 0x229c1e3888d0c86 0x21ac12987f8822f) (w 0x42c61786e700c6 0x45c1c38393102a 0x68a08bc3c7111a 0x51e28087551202))) (q (q (w 0x230424d879909ca 0x45c08582a51882 0x1e942d44237879a 0x2bec37f86f91272) (w 0x1f6a128c62706da 0x51c085849b185e 0x9441c38393102a 0x139408b8799000a)) (q (w 0x24b411786f2828f 0x3dc41a187f9020a 0xd8400283370432 0x8dc031886b0216) (w 0x24b2117c1471182 0x8640d142518492 0x45c117827904a2 0x51c46082370216)))) (q (q (q (w 0x280435e8336822f 0x25841b683c90dfe 0x2054020839307ce 0x189c3218361022e) (w 0x16aa020c2370216 0x2cc208bc8c109ca 0x1934220823d0a8a 0x29a42728b970a02)) (q (w 0x45c2d383d503ce 0x1d0c49c870b0f4a 0xdb457d86ff0df2 0x1044468b9b071e) (w 0x1441e86270f32 0x45e1b1810a8083 0x45e08b86551119 0x45c033c0670215))) (q (q (w 0x23141b686f90e16 0x68c35041178082 0x51a10cce39028f 0x51e45a82191b2e) (w 0x1d2466188530b8d 0xe1c45a81470d6a 0x1a8431b83c0828f 0x2c845844219916a)) (q (w 0xa8414d8c43116a 0x15f46ae422f8216 0x26cc10c822f0b76 0xe1c0a382a5111a) (w 0x23141b0810b022e 0x343c43541178082 0x223441983431f4a 0x14085827f054a))))) (q (q (q (q (w 0xcdc53041478586 0xafc4534219916a 0x22f42b680050432 0x1415f42198afa) (w 0x1eec35e82190ffe 0x15f445e8553084a 0x2a640a3892d0ada 0x19c44fe8041118a)) (q (w 0x3d20a3c117000a 0x23140a382198caa 0x229a0a3c1350082 0x32943ff4237951e) (w 0x12342738696847b 0xf3407a82e502da 0x8da0b6c0050b36 0x51c46084f905ca))) (q (q (w 0x231211bc00510fa 0x137c272856d175e 0x17247ba82bf102a 0x19cc00284f9114e) (w 0x22f43da89970f32 0x81411b82251d42 0x8de3cc810b000a 0x137c40a8aff1189)) (q (w 0x32940b68a5b0f42 0x3a4c4608c43091a 0x1f6c6b1829f1882 0x58456b80810ad6) (w 0x23a43dd87490d7a 0x1427c82e5114e 0x8dc3cc86730216 0x137c1ab833a82db)))) (q (q (q (w 0x3294462834310d6 0x23045ac83d91fc6 0x9fc14f8c410532 0x2042b587db1ac6) (w 0x1af407f86bf15ae 0x1eec578870b0e92 0x13e417288a711d2 0x22d4459889b107a)) (q (w 0x1e64339810b000a 0x5b60b6887d046e 0x1b9a11bc12f10f9 0xa9460a425189f2) (w 0x94e085888d1882 0x21ac0a983051bb1 0x20cc66481910686 0x1fe43cc8005079a))) (q (q (w 0x21ac25987fe866f 0x1af43fc888d00c6 0xd5e00287990f76 0x1e6404f82510d2d) (w 0x2f2c04e4251800a 0x205419b8c4303de 0x21ac12884df0282 0x20cc66483870686)) (q (w 0x1405883571362 0x5b408f87990216 0x4d413f87f9013e 0x94633987c68283) (w 0xe6c43e8b911029 0x137c128433796fa 0x21ac19b88c5047a 0x33244608c43070e)))))) (q (q (q (q (q (w 0x3104153829f1362 0x1c2c3a481410fb6 0x1413f813511d2 0x5b408f87990216) (w 0xbd20a0c7f9013e 0xd9c15b423d8f32 0xe1c08f810b1d42 0x27c272823c856f)) (q (w 0x31fc1818d5485eb 0x231417a8ea11eaa 0x27c0b6811f0216 0x408c43e43378282) (w 0xd8e1d583bd06af 0x4d412884df0479 0x27c0b6833706c6 0x248c0408f4c847b))) (q (q (w 0x18c1f1886b03e2 0x21aa0f8c10b116a 0x7c44468b2d193a 0x23a43dd870b0d7a) (w 0x1e640858005026a 0x8f462181410ff2 0x33241a48e70866f 0x327443581051246)) (q (w 0x1a4c35e81f1111a 0xcdc15b87b70f76 0x5b43cc810b000a 0x310c0a087f9013e) (w 0xb0c5b641f1847a 0x2be409c8ea10406 0x327443581050692 0x1e64339810b000a)))) (q (q (q (w 0x1fe404f816d023e 0xe1c11e8c430282 0xeec1ab413983e2 0x7c409c888d074e) (w 0xbd20a0c09f02da 0x5060a088c51eaa 0x5b40a083a503e9 0x310c0858d4f013e)) (q (w 0x4e44464141847a 0x397c43e41398282 0x22d4091812f102a 0x5b412581418216) (w 0x7c609c81b3013e 0x19cc0858c53046d 0x7c409c809f02da 0x8de1c1823683eb))) (q (q (w 0x4e40f881f50486 0x19cc04f816d023e 0x90c12582368273 0x78a0b6c11f0ce6) (w 0x166c10d88c10b02 0x78e08588a70d42 0x4bc0a08c5310f9 0x19cc08581b302da)) (q (w 0x2c7c16c875882db 0x27041c18381005e 0xbc5eb41f18216 0x42c0f881410752) (w 0x205408f81390ce6 0xbe097887d0246 0x23441128bd70281 0x4bc43e802f0d42))))) (q (q (q (q (w 0xbe08f81390216 0xe0c285826f0a55 0x14ca0a0c67311a2 0xb6428586a1082a) (w 0xe045f588d104de 0x21f41d48b910706 0x42c091812f102a 0xbc08f81390ce6)) (q (w 0x42c1508c4303e3 0x14c20fac02f02da 0x30ac0f781fb08f6 0x4bc0f8887d1886) (w 0x166c2cc88a7117a 0x4e408581f51182 0x21f2017c02f02da 0x1dfc7544117822e))) (q (q (w 0x1394462857d1c36 0x22d404f80cf09be 0x78c350802f0cda 0x13e4453859b1182) (w 0x1dfc766416d8272 0x4e43348d0109be 0x310c15387db005e 0x5b4085829b0542)) (q (w 0x13e4350402f8ffe 0x1ffa017c139005e 0x4e401788c10b36 0x4e61808968805f) (w 0x18624280611779 0x23c20b6c3b11aa9 0x78e3cc809f000a 0x42c6a88b2510f9)))) (q (q (q (w 0x14ec70641f1813e 0x143cf88c483eb 0x7544354237813e 0x9c1a1810b068e) (w 0x23643ed4027805e 0x123424d844f114e 0x91c46080350b26 0x42c5c286af1886)) (q (w 0x8c41c38487005e 0x4f45aa8027073a 0x78c08588b3107a 0x20cc4d882f9070e) (w 0x190c04f80050f32 0x213411b863906c2 0x1404f88ef09be 0x2fb408541d58f32))) (q (q (w 0x1404f8ed2846f 0x20cc1a1823701fe 0x1e6400281d510fa 0x33243fc41d5813e) (w 0x75600281d510d6 0x126c45380f70fb5 0x121c017810b091a 0x9fc01c81e281ef)) (q (w 0x154c01a88bc846f 0x9e42408205084a 0x16bc45387db0142 0x8dc460848d0936) (w 0x19c44fe802f0216 0x78c24380050f32 0x75211ec1d504fe 0x170c43e4237846e)))))))) (q (q (q (q (q (w 0x7c42cb886b068a 0x8142a988bd03ae 0x9ec13c84250a4e 0x229c3ed80a10902) (w 0x123424d85af01ee 0x8f446282371182 0x22cc41e81d504fe 0x23a4385802f0216)) (q (w 0x143cc867113fa 0x34c20eac1e3090e 0x6cc0f98e5700aa 0x310c549879280ab) (w 0x9ec2408055084a 0x229c3ed80a1032e 0x230443e848d0936 0xbd446286551b7e))) (q (q (w 0x1ed44cb802f0216 0x94c2438799000a 0x754446806303c6 0x5ac1d38d54800b) (w 0x365c71c40558216 0x1609a800482d7 0x310c2be83bd045d 0x65e08582a10536)) (q (w 0x1a820a3c12f028d 0x22f42cc88c1106e 0x81408b41d5800a 0x2040ae82791aee) (w 0x19b43cc809f0216 0x248c3fc4117800a 0x4bc0d141e390d6 0x45c52841a3813e)))) (q (q (q (w 0x68c453859b1182 0x78c0408d7710fa 0x754002809f0216 0x68e01a88c4822f) (w 0x42c13c82050082 0x68a020c02f013e 0x10405087db1c22 0xbc04f810b025e)) (q (w 0x25e444640419182 0x35dc02a83870142 0x2304020887d1aaa 0x7543cc809f0216) (w 0x45c35a87490e16 0x139401c85008083 0xd44628799013e 0x1d240ea802f0082))) (q (q (w 0x3552020c1170d6a 0x205443e830d1cbe 0x1404100812f0dce 0xd446284e5019e) (w 0x1ad43a48041114e 0x27c08588b5022e 0x143368799005e 0x27c0a3404183aa)) (q (w 0x9dc112887d040a 0x42c0ea804103ae 0x3fc7c58a1a80ab 0x2843ed829311b6) (w 0x154460859b114e 0x9dc1a18081044a 0x75c724888d04f6 0x27c085804100c6))))) (q (q (q (q (w 0x1060ea80050f32 0x21f431f8b55004d 0x2d8c5be8ee5102a 0x20f426f877f118a) (w 0xa8462188b31136 0xa9444683d90536 0x1e64033838704fe 0xa9c3ed8499013e)) (q (w 0x26ca02ac0410216 0x65c2be865d028a 0x15427f41178c6e 0x1ad4385874914be) (w 0x1563cc809f02c2 0x310c15281171119 0x104085829b0542 0x2a343634117870e))) (q (q (w 0x20f40338117118a 0x1e6404f82571166 0x22342d38543000a 0x51e020810b054a) (w 0x2d5a0cbc09f18dd 0x2df443e8027070e 0x1c4c03383d9028e 0x2d8c40a81970eaa)) (q (w 0x223413f8799013e 0x9e020810b054a 0x1dfc08b84df1465 0x1540448027118a) (w 0xa9c4468c430fb6 0x42c15282a10536 0x9e020827f013e 0x27c45a86ad14bd)))) (q (q (w 0x23042cd88a70f32 0x3da02ac005004e 0x166c45380550822 0x9e00280271182) (w 0xbc097815b10f9 0x34542f54027804e 0x1a842cc88c10822 0x104013850b117a)) (q (w 0x16017810b000a 0x3682013c1fb0f0d 0x327c1e1402f8496 0x343c62f8c548083) (w 0x221c4668e7d0536 0x1560eb827700c6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,34458333727990773306359822),(1,3874194599633979097127),(2,1982578),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(12,589390329386310641731746420243551037423630),(13,562166743213075545179301752881660778004514),(14,1022662088029662530512739385376),(16,8597119583838905966732),(17,1368201),(18,13356040329),(19,13289005225),(20,71948177324236741347024346671300739086),(22,9224457533571347112103),(23,619038633156664802364460753066),(24,1044959370579132584),(25,1425454),(26,16980467934),(27,9224430493830433054874),(28,16174678097),(29,15637487750),(31,4169432585602442068000),(32,9298244486225611669684),(34,8670969627573507973259),(37,427414925729817454208058675220165660360744),(40,1990879),(41,16309264590),(42,75566755898831598800683072),(44,9298163418683137220747),(46,15704932475),(47,73148682903179255057121450),(48,8634076139426088837262),(49,1581239),(52,1103511113872875690),(54,131948911976471),(55,6494033124651959435403),(56,9298244484576142852252),(58,6752319077328457351318),(59,8892357563211104788655),(63,1004403330808021039),(75,1582191371073917348503010435743750),(78,8929061901823307538601),(85,100616925012106),(86,1139516821147566234),(87,510089331487755554103688167456),(93,15705350267),(94,8892384591956231446653),(95,842274297670369430),(96,7637758287067730985106),(97,1917051),(98,61149599567608198992587028488948351024),(99,132499137585207),(102,1135035762783256687),(103,4501505504126605459482),(106,626473526836474624280210145302),(108,414371851607998478),(109,50582501466171),(110,16980238523),(111,157233853997081),(113,9224430507025579278504),(122,1572993),(124,8117409665079062012051),(125,9334921795542864593047),(126,124257096310953),(135,1044959370579157166),(137,5760432126540293277546574053056535),(140,827014070471107282775183065167),(141,128108339847318),(142,16174940333),(147,747946132074413630464809678271474394627033466932473970694),(154,1982587),(155,157239759790105),(156,833266548525621398),(157,139104530170029),(159,138004884054185),(160,599233104939756337963931656346),(161,8892375579808369025160),(162,1103511113872875695),(164,842269349062525062),(166,13825064993),(167,15570641031),(173,15772401851),(180,1089973376619864118),(181,9335137998015148032176),(182,9335110950025614975133),(185,4722659247085215490062),(187,1080966727188471920),(190,1135009371148263485),(193,37782326397168834780151834),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(210,1126029113486319786),(214,14905419600110310195234),(215,124256559382697),(216,99515601338502),(218,1080969475833340048),(223,23757471843),(227,1324083581899038743),(228,1080966173405634672),(231,68915671629080378624761991),(233,70727916480195525360607260),(238,132506722271453),(242,37783285790013895976951867),(244,15369453691),(250,1135039612953428139),(254,6752310067930112245898),(256,499950141474865181),(257,1523835),(263,2170465435547780508135207559380998),(264,6490990099711916418892591993913376),(265,10994736874783114616842),(266,10994736881380184383498),(268,16980516993),(270,1080977173152145472),(272,139104530292918),(277,1080966170586767418),(278,1085473625619013777),(284,596758131555631349330882166954),(285,4169446096401324048410),(288,508963935651889169),(291,132505111224489),(294,4868293345967713892567445568340104),(296,1139533316036722869),(301,71116294224999283458244494836470333455),(302,4612217478921505333280),(306,1085496716772876457),(313,101252260268172000826359825),(330,2271877479334687806636249575604240),(334,9335178534809303949469),(349,8855504605810728960144),(350,510078449605780464855036051488),(351,4722897967006484127786),(354,2028404386284037923462673126735878),(356,130304208887976),(360,4317051569788667977746),(365,128655411290235),(366,133606435209397),(370,1826939),(371,594282250333222840224126910603),(372,1089973376620331187),(373,21270122678717396452410301868237127705),(374,1089973376486105234),(375,1089973376620322962),(377,1445685719103389721),(379,1080969473349263407),(381,2373324208112046637570628149190690),(382,2596450522304369702139917360168985),(383,869298094524833937),(390,1058448728514699409),(395,21270183535849729418832093937494523951),(396,842268247806033966),(397,9335137998015014084814),(399,1072092041962597307233769701408),(403,1010265462251925879489009565728),(409,316949526648482652748918636586),(410,6899906540717217112215),(414,13893034119),(423,60486364449180741304786930597185806368),(424,138554639884464),(426,14966710441),(431,4326861850884377005270181752870122639612723232),(434,4722659249834464329753),(441,1004408282301333551),(456,562985691509030944),(462,2515266397298923014271456770277404),(480,9335178533710329249949),(482,8965982406064355237952),(485,9298023808193931911324),(488,7600900817820719300686),(489,792357796324009019919118565424),(493,1089973376620322967),(501,133604555808915),(510,9334921798841533825192),(514,14499591248083033849922),(518,4612203965373844029454),(519,179225227747334),(524,111225898279995991998931015),(526,1139539912234213546),(527,3874181078388394262562),(529,9261351021170822717648),(531,1058467422225785007),(534,9224457533571414220973),(535,12175328513094859710474),(537,13892804755),(539,138552290287694),(540,1080977167783157775),(541,6775072593525142472960533355421710),(542,16175104221),(547,508950193300045838),(559,72544183072845150305247286),(561,30409640196681291548138848826433994778),(563,1090003613324279981),(571,619042866094318578474507935924),(574,133606837879005),(586,14315123807346273828881),(592,6490995067491484467534683984748576),(597,138554707026089),(601,1288072927828451345),(606,1080992565912526906),(608,747778050270777577357435068458),(612,111225787599531549674766416),(615,8412584595705744941216),(617,9335147000266063560886),(618,1053955572972249116),(619,9335137998015416795324),(629,121509860958351),(630,33247231138525652799635470),(633,8670992132375961755799),(638,16175087814),(642,9298086840439994327101),(644,8276139231400154659469378485387314),(645,16242262243),(647,130307833077937),(663,1062978719843836079),(667,33247231138525652799668238),(668,197919140020264),(676,7708172342585058639872488351555610),(677,16174915760),(678,12483526683),(679,9224425992428888907855),(683,9224466480288066134030),(685,4353724365611158675470),(686,75566571647584536620253322),(687,4501419930232973115406),(690,113262180548635),(692,7600923335263932358715),(693,96768432398351),(696,68727396483097),(701,307042983687456028022492430370),(710,8707894651362940936298),(712,710635919714376543991970873366),(713,1080994218401956012),(714,1139548160517611708),(715,9298240006267967332527),(722,14352071353534306172974),(725,309521886228307425713168195616),(726,9335151504413634830508),(728,8228175697365288943727),(738,12214722614),(744,13577366650333239451665),(745,8891893644063322628128),(746,14020088509200169664563),(747,8191291231262276436107),(750,272363433143902484979454779409),(753,138550948364315),(754,72544183090809514660061227),(756,75566792792319196128313479),(758,9335147001362890719400),(759,102816619585687),(760,626470506330030858474769252497),(761,911162558709727166455712587823),(762,1288061932712230937),(763,710615365872289090911743508506),(764,41875550224943698609341980535320600608),(767,13577366650333239771215),(769,9298249016766293786798),(770,76171219020332286338302129),(775,138554908754100),(777,213862998491190),(788,128655343706227),(789,96721149956632892974497840),(792,128655343706179),(805,1085497267736461486),(807,9335178533709792542925),(808,1135039612953567401),(809,124258706964654),(810,16980517057),(811,1504245711217672239),(812,38690127764707353192243217),(815,1558312546783019067),(824,1909596618937516142),(829,4612217506962676211772),(831,4868288370328578165624912596033568),(832,12323506033796712022030),(833,14351864145614343323654),(834,132504104542368),(835,71947061692664873258269826139258355729),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,3449143),(842,510065452324945916553020694560),(843,38690127764707354065109024),(844,3547451),(846,3874140545991747928098),(847,2957581),(850,1080943082922696719),(851,8597025012095827361942),(852,3547409),(853,133604757168309),(855,1139540462862303419),(857,3547421),(858,3383583),(862,3514655),(863,4722897968102774145038),(864,4611978784842518364182),(865,12987588797364873723936),(866,15369420823),(868,215512265932854),(869,8634008573885799587975),(870,10884029392041627942946),(871,4169446089253156290589),(872,132506520658095),(873,4169432579004432769056),(874,3219755),(875,100617193595030),(878,15369429115),(880,3481903),(882,123),(884,1020120928945470868044624134224),(885,125356876423337),(886,122059683840142),(887,11585361489697134043162),(888,1292603467974180896),(890,3547447),(891,411079378153817808309071771250501725012002),(892,3383611),(893,15906668765),(896,4612222010010534109213),(898,9224435015573344477323),(899,932341341543014539),(900,80273610948675),(903,128651518410858),(905,3547457),(906,4125806662055278611473432932578596793771950114),(907,7017998479299053651248222931468294),(908,21270183535852147492034932206203265056),(909,14647165200672710262850),(910,14942313105852063088706),(911,15052993570294320398402),(912,316949526648496140455237771296),(914,224308358955062),(915,3318091),(916,262466865186225991416331452422),(917,199027308748835),(919,3481935),(920,3514703),(924,34458075586179676921987090),(925,1134986279256711183),(926,2842945),(927,1292600168768159770),(929,3514715),(930,1080964526017429616),(931,80273610948709),(934,940939013525417482116043071517),(936,3023201),(937,30575955900960059980957771641211060250),(939,3219811),(942,61151790221315198195755455254498517006),(947,1974479),(948,3416427),(949,2974043),(952,36876591438790081330405408),(954,1945625415956480110),(955,1080944184179867760),(956,810742502202245153),(958,8633913992245169733770),(959,1139543212648267957),(960,132503433552038),(962,1974448),(964,1085492866602860712),(965,3449203),(970,1053922586415644778),(971,11806479192865622130736),(973,9224462037722206527627),(974,70374045990929),(975,68727396483104),(976,563014831989981216),(977,37782916774043986778587161),(979,3416445),(980,14899863694),(984,549504033309294671),(985,100067437764751),(986,1873567821918552174),(987,1891582220428034158),(988,1085496718383251629),(989,1927611017446998126),(990,102266997989527),(994,1026919683100868776),(1009,98967590600728),(1010,4169459615994218807313),(1024,76473782561672416254722225),(1035,8275540067816530015619377877499936),(1036,16980533470),(1037,15571108047),(1039,819735405792378934),(1041,837749804301860922),(1043,864771402066083904),(1047,927821796849270862),(1049,316949526648482629656355668000),(1053,1053955575388168256),(1057,1135006073687965820),(1059,9335178533710329512124),(1064,86445796998753055089745952),(1066,1135040162575089844),(1068,15570804917),(1123,1360149213027319825),(1124,128656685785135),(1125,1504264403250921542),(1127,2629919),(1128,1058449279075868826),(1129,113259563843727),(1130,783720353071489158),(1131,8670969627573977489550),(1133,38688024556625685391785998),(1134,139104530219218),(1135,157234122375182),(1136,3383599),(1137,23622975553),(1138,2892063),(1140,1860057023036440686),(1141,157240296472590),(1142,111225787599529898595065903),(1143,4722915986902753181728),(1144,4722915986902753083424),(1145,1126002722589589565),(1146,2596420795723314992150918663028768),(1147,71117409826871169369181331625529835546),(1150,101252260268175301039226928),(1151,125358353014929),(1152,3547423),(1153,1058448728514674830),(1155,11806425149669892284448),(1156,131951865233501),(1157,2482463),(1158,8855301932278463569979),(1159,62264992935461462838214734),(1160,9335142475223409205418),(1161,157234122457102),(1162,157234525331470),(1163,1080956830509563958),(1164,11142315338119512449038),(1166,33248411874279150472871950),(1167,9224435015571264102539),(1168,166578159304718),(1169,157233853964302),(1170,33248374958270805893660686),(1171,1139548161054187691),(1172,2596450506284257890817661898850330),(1173,1139543212648366288),(1174,16175169712),(1175,127558516924591),(1176,1139548160987381938),(1177,1558314198734880842),(1178,8670974130622171545768),(1179,3121505),(1180,3514721),(1181,2892097),(1182,4612046342135665262624),(1183,2744623),(1184,3121473),(1185,3383643),(1186,1139548160584818876),(1188,2842939),(1189,3416379),(1191,623984046194805238006842572832),(1192,37783101309053563033845786),(1194,594245071879327059109264850984),(1195,13960339658),(1196,100617126535338),(1197,500937686014135269050378779255892844855376),(1198,139105000005852),(1199,2547999),(1200,106115020226720),(1201,3547439),(1202,869290946961080477),(1203,1139516820342284448),(1204,100617260753046),(1205,824254950485975175),(1206,114852675792886374056296508),(1207,14315123807345938333762),(1208,139105000005820),(1209,1080977173152391232),(1210,619026846056127575136268558470),(1213,137455262802098),(1216,1085496717980688557),(1217,1058448728581857446),(1218,9224457533572756660429),(1219,1062978718233223343),(1220,1085473625686343855),(1221,139104530219186),(1222,133606502391978),(1223,2596420795723314992150918394544142),(1225,3383631),(1226,2892111),(1227,3416411),(1228,138554102481008),(1229,122059751022734),(1230,2744607),(1231,510087516549359991988106297370),(1232,35665377961693285567373326),(1234,127556637876399),(1235,4868288370026568071652886985228302),(1236,1139544862318485692),(1237,100617059385486),(1240,316949526648482629656624103456),(1242,9298212941231439749181),(1243,927847083804196911),(1244,927847088032440384),(1245,123616834470152191827386402),(1246,4722915986902752690205),(1249,33247231138523453776379918),(1250,9334975834338937225364),(1251,626473226634517448222305796276),(1252,38690127764707350038102030),(1254,1876152),(1255,999912930488664206),(1256,3481969),(1257,131957100232815),(1258,576505836239847453),(1259,1126029113016426669),(1261,3383659),(1262,28790726688),(1263,294649376460740778028737757198),(1266,1126002723596443802),(1267,8228090126223656927371),(1268,1094477526070542490),(1269,828762944333815825),(1270,91277958146518317667762190),(1272,6863008486290155315225),(1273,1126029114626760843),(1274,122608029384762),(1276,96218408665131),(1277,916112505662629218849355423799),(1278,3481963),(1279,1139548160517701813),(1281,1179681),(1282,11585073225236054728730),(1284,9298244509318241714317),(1285,1139548159443050557),(1287,193522435358749),(1288,235847391854606),(1289,1004401684494221390),(1290,1080959577744744497),(1292,14020088508102268911676),(1293,14094557334),(1294,13577366650333239574576),(1295,1089984920418369675),(1296,7084252354570109820987),(1298,7084401006900703273116),(1299,133054799724679),(1300,7084387452663326171179),(1301,1062978719843958971),(1304,7084247865269100265536),(1305,414366903872913440),(1306,193521630052369),(1307,1099011914909311159),(1308,157788307947552),(1309,8590172182),(1310,1058458625931436205),(1311,414371851607998486),(1312,38690127764707354065125402),(1313,4722897966455721705551),(1314,9335178534810377748661),(1315,9335147007963584495793),(1316,1085497268139204777),(1318,13356005721448725102666),(1319,16174940336),(1320,157234122457110),(1321,1558304301116940317),(1323,1058471271925948586),(1324,508950193568604192),(1325,1126034609567867050),(1326,508950191756541974),(1327,576504734916231182),(1328,8744783633713051811982),(1329,157234122432534),(1330,16309272763),(1331,113259361722383),(1332,190223900819482),(1333,1026919682631073959),(1335,19261268000),(1336,4722915972607222480922),(1337,35667591841224500661862474),(1338,9298240005716868702286),(1340,13023896755983721513030),(1341,38689684871695755557519392),(1342,576504734916231190),(1343,1657386792527921231),(1344,132506319249577),(1346,96768768483463),(1347,13356005721448725102671),(1348,4612235522460495380509),(1350,123617277192009961460531234),(1351,549504033309188128),(1352,72842392867289571600597024),(1353,106114483200145),(1354,96768432914478),(1357,9298244509318241714379),(1358,316949526648482624708486250518),(1360,4501537039220474388505),(1361,4612194984015730171933),(1362,16174932173),(1363,127558516924462),(1364,132506923172013),(1365,13577312604387052888111),(1366,8670969628123868012742),(1368,124257230577833),(1369,15168102569),(1370,1126033512673501365),(1371,139104127639780),(1372,16309379294),(1373,124258706907271),(1374,16175177963),(1377,139104530301148),(1378,8596691705582904934417),(1379,1414197357163462698),(1380,96218407903275),(1382,190221686227003),(1384,851282596369686674),(1386,9224241334399142174874),(1387,1288072926284955665),(1389,16175169744),(1390,33249408002965479195099150),(1391,132506990420137),(1392,35738087718941),(1393,1085495067505189009),(1394,106114214789265),(1396,9298244509317973385424),(1397,1139540462862344379),(1399,122059884650519),(1400,38690127764707350038134806),(1401,16107044897),(1402,508966138500735008),(1404,316949526648482629656624168992),(1407,9335178535359059812509),(1408,131953878499355),(1409,792729753094414482),(1411,1085473625619144864),(1413,279807698175818435469169262624),(1414,190223900885021),(1415,4169432579003291918368),(1416,8117414168128933568652),(1417,122059884716167),(1419,2048207),(1424,139103523545245),(1425,1139548160852861085),(1426,11806479192865622130720),(1428,103916131229862),(1430,11806492703664571342873),(1431,940873120095352198418110701660),(1432,277331515939561726010775109666),(1433,1085473625686122641),(1434,11806740428032691372064),(1435,122607896027305),(1437,122059885043847),(1438,3874140543242431954978),(1439,68727261855776),(1440,4612235521359776022560),(1441,1094477526070558889),(1442,238046415110166),(1443,139104530342108),(1444,13355929156955920621615),(1447,75566792792319196128297106),(1448,4722780858017976107030),(1449,11437787534908165906454),(1452,37783285789990254262222880),(1453,576529478961455121),(1454,619040748739955635969806680235),(1455,9335110969817562456218),(1456,1094477526137757862),(1458,1085473625417687185),(1461,8929061901822569136274),(1463,16376463417),(1464,133606435012778),(1465,15302631633),(1468,309519165923712737481087778833),(1469,15089733922307694616582),(1470,11806479192865622065184),(1471,828762947891413043),(1472,139103791669429),(1473,124259780575383),(1474,139102986395829),(1475,75566792796825545340256426),(1476,7674638247921580048399),(1477,15168036999),(1478,37783212016547850265157658),(1479,842273746773524627),(1480,8228090130622240235674),(1481,9335178533709792256157),(1482,1139539913106366621),(1483,940931148534693687421135396896),(1484,117269494144196338226946082),(1486,1823994135250690054),(1487,96718788228419618550841369),(1488,122105197422654854925770786),(1489,8670969627573977735313),(1490,1126002723327918234),(1491,819754099772031030),(1492,13691699254),(1493,936859785381920822),(1494,11806425149670160719904),(1496,4612046342135665254417),(1497,132505111371949),(1501,127558516859049),(1503,1589837744845766730),(1504,4722915972607222824992),(1506,508950193568481294),(1507,1094478076094660755),(1508,792357796324581029851909455904),(1509,102816686727334),(1510,7674741838959682371724),(1511,7121294492848293650486),(1512,1139548159443607725),(1513,7637771781922016583734),(1515,96768768688297),(1516,7121294495598012334134),(1518,157232310493198),(1520,11142585582134701187086),(1521,1103514961828012178),(1522,114912791191696),(1523,98416425255046),(1525,75566792792319196463841419),(1526,101167352111254),(1527,788210208669253766),(1528,1085495065290580110),(1529,76473192166759772177424527),(1531,15168299174),(1532,1017927327454445702),(1534,190221686292539),(1535,1139548161054310556),(1536,72543740526655808182812814),(1538,11437499272096421175334),(1539,1876175),(1540,127555631227030),(1541,1085473625619234989),(1542,15570952358),(1543,9298023769156637687840),(1545,15167774855),(1547,16175087782),(1548,1139533315029967005),(1549,8412584594056276205740),(1550,111225898279992691517685777),(1552,12886081569),(1553,9298212957725321977899),(1554,29233400333387382910310522294132344457244499574816),(1555,1504246261309030447),(1556,134156727967970),(1557,1058448728514699406),(1558,9298239982621621100591),(1559,869298093920854161),(1561,8855365002462174257199),(1562,33248374958270806900342806),(1564,37783285789990254262239274),(1565,927847080649941007),(1570,8412584591307564245134),(1573,1053942373665038390),(1574,8412526042313250930856),(1575,56826413423925238221193362),(1576,1126006022265495725),(1578,864790096045736000),(1579,7084373966059203543104),(1580,9298244509318241452204),(1582,133606435258534),(1584,101716571013289),(1585,15167963207),(1586,1585329197415661585),(1587,1139539913509036205),(1588,131955220422673),(1589,16912711773),(1591,23623344160),(1592,1139543212648366256),(1593,1504261104783188038),(1594,12322920496026232676366),(1596,100617260753031),(1597,1288131758478589974),(1598,8670987641421523443850),(1599,1058448728716075162),(1600,113257281626136),(1602,139104530301116),(1603,56826413423925238221193367),(1604,435806883542358030672054009992),(1605,9335178533160976089269),(1606,190220478144541),(1607,1058448729185837225),(1609,106115020095645),(1610,106115422920864),(1611,124256626532487),(1612,138004280074406),(1613,96768768532615),(1614,100617126535337),(1615,16174784685),(1617,130303873360038),(1618,1585329197416046624),(1620,1053944579802652841),(1621,1139516821147680944),(1622,139104060137653),(1623,1139516821147615401),(1624,15168118953),(1625,12322933991431280402446),(1626,1139540463667871925),(1627,138554170097787),(1630,15168037033),(1631,37783285803524145505853482),(1635,1139544861982433437),(1636,36876591425279282112757785),(1637,193521630437408),(1639,316946806196318514975489785870),(1640,1139516820946280621),(1641,96768768655499),(1642,8929061902373466046630),(1643,132506990354608),(1644,1135039612819210412),(1646,76473450479738993033724076),(1648,75564800543955386132258950),(1649,8892199938323725557814),(1650,1080977172481056822),(1651,927841582420713487),(1653,16980361403),(1655,15302516878),(1656,1135039612953428137),(1657,1085482422987260048),(1659,1135020365459718225),(1661,34458333818065515102724128),(1662,114912791191690),(1663,103916131229846),(1664,576511335140114449),(1665,71032620078056829302931594),(1667,16175112368),(1668,101167351849095),(1669,16376537272),(1670,8965964399369407144070),(1671,101167352135855),(1672,4929100957977402469016370397888576),(1674,124258102993071),(1675,138004951490731),(1676,75566571647587284057178284),(1678,828762948898177171),(1679,9335137991415326679194),(1681,8412526041763293757582),(1685,7600851288121161212048),(1686,1058442681200779430),(1689,927826745054322822),(1690,68915893012529460567990440),(1692,369335855334293518),(1693,7707939643711617773671350822092860),(1694,1094478076094857386),(1696,124806650757288),(1697,8412557571359201657000),(1698,10552465453942837608470),(1699,6457139636504540332166),(1700,133606837510325),(1703,106115489980585),(1704,792352656434416219274722344992),(1705,500184299868763656465291255862),(1706,1058449279075877039),(1707,56826413423923039533088822),(1708,114363102478478),(1709,5111761502976308495699086725669006),(1711,123615100178949695544115210),(1712,455617247535926560282353467424),(1714,619038935314314707081465405594),(1715,316949526537802161915496316954),(1716,1126029664986677323),(1717,5132043909858622607816467296936107),(1718,1441187618913386528),(1719,2398346971950310670350),(1720,869298093987963025),(1722,101167352135827),(1724,18777373889420711876228171802628988962),(1725,1139544861982556347),(1726,124806851911818),(1728,11142342363015744405542),(1730,16980517101),(1731,139100704661673),(1732,9224214307853374431371),(1734,101167352160403),(1735,102816686727315),(1737,76171551088751611135533226),(1741,1414189110826254383),(1742,1099005867662516396),(1743,51684530623402246461054990),(1745,124806986391724),(1746,1139513522210095258),(1749,1026919682631098536),(1750,927840490828922958),(1751,139104530268344),(1753,1139516821147631786),(1754,1085491767225467048),(1755,23623245841),(1757,76473487184054515358105770),(1759,76473487184054515358105775),(1760,827014676003959753418360668174),(1763,111234457636801837042999341),(1765,1288072926284922897),(1766,132505044066449),(1768,1288061932712206361),(1769,11677589519),(1774,14942159963120948363279),(1776,13356496618756112220227),(1778,131951865233441),(1781,12282290222),(1782,6863017558368784269427),(1783,623997346555942186269285941423),(1786,37783101309038718284587040),(1787,190229135458363),(1788,235852828106784),(1789,1139535512979595432),(1790,8855085735304879267855),(1792,224305204486150),(1793,21763284487978060213207046),(1800,1585335795894714385),(1801,14351864157160289263626),(1802,34155548960842945191600160),(1803,562993937846108182),(1807,139104396075184),(1808,96768768688143),(1809,139104530170044),(1810,75566792796825545541599402),(1811,11843327642267988451354),(1812,316949526648496148150208380945),(1813,16174129233),(1817,11142630618130907709454),(1818,950361788171845811),(1819,96218407903247),(1821,8855274888140710928435),(1822,15369420974),(1823,131957100494959),(1824,9224435015573008933037),(1825,1126029113016328365),(1826,132506453680273),(1828,101167352119471),(1831,208915598835772),(1832,37783285803501053144326176),(1833,1288072928097067040),(1834,8929061902373466005673),(1835,106114214764689),(1837,70374113124366),(1838,6973711533059362496566),(1839,68915745429563624255717533),(1840,8228094636420488208523),(1842,68915671624575129729958038),(1844,33247194222517308220424206),(1845,12322920480632666726414),(1846,8892335049060855791761),(1847,96768164479022),(1849,85771571404816),(1850,10552465437452243566606),(1853,9224430507025914781835),(1855,38690127764690308614586390),(1856,131955220668523),(1857,128105319366710),(1858,131955220938833),(1861,13288988841),(1864,132505111175313),(1865,842269349196734606),(1866,1288072927291637782),(1867,824254950418817166),(1868,824254950418858126),(1869,1932103070188691482),(1870,139103590383803),(1871,8412526040113757782171),(1872,16242262139),(1873,9224457507731615899821),(1874,137454323122290),(1876,71335294353921087464898728),(1878,131955220668463),(1879,828762946549137542),(1882,1139548160047808668),(1883,125358218756241),(1885,4169450606598893985824),(1887,1558314197728223258),(1888,138548129538064),(1889,9298239962829606625341),(1890,131951865233435),(1891,1053939631262097546),(1892,194067493494798),(1896,238046415134734),(1897,4722897968102774145046),(1904,4523487429434542413219445949382734),(1906,2535548816574497813508442351271970),(1908,76472970810329540158881946),(1909,1103507265045233832),(1911,102266795638811),(1913,67404551261561588951695506),(1914,626473226413025901750900834442),(1915,38689869474234035106930714),(1918,8855491110951476633678),(1920,1080962878159519856),(1921,1099003116601573545),(1922,9298244509318241558704),(1923,138554169442397),(1926,133606233612469),(1930,139104395854029),(1931,190222692900893),(1932,190222692925451),(1933,15385710590979660546107),(1934,1026919682966642856),(1936,73148424621736776397291639),(1938,1139516820946133137),(1939,4612167947020373565454),(1941,1053948423999193194),(1946,842273747645841542),(1947,132505044123793),(1948,76473782561672416254763189),(1949,1585337442880823328),(1951,86445796998759650079014934),(1952,16913399937),(1953,8855491099955487432747),(1954,10552672619530864033806),(1955,1080963428250927248),(1956,927843781712404495),(1959,1080992565912625264),(1960,1288131758478589966),(1961,9297996781647895527547),(1963,1134986278518628433),(1964,869297544030847121),(1965,11585325460900115079194),(1966,68916999808162835058630795),(1968,1572897),(1971,102266796204086),(1975,1277985),(1977,11585104750433446281245),(1978,1558304301116940314),(1980,16443523270),(1983,869297544165040273),(1987,105565598990369),(1989,8929174493463661822102),(1990,1504264405130010694),(1991,75564800543959784178663558),(1994,102816619479187),(1999,15369502753),(2004,139104463118558),(2006,896305464738879200474060775471),(2007,15369502902),(2009,9298244509317838848174),(2010,6862837375893064073265),(2011,16107798640),(2013,104581381609634144050708506),(2015,414376249654509590),(2019,1058448728514502791),(2022,1085463728604979342),(2024,127555631177879),(2025,139104395591853),(2026,1085497266461343889),(2028,10551893424772149936153),(2031,138552290582606),(2032,184171888844814),(2033,1360506088666468073205867828372196665936068640),(2034,1022419930287661190),(2040,9224241334398605303962),(2041,1080969475833340078),(2045,100951763063952187199193167),(2046,1089987120515678387),(2051,113811198918791),(2060,1085473625283199030),(2061,15237587130515297517627),(2064,8855279414832968810608),(2067,38689980154697927339802649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9dc687802f06fd 0x14d447e402f83ae 0xac248853108e2 0xa644ba84250f9a) (w 0x7dc6a1824b1c86 0x240c040888701ea 0x220c2cd827704fe 0x222c0eb82df0182)) (q (w 0x18c112863f00aa 0x209a02ac1d71796 0xbc074896b13e6 0x18fc02a896918fe) (w 0x28c2017c063044a 0x132c33a405580ae 0x390c16085bb134a 0x9dc4b480630ace))) (q (q (w 0x2646878c6103ae 0x542033c9ab00b6 0x75c594830b0322 0x13c04c80631a1e) (w 0x307429a8118809f 0xa6c445859b0922 0x1d34403804f18aa 0x265c3d389d10e5e)) (q (w 0x59435b86bb1296 0x19c31b888f025e 0x220c3e68b71000a 0x209c051809900b6) (w 0x3fc017886f01ea 0x9fc0408d0f18c2 0x26ac02a81d704ee 0x25a4086806312d2)))) (q (q (q (w 0x13c11381fc809f 0x3442027cc7903ae 0x392413b8c9703fe 0x263202ac1d700c6) (w 0x7ec78e8c55049e 0x317428682d700aa 0x13c0eb8063110e 0x2f9c3c082e680ab)) (q (w 0xb541808b6b1a12 0x13c0eb88870f8a 0x19e031802f00aa 0x340788a1b0151) (w 0x335417687bd0012 0x26ac03381b90532 0x15404e804f03ae 0x315c5b54067805e))) (q (q (w 0x19c1138f1d05aa 0x75c0318887013a 0xbe02a804f005e 0xc0410d83590f89) (w 0x13c0178e4904ee 0x18c42481d7110e 0x9c430d8e48805f 0x2124017850b125e)) (q (w 0x131c68a404f80c6 0x18c424802f0a16 0x1df40068b6b00ab 0x212401781d7009e) (w 0x3f464d404f80c6 0xddc6a186a719c2 0x13c10b837906e2 0x142c49781d7110e))))) (q (q (q (q (w 0x13e0318849005e 0xd4c78e8cd303f9 0x343c55881d7110e 0x2124017850b009e) (w 0x9cc659404f80c6 0x19c5fb888280cf 0x1dc14c888b0f9a 0x2fb44b4830118aa)) (q (w 0x6bc040827f00aa 0x102c02789ab04ee 0x142c4978d150a6a 0x21240eb888701ea) (w 0x209a027c063005e 0x212405280a307d6 0x1da02ac04f00c6 0x19e6878e4905ae))) (q (q (w 0x1e2408e829b19e5 0x221c0338d4906b2 0x18c02a804f1092 0xac30d89a480cf) (w 0x21240eb8cd3104e 0x264c63a402b80c6 0x3d429a8c1d0ef6 0x2663e6888b0922)) (q (w 0x1dec50e8a47111d 0x26942058cb31326 0x7dc160824b0132 0xbc41d888904fe) (w 0x222c2488849009e 0x1f3402a888300ce 0x154469802b00c6 0x1ccc48088de8057)))) (q (q (q (w 0x1244017883b1ff6 0x3fc033888b1106 0x21bc724827117da 0x75c027802b16c2) (w 0x18c42487cd00aa 0x27e1258a468133 0x223c2b783c5199d 0x222c44480f5013e)) (q (w 0x27ac16b809918aa 0x12440158d0f1c92 0x15444180671116 0x1f34027802f1092) (w 0x15bc3f2402b80c6 0x1b5c0fd8fd080ab 0x9ec4d582430582 0x18c42481d70056))) (q (q (w 0xa846a48c5480cf 0x26ac13d824300ce 0x13c42481d70056 0x224441402b80c6) (w 0x31546a482c080cf 0x1044033409980c6 0x9ec03181fb134a 0x90c04c81d70102)) (q (w 0xac04089ab04f6 0x18c42481d70f9a 0xd4c687402b809e 0xa6414f8c5505ae) (w 0xac02780631092 0x209c17181fc80cf 0x19c13b8cd3150a 0x21240eb804f0056)))))) (q (q (q (q (q (w 0xb0c687402b80c6 0x19e2728182809f 0x26627084e312dd 0xda204fca7909f5) (w 0x2a61658c0504b2 0x1fec33e86550fed 0x324c3f140c18cf2 0x1207bce571526)) (q (w 0x3dc50140fd9e36 0x206207bc1671ede 0x224430410b80a2 0x19f443441178f92) (w 0x38947a38caa8233 0xe9c31c806300be 0x195433e8f42828f 0x19f438741518066))) (q (q (w 0x54433c8c2282cb 0x83a0a8c25701ea 0x70c0e282cd058e 0x60e333832d0656) (w 0x32540cbc6791085 0x3d458386550d0a 0xf9c5238b868347 0x3d0431c83a71916)) (q (w 0x3d403181510346 0x1bec71141a3840a 0x322c74e8b87190a 0x18c7a08639074e) (w 0x34f400241d581ea 0x120f1c1830586 0x8140ea41f18c7a 0xe940c641f382a2)))) (q (q (q (w 0xb0c002863d06fe 0x81433389a10306 0x2c407a815102ca 0x21c0b186b90d26) (w 0x296a0c1c1a302ce 0x70429d8d0b1932 0x9fc15889c3032e 0x19540c683a507c6)) (q (w 0x19a40c183431816 0x7cc0d18167040a 0x21c05880f502a2 0x195433c889c8163) (w 0x83e0f9818381ea 0x1954117c679116d 0x83c0f980f50162 0x83e53280048163))) (q (q (w 0x2c4060c0c101e9 0x142c2f386aa8163 0x19446858fb3032e 0x95c07a8c0b00c6) (w 0x8de0f981510432 0xd0c1ee81e30655 0x5943338693046e 0x8640c1822f01ea)) (q (w 0x68c0f9820502a2 0x313c5e3860282cb 0x95c03183dd06b6 0x68c0f980f5040a) (w 0x78e33c87dc8307 0xf8c117c3a1032d 0x302c0f182b51b9a 0x57c7ef811f0306))))) (q (q (q (q (w 0x3d40b286b91d2a 0x544058821902ce 0x4062058c1a303e6 0x54607a80630cf2) (w 0x41432a86790ff5 0x3d40f981510162 0x3d41d1822e8163 0x18c33c886c82a3)) (q (w 0x1484775416581ea 0xc046a08fb28307 0xaac158825700c6 0x60c10c8d0b01ea) (w 0x68e07a82b10556 0x3476341f39e82 0x20046458b8717c6 0x291c07a80630c72))) (q (q (w 0xdbc5fc8f48845f 0x14dc63d86b71296 0x59c060854d020a 0x3d1c00483e50316) (w 0x8bc17482ef06b6 0x199408c8a470a16 0x95c07a80630cd2 0x68c13f82c30162)) (q (w 0x251464241a383e6 0x249a0f9c6351c46 0x18e46dd83fd0c32 0x18c1ae81f305d2) (w 0x68c07a83e30602 0x3f7c79b81e283e7 0x199c4d08095010e 0xd0c06081651e82)))) (q (q (q (w 0x3d41f383e302ce 0x68e0f981a30586 0x21fa038c36100e1 0x19440a841f38cf2) (w 0x65a0a8c1a301ea 0x7cc03883b70ca2 0xc0c07a821902a2 0x3c0c6a040718346)) (q (w 0xba4078860711ba 0x3d041d383b915a2 0x3c618180f500c6 0x142a038c1a300e2) (w 0x18c29d8fb31e1a 0x544302878482a3 0x95c07a80631f66 0x8662fd80048347))) (q (q (w 0x68e07a86550345 0x2912117c59102bd 0x3a7443b42378c6a 0x94e40c8004847b) (w 0x21ea12ccb5d1b65 0x19f440942738cfa 0xb061628368856f 0x1a92162c67d1e01)) (q (w 0xabc16242c78cfa 0x962166c0f50552 0x41427642598c72 0xf940b382c70182) (w 0x19a43068617059a 0x9fc0d180b101ea 0x9640978272858f 0x68c07a825700e2))))))) (q (q (q (q (q (q (w 0xb341ad8f2485ab 0xb1c59086630576 0xaee0d1825701ea 0xaec15b80df0181) (w 0x291c285810f0a7e 0x3d403182571c7a 0xdbc37f86bd0346 0x199413982cb05aa)) (q (w 0x68c52380050162 0x3d412b807104b2 0x1f7c08280d484b3 0x142c30b803081ab) (w 0x18e46d9810b124e 0xaee07a835d00c6 0x41409785910be9 0x42c00282c781ea))) (q (q (w 0xaec13980c102ce 0xf8c1ae835b058a 0x95c07a825907ce 0x46212cc1a300e2) (w 0xaee07a80630346 0x18c71e425984b2 0x181c78185ec85ab 0x374406042d79316)) (q (w 0xda437f82e98d7a 0x6dc16b80050596 0x199413982c5056e 0xe1c0d180710162) (w 0xeec1d383b50772 0x1c615d80f504b2 0x2c631a860b1e71 0x1c60d180711e81)))) (q (q (q (w 0xb720b8c1710bb9 0xaac55441a38a1a 0x158c2128d9e84b3 0xb1215dc63f1456) (w 0x24c400242dd86b6 0xbd6290840885df 0xc0e07a82ab0f71 0x3d41ae835b032d)) (q (w 0x6941028170866f 0x5c60b280710cd2 0x1e344b1872f0875 0x295c28385df0f22) (w 0x1c433486670cca 0x345c6da41a5890e 0x18fc0f982cb034a 0x3047ef808b02e2))) (q (q (w 0x95c03185c1093e 0x15fc29085fd02ca 0x1824002807105ea 0xf8c15a81e304fe) (w 0x19540cb8337061e 0xf8a0b8c53b01ea 0x185c225863b13ae 0xaac1818bb30c1e)) (q (w 0x65e07a86550372 0x15fc0cb8adf02e1 0x5c607a807105ea 0x3d432a83371a15) (w 0x1c407a825902e2 0x3d41ae82dc82e3 0x69628f8ab6832f 0x78e0b88f4100e2))))) (q (q (q (q (w 0x5c403880351e81 0x1094566827283e7 0x1adc2b38147132e 0x280c2768163040a) (w 0x183426f82cd14ce 0x95c334865d0cc2 0x4140388f410c6e 0x3d403181710232)) (q (w 0x9a0a3c27f0182 0xed449a80278986 0x3d40f181470772 0x1440b880711e82) (w 0x9ca0a3c1f309f2 0x15347b78f3f0b22 0x4147a083bb074e 0x3d403181710232))) (q (q (w 0x87c6dd41e38182 0x65c0b382c704e6 0x51c0f183e307ce 0x14427c80c1000a) (w 0x18c08c807103e6 0x1c60b88f4101ea 0x102c742867d134d 0x9f429989570102)) (q (w 0xdbc19782050382 0x1a4c2878593089e 0x1adc35c86631296 0x63408285f51642) (w 0x19a433386650182 0x6f41518a030a16 0x4bc0cb860d07ca 0x322c31c82730596)))) (q (q (q (w 0xcc14b8d4f058a 0x464523800500e2 0x51e07a80630caa 0x172c1638dbf04e5) (w 0x195408c80710066 0x24c20b8c0f500c6 0x1ae4256869316a6 0x75413985f51f7e)) (q (w 0x181c711892709be 0x4140b880050c6a 0x199c16281190182 0xd0c32a8d4f00c6) (w 0xf9c0b383e306b6 0x3d40388033028e 0xcc6a782c4828f 0x5c607a865500e2))) (q (q (w 0x5c43068ab70cb9 0x5c60a3863712e2 0x52c05c844d00f9 0x95448f85670cc2) (w 0xa5c10d858504f2 0x51c31b817112ce 0x1f607a80710066 0xadc03182e90231)) (q (w 0x1f41d382730776 0x1205cc0f50caa 0x1bfc50281478442 0x9cc15b81250172) (w 0xe1c03186550232 0x3d403e83a70776 0xb5c2858cbc8173 0x195416280f1036e)))))) (q (q (q (q (q (w 0xed41dc80710066 0x1f605c80f500fa 0xd0c05cc35107c5 0x58c35c8693065a) (w 0x199c0b380c1020a 0x9e404082770382 0x3d40388033054a 0xcda060c07d02ca)) (q (w 0x3041f483e7193e 0xcc07a82a500fa 0x30603e8f4100e2 0x9141248cd71311) (w 0x304038803301ea 0x30419b80b88183 0x1f47a0807d01ea 0x2e41528f408173))) (q (q (w 0x3d4038803300fa 0x1f650887ba80e3 0x1f205cc3730055 0x1f603885a3012a) (w 0x306454825d10e5 0x3c614f82991a45 0x3d6097838f06d5 0x79c16583450095)) (q (w 0x46614d8d2c8097 0x1c424786f11b95 0x5966fe88a48297 0x120b8c2a914cd) (w 0x61402a4197931a 0x1f443f788a31152 0xabc62e8daf02ca 0x7ec0f781f70562)))) (q (q (q (w 0x27743c1405584fe 0x2c406288a902cb 0x14d4452814d0346 0xd6c3048f0d1a16) (w 0x5c413f80551b5a 0x15604a80710cde 0x154002861119cd 0x172c176405580c6)) (q (w 0x53630480048163 0x120b8c63b0009 0x172c30741858a1a 0x78e2e5850a83ab) (w 0x12da0f9c07107b1 0x1c428142218b96 0x92603884fe848b 0x1212ac6350009))) (q (q (w 0x12d400242598c0e 0xaa603885b484e7 0x191a157c0710b71 0x1c432642b180e2) (w 0xade03885b2856b 0x1402162c0710c91 0x1c427d42c780e2 0xb5e2e58640859b)) (q (w 0x1216ec2e10009 0x1c41ea42e185c6 0xba603885b685c7 0x2722176c07112d9) (w 0x1c446d42f580e2 0xcde2e5879a8607 0x29ea1abc07111dd 0x1c43ce435d80e2))))) (q (q (q (q (w 0xd9e0388a9c86c7 0x29f21b4cac30009 0x1c4538437180e2 0xdde03888e886e7) (w 0x1eda1bcc0710ee9 0x1c43da43a380e2 0xede03887ba8757 0x290a1e1c0710ce1)) (q (w 0x1c457843c580e2 0xf26038874c878f 0x2e7a1eacab90009 0x172c5b543d780e2) (w 0xf76614800487b3 0x2faa1efc07111e1 0x1c434b43e18b96 0x10560388b5087cf))) (q (q (w 0x12215ca370009 0x172c2554441990a 0x112e6d780048893 0x152223cc0711659) (w 0x1c46b0447b80e2 0x121603889b088ff 0x12248ce230009 0x1c46e34499956a)) (q (w 0x12ae0388e28893f 0x28ea12dc07104b5 0x1c473f44b580e2 0x132e038898e896f) (w 0x1fa276c5cb1e41 0x1c472d407f80e2 0x13fe0388ef689f7 0x3952280c07113a9)))) (q (q (q (w 0x1c447b45038b96 0x143603888f48a17 0x3e2a287c0711da5 0x172c513452d8b96) (w 0x15160388bc08a83 0x118a1b2c07106c9 0x1c4680446380e2 0x14e02980048a8f)) (q (w 0x8422a4cd0d0009 0x1c4612421180e2 0x158e0388a408aa7 0x3ea22bbcb430009) (w 0x172c23345798b96 0x16460388f3a88cf 0x1200cc0710031 0x172c04e459393d2))) (q (q (w 0x16a62e58b86813b 0xa22d7c0711065 0x2d1c002402980e2 0x16d60388d668b67) (w 0x5ca2dbc071204d 0x3174002417380e2 0xcce03883328b73 0x354215fc071057d)) (q (w 0x1c44de45bb80e2 0x170e038901a8b7f 0x21522e3cd490009 0x1c43a945c98b96) (w 0x106603884188bbb 0x4d22f3c5cb169d 0x172c75041358b96 0x17ee2e58a1e8bd7)))))))) (q (q (q (q (q (q (q (w 0x2442301c97b0009 0x1c452f46078b96 0x4ee09d80048c13 0xaf2305c07116b5) (w 0x172c1ed42bd80e2 0x17a62e585e887b7 0x122f6c5ed0009 0x172c0b4429d853a)) (q (w 0x183e0388af882d3 0x1afa31ac071165d 0x144002463b80e2 0xc9e038832680a3) (w 0x3121f5c3eb0009 0x1c44ad40c580e2 0xd7e038835e8c7b 0x122abc5570009))) (q (q (w 0x134c002447d88fa 0xbf603882fc89a7 0x1c62320c0710e41 0x172c02f464780e2) (w 0x1926038881680bf 0x1a1a0e9c07103a5 0x1c42f9464d80e2 0x19962e58ffc8be7)) (q (w 0x196218bc071062d 0x1c4175465980e2 0x199e038892885d7 0x27a0a0c5cb0281) (w 0x42c002407180e2 0x42e11b8004813f 0x21ea002c1a30009 0x366c44441a3921a)))) (q (q (q (w 0xd444c4423790de 0x31ca1a8c655054a 0x3aec4c9801b0836 0x21b4163856f0e92) (w 0x2074430886910ce 0x17ac71f861110be 0x13a474d83b68037 0x14ec71f45cb8b3e)) (q (w 0x19c61a4860e8cd3 0x13a41c9847b06d9 0xb1a1b6c627024a 0x167c43c4393890e) (w 0x6f4423447b90e6 0x305c13781f48cef 0x19f63d282c48cf3 0xad22d0c5a10065))) (q (q (w 0x166443446858f4e 0x107c15b468790ce 0x102c266441f8552 0x1a2607f84ad0ce6) (w 0xf5c27084971af1 0x61c5508cc907be 0x331a34bc3790e26 0x2e9c401858f8b1e)) (q (w 0x4142c787e28d37 0x1b14204869b01aa 0x1a5a34dc6390a1e 0x1ff4401880d1012) (w 0x1a5e27389090fbe 0x1a8679285b70f7d 0x1fda06ac63901a9 0x3543508a350b6e))))) (q (q (q (q (w 0xedc49c835709ce 0x12341ae40d58c3e 0x2a3a351c4290d43 0x21ec42d88730c22) (w 0xd743088c4a8d4b 0x352353c48d151e 0x218206ac2550c22 0x354353c8690d4e)) (q (w 0x18dc71f82550c3e 0x187c31c82550d4a 0xee41dd877881ab 0x3540b383e5076a) (w 0x9f47f980ca81ab 0x1a6c2da8081040a 0x1a5c03c812f0c76 0x121c10e8e8509ce))) (q (q (w 0x187c30883df06ae 0x1a9c31b8e3f04aa 0xcfc06a8f610d4a 0x942638e3f0812) (w 0x14fc30d86150816 0x14ac2998bf70a3a 0x9540f186390c3e 0x3e3443040258c6e)) (q (w 0x219a065c86710d2 0x9243a4894314a6 0x9c65740d590c2 0x77c2a9885d19d6) (w 0x159c01984ed040a 0x218406a8427147a 0xd5c56d895710d2 0x13dc31c8cad026a)))) (q (q (q (w 0x9243aa871312c6 0x1f9c22c844d02fe 0x2dcc2e284df0812 0x16fa0efc80310ca) (w 0x85c30343b58b8a 0x19d42618e8b174e 0x2c321dcc639170a 0x2d043a485cf1286)) (q (w 0x21b41cd84ef141e 0x77c40183b50772 0x13bc54843e59ede 0xb242d4439b8736) (w 0xe9c5758b851a9e 0xa8c1f142c98c72 0x63664a835b031a 0xa5c13c808117b9))) (q (q (w 0x2f640c68ba7042e 0x283c3aa84491202 0xf9442e82c910da 0x4d47b781df1006) (w 0x9fc2a58868831b 0xe9c42e8a33175a 0x9243aa8713070e 0x113c4ab80d486b7)) (q (w 0xd6c357858308aa 0x63401981df09ce 0x1f9c0bf88650812 0x339c5ee40d59006) (w 0x2a1c43041df89f2 0x78c31a86530b9a 0xcc0ef815b10ce 0x81403441df8c42)))))) (q (q (q (q (q (w 0x43c13481511b3a 0x9fc02a8ce30556 0xe6c2a58aa510ba 0x63401988691d06) (w 0x171454488650812 0x283c3aa89630c42 0x1f9c0bf80d510da 0x276c3d381df1006)) (q (w 0x1d543a4874b1202 0x188454484ef141e 0x1f9c0bf80d510da 0x1560c688030b8a) (w 0x298a034c4e71005 0x1acc17181210226 0x9243aa87131202 0xe340c087e700d2))) (q (q (w 0x1a602a885b1006 0x5fc02a81690769 0xa947d940d59006 0x3132087c6550a96) (w 0x14fc5f980fb19a2 0x33bc32983db0c36 0x21b427c84111036 0x12b438088611436)) (q (w 0x43c43485010d9e 0x15442d886703c6 0x2194204880302fe 0x1a606a806910ba) (w 0xdbc64682051ad1 0x1d543a486991286 0x140427385d90492 0x216c31b8583024a)))) (q (q (q (w 0x200c0bf805502d2 0x1a406a88650812 0x250c3d383c880d3 0x1d543a4874b0d32) (w 0x5fc034886d141e 0x1f9c02a885b1006 0x2e1422e8b1080ab 0xec420484f10d5e)) (q (w 0x35602a886500d3 0x78c0398b8b103d 0x3e4188814502b2 0x255c56b886081f7) (w 0x54c2288457023e 0x17446ab410f82b2 0xc2c6858869036a 0x193401980fb021e))) (q (q (w 0x217c40e88630f92 0x325442e890110da 0x57c577881e81f7 0x1e40aa811f0266) (w 0x15407c822101f6 0x1d3c4e887551202 0x1714436840918de 0x285442e40f990ca)) (q (w 0x45c22480b3130e 0x1f245d38e850036 0x1e403d8adb12ae 0x194228845d08ae) (w 0x139402a80f91622 0x102463787550d52 0x354436879f10ca 0x1962e287e702ea))))) (q (q (q (q (w 0x10945d68d530065 0x173c548854510d2 0xe9459f82b510ba 0x1d5438984e5070e) (w 0x3e6637874b0f4e 0x1f240e080210a61 0x231c136840b04fe 0x81404a8c2704d2)) (q (w 0x18fc4c385670066 0x21a4430848d0036 0x113422d843d12ae 0x3e40328b7308b2) (w 0x1d244b189930812 0x1394637879f0eaa 0x1f9c0ba80d510da 0x4d402a85c510ca))) (q (q (w 0x863a482448037 0xb32032c1750fcd 0x397446840d58e92 0x43e1a1830281f7) (w 0x3b92089c1850b2d 0x139c26a412183d6 0x6ec23e813a824b 0x24b414d8db482a7)) (q (w 0x135c0f141698366 0x6ec0b4853b193e 0x54e0a983150b16 0x5a63888939058d) (w 0x11020bfc749058d 0x71c1944181870e 0x3dc7b0418d8656 0x190c7d940f782ea)))) (q (q (q (w 0x21a20e3c1e310d2 0xe720efc48d1e2a 0x1b4c11f81eb05f2 0x12345558907175a) (w 0x1d3c4e887550e26 0x26546e041eb9996 0x2184247808b048a 0x211403281e30ca6)) (q (w 0x121c13288688557 0x1c4449c8245146a 0xeec42e82891ada 0x27fc3308ba7070e) (w 0x19431b8583172a 0x21b442282ab09e2 0x1234327886884cb 0x339c0978609090e))) (q (q (w 0x19433984f910c2 0x121c0ef8ba88557 0x10c40f1865283bf 0x77c43089571752) (w 0x78a0efc86d090e 0x23fc3298411155a 0xad47298860856b 0x77c12287551202)) (q (w 0x216c13287c90556 0x21142e2886500ca 0x2ea402a886d09e2 0x21744e8863c83bf) (w 0x123466581eb0e9e 0xd84032881d10c6 0x18645d5886d0c72 0x21941e0886915fe))))))) (q (q (q (q (q (q (w 0x113c2e2813d108a 0xec431c866108aa 0x21b402a84f103be 0x1943cf41df9752) (w 0x10ea0f5c1df0b8a 0x22c4b182659326 0x9143e487550e92 0x9fc56d8487094a)) (q (w 0x2a942a5857f10c2 0x1944348e83038e 0x77c4228ba90b8a 0x704673826a838f) (w 0x9fc58785350a62 0x258c2468461108a 0xaae0328ccb0eaa 0xbfa1adc46119cd))) (q (q (w 0x14fc369885d179e 0xbfe03285350c36 0x21742248bcf1ae1 0x14c40e0826b0516) (w 0x258c42282ab06b6 0xaae0328ccb0eaa 0xaac2058ce708e5 0x1542e284a905fe)) (q (w 0x169c0ef8643108a 0x1d244c9848d08c2 0xaae03281c71996 0x2f3406480230a61) (w 0x1ecc01180d08193 0x204223840b0a62 0xa2c00c40c98192 0x3240c5885d19ce)))) (q (q (q (w 0x2074431807905fe 0x123423085c510be 0x3260328ccb0eaa 0x10c035869f0eb9) (w 0x2d473584210aea 0xa343f2808b0166 0xaac06487c90482 0x258c354899313a2)) (q (w 0x332c3aa87490e9e 0x4f42e28065091a 0x21145d4843f00aa 0x10e0f581c703be) (w 0x14d44b18be11819 0x28d4120828d0eaa 0x33bc15a80810f92 0x1714432806509f2))) (q (q (w 0x1ae0e388451752 0x10e035804310c1 0x1322035c4f10591 0x274440d849b0a6a) (w 0x2f43a7886110d2 0x219c0f18c6f0c16 0x219a045c06502b6 0x182c059c11f11a2)) (q (w 0x22c27c886106c6 0xe943e4806b10da 0x3f1c7f2406b8316 0x3a0a045cc7d11a2) (w 0x78c29485350bfe 0x39844e8808b10ce 0x1e7c63780f90e9e 0xee2045c86100ca))))) (q (q (q (q (w 0x130c045886d09e2 0x2ea402a85c509f2 0x152a045c043026a 0x102c06540c9854e) (w 0x15bc57a85350a52 0x1d244c9886703c6 0x19443088691996 0x3fec7f280fa8197)) (q (w 0x32c11285971f8e 0x123466587491326 0x19443080c910d2 0x33ba065cceb10da) (w 0x22c06580d18142 0x1714432806b0322 0x1ae0218ba900aa 0xd8c30580f90165))) (q (q (w 0x21b4430894f0f92 0x19403484f90116 0x4d402a85c510ca 0x6e035801b0086) (w 0x235c2ed833310cd 0x21841b784dd09f2 0x23c02380490f92 0x265c4a5812f0106)) (q (w 0x19431d80810756 0x192424a809680ab 0x40402a868f0d06 0x18ec28784e10206) (w 0x2074431835707be 0xdaa02ac06510be 0x176420c86891416 0x1d5434c84dd0d42)))) (q (q (q (w 0x1d3c4e887491286 0xe1c7ad40699996 0x18dc2c186610ace 0x1a4212842910ce) (w 0x137c272809910da 0x1a6442d885f10c6 0x1a60328ccb0eaa 0xdac1b782350425)) (q (w 0x1a45fe8f750bb2 0x250c341868d0db2 0x1d543a481010d32 0x21a42468ccb06e2) (w 0x45c049808f0192 0x20740408cef10c2 0x4bc432806510be 0x6c42d87e700aa))) (q (q (w 0x17145d4813504ae 0x3443e440558086 0x21a4246849b10c2 0x1d24637886d1e2a) (w 0x244c30486b5090e 0x2194032812f00aa 0x6c42d80431752 0x10e2cd887a8037)) (q (w 0x21a202ac59b1025 0x1e2c1d140698b36 0x266457188c280d7 0x1c52045c48719ee) (w 0x8c64440b38716 0x326542827b1a8e 0x32e3fb85990fe9 0x3460be8a21111d)))))) (q (q (q (q (q (w 0x166450c87a70755 0x3ee36888b081f3 0xf0a08bc81b1141 0xd0c2ee413d8e5e) (w 0xcc04a82ba838f 0x77e28f851b0a5e 0x7a436e852f1c79 0x2ee05d851f0a36)) (q (w 0x21920f4c3431399 0x24ec0f941eb925e 0x5ec13f8c6f0557 0x210c62a851f125a) (w 0x7a40de81bb036e 0x180c71a8ea4856b 0x61c28642bb837a 0x9fc29587f30382))) (q (q (w 0x3374456820d1a0e 0x315428e851b0066 0xad40dd81bd036e 0x301c25342c986c2) (w 0x170468382ff854e 0x147c28e84070592 0x102c214835c8593 0x301c29480f71142)) (q (w 0x22b4243851d0a36 0x198c4b889a90846 0x147429082c9070e 0x3ad2164c2b50a3e) (w 0x8f431c835b8762 0xad420382c910ee 0x33742d088ac8593 0x101c17f81bb0a36)))) (q (q (q (w 0x341c28f851d0b82 0x35ea164c2b50592 0x101c290863906b6 0xaea15ac2b50a3e) (w 0xad416442ff84aa 0x146c2ce8aa6856b 0xb2615a88b10a3a 0x146c0f583151f5d)) (q (w 0x24fc639435b8a3a 0x704205848d1b02 0x301c29585291142 0x6dc62a851d0a36) (w 0xad445881bb037a 0x34644568033041a 0x6ec28f851b06b6 0x3e7c1ab435d90ee))) (q (q (w 0x7ae30881ea8737 0x22840bd840b0d45 0x147428d8c070a52 0x6ec0de81b718aa) (w 0xed615a88b10b32 0x22b21dcc1c10a55 0xd761ae8637076a 0x22c40198f9f1ca1)) (q (w 0x31541ae8843056a 0x21dc0dd81bd036e 0x1bd45b78328876b 0x70405d852106f2) (w 0x219428d851d0a56 0x166c60388a08653 0x24bc43282cb0652 0x22c428e851b076a))))) (q (q (q (q (w 0x3e2194c877056a 0xad445880bb09ca 0x31541ae8843071e 0x21dc0dd81bd036e) (w 0x30e41028196876b 0xaec30182c90586 0xca41da88ad02e2 0x31541ae88430a3e)) (q (w 0x21dc0dd81bd036e 0x1c440c38df8832f 0x206c1e987f31142 0xcc14589cd0686) (w 0xad4458851d0a36 0x31541ae8843071e 0x21dc0dd81bd036e 0x147428d81ea830f))) (q (q (w 0x5c449782ba83d7 0x147428d818703d6 0x3e7c6fa4187832e 0x61c456835b0066) (w 0x315443b835d1086 0x22c40dd81bd036e 0x8f445c4187856a 0x27445d688ed070e)) (q (w 0x332c3aa874f0e26 0x12340ef88ad1f3e 0x147428d881b1142 0x3154145818706c2) (w 0x22c40dd81bd036e 0x3eba0cbc033056a 0x146c0cb81eb0856 0xe6a0c3c1870a42)))) (q (q (q (w 0x22c41ad80330b3a 0x65e05d8187056a 0x17cc15b84970241 0x225441885110c8a) (w 0x315432087710516 0x3e7c0dd81bd036e 0xcc2ce83770ef6 0x61c15a88b106b6)) (q (w 0x22e2090c1970176 0x65c26f81210cc6 0xd6c0198771070e 0x315428f85211f3e) (w 0x2ec0dd81bd036e 0x4860c382b51162 0x18dc45885991159 0x3e320c3c1210caa))) (q (q (w 0x301c29488a10816 0xf0c397851d0a36 0x61c30f8637115a 0x61e09086551162) (w 0x25c44ae83bb09e9 0x61e0908407030e 0xff40c3861105fd 0x21940dd81b7037a)) (q (w 0x1c20c3c12100c6 0x10a4458840b091a 0x31c29488a109ca 0x5c46038877115a) (w 0x146c337861103e2 0x48403188650a3a 0x6ec0db81871086 0x59c3744071837a))))))))) (q (q (q (q (q (q (q (q (w 0x30bc3ea8c650936 0x146c07c83870062 0x203c3a484e50a3a 0x22b41bb87a506da) (w 0x21dc1d5899702e2 0x1c430f83790d32 0x61c421812100c6 0x65e0de81bb036e)) (q (w 0x77e68382a50061 0x147428d81971162 0x65e0db812100c6 0x65c2cc80fb0b41) (w 0x3ee0908171115a 0x4820cbc2d50241 0x166c08b41eb8da2 0x146c0cb81eb1162))) (q (q (w 0xee460241178a3a 0x219428e851b03d2 0xde437a80fb10ee 0x18c038861f022e) (w 0x7ac01840fb8242 0x484031851d0a36 0x15c43f94117836e 0x22b408b88b10b32)) (q (w 0x210c03880fb0c7e 0x6f40dd81b7030e 0xd5c0ba87f280e3 0x6dc0c3884309ca) (w 0x163207dc1bd0376 0x147c28d81970b32 0x45c05d80fa822f 0x2efc16640bb9162)))) (q (q (q (w 0x22b424684e50852 0x301c25683dd1142 0x146c33586111d4a 0x48403188650a42) (w 0x6ec0db81871086 0x2ec07dc071037a 0x13943d840bb9162 0x3d4c45880fb1086)) (q (w 0x6dc0c381bd0376 0x284c33a40bb8176 0x6ec0db81bd0176 0x6dc28d81df00e2) (w 0x1c609080630a3a 0x1cfa05dcbbf058d 0x21ba07dca51025e 0xb1a068c0d102fa))) (q (q (w 0x9f401941179d82 0x28144a484dc8243 0x1d44708417d825e 0x11da0c3c49b143a) (w 0x10220cbc98500e2 0x1c457441b780e2 0x4603880108377 0x2a007c071001d)) (q (w 0x1c45b9400b80e2 0x77e0388b20837b 0x1f120f4c07119dd 0x1c462641eb80e2) (w 0xad60388c44847b 0x359215dc0711a85 0x1c40e742c980e2 0xb360388d34839f))))) (q (q (q (q (w 0x3aa216ac0711cc9 0x1c477442ff80e2 0xd6e0388e9e8653 0x36aa1aec0710be1) (w 0x1c4276436d80e2 0xed60388f5c8737 0x3ada1dcc0711c89 0x1c460d43c180e2)) (q (w 0xf4e0388e5e8793 0x23fa1edc0711e39 0x1c46b543dd80e2 0xff603886ea87cb) (w 0x2982203c07114d5 0x1c42f6440980e2 0x77603881dc8843 0x271a03bc07100ed))) (q (q (w 0x1c43c4442780e2 0x10ee03884ce8857 0x5aa078c07101e1 0x5c40cb407180e2) (w 0x65e654823c82d7 0x19d221ec2a50f09 0x1844220c1f100a2 0x113604081e88893)) (q (w 0x183c24284bb05f5 0x3e62cc867b01f2 0xbee192831d0b5d 0x2b444088f31759) (w 0x81410688710c72 0xc743178554863b 0x29340b0889d023e 0x23843b486bd0e16)))) (q (q (q (w 0x95c2d086df0dc6 0x1d218ec3f307de 0xe0c1c28ba5075e 0x70407f82fb10be) (w 0x1d605688810c72 0x220403a88f31add 0x137203ac639015a 0x1adc4cb83f107de)) (q (w 0x18bc228c11f02c2 0x1164317807488b3 0x81448c887104d6 0x95c2d0831d04d2) (w 0xadc192800280eb 0x24043bd83ab02c6 0x29343b789db0ed2 0x1d444e856f0c46))) (q (q (w 0x95c2d0831d04d6 0xfd41fb83f307de 0x4143f6400387f2 0x1d63b7890102c6) (w 0x227444084510159 0xade001856f0516 0xf0c17186110301 0x195c399872f0e26)) (q (w 0x15ec7ea83451122 0x9fc14482850f9e 0x20a41fb83ef07da 0x60644c889d0ada) (w 0x60418ec1730fd9 0x227422880ad1102 0x155410282b70412 0x1d46f083f307de)))))) (q (q (q (q (q (w 0x54430240ad8a86 0xc744408fb3125a 0x22642b68257062a 0xfbc2aa8205056e) (w 0x150c03a8de107e6 0x36d2056c0ad0c86 0xc5410781e3017a 0x195444e85430ca2)) (q (w 0x5461528dee817b 0x54401881e300a1 0x14ec32880bd0ce6 0xc62a183150caa) (w 0xcc2d0820d0665 0x150c31883f307de 0x25840cb40bd90e2 0x34e20a8c96507d2))) (q (q (w 0xfc41f781e90102 0x20220cbc8710303 0x65c0b3815102de 0x388423a4167854a) (w 0xedc1998731040a 0x59c448859f032f 0x18c406380bd054a 0xfbc1f6803110e2)) (q (w 0x65a018c54307e6 0xfb44388631018e 0x167c2a183f307de 0xfbc1f6819682cf) (w 0x83a0cbc59f07e6 0x187c33a42098c22 0x59e0b38209032e 0x1da42368e2b1bc1)))) (q (q (q (w 0xfb41db83ab0e62 0x65e2cf854307de 0xade063820910e1 0x18c402e82db00ed) (w 0x150c0b382b7032e 0xade308805082cf 0x59e0b3862f032e 0x9fc04a817b0159)) (q (w 0x65c06388710f0a 0x59c019859f1102 0x1d9c31780311122 0x2b60ba87ec8063) (w 0x11ba0b3c2a51551 0x22424784b3133a 0x32c20cbc3ef07da 0x14f45248bd70ab2))) (q (q (w 0x2ccc5b283b3047a 0x1fb40b381970f9e 0x22440188897054a 0xf4c6aa416789f2) (w 0x42c26f8a72832f 0xa842fe82ff0cc2 0x54c03889a90afa 0x19cc1f883f307de)) (q (w 0x264c2374071856e 0x1f3c3858089091e 0xfb413f82a71ada 0xfbc69c410b87de) (w 0x4bc033423d87e2 0x42c11e856b040a 0x13e444883ef071e 0x22740b38881015a))))) (q (q (q (q (w 0x42e018889700e2 0x47c3e784e50a8d 0x21c46aa88d1054e 0x225c038889d0216) (w 0x1c627c88910062 0x10b411283a90471 0x5f4438410b8ce6 0xfbc02882e50216)) (q (w 0x13e4018889707e2 0x158a038c071070e 0xb9427381230402 0xfc4038880902de) (w 0x1c627c8891056e 0x25432b8fe10fd9 0x13e444880711096 0x21c2038c3ef07da))) (q (q (w 0xf22085c5bb164a 0x59e15283511552 0xe3c592804b16f9 0x1c4c34c81671102) (w 0xf5416585e10f22 0xfc444983f30c4e 0x56c43880c704ae 0x5f60388031112e)) (q (w 0x225c0be80351139 0x2b605680710062 0x5c40c28985036d 0xfcc31689fa82fb) (w 0x5f444b423987e2 0x4f432b417d8062 0x5f4448813d8b46 0x2b442583ef07da)))) (q (q (q (w 0x54c66e417d818e 0x6140be8627113a 0xd840568031112e 0xfc41f7865e815b) (w 0x8e43c7874302fb 0x2b606380ad0c5a 0x4f61f783ed0279 0xc411ec15b112d)) (q (w 0xc6056887100e2 0x1c61f883ef1265 0x2202056c63302f9 0x189444e417d82f6) (w 0x8f216dc315028e 0xfbc1e189fd149a 0xc444c859d07e6 0x82406e889d0c4a))) (q (q (w 0x4f2104c84b09f2 0x4d409e423d8c4a 0x112411e889d013e 0x4f642582091122) (w 0x2b2104cfad112d 0xfb432b872d132e 0x212c09e887107de 0x8e4316806a847b)) (q (w 0xc444c884b0b3a 0x822035c13d10e2 0x5d4040818500ea 0x6dc3f689cf0ca6) (w 0x19ac30882b70822 0x167418a83f307de 0x21c401888991096 0x1d611e8891027a))))))) (q (q (q (q (q (q (w 0x225c104c1850ca5 0x224403a80bd00d6 0x1ae18a813d047a 0x1bb203ac7430159) (w 0x44a052c0a50826 0x18bc44b40bd828e 0x286a089c13505b6 0x1c24139821901d6)) (q (w 0x5c40c28e7b1576 0x225c3c7806b0472 0xedc2cd88910b32 0x3ae01888990226) (w 0x31fc2cd84331121 0xc5405e85e10586 0x225c1f883f30f1e 0x226408983b70b32))) (q (q (w 0x1ac07588710062 0x240c6fd8d5a827b 0x1c1473d84350e0e 0x4f438480a31b12) (w 0x401c2f082c306fe 0x21c411280bd0c7e 0x166c44b889101d6 0xfcc3c783b70b32)) (q (w 0xc444c831507e2 0x21c2035c11300d6 0x4dc3f640bd815a 0x13e420881b7139e) (w 0x2242075c06b0d7a 0xfbc1f680eb1196 0x1ac39880311132 0x1ac15b867480d7)))) (q (q (q (w 0x29343b5807081d7 0x5c412a8897113a 0x22641f983ef01d6 0x1ac308866b0062) (w 0x1ae1b4889c8063 0x2ea075c5811c81 0x1c2205dc3f107de 0x2e4c008800b001e)) (q (w 0x22744048255053a 0x2ec26f84e509ce 0x22041dc87cf0312 0x121c018885f00c6) (w 0x6dc540857f15b6 0x1b94018885f030a 0x17f44ed867c8177 0x342c425838f1692))) (q (q (w 0x15dc1ac824710e2 0x2b6c08e856d0856 0x18c44083f30b8e 0x2274372803110be) (w 0x35205dc0bb112e 0x121c03884e51286 0x2ee372889d0176 0x35605d81bd0b65)) (q (w 0x47421081f70895 0x35429d85c7149e 0x2ee018885f0176 0x1aa06ac17d1a71) (w 0xf743e78c011762 0x22042408409090e 0x2ec018885f00c6 0x144448844110e2))))) (q (q (q (q (w 0xfbc04080d480d7 0xc442f806307e2 0x6da06ac44110e2 0x35403581138862) (w 0x1d43b6406b9122 0x1ac44b820d0aaa 0x22641f983ef0b3a 0x110443886330176)) (q (w 0x28c0f4889080d7 0x1ac42583eb0e12 0x2244018885f067a 0x2ec465889880d7) (w 0x21c405687410e5e 0xfbc1f6806b0882 0x1d61c68f7280d7 0x602056c13500d5))) (q (q (w 0x217c031888102f6 0x34e205dc8710062 0x21c405d8891012a 0x22040bd83f107de) (w 0x2ee018885f00c6 0x101a06ac1bd12ad 0x2794404889d077e 0x139c2728f8f03a2)) (q (w 0x2e3c16f8d750866 0x15041108545001a 0x1ac1f883ef1436 0x217c031888102f6) (w 0x387c44e413d8062 0x9fc14580711132 0x1ccc3968029132e 0xfb42d18657012a)))) (q (q (q (w 0x18c440817b07de 0x2242038c03110be 0x2ec31f8071027a 0xfbc272854480e3) (w 0x18c440817b07e2 0x30d209ec03110be 0x5ec1f783ed0b46 0xc442f80631102)) (q (w 0x4f406e889c828f 0x51c44880bb8176 0xa038c07101fe 0x18c440817b0516) (w 0x24b2001c03110be 0x305c2b681c11c66 0x258c3b488991bc2 0x254399872d0006))) (q (q (w 0x168405d88910cae 0x95c038889703c6 0xe03583ef07da 0x1dec2aa8ac905d1) (w 0x123439689930ed2 0x104444c88911196 0xfcc1f783ed182e 0x24bc29a8d1503ae)) (q (w 0x217c035854303c6 0x1c6001884b0062 0x1c42cc853b1131 0x1ac2a181e3125e) (w 0xc442f80031096 0x14f415d80bc80e3 0x75c03888970232 0xc442f80031096)))))) (q (q (q (q (q (w 0xa9c6e587ce8177 0x5ec5f68e4901fe 0xc442f80631102 0x1dc638889c817b) (w 0x2f41a183010216 0xfb446588990176 0x18c440817b07de 0xc425803110be)) (q (w 0x46a03bc071112e 0x303402280bb9afa 0x22445fb841109f2 0x2404397874300ee) (w 0x1e443c6878f0e26 0xfc41f982c30bc2 0xc42581d700d6 0x1c444b803110be))) (q (q (w 0x38dc0b140458cde 0x1de389890103e6 0x26ac13f80810605 0x434384822719a6) (w 0x343c07f834318f2 0x22040bd804512d2 0xc442f81d700c6 0x1c444b80031096)) (q (w 0x28c23a8890808b 0xfb411389ab0102 0x2f6018885f07de 0x2ee5fb80bb1819) (w 0x3f343e740dd83ae 0x232c04480811132 0x374448810b88ea 0xfbc1f68733017a)))) (q (q (q (w 0x212c018885f03ae 0x11403888970006 0xfbc1f6810a817b 0x1a7424682e881bb) (w 0xe2c0f982f11132 0x9fc1ed8fcd1ada 0x9ec3e78871013a 0x20404489ab1206)) (q (w 0x22040bd83f51052 0x2f43898071112e 0x75c06e89930ef6 0x18c02280031096) (w 0x116035803110be 0x7cc0f5827f1a59 0x2fb41a1830106b2 0x1140b180ff12d2))) (q (q (w 0x75c031888102f6 0xc425803110be 0x24043898071112e 0x14b450d4045817a) (w 0x1ac5f683430b76 0x75c031888102f6 0xc442f80031096 0x2f43898071112e)) (q (w 0x35f2038c0451122 0x58c0408bf70bf6 0x114448807101fe 0x212c0eb80bd1202) (w 0x22040bd806b0006 0x2b4018885f00c6 0xc602883d48007 0x1a4c19782cb00a1))))) (q (q (q (q (w 0x217408285f50d72 0x21bc05c8f610fd6 0xadc05c885c808b 0x23c096816080d7) (w 0xc0808d5e80e3 0x15ac5d280f0815b 0x78a05ec6730102 0x172206ec1f10c7e)) (q (w 0x7442dc853f06b2 0x161c0db410b8a7e 0x42e0d2810b18aa 0xa1c59e8419184d) (w 0x264c4e882a90506 0x2bd412287490e9e 0x1674441821d1ec2 0x113c22a888b12ae))) (q (q (w 0x42c17881b70afe 0x42e017856d104a 0x7c20d804d1c05 0x2974223860901ae) (w 0xc246809514b2 0x58446781f2809b 0x46e0bb887a81af 0xcfc6b6833511e5)) (q (w 0x1ad41a1870b0672 0x20413f816101ae 0xac112890304ee 0x132a09ec1d704ae) (w 0x1a0c5cc868b072e 0xc1a6834b0206 0x87c0e7819c828f 0x264c010417d8452)))) (q (q (q (w 0x2fbc6e9402188e2 0xcfa0c0c081105e 0x363c114817d0e8a 0x696097822e82fb) (w 0xe440f989f10fd1 0x6f663787550e26 0x139463789370561 0x6241558c64839f)) (q (w 0xbec43180188313 0x12dc04a826b0326 0xc1e186e106f2 0x86618d877e83e3) (w 0x9420e3c1c70c1d 0x14ec159842b10b2 0x262117c11d149e 0x1af424580711c26))) (q (q (w 0xc1db83df06ae 0x31f44f983e08473 0x3a5c1b6423d8ce6 0x25401980bd1d26) (w 0x86421340bd8102 0xde31f80368433 0x57a123cd1d1bd9 0xf52141c32b12be)) (q (w 0x3d3a143c2e5026a 0xa1c2f5805d05ba 0x2e941d68d0280bb 0x4084186838307c2) (w 0x19d458b82251f8e 0x87c02f428782ee 0xd4c008429d875a 0x8a40be877706b2)))))))) (q (q (q (q (q (q (w 0xa8c445417d843e 0x2e9414e8d028453 0xaa631f811f1d8a 0xace615830d11a5) (w 0xb94019806d096d 0x14430884f9114a 0xa1c1b187d880db 0x5dc11285e90552)) (q (w 0x229402880070c7e 0x1a3c324400789f2 0x1f43fb8101025a 0x20e40198ead096e) (w 0x13e445282e5115e 0x14fc0a7412d8006 0x2bcc00a812d000e 0x5630d8530800f))) (q (q (w 0x21a420b81db1796 0x1e02880070c22 0x1adc2e787a705d9 0x1f40b0855f1d86) (w 0x4b6461811f2042 0x4b41c280591e69 0x2fa096c8c309ca 0xe1419485ef06b2)) (q (w 0x53e31f8b5f0706 0x242435a87490491 0x53c08f902102c2 0x10e4434817d025a) (w 0xb94003806d114a 0xcc31f805109f2 0x1b601889d2800f 0x229445d8e3f18e9)))) (q (q (q (w 0x24246f28248825b 0x13940b48b24829f 0x2c041c7836482d3 0x152443d417790f6) (w 0x222c0048387071e 0x1c4056400980c6 0x24761417d82be 0x26031888b1186)) (q (w 0xdaa12ac25505dd 0x1d5425c869905a2 0x13946378b3f06e6 0x21ec12a88c30012) (w 0xb8418a80d3041e 0x9cc031888b02f6 0x1272004c05100ba 0x384c39b80710106))) (q (q (w 0xc27080990e36 0xeec1b2888a80bb 0x137c4618491070e 0x204c3a4824918de) (w 0x4140af84b50d6a 0x2443487f702ea 0x5d6001868c8013 0x1c720bdc0030d1d)) (q (w 0xc4b742558006 0xaa6001871e850f 0x1a0a15bc0030809 0xc5ce42d18006) (w 0xb760018b7a85b7 0x384a16fc0031bb9 0xc00c42e18006 0x76001801c8033))))) (q (q (q (q (w 0x3f8a093c003024d 0xc24a42ed8006 0x25e001809685df 0x192217dc003064d) (w 0xc32642ff8006 0xb0600182c08607 0x2e2001c0030131 0x167c63a409980c6)) (q (w 0xc362cc84c88173 0x8020a5c1790295 0x6e414e416f82de 0x8062d3867e82f3) (w 0xf9210cc6370431 0x11842a7429d874e 0xc761108a1a8637 0x1f22192c4c71811))) (q (q (w 0x217442d886d16f2 0x2042193c86910ce 0x1ad40bf43298b32 0xcd60eb878082ff) (w 0x9da19cc59b1185 0x389c6b643519b26 0x5ec033850886cb 0xb2c308807108d6)) (q (w 0x57c0838161002e 0x19c0f488a480cf 0x1e2c0e488390466 0xb8c1a280810dfa) (w 0x1af40b086f90e16 0x13fc1b28a050dfe 0xb82033cb0110f6 0x19c34582950106)))) (q (q (q (w 0xb8c1308347068a 0x1af4385816102be 0x28141b286ff0df2 0x21ec41c88af09fe) (w 0x23c24e40679602 0xadc16887350106 0x20e27084e30006 0x8a20e4ca291111)) (q (w 0x5fc4894229854e 0x38ec434417f89ca 0xb2c0fe88608467 0x98627c80510586) (w 0x7e40fd81430065 0x77c128414383ee 0xd6459b41f9877a 0xa563a48cca83f7))) (q (q (w 0xade29d846719b1 0x1a940e0838f0089 0x5142988b3f07c6 0x130c2fe81d5061e) (w 0x190c15b82e50c3a 0x11672484f900a2 0xe3c09780cf1105 0x75602189f4828b)) (q (w 0x8f611e85231305 0x33c43085f50fdd 0x28e411e81d5025e 0x3ab40198e49008a) (w 0x13e402882b71c7e 0x116321866f05ca 0x230c409816d1601 0x8f62cd816f019e)))))) (q (q (q (q (w 0x37c0ea816d1015 0x1d5448087ef0bea 0xcc71f85c50492 0x8f445484f91d5a) (w 0x392471f804505ca 0x13e43c28ead0066 0x1fbc130855a808b 0x8f404088611106)) (q (w 0x323c113827b03aa 0x19bc1ac8bd7039a 0xcc71f82e5008a 0x5b627c87851d5a) (w 0xb2c11ec1050505 0x4bc06788610fde 0xd4c1848d5503aa 0xcc71f83430cde))) (q (q (w 0x5b42d842839d5a 0xa0c75680330792 0x14417280450f0a 0x3640ea416d89f2) (w 0x16142b384250c0e 0x166c45440d98ce6 0x20406c83099186 0x5b410d895904f2)) (q (w 0x3ab40198e3f00a2 0x2c0206cc4f90f0a 0x5bc0678813032e 0x48c06b416d8b36) (w 0xe1c40588830b56 0x2046aa817918a2 0x30120b7c21b04f2 0x5bc0ea891312be)))) (q (q (w 0x2040b688a510c2 0x9dc4ac82790382 0x38fc33981b30436 0x10320b6cead0066) (w 0x9ec0ea8081028a 0xf242d881cd191e 0xcc14180d902da 0xd0c3c28e3f1d5a)) (w 0xb9427c8051008a 0x8b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,34458333727990773306359822),(1,213311967436872),(2,15772065906),(3,594282251476975017085400260640),(4,1080944732324888602),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,810742502202146832),(10,13289070758),(12,8782555735415359860523572142538766),(13,12214755382),(14,124836680667673518697365536),(16,4058644027621966610446),(17,1368201),(18,139105067204774),(19,14966726825),(20,8782736489774328554754950251675662),(21,12281446446),(22,9224457533571347112103),(23,129204897710126),(24,1925234),(25,1425454),(26,16980467934),(27,1058456975657246874),(28,16174678097),(29,15637487750),(31,4169432585602442068000),(32,9298244486225611669684),(33,1080966172600033338),(34,1004399481376702496),(37,3501383073074167873625085761191209626340040750),(38,4169437082053096259616),(39,101167352111155),(40,1826930),(41,14832746610),(42,1080949679925616668),(44,9298163418683137220747),(46,3189159026507496101645085932843006250891534351),(47,71031328720404376762794099),(48,8634076139426088837262),(49,1581239),(50,12214255649),(51,4868238853331764925220001151377440),(52,1080963973576777782),(53,122608432373824),(54,131953073209455),(55,6494033124651959435403),(56,157235464634379),(58,11585104753182225350685),(59,130872677081342682534772758),(62,4501537022175023988762),(63,122607827943471),(65,2271877491727358166395007304589318),(69,9298086850888442183761),(75,193132550029904561722414415878),(76,14966775872),(78,6863013051470286495859),(79,2072690),(82,122059683651719),(84,52178486683627208446127590441239322671),(85,100616925012106),(86,1841990940970115082),(87,510089331487755554103688167456),(88,837768498751094899),(89,276878198174161652819479450289467636353755606197534754),(92,1504261104783187982),(93,113811735756938),(94,552177781555665650101676269583),(95,842274297670369430),(96,623984046342262075012954841120),(97,1917051),(98,7464550728467797728579037212508208),(99,132499137585207),(100,53199193144131194048331914),(101,131957099716632),(102,1135035762783256687),(103,4501505504126605459482),(104,1135012671697158205),(106,14832754890),(107,2398328957551801221134),(109,50582501466171),(110,16846184635),(111,157233853997081),(113,9224430507025579278504),(117,9224457533571145785517),(120,810745251450986638),(122,11585118295317591580722),(123,33),(124,170161456581011569414705721242754954313760),(125,4501374889840464887830),(126,15385710526107736309819),(133,1067482317189472320),(135,6825588067638739910670),(137,15772278987),(139,12987642814167827873808),(140,1085496714558021798),(141,1080964527627829306),(142,16174940333),(144,93469629595694),(146,1053955572972249181),(147,91302018075489944958823633842041937164393012697055238),(150,100954161428932486691946510),(154,1007731),(155,157239759790105),(156,833266548525621398),(157,139102986281074),(158,75566534537902714284933146),(159,138004884054185),(160,574471582779678005293317570675),(161,132503030800430),(162,4178651785110763061819982135910432),(163,82320907324561581638358819869280694479972275159416842),(164,842269349062525062),(165,50582836658193),(166,16443154546),(167,193530153894000),(168,70729281728434558066753693),(169,139104395567159),(173,15772401851),(178,24764194848),(179,132506923311279),(180,4612046342135665328160),(181,8892389113699008675954),(184,16846250098),(185,292764215570276366),(186,1823976541990764550),(187,72542411928684700870565913),(188,8670811987840976789619),(189,1841990940500246534),(190,123623216949009059384868889),(191,562993937846108174),(192,927821796849270799),(193,134702188298408),(194,15772442738),(195,4612194984012374343697),(196,4169378527561963143185),(198,767611684758361278896310435880),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,8855301948774091194429),(210,58337164568266199873617942),(214,14905419600110310195234),(215,124256559382697),(216,99515601338502),(218,1080969475833340048),(219,204),(221,1135039612953796816),(222,6863008519275973836832),(223,23757471843),(227,3711983050505211575464164214439962),(228,8633941019883402027051),(231,563017031416119328),(233,8633778867208951816220),(234,1080986518598574138),(238,16175136989),(239,16980353181),(241,15705333875),(242,37783285790013895976951867),(244,1695886),(245,98968060395688),(248,3691700640901559968093359787335712),(249,1441187618644951072),(250,1135039612953428139),(252,139103187673245),(253,14966775977),(254,6752310067930112245898),(256,510065452177263877572287389728),(257,1523835),(260,1058459724100780146),(263,14899699826),(264,792357189906239797223871676448),(265,10994736874783114616842),(266,10994736881380184383498),(268,1139543212648317134),(270,1080977173152145472),(272,14161166451),(276,797233351043711040),(277,1080966170586767418),(278,1085473625619013777),(279,9335137991417541558417),(281,8855274924974552252467),(283,94909310780768273616486447),(284,2474746158743924885498094478950423),(285,4169446096401324048410),(286,35665377961693285567381529),(288,508963935651889169),(290,23622975520),(291,6863017558367844589683),(292,23623073824),(294,4868293345967713892567445568340104),(296,1139533316036722869),(297,16980361330),(298,1824012830304206920),(300,16980549746),(301,8681173387379759018001286857703439),(302,4612217478921505333280),(304,552174154335421889249750245427),(306,8377382952213624436452366207016974),(313,14161174642),(323,1747451636638908488),(330,226506979270688),(334,76473413397078220318564523),(340,1837523629186318408),(341,1589806406348177440),(343,13577312604388730732592),(344,14020088513050675347548),(345,8670897558982810214547),(346,869293696008708238),(347,1135039609597984883),(349,842273747646120104),(350,62265435742889824347865120),(351,531484136838914090),(352,427414925608023961080626757365047582867462),(354,14020088513050675347516),(355,193520221159456),(356,75564763632450092364177562),(358,7121294495597609738408),(360,1751918947952836614),(362,6899906541266771706006),(363,1135045110511648883),(365,222653386547206),(366,1842004685469474822),(367,1823983689890152463),(368,1751930493898776586),(369,1441187618913452064),(370,1826939),(371,594282250333222840224126910603),(372,13577312605488242360368),(373,2474746158742485949388903751614489),(374,166077403401668465967476242131145736863776),(375,1747451636638949393),(377,1445685719103389721),(378,4501537039216447504398),(379,1080969473349263407),(381,15054128499942016802848),(382,302093036955887874669195558937),(383,123314935137731396831404064),(385,1072089323170820294923440619537),(388,1135039061318140015),(390,13577366650333239771216),(395,2535603291075452371180973009010735),(396,842268247806033966),(397,1126028561313816655),(398,113809521000563),(399,1072092041962597307233769701408),(402,127556704985269),(403,41875550224943700085279670314656514080),(404,1053928082295873564),(409,36876591425302374742835242),(410,132503433552047),(411,9224435011171808010355),(412,1135039055815106639),(414,13893034119),(423,60486364449180741304786930597185806368),(424,623997346519053198422153969830),(426,14966710441),(427,549504033107968032),(429,810742502202245275),(430,76473450479737345242726545),(431,528181378281776873853403463729148384788512),(433,5301813265),(434,284745856294081232413839851546),(435,36876591425274334310449174),(436,139104060407922),(438,98967590625448),(440,43982612807702),(441,549489737577267226),(443,227057339383918),(444,237502699847790),(457,193528072994848),(461,6715425585332478730355),(462,2515266397298923014271456770277404),(465,230905630081134),(469,228706606825582),(474,8228090128972100378763),(475,235303676592238),(476,16174948497),(480,13893189777),(481,233104653336686),(482,531483586076491855),(483,4501537039216447537174),(484,869296444720668844),(485,9298023808193931911324),(488,7600900817820719300686),(489,6973711529761297465501),(490,15772401778),(491,11806208973589042167833),(492,6863013045421294633075),(493,98967926169768),(495,549504033107869728),(499,4501537039220474511392),(501,113811735601266),(510,12550856873),(515,98967590600871),(518,4612203965373844029454),(519,179225227747334),(522,414375148330893334),(524,13577312605488510738503),(526,1139539912234213546),(527,7464206541842138004810708526923810),(529,9261351021170822717648),(533,132503232151720),(534,9224457533571414220973),(535,12175328513094859710474),(537,13892804755),(539,138552290287694),(540,1080977167783157775),(541,869298094189404320),(542,16174817455),(544,1532018),(547,508950193300045838),(549,139103791677554),(550,1695759),(559,72544183072845150305247286),(561,3712114281821225104548105948495898),(572,1441187618913443865),(573,1053955574985515066),(575,55617339503370884820107296),(578,36876591425279282448302112),(584,139102986403954),(588,1126024163938967666),(591,13578424996245872812077),(592,6490995067491484467534683984748576),(597,36876591438797776032579601),(602,237590),(603,4501537022175023988758),(606,1080992565912526906),(608,747778050270777577357435068458),(617,9335070435771581644914),(629,121509860958351),(633,8670992132375961755799),(637,5368946702),(638,16175087814),(639,4243246565901516333082),(641,6863017558368448749683),(642,9298086840439994327101),(645,8681324441756512924499580899557402),(647,531485233128931350),(667,33247231138525652799668238),(668,197919140020264),(675,50582836690961),(677,16174915760),(678,12483526683),(683,9223935049484722462734),(685,4353724365611158675470),(686,75566571647584536620253322),(687,4501419930232973115406),(690,113262180548635),(692,7600923335263932358715),(700,139103456444531),(711,1139544859902058653),(712,193519348719648),(713,842273747041992818),(714,1139548160517611708),(715,9298240006267967332527),(722,14352071353534306172974),(725,309521886228307425713168195616),(726,9335151504413634830508),(727,36876591425279282179866656),(728,8228175697365288943727),(730,36876480744811541320515610),(731,4353927029793749205017),(735,549504033107476509),(737,1860051525008474171),(738,12214722614),(739,132503433551986),(740,1135034661795692659),(741,37783433399994732043804698),(745,8891893644063322628128),(746,14020088509200169664563),(747,8191291231262276436107),(753,138550948364315),(754,72544183090809514660061227),(755,75564763627946491797192819),(757,15704481907),(761,111225344864161880439529519),(762,1288061932712230937),(763,710615365872289090911743508506),(764,41875550224943698609341980535320600608),(772,43982612807694),(773,68726658031633),(775,36876591425279282448367648),(777,213862998491190),(788,128655343706227),(789,96721149956632892974497840),(797,531485233128931342),(800,36876591438790081061969952),(803,2535603293493525574019241717751840),(805,1085497267736461486),(809,124258706964654),(810,16980517057),(812,4501537039219601645585),(818,950359589014364275),(819,302077016844076552413734240282),(820,128658498502767),(824,302093036955887881816960663577),(827,9335178533709792379061),(828,9298244509317838790827),(832,12323506033796712022030),(834,15385147574504645165116),(835,1080992565644091446),(840,15089887040847405711394),(841,3449143),(842,510065452324945916553020694560),(844,3547451),(850,594273485399701202984138915872),(852,3547409),(858,3383583),(862,3514655),(864,4611978784842518364182),(865,12987588797364873723936),(868,215512265932854),(869,8634008573885799587975),(870,10884029392041627942946),(873,4169432579004432769056),(874,3219755),(875,100617193595030),(880,3481903),(882,123),(886,122059683840142),(887,11585361489697134043162),(890,3547447),(891,411079378153817808309071771250501725012002),(892,3383611),(905,3547457),(907,7017998479299053651248222931468294),(914,224308358955062),(915,3318091),(916,262466865186225991416331452422),(917,199027308748835),(920,3514703),(924,34458075586179676921987090),(925,1134986279256711183),(926,2842945),(929,3514715),(931,80273610948709),(939,3219811),(947,1974479),(948,3416427),(952,36876591438790081330405408),(955,1080944184179867760),(959,1139543212648267957),(962,1974448),(965,3449203),(970,1053922586415644778),(971,11806479192865622130736),(975,68727396483104),(976,563014831989981216),(977,37782916774043986778587161),(979,3416445),(980,14899863694),(1009,98967590600728),(1037,15571108047),(1041,837749804301860922),(1043,864771402066083904),(1047,927821796849270862),(1053,1053955575388168256),(1064,86445796998753055089745952),(1068,15570804917),(1124,128656685785135),(1128,1058449279075868826),(1129,113259563843727),(1130,783720353071489158),(1136,3383599),(1137,23622975553),(1138,2892063),(1141,157240296472590),(1152,3547423),(1155,11806425149669892284448),(1156,131951865233501),(1157,2482463),(1159,62264992935461462838214734),(1161,157234122457102),(1162,157234525331470),(1163,1080956830509563958),(1164,11142315338119512449038),(1166,33248411874279150472871950),(1168,166578159304718),(1169,157233853964302),(1170,33248374958270805893660686),(1171,1139548161054187691),(1173,1139543212648366288),(1174,16175169712),(1175,127558516924591),(1178,8670974130622171545768),(1180,3514721),(1182,4612046342135665262624),(1184,3121473),(1185,3383643),(1189,3416379),(1192,37783101309053563033845786),(1194,594245071879327059109264850984),(1195,13960339658),(1196,100617126535338),(1201,3547439),(1204,100617260753046),(1209,1080977173152391232),(1210,619026846056127575136268558470),(1216,1085496717980688557),(1220,1085473625686343855),(1225,3383631),(1227,3416411),(1229,122059751022734),(1231,510087516549359991988106297370),(1234,127556637876399),(1237,100617059385486),(1242,9298212941231439749181),(1243,927847083804196911),(1244,927847088032440384),(1245,123616834470152191827386402),(1249,33247231138523453776379918),(1250,9334975834338937225364),(1255,999912930488664206),(1256,3481969),(1257,131957100232815),(1261,3383659),(1263,294649376460740778028737757198),(1266,1126002723596443802),(1267,8228090126223656927371),(1270,91277958146518317667762190),(1274,122608029384762),(1276,96218408665131),(1278,3481963),(1281,1179681),(1284,9298244509318241714317),(1289,1004401684494221390),(1290,1080959577744744497),(1293,14094557334),(1298,7084401006900703273116),(1305,414366903872913440),(1306,193521630052369),(1311,414371851607998486),(1319,16174940336),(1320,157234122457110),(1326,508950191756541974),(1331,113259361722383),(1332,190223900819482),(1335,19261268000),(1338,9298240005716868702286),(1343,1657386792527921231),(1347,13356005721448725102671),(1348,4612235522460495380509),(1350,123617277192009961460531234),(1351,549504033309188128),(1352,72842392867289571600597024),(1354,96768432914478),(1357,9298244509318241714379),(1361,4612194984015730171933),(1362,16174932173),(1363,127558516924462),(1366,8670969628123868012742),(1369,15168102569),(1374,16175177963),(1378,8596691705582904934417),(1379,1414197357163462698),(1382,190221686227003),(1386,9224241334399142174874),(1389,16175169744),(1390,33249408002965479195099150),(1392,35738087718941),(1394,106114214789265),(1402,508966138500735008),(1408,131953878499355),(1409,792729753094414482),(1413,279807698175818435469169262624),(1415,4169432579003291918368),(1416,8117414168128933568652),(1417,122059884716167),(1425,1139548160852861085),(1426,11806479192865622130720),(1432,277331515939561726010775109666),(1434,11806740428032691372064),(1437,122059885043847),(1442,238046415110166),(1444,13355929156955920621615),(1452,37783285789990254262222880),(1470,11806479192865622065184),(1471,828762947891413043),(1472,139103791669429),(1473,124259780575383),(1476,7674638247921580048399),(1477,15168036999),(1478,37783212016547850265157658),(1479,842273746773524627),(1480,8228090130622240235674),(1481,9335178533709792256157),(1482,1139539913106366621),(1483,940931148534693687421135396896),(1488,122105197422654854925770786),(1489,8670969627573977735313),(1490,1126002723327918234),(1494,11806425149670160719904),(1501,127558516859049),(1506,508950193568481294),(1508,792357796324581029851909455904),(1509,102816686727334),(1512,1139548159443607725),(1513,7637771781922016583734),(1515,96768768688297),(1518,157232310493198),(1522,114912791191696),(1523,98416425255046),(1526,101167352111254),(1528,1085495065290580110),(1531,15168299174),(1532,1017927327454445702),(1534,190221686292539),(1535,1139548161054310556),(1538,11437499272096421175334),(1540,127555631227030),(1543,9298023769156637687840),(1545,15167774855),(1547,16175087782),(1548,1139533315029967005),(1552,12886081569),(1553,9298212957725321977899),(1557,1058448728514699406),(1558,9298239982621621100591),(1559,869298093920854161),(1561,8855365002462174257199),(1564,37783285789990254262239274),(1565,927847080649941007),(1575,56826413423925238221193362),(1580,9298244509318241452204),(1585,15167963207),(1587,1139539913509036205),(1588,131955220422673),(1589,16912711773),(1591,23623344160),(1593,1504261104783188038),(1599,1058448728716075162),(1600,113257281626136),(1603,56826413423925238221193367),(1610,106115422920864),(1612,138004280074406),(1614,100617126535337),(1615,16174784685),(1617,130303873360038),(1618,1585329197416046624),(1624,15168118953),(1626,1139540463667871925),(1627,138554170097787),(1630,15168037033),(1631,37783285803524145505853482),(1635,1139544861982433437),(1636,36876591425279282112757785),(1637,193521630437408),(1650,1080977172481056822),(1651,927841582420713487),(1653,16980361403),(1656,1135039612953428137),(1661,34458333818065515102724128),(1662,114912791191690),(1663,103916131229846),(1669,16376537272),(1674,124258102993071),(1679,9335137991415326679194),(1685,7600851288121161212048),(1689,927826745054322822),(1692,369335855334293518),(1693,7707939643711617773671350822092860),(1696,124806650757288),(1698,10552465453942837608470),(1708,114363102478478),(1718,1441187618913386528),(1719,2398346971950310670350),(1726,124806851911818),(1730,16980517101),(1731,139100704661673),(1734,101167352160403),(1735,102816686727315),(1741,1414189110826254383),(1745,124806986391724),(1746,1139513522210095258),(1750,927840490828922958),(1754,1085491767225467048),(1755,23623245841),(1765,1288072926284922897),(1769,11677589519),(1781,12282290222),(1782,6863017558368784269427),(1786,37783101309038718284587040),(1787,190229135458363),(1788,235852828106784),(1792,224305204486150),(1800,1585335795894714385),(1802,34155548960842945191600160),(1803,562993937846108182),(1823,131957100494959),(1825,1126029113016328365),(1828,101167352119471),(1831,208915598835772),(1832,37783285803501053144326176),(1833,1288072928097067040),(1844,33247194222517308220424206),(1846,8892335049060855791761),(1847,96768164479022),(1849,85771571404816),(1850,10552465437452243566606),(1856,131955220668523),(1858,131955220938833),(1861,13288988841),(1864,132505111175313),(1866,1288072927291637782),(1868,824254950418858126),(1873,9224457507731615899821),(1878,131955220668463),(1879,828762946549137542),(1885,4169450606598893985824),(1887,1558314197728223258),(1888,138548129538064),(1890,131951865233435),(1892,194067493494798),(1896,238046415134734),(1904,4523487429434542413219445949382734),(1911,102266795638811),(1913,67404551261561588951695506),(1914,626473226413025901750900834442),(1918,8855491110951476633678),(1920,1080962878159519856),(1922,9298244509318241558704),(1923,138554169442397),(1930,139104395854029),(1931,190222692900893),(1932,190222692925451),(1939,4612167947020373565454),(1941,1053948423999193194),(1946,842273747645841542),(1954,10552672619530864033806),(1956,927843781712404495),(1960,1288131758478589966),(1963,1134986278518628433),(1964,869297544030847121),(1968,1572897),(1971,102266796204086),(1980,16443523270),(1983,869297544165040273),(1987,105565598990369),(1991,75564800543959784178663558),(1994,102816619479187),(2009,9298244509317838848174),(2010,6862837375893064073265),(2011,16107798640),(2013,104581381609634144050708506),(2025,139104395591853),(2028,10551893424772149936153),(2040,9224241334398605303962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522541 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdbc119859b04c1 0x20448986b71296 0x814113827b193a 0xb940288bd7039a) (w 0x13e40ea812f1c7e 0x10dc0fc880a81b3 0x7e4484416d89f2 0x13940b6859b1186)) (q (w 0x89406c416f89ce 0x38fc0b785b117ae 0x3663c2804509f2 0x10da0cbc7851d59) (w 0x10b4092831b1646 0x10da092c1970066 0x202a0d9c4e50672 0x139c0d98b9500aa))) (q (q (w 0xcc06c81251c7e 0x19cc02284df032e 0x2f442d8404589f2 0x19cc26f816f0366) (w 0x13e4756803306aa 0x75408f88d080ab 0x1d244a18acd09b6 0x390c7428425058e)) (q (w 0x38fc339824b0532 0x1d5206ccead0066 0x4961248105168a 0xaec06785c50fde) (w 0x894468837f023e 0x15406c8e3f0ce6 0x3ab4019835505ca 0x14e20b7c04509f2)))) (q (q (q (w 0x111415780b703da 0x31a43af83fb0886 0x12c404b82d10e52 0x2b3426c80170092) (w 0x250c4e8816102be 0x1d243a789010d52 0x20b4452812f0eaa 0x9fc09780cf0492)) (q (w 0x220a04bcead1d02 0xe8408f80cf1466 0x8940b78ba5070e 0x3642d8809703aa) (w 0x3ab4019835500aa 0x13e402886731c7e 0x156022827f05ca 0xd2400d82bb0675))) (q (q (w 0x1fbc3aa871303e6 0x13e402884c50492 0x220c150829b04fe 0x13e40228055054a) (w 0x218417987ee812f 0x25c1a1835303e6 0xa8415285b11106 0x11413f84f90536)) (q (w 0x494430409780aa 0x2de29d85b11812 0x4741c1833719f9 0x92c1278e431302) (w 0x131401380b70486 0x25c01988c90fde 0x13e40288673019e 0x25e02a804505ca))))) (q (q (q (q (w 0x19cc121824b0705 0x220c54888a8816f 0x202c1c383a50762 0xe040c18d0a81b3) (w 0x16c44f282e501b2 0x2dc27c8055004e 0x50206cc673008a 0x8940e986690752)) (q (w 0x2e942d18033054e 0x48c05b85b101b2 0x1443398097023e 0x11402a802709f2) (w 0x6dc0168530812f 0x11ec2d180330986 0x13e4339812f0aca 0x94445440d98a76))) (q (q (w 0x220c0ee88590ba6 0x13e414d82a50b62 0x15429d8045004e 0x24041dc8850824b) (w 0x9242bf875515b6 0xcc46484f9036e 0x3640678873024a 0x25c02a82e509f2)) (q (w 0x14a401681e2812f 0x19cc26181b70a62 0x16c2016c53b00a2 0x10dc0b6880b172a) (w 0x137c27c85a31192 0x364016803281b3 0x154013809709ce 0x4e45f64027808a)))) (q (q (q (w 0x1560eb8b83008b 0x26ac04bc08101ad 0x9fc6f683db0686 0x35f204ec1d7013a) (w 0xb8400140d985ce 0x88c15d81fc824b 0x4e64ac81d7042e 0x5061de81df0ced)) (q (w 0x19744ac83af1449 0x18c3398927198e 0x3cd20b6c1d71946 0x3bf43d189f513ce) (w 0x1fbc0b688a9086e 0x2fb44b483430c2e 0x24bc02a8b831426 0x75c0f18b8b197a))) (q (q (w 0x14430888610132 0x86c1a8416f89f2 0x32f402a893518ce 0x60e0eb84f90ce6) (w 0x2fb421b83430311 0xa646be86610fa2 0x13ac02d827f0496 0x328c4d589590ace)) (q (w 0x75c27c86730436 0xd5406c41978132 0x7366d180d997da 0x75c0b78183032e) (w 0x144308886100c6 0x7320b7c4f9114a 0x1440eb81e300c6 0x78c03180d88307)))))) (q (q (q (q (q (w 0x60a06cc05103ae 0x229402881e3032e 0x21ca0cbc4f9005a 0x25d445484370c8e) (w 0x32c430b8dad02da 0xe1c02a8b8317da 0x75c59a8b8b125e 0xddc38588a50ce6)) (q (w 0xb94013802d02de 0x65c27c80631106 0x37b44f380aa832f 0x2ae0dc8051067e) (w 0x220a0e6c1050fdd 0x47c1a481d395aa 0x37c1e3832d1016 0x1bd41db86bd020a))) (q (q (w 0x218433987ef06f2 0xb9401381970382 0x75627c802d02de 0x75443985b70fdd) (w 0xb40b7819710c2 0xcba0eac4f9004e 0x7040ea82c3039a 0xb40b783790dea)) (q (w 0x65c43082e5004e 0x243c45441d589f2 0x3dfc56a829d1d0a 0x9f413f8cc91106) (w 0x204405811f04f6 0x41449180df078e 0xedc35e86730fde 0x9c172802d02de)))) (q (q (q (w 0x75427c819710c2 0x16d404089f883db 0x7b443985651226 0x1af40cb886103aa) (w 0x144016816f076e 0xb627c802705ca 0xf5c1c582fd0359 0x21840ba807f038e)) (q (w 0x1c2c048808d0202 0xddc31d850f0b6e 0x3bd20b7c82d113e 0x284c4e288a3040a) (w 0x3b40728d9b06de 0xf641618301001a 0x21cc3398341067e 0x2e54006855c81db))) (q (q (w 0x7e420380b10b0a 0x2c627c80510ce6 0x2e542b384df1bed 0xcec1a984070b0a) (w 0x81410688a30162 0x250c07681c104ce 0x7cc38588e10df2 0x2e840d68d87069a)) (q (w 0xe3c1c583891152 0x20b444f86730ad2 0x1844430807f00c6 0x1fbc439856502de) (w 0xcc02882e5004e 0xa058c4f9005a 0x17644528bfd092e 0x1be4203836b023a))))) (q (q (q (q (w 0x35b423f870b06a6 0x21840e88487113e 0x293c45240ed8c22 0x1bba0cbc27f0516) (w 0x3b438583410df2 0x238c24381971ada 0x2c428587431272 0x3fc08082df05a2)) (q (w 0x1844430807f105a 0x1fbc439856502de 0x13e402882e5004e 0xb4019808d0122) (w 0x366c271842e81db 0x12c41678bfd09ba 0x1314058872705be 0x1af44a5899704b6))) (q (q (w 0x234076815f0d6e 0x1844430807f105a 0x1fbc439856502de 0xcc02882e5004e) (w 0x238a058c4f9005a 0x37b2076c197090e 0x15a4454834303f2 0x35b45be81f30382)) (q (w 0x1c2c3a480ed04d6 0x244c35d86b50dc2 0x2184031807f0162 0x21cc2b2816f0c22) (w 0xcc01382e500a2 0x2c627c802d0fde 0x8c432181470739 0xaec01e80590202)))) (q (q (q (w 0x7444178ef31386 0x2f2c6c781c103b6 0xe1c1a1834b069a 0x227c0138d6d03e6) (w 0x2c41b087ef105a 0x13e4016803300fe 0x51e1dc88a480b3 0xa2414581970fa2)) (q (w 0xb220b7c4f900fe 0x7041028bcb06b2 0x39d41358269023e 0x1c2c35a88e102c2) (w 0x9c339816f00b2 0x2c4016803309f2 0xcc420b801480b3 0x19cc164837f07a2))) (q (q (w 0xd6450984f9075a 0x105c0ce401586a6 0x78c0e085331f2a 0x54102821f04ce) (w 0x23840198051076a 0x561a983591426 0x1c4449c84e70491 0xf4410282c882df)) (q (w 0x7040ed81d104ce 0x13e433980151796 0x202c07688e10066 0x1c2c388893902de) (w 0x13e403f80b1004e 0x65a00ac02d0066 0xd0c0f98907028e 0x13e402c8a6700fe))))))) (q (q (q (q (q (q (w 0x3b600a802d0066 0x363c0ed81d11dc1 0x2c427c80ed1796 0x8c2ca824c81db) (w 0x92c12782ad0942 0xcc27c867300de 0x2fa011c02d031e 0x76c4178023098a)) (q (w 0x18c0588bcb1b1e 0x13e402c8a670102 0x3b400a802d0066 0x14147e988a48047) (w 0xb8c4838a1304fe 0xd0c1ac835303e6 0x1fc00a80ed0046 0x5627c802d0066))) (q (q (w 0x74a011c5bf1015 0xd9c12f82c31992 0x1661bc86f5065a 0x2b541d2818b0875) (w 0x1641a488831fe2 0xbd41e38a67023e 0x218430881050046 0xcc3f780b1002a)) (q (w 0x13e40288673005a 0xbfa00ac02705ca 0x2074431802382f6 0x12dc7ec81030202) (w 0xb61db86bd00e2 0xf1c049812902f5 0x218c17f80ad05ea 0xedc35e8071103a)))) (q (q (q (w 0x24c09482d080b3 0x1c405682f5078e 0x1f4a03fc3b70d7a 0x137c45b88af045e) (w 0x1dfc1ae40b1890e 0x1cac42088390f86 0x2c417f828700fe 0x137c27084870916)) (q (w 0xd5c66582450cb2 0x1d244fe85910f3e 0x9c17283770786 0x19cc0a0407f802a) (w 0x3a44604842a8163 0x3b629d811d098a 0x3c020a0cc19036d 0x230c0a081fb03f2))) (q (q (w 0x2c42154147829e 0x39cc7608b9303f6 0x31bc26f814701da 0x10aa058c6730492) (w 0x4742628c090dae 0x1c5a076ca4f0a76 0x57c04981010106 0x24c38b408382c2)) (q (w 0x2b4700414782c2 0x1c0b186810206 0x2c0408d8b91017a 0x18c035811f025e) (w 0x1fc41c801500e2 0x20e2458082829f 0x1f64041814f1d89 0x264c4a180ed1072))))) (q (q (q (q (w 0x2c43aa87491202 0x5402884870916 0x2f4003812c8107 0x4bc580811b1722) (w 0x1e00a84f9023e 0x75c02280f104f5 0x20404a80ff0066 0x1d54480860902be)) (q (w 0x1c76240b1848a 0x1ac00a87d90162 0x9143a4899300c6 0x4b61dc80ec800f) (w 0x2dc68f821f03e9 0x2e440fd842b0592 0x47c097812d0f96 0x2fc421540b78ce6))) (q (q (w 0xcc74c853b066a 0x57c040809501fe 0x240400a80b70c12 0xb5205bc2450eaa) (w 0x131460481fb1cda 0x2c408f854d0a76 0x3ac019414f802a 0x1f5c0fd801317ca)) (q (w 0x2f7478b8c09012a 0x1f04076853b098a 0x250c00380b7029e 0x9143aa87491202) (w 0x5427c86730106 0x1d44cf400780fe 0x17642348033027a 0x136426d80950fae)))) (q (q (q (w 0x48c5ee8f170162 0x2404246867309ce 0x1d244a187550d32 0x2e440840139996) (w 0x7ec1b680bd043e 0x15341c0838305a6 0x2cd40588387023e 0x1c4c24686730f82)) (q (w 0x332c3a489930eaa 0x76c1c38f8e80eb 0x14cc59a8b91076a 0x19cc0f188791566) (w 0x7440ff85308107 0x2e4401b82d5017e 0x159c10d8182806f 0x13042b680330ac2))) (q (q (w 0x103c24f82150832 0x2cd439187650db2 0xdc41080ad05b6 0x40c212840b0106) (w 0x2f1423980b901fe 0x144013867302c6 0x1fc031806b09f2 0x258c389848d0b4e)) (q (w 0x1d3c4e887491326 0x332c3aa890100e2 0xde097811f002a 0xa6407880d900a9) (w 0x75c03b827b0686 0x20404a815d0066 0x18c03580b1006e 0x1d5424685a700fe)))))) (q (q (q (q (q (w 0x4e202ac0151996 0xe0c01981fb07b6 0xdc3e580951722 0xe1c339811f025e) (w 0x4c03a8055166a 0x1ac27c805105ca 0x1d54389807f00c6 0x9ea009c0151996)) (q (w 0x3a640eb89ab07b6 0x3fc0198037808a 0x18240af8081012a 0x1d54480848d0026) (w 0x1e00380151996 0x4e0f981150169 0xcc08d853b1349 0x102c00982890526))) (q (q (w 0x1aa44c9814b08e6 0x1d543a484d10e26 0xd8c1228021025e 0x9c003848f0112) (w 0x1fc031806b002a 0x860808174800f 0x1fc30880070035 0x185c055400780a2)) (q (w 0x6e40eb892f02da 0x327c2c58594808b 0x1ae2628bec80ab 0x44007800b0e8d) (w 0x33fc5ff400b83f6 0x22dc0fc860d098a 0x14641728673039e 0x184400388630a2e)))) (q (q (q (w 0x13ea03ac05100fe 0x255440680ed090e 0x540db8af51832 0x6a420085170a2a) (w 0x100c1ff81ab034e 0x184443180750016 0x254028800700fe 0x218c00a806b0066)) (q (w 0x144003807f0c22 0x255402a80ec80ef 0x145c28a86730d2a 0x6ac0d381a90802) (w 0x2c04c840307fe 0x1fc308886300ea 0xd0c27c8051000e 0x9fc585405580ee))) (q (q (w 0x86c4578959091a 0xcc02281e3085a 0x19cc03b834300aa 0x26428a8015004e) (w 0x184443180750016 0x13e4028800700fe 0x24e41c980ec8017 0xac475d87ad12aa)) (q (w 0x218c00588b709ca 0x69c0d583ff0806 0x145428b84010352 0x1fc30880070a32) (w 0x1e00a82e500a2 0x131429d8c090b91 0x643aa400b80a2 0x2c3fb828b194a))))) (q (q (q (q (w 0x264013864309ca 0x25400387e10fe2 0x2e00a806b0066 0x7e4022c1410fc5) (w 0x1c24684fb0fbe 0x101a02ac015012a 0xcfc6048595193e 0x131429d87850b7a)) (q (w 0x7ec02a87f701da 0x1ac019800b0ff6 0xb1a005c0070ce6 0x24b426f827f0556) (w 0x327c2c584870cc2 0xd0c04c867301da 0x2c1ac83530fc6 0xd4c0224055800e))) (q (q (w 0x116003800b06b2 0x1efc078806f0191 0x38542a380810066 0x1f7c273812309f6) (w 0x1fdc2468045031e 0x264031801500aa 0xd641a987e30686 0x842022c0070016)) (q (w 0xcc3f48713042e 0x329470a81690eaa 0x1562728673091a 0xcc181812d0f7d) (w 0x1fa41638ea30eaa 0x3b464f85d3090e 0x1fec27280550fee 0xd4c1ac87e3008a)))) (q (q (q (w 0x1fc43f0800b0686 0x5401386730132 0x4bc437400b800e 0x123401c87f6808b) (w 0xa9c0f880328073 0x8b43f5803904fe 0x4bc09187e90fbe 0x12343fb87e70c22)) (q (w 0x51a01cc48f0f7e 0x1561e3816100ba 0x1fc4246848b0072 0xedc3a186bd0fc2) (w 0x18441bb87490b22 0x1f9c30883df0fce 0x122c24680548073 0xedc3a186bd0912))) (q (q (w 0x2c01c40558c22 0x9c1728051000e 0xa2c0194007802a 0x1e07b80068017) (w 0x9ec13e81f707b5 0x9e0508032802b 0x3caa01cc2a70065 0x1f5c24d80f70f3e)) (q (w 0x139c40883bb185e 0x1e7c1ab83df117e 0xbba028c0c301ee 0x30bc3eb849b0b4a) (w 0x22ac78384e10776 0x4dc433405d84ae 0x266c035c7f500c6 0x17412487551202)))))))) (q (q (q (q (q (q (q (w 0x14400380f7090e 0x1ac3d440519146 0x14412287551202 0x146451800701ee) (w 0x9243aa890101bd 0x3dc028881109ce 0x1463fa806310ce 0x144547843d1175)) (q (w 0x228a028c0c301ee 0x121c246842512ae 0x22ec0828e17147e 0x21e445f8f07018e) (w 0x1443088441013e 0x1fd4031886701ee 0x3c1c227836880a3 0x91426f848712ae))) (q (q (w 0x58c35a87490492 0x194c04081e3020a 0x3dc20881b7139e 0x1443fa806310ce) (w 0x3dc52e405d800e 0x17445180510066 0x1fd40318867020a 0x31c107887880d7)) (q (w 0x1be03188670c22 0x1c037806b1175 0x228c46480c3005a 0x1fd403180f700ba) (w 0xf1a016c0510066 0xa6c01940518252 0x1ae10b803280bb 0xca037cc2b0065)))) (q (q (q (w 0xe3c33840759d16 0x1fe26f824880ef 0xcc4dc85a30181 0x1e7c3fd40838cde) (w 0x2c941e7804a8133 0x252c1bb870b16b2 0x64c136404b8756 0xca440940ab832a)) (q (w 0x230c2cc88be8163 0x2de1c780f8816b 0x9aa05cc6cd0319 0x136a05ec26d0bca) (w 0xda05fc3e708ca 0x30e07f80c18102 0xedc35e83c702c2 0x36675f88788193))) (q (q (w 0xf6206fc0ff08c5 0xd0c02740eb91a6 0x1adc4a586c101ea 0x3c1c067404f94a2) (w 0x3c627280ce81db 0x4bc1c780df009d 0x167c33680ec809f 0x974027803281bf)) (q (w 0x3e60cd8bf681db 0x68405180611355 0xfac00386cb1a2a 0x13cc4d541158822) (w 0x324019411b806e 0x204304407d80fa 0x4b604d87768193 0x33ec48e80c10065))))) (q (q (q (q (w 0x30609783150852 0x4e60d684e104a9 0xda050c0a103d1 0xbea01bc1d701d6) (w 0x1b62075c34b0d22 0x32209ec21302ea 0x1a443040c9890e 0x145428b8a7e80d3)) (q (w 0x75c1238eae8283 0x2541458018828f 0x4240b1414f8066 0x57e72888a88213) (w 0x6220b6c27f0909 0x17545fe416f8526 0x1be44a187a701ea 0x5d61c7870b0e1a))) (q (q (w 0x5ee10585730aa1 0x2fa010c1030041 0x2fe1db874309ce 0x23c148828f024d) (w 0x145c162408f85da 0x2af456d41038a32 0x1c2bc8218824f 0x1f742f183628307)) (q (w 0x4c6e541899152 0x2df43e587e90112 0x4e38989010d52 0x1c4c0098b7d10e5) (w 0x9fc0c488e30eaa 0x49c24384a70a96 0x121c1ef40138306 0x6361dc892a8307)))) (q (q (q (w 0x4e00983b9024d 0x2c44135890b1ea1 0xa6c019819114ce 0x7bc65a8407193e) (w 0x1624229845704fe 0x14ec0db854b1e2a 0x19d2093cc170382 0x78c093818f85ae)) (q (w 0x36d2093c0070026 0x3a4421582a71702 0xee429d811d149e 0x31ac0688a32833b) (w 0x49c0ce818e834f 0x4e003801303c6 0x140c2816b036d 0x31ac0688684800b))) (q (q (w 0xc2c31581590e1a 0x53442c861d0686 0x2c440d341278406 0x6ec0c881270082) (w 0x15b4527827f1412 0x14ec04f800515b6 0x21e2020c09f0312 0x2df43e588730c16)) (q (w 0x1d542a5871304fe 0x121c0c488e3036e 0x4c002809f0082 0x3d240638ce68083) (w 0x16bc0ab811f01ae 0xc2c2118a09034e 0x187433a82530686 0xcc2e3814d10b2)))))) (q (q (q (q (q (w 0x3a4413f82a70856 0x14ec101811d149e 0x1c0208013000a 0xd2009c0410772) (w 0x2c043044041800e 0xcc50a8a67161e 0x18441ef411d9d0a 0x9433a41278036)) (q (w 0x2ac00c414d83ae 0x2c2c580401992c6 0x6d46f6809d0686 0x75c01b8d2b04fe) (w 0x2040878dec813b 0x34ac08d827f036a 0x75c01b892f01fe 0xdc0f1892e806f))) (q (q (w 0x6c04e811c806f 0x4c74283df0c22 0x299c00c409d8406 0x14d401b8033142a) (w 0x1d5400d809d0a2a 0x3a141ef88e30c22 0x15201bc0130406 0x2c044528839115e)) (q (w 0x68c0ef8660813b 0x13842af40ab870e 0xdac0f385d912aa 0xf5c05582e31ada) (w 0x1adc35a894b0e16 0x122c72982310b0a 0x3c043fb84390912 0x80c58088a510f6)))) (q (q (q (w 0x17646cd410f8c6e 0x10a435b8d391296 0x21ec45d84391ca6 0x5c047411d914a) (w 0x1c0a6408f8c76 0x1d2403f865a829b 0x47435a86370b06 0x2c047db807d02c2)) (q (w 0x14da03fc48d012a 0x2cec106803b1712 0x363401a82211146 0x163c03c82b91b5a) (w 0x65c0db8ae11016 0x80c03f88730aca 0x186c30a853f090e 0x4c003814d0066))) (q (q (w 0x16dc6404037806e 0x6c3528611013a 0x4c10180370077 0x1fe087811c806f) (w 0xb44001c0030491 0x1ad449c8a510202 0x1c2c388808d0122 0x20b42b287ef01ae)) (q (w 0xa2c483889f10e6 0xdaa048c48d092e 0x2ac4a584c716fe 0x18dc2c186b70a62) (w 0x474729891706b2 0x229443d8fb700fe 0x2e0418a82031602 0x28cc103813880ff))))) (q (q (q (q (w 0x13841b940ab8cce 0xe2c34882a9095e 0x2441a6834b0156 0x21cc41685650fde) (w 0x124c24b828b113e 0x1fc03e4091891a 0x80c0488b01114a 0xdc009814d0066)) (q (w 0xde00982030076 0xee58084390c11 0x2b437b8773069d 0x254046882d0fde) (w 0xbe411f80191e92 0x241c5d685f30a2a 0x10fc01d828b0da6 0x24044e88d45036e))) (q (q (w 0x1d543a7871312c6 0xc540a6803311c6 0x1f610d836c8077 0x218c3bd86110b85) (w 0x80c093407f8282 0xde00980370076 0xe3c0278dd30819 0xee24688c310f6)) (q (w 0x10dc1c781751669 0x23645288731152 0xa440f9403b8076 0x9dc1a9807c8123) (w 0xc3413f88791c92 0x75c29a853f05d2 0x46c040844680fb 0x24bc4d281e30816)))) (q (q (q (w 0x1d3c4e8814f00fa 0x21ec27282c70eaa 0x1f643a882110fe 0x2ae0bf804f1ba5) (w 0x30c30440d79186 0xa52061c12f06e2 0x30c0198e530d6a 0x2b404981628187)) (q (w 0x35a056c12b05ba 0x234101807d0186 0x3d201dc2030076 0x1a6443988a90596) (w 0x184404e8379091a 0xe3c27f407d99ca 0x2c04461887b10d2 0x216c30887a0811b))) (q (q (w 0x23c1e3409d90fe 0x210443685e30c22 0x4bc27f801a811f 0x1fc04780c3871e) (w 0x30c454407f813a 0x1f4046809d00fe 0x4c10180370076 0xee1158872806f)) (q (w 0x22ea03ec0070ce9 0x10e467d855702e2 0x2294461804f0066 0x5c407e407f862a) (w 0x2cd46fa870d1146 0x22a4027838f0066 0x23601d807f091a 0xfc0198535125d))))))) (q (q (q (q (q (q (w 0x21e44dd84c1030a 0x2a1c5cb8399042a 0x276c3d38b3500e2 0x6fc38989631202) (w 0x1b543aa87490e96 0x1b2439282c70eae 0x21cc43d87a109ca 0x80c43a882110fe)) (q (w 0x3fc1b8408f862a 0x2ac45f40c3825e 0x2ae06180310182 0x2e027800b1279) (w 0x1fc00580ab1151 0x80c0468203011e 0x2e0098037013e 0xc84534873d1649))) (q (q (w 0x17dc48a8a5108ca 0x4bc24688c30f3e 0x34ec4a08b24809f 0x17dc52880310642) (w 0x191c454838f025e 0x13c45288a9086e 0x242027cce50076 0x127c1af407f868e)) (q (w 0xb6c1688763035a 0x422046c129172e 0xc406c408f8126 0x1c403f808f011a) (w 0x24044a189d10f4e 0x1d243a7874b0e26 0x216c27282c70eaa 0x208443f887310f6)))) (q (q (q (w 0xc4433408d90ea 0x21a41c784e512a2 0x246097886d10c2 0x1e840b483211c2d) (w 0x2ae09783708127 0x24c05581050ff5 0x27c027808d0122 0x2c00980370406)) (q (w 0x9fc1a182b68017 0xd642814013964a 0x4e0098b58809f 0x14ec0c681e30339) (w 0x20d465f8840811b 0x2b1a048c1950332 0x1adc734894b0646 0x24e74a8095041a))) (q (q (w 0x9146658c6f0115 0xcc52886b50e92 0xc4101802d0126 0x22a45378a508117) (w 0x4ec2d6408b8116 0x18c12c84d30922 0x4bc272823a8127 0x1fbc01687fb0fee)) (q (w 0x31c0458031020a 0x542045c0530126 0x24046a280330546 0x31bc40287550316) (w 0x21cc0a587cb096a 0x14c049887f09ca 0x1fa2055c00707aa 0x262055c0ab020a))))) (q (q (q (q (w 0x2ac045850f020a 0x1f9a045c0530126 0x24c4368a6f02fa 0x3bbc43080530e4a) (w 0x14e0458063103a 0x218402980590fcd 0x14e031808b1ece 0x1c0c15a82f1073d)) (q (w 0x8d41708279017e 0x2040198195040a 0x1c472985b509fe 0x1af41e6812f0c76) (w 0x4d43218611076e 0x1fbc30881050132 0x14c308850f020a 0x21d4028802280b3))) (q (q (w 0xedc35e80711042 0x2084439808f0472 0xedc35e805910ea 0x6c02981350c22) (w 0x3e2011c06300a6 0x60c24140518342 0x1fa2029c0070822 0x4140f480811226)) (q (w 0xbd4040805280b3 0xedc35e802300b2 0x18c00d86110406 0x2f4c24d87c880a7) (w 0x20413988690c12 0x7a450d8eef154a 0x14c01180ff036e 0x1d24001407180c6)))) (q (q (q (w 0xdc430986b5092e 0x2a942878a5110d2 0x216c03881b71dde 0x14c011806310c6) (w 0xbd435e80588007 0x492038c203076e 0x18242af8f19092e 0x1adc09784ad132e)) (q (w 0xb43f887e10fee 0xc408280591436 0x80c001805301fe 0x6dc4e78081154a) (w 0x22e00380230822 0x2c4c39c80d300a1 0x22dc46184ad092e 0x16c63784e101f6))) (q (q (w 0x137c4ab8093084a 0x1d241228249090e 0x14c04581630d6a 0x204552843f0406) (w 0x8c20881b7139e 0x24c43f4051800e 0x1d241248c6f09be 0x1443f489230d6a)) (q (w 0x10440db89cf0102 0x1c01180530006 0x8e02188728007 0x1a4c1b78263065d) (w 0x351435b86b91296 0x1594439866f0cda 0x70401240438b46 0x17d435c8693065e)))))) (q (q (q (q (q (w 0x166416587f7020a 0xb425e868705ae 0x18c00186750cde 0x4bc3044025800e) (w 0x14e040848700a3 0x10440db81e9155a 0x1fa202dc007004a 0x7a40408c6f1d92)) (q (w 0xd402d885b10fe 0x960038063004a 0x69420a82a31d09 0x19b40d980cf039a) (w 0xcc01a806300d2 0x1c0978e3f1d5a 0x940118003004a 0xd63b380258006))) (q (q (w 0x218416581cd0085 0x10e03185a310e6 0xcc33a816705ad 0x9432a80350086) (w 0x1b4012c0070006 0x243bb40358006 0xb405280a30b32 0xf5425e812f03d2)) (q (w 0x1c0128003006a 0xb41ea8e3e805b 0xb600380250006 0x1446440358ece) (w 0xd421e80330087 0x3dc0018025005a 0x11c11a813c8007 0x13fc2da8107032a)))) (q (q (q (w 0x26240194017802e 0xb60f18bf6804b 0x1f2c43f8e1110f5 0x11e1468186806b) (w 0x1f2a01dc03b0139 0x1c2664047808e 0x1b600386ec80b7 0x2ab2045c00719d5)) (q (w 0x1c5d14093800e 0x276003815a8133 0x273a052c0070bad 0x1c03040ab800e) (w 0x1860e58032800f 0xca05fc2270065 0x76401940c1844a 0x29e12b80a68187))) (q (q (w 0xca067c25711a9 0xa9401940d384ee 0x36613a803281af 0xca051c0a30065) (w 0xa7c01940f584e2 0x3ee137803281f3 0x274a07ec2970065 0x264019410184ae)) (q (w 0x41e12b8bf88133 0xca084cbd70065 0x26ac019410f9606 0x47616680328237) (w 0xca092c2571f65 0x2e2c0194127997a 0x4ae46880328253 0xca09ccc7f0065))))) (q (q (q (q (w 0xf4c019413b8792 0x5065dd8032827b 0xca052c2570149 0x95c325414b835e) (w 0x53e2cb8032829b 0xca08cc1190065 0x19e401941498292 0x56612b820882a3)) (q (w 0xca0adc2b30065 0x540194167866a 0x20e12b8082802b 0xca0b4c2290065) (w 0x284019404f809e 0x51e0a380328143 0x177a019c1150065 0xd9208ac5190a26))) (q (q (w 0x5c1e3416b8b56 0x4540258f450bc6 0xde41d189010f16 0x8743d040178596) (w 0x2cc40f2404b911e 0x5f61a4823c82eb 0x1fec1a482eb08f1 0x2e20c1c3770e16)) (q (w 0xe2c1c481e10326 0x1bd430785af180a 0xe8c3c5811506f2 0x1e5a05cc62d0596) (w 0x1c4c37a86990152 0x113403840a9871e 0x1c63088003006e 0x61e001800b10dd)))) (q (q (q (w 0x61a0afc15f1149 0xea0c4c0031f0e 0x5c025403b8046 0x184410185430006) (w 0x63618a80410076 0x514033812f02d5 0x63418489730366 0xec10185430006)) (q (w 0xb6a033c3150082 0x16420a8163010a 0x24046b68399035a 0x1d541a283470e26) (w 0xd424d816f0526 0x21ec43f87cb09ca 0xc410887510de 0xc00b8c0e810b))) (q (q (w 0x10430882030a86 0x7a40298956802f 0x6dc04c80850862 0xc04c8c210082) (w 0x25cc0254053836e 0x14c07b80668097 0x21ec2ce807080a7 0x143a033c00310de)) (q (w 0x1661bc890100b2 0x230a038c6110406 0x1c42ce888b04ba 0x104308800300ce) (w 0x1fc1a280b280cf 0x210446186410ee2 0x1c630882cb022a 0x5d2033c0f700cd))))))))) (q (q (q (q (q (q (q (q (w 0x20e41038285068a 0x30e45ac80a909ca 0x57c0388e510b22 0xc01d804b0596) (w 0xde40208543062a 0x1e2c1bb87490e16 0x80c0338ead0746 0xee02980f70c22)) (q (w 0x9fc0de404b8ece 0xec18a81b70a96 0x10443f800310de 0x3c200bc01700a7) (w 0xc4478883008a 0x178c0be87fa80cf 0x19c02982cb0c22 0x80c020804b002e))) (q (q (w 0x1fe27285d280e3 0x80c00b806700e2 0x14c025803b0082 0x168c005401781ee) (w 0x104001888f1152 0x1e7a029c04b002e 0x168c0c44067936e 0x168c1ab407190e6)) (q (w 0x216101887309ca 0x4e1bb870b0025 0x4c2d184370ba5 0x12c0298067010a) (w 0x10430882030006 0xc407b80170076 0x21bc011800a8027 0xc00540178006)))) (q (q (q (w 0x7a401386c28077 0x14e66588828097 0x61c0f481370fd1 0x18a430883791202) (w 0x28d43df40678026 0x2160f487f7004e 0x7a4040855b0195 0x12f41658e3f0c22)) (q (w 0x1d2402580528133 0x18a4001888b06ee 0xea025c6110026 0x18a41bb8749010a) (w 0x184405c83490026 0x2222025c0670096 0x12c04c888b0b32 0x12e07b80030026))) (q (q (w 0xc43782cb046d 0x12c08083790d32 0x14e00986290c22 0x4c025810100cd) (w 0x1844025810100b2 0x40401d80130c52 0x12e009804b00a6 0x14e2b78399083d)) (q (w 0x27c025c0f70095 0x9c7da817280b3 0x104403687e90102 0x21ec001886f002e) (w 0xe643bd841e802f 0x19043b88377068a 0xc540de40678516 0x5c02c887f0516))))) (q (q (q (q (w 0x3dc001886f10f6 0x1c4449c8db6802f 0x114304406d83e6 0x17d2042c21d1876) (w 0x223c3f58c6f11ca 0x3dc001801700b2 0x2d40c180168133 0x16404c8013196e)) (q (w 0x191c05b8f068153 0xddc3d281030122 0x1dc02587f7071e 0x32dc00b80990152) (w 0x1b02025c01300b2 0x16643fa8349020a 0x12c0548099002e 0x5dc3fb404b8026))) (q (q (w 0x2a4048c09900ef 0x109406d40a98096 0x1442438f5712ae 0x104405580a10102) (w 0x164001800b036e 0x5c054866f0132 0x14403b88c280a3 0x5ca028c09900b2)) (q (w 0x10443fd80ab0102 0x332c4544077836e 0x308c18f875500ee 0x264145801300b2) (w 0x1fd2025c04b00a2 0xc5c38586b50bea 0x5c145804b16fa 0x40404c8059196e)))) (q (q (q (w 0x230a00bc01300a2 0x3dc00b80590122 0x12e3b3800a802f 0x32d2028cd850299) (w 0x50421581dd1b0a 0x4c18a81e300a2 0x27c00b853b02a6 0x1e1401c80ae80a3)) (q (w 0x5c43780c70ece 0xf9a02cc0f70006 0x714160864501ee 0x246413380490386) (w 0x2b6c496848704fe 0x5ec5a483330ada 0x164092820d0a0e 0xeac4b186990ed2))) (q (q (w 0x222444780c706f2 0xc54001886f110a 0x4c0288cb7002e 0x5c001804a8093) (w 0x5a024c0f70092 0x1fc23d404b8ece 0xc02580cd1076 0x12402880170026)) (q (w 0x5e00d801381ee 0x2fc1ed8353028d 0x37ac027811b1cde 0x28c6f580ba8093) (w 0xb400b833d0092 0x112a00bc0171bd6 0xa4c0368343158a 0x21740f480270f92)))))) (q (q (q (q (q (w 0xc434388690006 0xc9a013c013002e 0x21a400187c90936 0xc401380a10026) (w 0xc40194027802e 0x1d9c07b8027002e 0x9e03f886c802f 0x562016c0030391)) (q (w 0xc600980170036 0x37d4436801b013d 0x216c42e803110ce 0x4c434800300ca) (w 0x27c0134031802e 0x216c001885d0036 0x9e018801300ca 0x26c00c87550069))) (q (q (w 0x21ec14588750102 0xc600b800310de 0x10c420e83c1019d 0xcf400b81b703d2) (w 0x121c0bf4033804e 0x10440408093006b 0x21bc44781b703d2 0x29a024c0330006)) (q (w 0x7a421880310782 0x5c43d859d036e 0xc60198027067a 0x35bc1c3815501a1) (w 0x3402b831d01fe 0x35422b80a70322 0x6dc21880930782 0xa2c0f484110102)))) (q (q (q (w 0x9c19e80170006 0x1032025c0490066 0x12c461838f089a 0xc601880490066) (w 0x2acc24c811301c5 0x9c0188171030a 0x242c4f6403181ee 0x20402281c102c2)) (q (w 0x5c0f181e917ee 0xce001888910de 0x2224019844d0001 0x404009800310de) (w 0x14a019c0170062 0x1e40ab404985f2 0x9241c380a709be 0x2cd40db800d01ce))) (q (q (w 0xc7450d8b011ea2 0x5840b1811f01fe 0x238435e89390e16 0x70404080bd0dc6) (w 0xcf40f18bf703d2 0xc401980170202 0x12e04f8033804e 0xfac0f4809b1045)) (q (w 0x21e4025887f008e 0xcc0188027067a 0x3240524047802e 0x4bc028c41103d2) (w 0x5c19e80030bf2 0x9c01880470096 0xc6019802707d6 0x5e00b8b0100a1))))) (q (q (q (q (w 0x5c3bb8b010011 0x9c19e80330062 0x3562004c76701ee 0x1a400540179536) (w 0x24009800310ba 0xea017c02f004f 0xce01780318012 0x19bc18480ed0045)) (q (w 0x9c101802f0066 0x212011c0090082 0x2c00480230006 0x240118ead0006) (w 0x220c0228adc8047 0x2bd2017c0030012 0x30ec0174033809a 0xc444821d0056))) (q (q (w 0x240118e3f004e 0x8c71f80030016 0x224017400b8012 0xc44187cd1112) (w 0x444440238012 0x4c001886f1876 0x3dc00540018012 0x9e08c8d408017)) (q (w 0x4c001802b10b9 0x13c01381e2805f 0x6c55381671bd6 0x9e005853b0026) (w 0x1f3424780410045 0x26dc441800b011a 0x8e01380030012 0x2174085803515b5)))) (q (q (q (w 0x2c001888f0026 0x58405682fa806b 0x9b437186bd1272 0x78c0168c170382) (w 0x8c44787eb006a 0x22144418c3b136e 0x1c40058003104a 0xda011c009004e)) (q (w 0x1822016c0090006 0x168c49584870aca 0x299c29d802d1192 0x24013800b011a) (w 0x20c018402d8046 0xc0138023005a 0x59c21540038012 0x4c02e81430b8a))) (q (q (w 0xbc01887850016 0x1400040138016 0x4c02180310016 0x3dc00580090006) (w 0x202c54488a88003 0x1604580008007 0x2004c2d90001 0x18fc000400b8752)) (q (w 0x8e06080008027 0x2013c1330001 0xe94000402d86f6 0xc60988000805f) (w 0x201ac37d0001 0x1ac000403786ea 0x1061d680008077 0x2021cc870001))))))) (q (q (q (q (q (q (w 0x32640004045971e 0x12e1648000808f 0x2026c11d0001 0xc64000404f9b4a) (w 0x14e04e800080a3 0x202bcf590001 0xf4400040599b1e 0x1a62c9800080cb)) (q (w 0x2035c12b0001 0x4fc000406d8272 0x1de09e800080e3 0x2037c06f0001) (w 0xff400040798882 0x20e5e5800080ff 0x2042c5e70001 0x53c000405f80be))) (q (q (w 0x22e64a80008113 0x2046cba50001 0x37400040918292 0x2660bc80008127) (w 0x204ec15b0001 0x1840414001989e 0x1e84436406186b2 0x134012409f99ca)) (q (w 0x9606b8cf10276 0x13601380310361 0x3641b683530105 0x92050c0610076) (w 0x172c44740258caa 0x28e4448883100e 0x10445fb80d9000d 0x48c05140078046)))) (q (q (q (w 0x48c2e540a5900e 0x219c43688611006 0x3e4699806e814f 0x3bc02d406f8212) (w 0x78c00340a981d2 0x39c18940078046 0x14a4004805b0c2a 0x8c0f1812706da)) (q (w 0x16e03e80370076 0x187418884bf01e5 0xdb4004805b0a4a 0xec01181e3024e) (w 0x8c0f18f7880b7 0x16c0708313098e 0xdb403e80370012 0x8c01d81e3024e))) (q (q (w 0x16e30d8528806f 0x16a055c0f3097e 0xdc18580ab098e 0x78c093836d0012) (w 0x1fba01bc03b0046 0x1cc404f89230d02 0x8c71f83b70d7a 0x8c2f5801b0c22)) (q (w 0x14cc737840b0102 0x240278007006e 0x78c093836d0122 0x7a2003c03b0046) (w 0x5a201bc00701ea 0x6b40ae832b068e 0xb6c1e285db1d0a 0x23c340805509ca))))) (q (q (q (q (w 0xccc15f8c730ae6 0x22ec45288c30852 0x27c0628839115e 0x1af439886f50ef6) (w 0x8141db837906ee 0x8c71f827f0bd6 0x2184272803e80ab 0x154308886910da)) (q (w 0x17345c6403f84fe 0x2a8c274812300ab 0x219c436880310c2 0x102c01b803e80b7) (w 0x3ec29585330a6a 0x244004804f000e 0x78c093836d05e2 0x4a2003c03b0046))) (q (q (w 0x1a011c02303c6 0x1f2003c02301ee 0xc72003c007005a 0x199450d40238222) (w 0x4402080350086 0x8c003841100ea 0x19945f38a1a805b 0x36011800d00da)) (q (w 0x9240588ed10ea9 0x6c040861106ae 0xde00281e918d6 0x36016800d026a) (w 0x4c01a800b006d 0x8c006808d0012 0x7aa006c135000e 0x1b404c8085013a)))) (q (q (q (w 0x5b4413402d8026 0xbc03b800f0736 0x600083870082 0x3e0ab84df06ad) (w 0x6dc00d807b0c22 0x10401a80e50082 0x38fc0a580010022 0x4d4003802d03c6)) (q (w 0x31ac1244001801a 0xedc49c8001000a 0x4d400680531c7e 0x3c9c04080508023) (w 0x21b4401886108be 0xb6308839b10ce 0x14c0f1814b0022 0x3400380050002))) (q (q (w 0x6dc039800e8003 0x6c3088035033e 0x2c01a8009060a 0x2340098e3f026a) (w 0x2600680070002 0x1471f8c6b06ad 0x2e0468013026a 0x2c308805b10d1)) (q (w 0x404680130012 0x60038005001a 0x2600084330045 0x34c08785270151) (w 0x17c0378d410496 0x400480050112 0x318c492400b800e 0x66c3ca81810852)))))) (q (q (q (q (q (w 0x47c018802700ca 0x15bc3e1841e801b 0x26d41a284ab0e76 0x29424285af0a0a) (w 0x14413f80fd1792 0x8c40b08081152a 0xde438983b70d7a 0x29c71f83770ef6)) (q (w 0x52c006802d06b6 0x1400581e31c7e 0x409a8009023e 0x1e7c7dd400b800e) (w 0x38fc1db874318d6 0x2a8a006c135023e 0x200c43084e900aa 0x1844434886710da))) (q (q (w 0x2c0268053001a 0x14000811f0012 0x304c049807c8003 0x2004c0c30242) (w 0x1e4003800901ee 0x10ac02e87848003 0x342a003c07d00e2 0x1412004c3070602)) (q (w 0x31ac15e8a3301be 0x1343b380a31406 0x18440048035023e 0x9413f80390036) (w 0x1c0dc885918b2 0x17ac02381510186 0x14ec029807d03c6 0x6002800100f2)))) (q (q (q (w 0x1b4035804b0795 0x2a9a003c0630026 0x34c00381e30c36 0x284034800500c2) (w 0x37ac0418353002a 0x3d8404b40078002 0x9fc1a1802b00c6 0x1c08f80a101a6)) (q (w 0x37ac0418353002a 0x3c1401a40018002 0x121c2518116800f 0x2b9402b8dac8013) (w 0x7a460981068017 0x2384132400d8002 0x241c100870b0a6a 0x1fda007c28b0b3a))) (q (q (w 0x232417a8105151e 0x430880530bd6 0x232417a81050fde 0x14c2f586110002) (w 0x2e045800a8023 0x30ec005818b0005 0x20b44548a7500ce 0x4453380950872)) (q (w 0x184400088c9000a 0x1409280530bd6 0xe029800103c6 0xc02981e30019) (w 0xd0c4ef40038036 0x43402280590382 0x22242b780328017 0x36031888f104a))))) (q (q (q (q (w 0x7041358df90dc5 0x123400783430106 0x3ab4006828b012a 0x22a43aa8c6e801b) (w 0x241c0b28048801f 0x3ab40078713166a 0x30cc44188a9105a 0x34451800100c6)) (q (w 0x1402980010006 0x3e45782fa801b 0x2a3434886011c9d 0x22bc3aa87af001e) (w 0xa1414088c31072 0x4600080631116 0x264c340801f05b5 0x2a345d0800f0e92))) (q (q (w 0xb8c0b18161072a 0x22bc00887131202 0xa1446188a51072 0x4600080631116) (w 0x1d54480802102c5 0x1fdc1a580eb1742 0x1640ed8777007a 0xa1400883430106)) (q (w 0x20e445780010502 0x18c44588c3114a 0x2a341a687f68023 0x743858d6d03e6) (w 0x4400c8755001e 0x20e445780011d5a 0x18c44588c3114a 0xc002800d0872)))) (q (q (q (w 0xa2006c0530002 0x2482007c90111d6 0x299c01a826b023e 0x1e1413f82ad0486) (w 0x10ac2e48c9f0662 0x1fc27e81c1064a 0x78c002853b182e 0x3400180531192)) (q (w 0x18c607400d8002 0x30b2008c0050006 0x18c1bc800f0f3e 0x4e22680010dca) (w 0x81415b8331000d 0x3c136811f04fe 0x70429d896302c2 0x5a003c1e3182e))) (q (q (w 0x1c04080870012 0x14c00080130a76 0xedc49c86bd06f2 0x14001800d0dca) (w 0x26c3e640058022 0x14d402c8241104e 0x7a440d888b0c36 0xcf403180010ece)) (q (w 0xc7407f89c2800f 0x45fb800b0382 0x1c000828b0013 0x164096400b83c6) (w 0x206c004861b05ee 0x18c000800b03d2 0x11340f18007067a 0xc0068053000a)))))))) (q (w 0x402001c00d0ece 0x1d9c001800100a6 0x3c80f7001a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h31 h45 h48 h79 h95 h97 h107 h108 h109 h115 h119 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2257 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3943,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1012 82),(R u34 Z1724 34),Z2972⟩,⟨⟨Z300,Z4065,Z300,Z300⟩,Z1184,(R Z2008 u119 119),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u15 Z513 15),(R u82 Z1316 82),(R u48 (R Z2459 u47 47) 48),Z3596⟩,⟨(R u48 Z793 48),(R Z1496 u95 95),Z2783,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3985,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1059,(R u34 Z1815 34),(R u63 Z3125 63)⟩,⟨⟨Z336,Z4107,Z336,Z336⟩,Z1215,Z2041,Z3375⟩,⟨(R u15 Z621 15),Z1351,(R u98 (R u82 Z2587 82) 98),Z3644⟩,⟨(R u82 (R u65 Z866 65) 82),Z1527,(R u63 Z2821 63),Z3866⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4015,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1095 18),(R u34 Z1906 34),(R Z3175 u109 109)⟩,⟨⟨Z393,Z4162,Z393,Z393⟩,Z1234,(R u108 (R u107 Z2200 107) 108),Z3488⟩,⟨Z681,(R (R Z1393 u95 95) u123 123),(R u124 Z2691 124),Z3738⟩,⟨Z917,Z1547,(R (R Z2906 u119 119) u128 128),Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4038,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1139,Z1958,(R Z3227 u128 128)⟩,⟨(R u65 Z434 65),Z1274,(R u48 (R u45 Z2330 45) 48),Z3540⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1447,(R Z2747 u119 119),Z3794⟩,⟨(R u18 Z971 18),Z1649,Z2938,(R Z3920 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106),(R u124 Z2995 124)⟩,⟨⟨(R u15 Z309 15),Z4074,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1190,(R u48 Z2013 48),Z3321⟩,⟨(R u15 Z529 15),(R u82 Z1325 82),(R Z2511 u51 51),Z3613⟩,⟨(R u48 Z797 48),Z1501,Z2793,Z3835⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3989,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1069,(R u45 Z1866 45),(R u63 Z3135 63)⟩,⟨⟨(R Z348 u79 79),Z4113,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1222,(R (R Z2062 u100 100) u112 112),Z3399⟩,⟨(R u45 (R u15 Z631 15) 45),(R Z1363 u31 31),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3670⟩,⟨(R u18 Z896 18),Z1532,Z2862,Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4019,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),(R u34 Z1924 34),Z3199⟩,⟨Z401,Z1247,(R u107 Z2207 107),Z3495⟩,⟨Z707,Z1400,Z2710,Z3758⟩,⟨(R Z941 u51 51),Z1551,(R (R Z2910 u119 119) u128 128),Z3901⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4046,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1153 u31 31),Z1971,(R u63 Z3234 63)⟩,⟨(R u65 Z443 65),Z1283,(R u45 Z2339 45),Z3553⟩,⟨(R u15 Z778 15),(R Z1469 u31 31),Z2751,Z3803⟩,⟨(R u18 Z983 18),(R (R Z1657 u95 95) u128 128),Z2947,(R Z3924 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1044,(R u115 (R u107 Z1789 107) 115),(R u63 Z3031 63)⟩,⟨⟨(R u15 Z317 15),Z4079,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1200,Z2021,Z3328⟩,⟨(R (R Z559 u76 76) u79 79),(R u82 Z1334 82),Z2541,Z3618⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),Z1507,Z2801,Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,Z1881,(R u63 Z3139 63)⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,Z1226,(R u45 Z2083 45),Z3452⟩,⟨Z650,Z1369,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3686⟩,⟨(R u82 Z903 82),Z1536,Z2880,Z3880⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4027,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1120 82),(R u98 Z1938 98),Z3210⟩,⟨Z405,Z1259,(R u45 Z2285 45),Z3505⟩,⟨Z718,Z1421,Z2722,Z3762⟩,⟨(R u115 Z952 115),Z1620,Z2916,Z3906⟩⟩,⟨⟨⟨Z277,Z4051,Z277,Z277⟩,Z1158,(R Z1982 u47 47),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨(R u65 Z452 65),Z1288,Z2375,Z3575⟩,⟨(R u15 Z782 15),Z1478,Z2757,Z3813⟩,⟨(R u82 Z998 82),(R u34 (R u1 Z1668 1) 34),Z2958,(R Z3932 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3981,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1052,(R u34 Z1800 34),(R u124 (R u108 Z3113 108) 124)⟩,⟨⟨Z329,Z4095,Z329,Z329⟩,Z1211,(R u48 Z2029 48),Z3339⟩,⟨(R Z588 u44 44),Z1344,(R u34 (R u18 Z2561 18) 34),Z3633⟩,⟨(R u18 (R u1 Z840 1) 18),Z1515,(R u63 Z2808 63),Z3854⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4009,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1083 18),(R (R Z1900 u97 97) u109 109),(R u127 Z3154 127)⟩,⟨⟨Z381,Z4152,Z381,Z381⟩,Z1230,(R u34 Z2125 34),Z3463⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1389 u95 95) u123 123),(R (R Z2671 u51 51) u60 60),Z3697⟩,⟨(R u82 Z910 82),Z1541,Z2885,Z3884⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4033,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1130,(R u98 Z1948 98),Z3223⟩,⟨(R u1 Z420 1),Z1267,(R (R u45 Z2299 45) u47 47),Z3524⟩,⟨Z723,(R u124 Z1429 124),Z2733,Z3767⟩,⟨(R u115 Z962 115),(R Z1631 u31 31),Z2928,Z3914⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,(R (R Z1179 u95 95) u119 119),Z1991,(R u63 (R u48 Z3267 48) 63)⟩,⟨Z491,(R u18 Z1299 18),(R u127 (R u107 Z2425 107) 127),Z3589⟩,⟨(R u48 (R u15 Z786 15) 48),Z1491,Z2778,Z3825⟩,⟨(R u82 Z1008 82),(R u34 Z1716 34),(R Z2962 u123 123),(R Z3937 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3944,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1021,(R u34 Z1726 34),(R Z2989 u60 60)⟩,⟨⟨(R u15 Z302 15),Z4067,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1186,(R Z2009 u119 119),Z3317⟩,⟨(R u15 Z517 15),(R u82 Z1319 82),(R u48 (R (R Z2460 u44 44) u47 47) 48),Z3598⟩,⟨Z794,(R Z1497 u95 95),Z2787,Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1063,(R Z1824 u44 44),(R u63 Z3126 63)⟩,⟨⟨Z342,Z4109,Z342,Z342⟩,Z1216,Z2047,Z3380⟩,⟨(R u45 (R u15 Z622 15) 45),Z1356,(R u115 Z2624 115),Z3651⟩,⟨(R u18 Z890 18),Z1528,(R u63 Z2826 63),Z3868⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4016,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1103 82),(R u34 Z1911 34),Z3177⟩,⟨⟨Z394,Z4164,Z394,Z394⟩,Z1235,(R u108 (R u107 Z2201 107) 108),Z3489⟩,⟨Z694,Z1394,Z2700,Z3739⟩,⟨Z922,Z1548,(R (R Z2907 u119 119) u128 128),Z3898⟩⟩,⟨⟨⟨Z244,Z4042,Z244,Z244⟩,Z1142,Z1961,(R Z3229 u128 128)⟩,⟨(R u65 Z437 65),Z1277,(R u48 (R u45 Z2331 45) 48),Z3542⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1453,(R Z2748 u119 119),Z3799⟩,⟨(R u18 Z972 18),(R (R Z1654 u95 95) u128 128),Z2943,(R Z3921 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,Z1746,Z2998⟩,⟨⟨Z310,Z4075,Z310,Z310⟩,Z1191,(R u48 Z2016 48),Z3323⟩,⟨(R Z536 u43 43),(R u82 Z1328 82),(R Z2512 u51 51),Z3614⟩,⟨Z817,Z1502,Z2794,Z3837⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1070,(R u45 Z1867 45),(R u63 (R u45 Z3136 45) 63)⟩,⟨⟨(R Z350 u79 79),Z4143,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1223,(R (R Z2063 u100 100) u112 112),Z3417⟩,⟨(R u15 Z632 15),(R Z1364 u31 31),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3680⟩,⟨(R u18 Z898 18),Z1533,Z2863,Z3877⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4020,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),(R u98 Z1932 98),Z3200⟩,⟨Z402,Z1248,(R u107 Z2214 107),Z3496⟩,⟨Z712,Z1406,Z2713,Z3759⟩,⟨Z948,Z1552,Z2912,Z3902⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4047,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1154 u31 31),Z1974,(R u63 Z3237 63)⟩,⟨(R u65 Z446 65),Z1285,(R u48 Z2341 48),Z3560⟩,⟨(R u15 Z779 15),(R Z1470 u31 31),(R Z2752 u119 119),Z3806⟩,⟨(R u18 Z985 18),(R Z1658 u128 128),Z2955,(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3957,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1046,(R u107 Z1790 107),(R (R (R Z3042 u43 43) u51 51) u60 60)⟩,⟨⟨(R u15 Z318 15),Z4087,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1202,(R u48 Z2025 48),Z3333⟩,⟨Z568,Z1337,(R u34 (R u18 Z2551 18) 34),Z3619⟩,⟨(R u18 (R u1 Z833 1) 18),Z1510,Z2802,Z3849⟩⟩,⟨⟨⟨Z146,Z4003,Z146,Z146⟩,(R u18 Z1077 18),Z1882,(R u63 (R u45 Z3140 45) 63)⟩,⟨⟨Z377,Z4147,Z377,Z377⟩,Z1227,(R Z2088 u43 43),Z3458⟩,⟨Z652,Z1370,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3688⟩,⟨(R u82 Z906 82),Z1538,Z2881,Z3881⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4029,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1121 82),(R u98 Z1942 98),Z3211⟩,⟨Z406,Z1262,(R u45 Z2294 45),Z3517⟩,⟨Z720,(R u124 Z1424 124),Z2724,Z3763⟩,⟨(R u115 Z953 115),(R Z1628 u31 31),Z2920,Z3910⟩⟩,⟨⟨⟨Z282,Z4053,Z282,Z282⟩,Z1161,(R Z1983 u47 47),(R u127 Z3255 127)⟩,⟨Z455,(R u18 Z1290 18),(R (R (R Z2376 u106 106) u109 109) u112 112),Z3578⟩,⟨(R u15 Z783 15),Z1479,Z2762,Z3817⟩,⟨(R u82 Z999 82),(R u34 (R u1 Z1669 1) 34),(R Z2959 u123 123),(R Z3933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3982,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1053,(R u34 Z1802 34),(R u124 (R u108 Z3117 108) 124)⟩,⟨⟨Z330,Z4097,Z330,Z330⟩,Z1212,(R u48 Z2031 48),Z3341⟩,⟨(R Z590 u44 44),Z1345,(R u98 (R u82 Z2577 82) 98),Z3635⟩,⟨(R u82 (R u65 Z859 65) 82),Z1516,(R u63 Z2814 63),Z3856⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z4010,(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,(R u18 Z1087 18),(R (R Z1903 u97 97) u109 109),(R u127 Z3161 127)⟩,⟨⟨Z387,Z4158,Z387,Z387⟩,Z1231,(R u34 Z2134 34),Z3464⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1390 u95 95) u123 123),(R u124 (R u115 Z2678 115) 124),Z3703⟩,⟨(R u82 Z912 82),Z1542,Z2898,Z3885⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1132,(R u98 Z1949 98),(R Z3224 u128 128)⟩,⟨(R u1 Z421 1),Z1268,(R (R u45 Z2300 45) u47 47),Z3525⟩,⟨(R u15 Z726 15),(R u124 Z1433 124),Z2736,Z3773⟩,⟨(R u115 Z963 115),Z1643,Z2932,Z3915⟩⟩,⟨⟨⟨Z293,Z4061,Z293,Z293⟩,(R (R Z1180 u95 95) u119 119),Z2002,(R u63 Z3268 63)⟩,⟨(R (R (R Z507 u66 66) u76 76) u106 106),(R u18 Z1303 18),(R u48 (R (R Z2456 u44 44) u47 47) 48),Z3591⟩,⟨(R u48 (R u15 Z787 15) 48),Z1493,Z2779,Z3826⟩,⟨(R u82 Z1009 82),(R u34 Z1719 34),(R Z2964 u123 123),(R Z3939 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3945,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,(R u34 (R Z1729 u2 2) 34),(R Z2991 u60 60)⟩,⟨⟨(R u15 Z305 15),Z4071,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1187,(R Z2010 u119 119),Z3318⟩,⟨(R u15 Z518 15),(R u82 Z1322 82),(R u48 (R Z2461 u44 44) 48),Z3601⟩,⟨(R u48 Z795 48),(R Z1499 u95 95),Z2788,Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3987,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1064,Z1852,(R u63 (R u45 Z3127 45) 63)⟩,⟨⟨Z345,Z4110,Z345,Z345⟩,Z1217,Z2053,Z3385⟩,⟨(R u45 Z628 45),Z1361,(R u115 Z2630 115),Z3654⟩,⟨(R u18 Z891 18),Z1529,(R Z2829 u51 51),Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4017,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),(R u34 Z1912 34),Z3197⟩,⟨⟨Z399,Z4166,Z399,Z399⟩,Z1236,(R u108 (R u107 Z2203 107) 108),Z3491⟩,⟨Z695,Z1395,Z2703,Z3741⟩,⟨Z934,Z1549,(R Z2908 u119 119),Z3899⟩⟩,⟨⟨⟨Z247,Z4043,Z247,Z247⟩,Z1145,Z1962,(R u63 Z3232 63)⟩,⟨(R u65 Z440 65),Z1280,(R u48 (R u45 Z2332 45) 48),Z3543⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1455,(R Z2749 u119 119),Z3800⟩,⟨(R u18 Z974 18),(R (R Z1655 u95 95) u128 128),Z2945,(R Z3922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3953,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1038,Z1753,(R u124 Z3004 124)⟩,⟨⟨(R u15 Z314 15),Z4076,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1192,(R u48 Z2019 48),Z3325⟩,⟨(R u107 Z554 107),(R u82 Z1329 82),(R u115 Z2525 115),Z3615⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1503,Z2795,Z3839⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3993,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1072,(R u45 Z1872 45),(R u63 Z3137 63)⟩,⟨⟨(R Z351 u79 79),Z4144,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1224,Z2064,Z3427⟩,⟨(R u45 (R u15 Z633 15) 45),(R Z1366 u31 31),(R (R u115 Z2643 115) u119 119),Z3682⟩,⟨(R u18 (R Z900 u2 2) 18),Z1534,Z2869,Z3878⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4022,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),(R u98 Z1936 98),Z3201⟩,⟨Z403,Z1251,(R (R u107 Z2222 107) u123 123),Z3498⟩,⟨Z713,Z1411,Z2716,Z3760⟩,⟨(R u115 Z950 115),Z1606,Z2914,Z3903⟩⟩,⟨⟨⟨Z275,Z4049,Z275,Z275⟩,(R Z1155 u31 31),(R Z1979 u47 47),(R u63 Z3238 63)⟩,⟨(R u65 Z449 65),Z1286,(R u48 Z2343 48),Z3561⟩,⟨(R u15 Z780 15),(R Z1471 u31 31),Z2753,Z3808⟩,⟨(R u18 Z986 18),(R u34 (R u1 Z1663 1) 34),Z2956,(R Z3926 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3958,Z88,Z88⟩,Z1048,(R u115 Z1791 115),(R u124 (R u108 Z3111 108) 124)⟩,⟨⟨(R u15 Z320 15),Z4088,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1205,(R u48 Z2026 48),Z3335⟩,⟨Z573,Z1341,(R u34 (R u18 Z2557 18) 34),Z3620⟩,⟨(R u18 (R u1 Z836 1) 18),Z1513,Z2804,Z3850⟩⟩,⟨⟨⟨Z150,Z4007,Z150,Z150⟩,(R u18 Z1081 18),Z1894,(R u127 Z3151 127)⟩,⟨⟨Z378,Z4148,Z378,Z378⟩,Z1228,(R u107 Z2106 107),Z3460⟩,⟨(R (R Z666 u79 79) u109 109),Z1375,Z2647,Z3690⟩,⟨(R u82 Z907 82),Z1539,Z2883,Z3882⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1126,(R u98 Z1943 98),Z3212⟩,⟨(R u1 Z411 1),Z1264,(R u45 Z2296 45),Z3519⟩,⟨Z721,Z1425,Z2726,Z3764⟩,⟨Z960,(R Z1629 u31 31),Z2922,Z3911⟩⟩,⟨⟨⟨Z283,Z4057,Z283,Z283⟩,Z1167,(R Z1984 u47 47),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z459,(R u18 Z1293 18),(R (R (R Z2377 u106 106) u109 109) u112 112),Z3579⟩,⟨(R u48 (R u15 Z784 15) 48),Z1482,Z2768,Z3818⟩,⟨(R u82 Z1000 82),(R u34 Z1714 34),(R Z2960 u123 123),(R Z3935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1057,(R u34 Z1803 34),(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨Z332,Z4101,Z332,Z332⟩,Z1213,Z2034,Z3351⟩,⟨(R Z591 u44 44),Z1349,(R u98 (R u82 Z2583 82) 98),Z3639⟩,⟨(R u82 (R u65 Z862 65) 82),Z1525,(R u63 Z2815 63),Z3857⟩⟩,⟨⟨⟨Z194,Z4011,Z194,Z194⟩,(R u18 Z1089 18),(R (R Z1904 u97 97) u109 109),(R u127 Z3163 127)⟩,⟨⟨Z388,Z4159,Z388,Z388⟩,Z1232,(R u108 (R u107 Z2197 107) 108),Z3465⟩,⟨Z671,(R Z1391 u123 123),(R u115 Z2680 115),Z3733⟩,⟨(R u82 Z914 82),Z1545,Z2901,Z3886⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4035,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1133,(R u98 Z1950 98),(R Z3225 u128 128)⟩,⟨(R u1 Z423 1),Z1271,(R (R u45 Z2302 45) u47 47),Z3536⟩,⟨(R u15 Z735 15),(R u124 Z1438 124),Z2743,Z3774⟩,⟨Z964,Z1644,Z2933,Z3917⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4062,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1181 u95 95) u119 119),(R Z2005 u119 119),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R u18 Z1305 18),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3593⟩,⟨Z789,(R Z1494 u95 95),Z2781,Z3827⟩,⟨(R u82 Z1010 82),(R u34 Z1720 34),Z2965,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3946,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1025,(R u98 Z1740 98),(R u124 Z2992 124)⟩,⟨⟨(R u15 Z308 15),Z4072,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1189,Z2011,Z3319⟩,⟨(R u15 Z524 15),(R u82 Z1323 82),Z2488,Z3602⟩,⟨(R u48 Z796 48),Z1500,Z2789,Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3988,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1065,(R u45 Z1854 45),(R u63 Z3128 63)⟩,⟨⟨(R Z347 u79 79),Z4111,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1218,(R (R Z2059 u100 100) u112 112),Z3397⟩,⟨(R u15 Z630 15),(R Z1362 u31 31),(R u115 Z2636 115),Z3668⟩,⟨(R u18 Z893 18),Z1530,Z2859,Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4018,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),(R u34 Z1922 34),Z3198⟩,⟨Z400,Z1239,(R u108 (R u107 Z2205 107) 108),Z3493⟩,⟨Z701,Z1399,Z2704,Z3756⟩,⟨(R Z940 u51 51),Z1550,(R (R Z2909 u119 119) u128 128),Z3900⟩⟩,⟨⟨⟨Z262,Z4045,Z262,Z262⟩,(R Z1151 u31 31),Z1968,(R u63 Z3233 63)⟩,⟨(R u65 Z441 65),Z1282,(R u48 (R u45 Z2333 45) 48),Z3546⟩,⟨Z777,Z1457,(R Z2750 u119 119),Z3801⟩,⟨(R u18 Z981 18),(R (R Z1656 u95 95) u128 128),Z2946,(R Z3923 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3954,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1039,(R (R Z1770 u43 43) u51 51),(R Z3016 u106 106)⟩,⟨⟨(R u15 Z315 15),Z4078,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1197,(R u48 Z2020 48),Z3327⟩,⟨(R u107 Z558 107),(R u82 Z1332 82),(R Z2539 u97 97),Z3617⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1504,Z2799,Z3840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1074,Z1875,(R u63 (R u45 Z3138 45) 63)⟩,⟨⟨(R Z352 u79 79),Z4145,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1225,(R u45 Z2070 45),Z3439⟩,⟨(R u45 (R u15 Z634 15) 45),(R Z1367 u31 31),(R (R u115 Z2644 115) u123 123),Z3684⟩,⟨(R u82 Z902 82),Z1535,Z2875,Z3879⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4026,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1115 82),(R u98 Z1937 98),Z3208⟩,⟨Z404,Z1254,(R u45 Z2284 45),Z3500⟩,⟨Z717,(R Z1418 u60 60),Z2721,Z3761⟩,⟨Z951,Z1617,Z2915,Z3904⟩⟩,⟨⟨⟨Z276,Z4050,Z276,Z276⟩,Z1156,(R Z1980 u47 47),(R u63 Z3241 63)⟩,⟨(R u65 Z450 65),Z1287,(R u48 Z2345 48),Z3572⟩,⟨(R u48 (R u15 Z781 15) 48),(R Z1473 u31 31),Z2755,Z3809⟩,⟨(R u82 Z997 82),(R u34 (R u1 Z1666 1) 34),Z2957,(R Z3928 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3960,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1051,(R u115 (R u107 Z1792 107) 115),(R u124 Z3112 124)⟩,⟨⟨Z323,Z4093,Z323,Z323⟩,Z1210,(R u48 Z2028 48),Z3337⟩,⟨(R Z587 u44 44),Z1343,(R u34 (R u18 Z2560 18) 34),Z3632⟩,⟨(R u18 (R u1 Z838 1) 18),Z1514,Z2805,Z3852⟩⟩,⟨⟨⟨Z159,Z4008,Z159,Z159⟩,(R u18 Z1082 18),(R (R Z1899 u97 97) u109 109),(R u127 Z3152 127)⟩,⟨⟨Z379,Z4151,Z379,Z379⟩,Z1229,(R (R (R Z2115 u97 97) u106 106) u109 109),Z3462⟩,⟨(R (R Z667 u79 79) u109 109),Z1381,Z2666,Z3691⟩,⟨(R u82 Z909 82),Z1540,Z2884,Z3883⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4031,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,(R u98 Z1944 98),Z3221⟩,⟨(R u1 Z417 1),Z1265,(R (R u45 Z2297 45) u47 47),Z3521⟩,⟨Z722,(R u124 Z1427 124),Z2731,Z3765⟩,⟨(R u115 Z961 115),(R Z1630 u31 31),Z2926,Z3913⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),Z1988,(R u63 Z3266 63)⟩,⟨(R Z484 u2 2),(R u18 Z1297 18),(R (R (R Z2378 u106 106) u109 109) u112 112),Z3582⟩,⟨(R u15 Z785 15),Z1490,Z2776,Z3823⟩,⟨(R u82 Z1007 82),(R u34 Z1715 34),(R Z2961 u123 123),(R Z3936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3984,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,(R u34 Z1811 34),Z3124⟩,⟨⟨Z333,Z4106,Z333,Z333⟩,Z1214,Z2040,Z3373⟩,⟨Z618,Z1350,(R u98 (R u82 Z2586 82) 98),Z3641⟩,⟨(R u82 (R u65 Z864 65) 82),Z1526,(R u63 Z2820 63),Z3861⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4012,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1094 18),Z1905,(R u127 Z3165 127)⟩,⟨⟨Z389,Z4161,Z389,Z389⟩,Z1233,(R u108 (R u107 Z2198 107) 108),Z3467⟩,⟨Z677,(R (R Z1392 u95 95) u123 123),(R u124 (R u115 Z2682 115) 124),Z3735⟩,⟨(R u82 (R Z916 u66 66) 82),Z1546,Z2904,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4036,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1135,Z1955,(R Z3226 u128 128)⟩,⟨(R u1 Z424 1),Z1273,Z2329,Z3538⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R Z1441 u76 76),Z2744,Z3793⟩,⟨Z970,Z1646,Z2934,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4064,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1182,(R Z2007 u119 119),(R u63 Z3273 63)⟩,⟨Z512,(R u18 Z1306 18),(R u48 (R (R Z2458 u44 44) u47 47) 48),Z3595⟩,⟨(R u48 Z790 48),(R Z1495 u95 95),Z2782,Z3829⟩,⟨(R u82 Z1011 82),(R u34 Z1721 34),Z2971,Z3942⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
