import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2577759 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15436914790) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225878454323) (lf 52232775721031) (lf 3473719)) (node (lf 113811198697607) (lf 136901614297257) (lf 14832853149) (lf 3391859)) (node (lf 84628054252200188107210772) (lf 98531217821732469624815622) (lf 136904835670185) (lf 10469269532)) (node (lf 319523) (lf 12322848423038629232654) (lf 136904768684216) (lf 1876142))) (node (node (lf 4764917767) (lf 8929043885775664726162) (lf 972895731106496662) (lf 3227973)) (node (lf 3422740499) (lf 12550824107) (lf 14765719760) (lf 3391869)) (node (lf 50031738724379) (lf 7047094345) (lf 1941613) (lf 286750)) (node (lf 1876141) (lf 14027448521) (lf 3162371) (lf 136351656640566))) (node (node (lf 900812294652502150) (lf 16443220149) (lf 136903762043081) (lf 3539287)) (node (lf 99516339626131) (lf 103915929829532) (lf 827491) (lf 1425552)) (node (lf 981870491076804746) (lf 50033081278475) (lf 1666395641519685682) (lf 1425443)) (node (lf 8486285992611741450374) (lf 120410953392339) (lf 3211543) (lf 14631329882))) (node (node (lf 7453250302387237781643) (lf 101167352135830) (lf 12765570287955624935450) (lf 3457383)) (node (lf 47832447049751) (lf 1646787) (lf 128108608643239) (lf 10939990040)) (node (lf 52228882915351) (lf 7315529805) (lf 134706483601589) (lf 15435874339)) (node (lf 129205167055019) (lf 6241853525) (lf 3227941) (lf 133054732320846)))) (node (node (node (node (lf 1597575) (lf 16242221170) (lf 1597575) (lf 1597575)) (lf 63225878437907) (lf 47834326425623) (lf 3391803)) (node (lf 88520417992845) (lf 833265998702641304) (lf 14832738461) (lf 3539315)) (node (lf 119307280490633) (lf 118210990497927) (lf 59930565173323) (lf 102265050841116)) (node (lf 1368227) (lf 113813078204559) (lf 1990843) (lf 16644423800))) (node (node (lf 13355786375) (lf 4094074931) (lf 1777753) (lf 3342667)) (node (lf 5570453523) (lf 4094124085) (lf 14497218720) (lf 3539325)) (node (lf 50029859659787) (lf 15638012103) (lf 130307430383788) (lf 12482723870)) (node (lf 56628540137479) (lf 941365585509941392) (lf 3260675) (lf 117660227125306))) (node (node (lf 5033287691) (lf 31339772796967) (lf 136903762026649) (lf 3490139)) (node (lf 954862087519273109) (lf 466977) (lf 1876195) (lf 13825605710)) (node (lf 1286173) (lf 120410416455883) (lf 16309182643) (lf 12482723875)) (node (lf 15637749927) (lf 133605361377491) (lf 3277083) (lf 15436636262))) (node (node (lf 918828891648401546) (lf 1515577) (lf 14832853195) (lf 3391851)) (node (lf 118207768879251) (lf 1745097) (lf 127558852821158) (lf 10201096216)) (node (lf 10551960966121102950414) (lf 14832771277) (lf 2039929) (lf 16241279011)) (node (lf 12684992683) (lf 14564368595) (lf 3162407) (lf 15369683030)))) (node (node (node (node (lf 1335443) (lf 133056342933606) (lf 1335443) (lf 1335443)) (lf 102816619602099) (lf 12617969311018801217558) (lf 3350935)) (node (lf 7674566190327676371080) (lf 33539064487963) (lf 6376087583) (lf 3408249)) (node (lf 6789122479188201341064) (lf 7896134315035445444742) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 160535408967714) (lf 114363102445710) (lf 133056612221114) (lf 113261912113206))) (node (node (lf 11208417415) (lf 7852204085) (lf 66526426882073) (lf 3244369)) (node (lf 12013723795) (lf 4094124061) (lf 106993846205060452603936802) (lf 3441023)) (node (lf 85232590957988797898440714) (lf 14027399305) (lf 202317388120144) (lf 14362001438)) (node (lf 96218610196615) (lf 63228026200147) (lf 3350935) (lf 126456320278586))) (node (node (lf 9597722763) (lf 1396146674501828630) (lf 9150562459341049888920) (lf 3318163)) (node (lf 30238650343447) (lf 680003) (lf 1892455) (lf 1876112)) (node (lf 6936696433977169445004) (lf 120410416439435) (lf 66528306159669) (lf 13825064995)) (node (lf 58827831861259) (lf 8043744303020015894674) (lf 3359007) (lf 16241942642))) (node (node (lf 43432789794823) (lf 8120639543) (lf 1810525) (lf 3285391)) (node (lf 118209782145171) (lf 1876181) (lf 1908841) (lf 119856968712216)) (node (lf 2214846493) (lf 8707854109071898132620) (lf 1693419988130136120) (lf 12215238710)) (node (lf 96218744414351) (lf 14832836821) (lf 3244331) (lf 136353804124246)))) (node (node (node (node (lf 1543626759) (lf 136355683172466) (lf 1543626759) (lf 1543626759)) (lf 102816619585683) (lf 119311441748119) (lf 3506497)) (node (lf 936836693155217544) (lf 1414163272303001626) (lf 14832836817) (lf 3539321)) (node (lf 7969822190145161576584) (lf 5436416071) (lf 15772442795) (lf 126454307012636)) (node (lf 1417385) (lf 5436465225) (lf 208914994659388) (lf 15369420854))) (node (node (lf 92918464454791) (lf 12685090997) (lf 119311441764505) (lf 3359063)) (node (lf 14161436819) (lf 4094074909) (lf 8634112179769926238370) (lf 10201727000)) (node (lf 120407060603019) (lf 1663051) (lf 64329148424243) (lf 15435874334)) (node (lf 100617059360903) (lf 63228026183699) (lf 3514795) (lf 13826023502))) (node (node (lf 13624270987) (lf 101717107957911) (lf 51133398212635) (lf 3342691)) (node (lf 47830836371475) (lf 1728707) (lf 1612345848116297766) (lf 16644178040)) (node (lf 18144022454295) (lf 1679437) (lf 8121131061) (lf 14630469667)) (node (lf 96218878664843) (lf 1744981) (lf 3490079) (lf 119860592590926))) (node (node (lf 96216999387271) (lf 8120639513) (lf 6241820701) (lf 3457393)) (node (lf 963870386017198226) (lf 56630687899719) (lf 8121032777) (lf 128653061865496)) (node (lf 10805813401) (lf 43435743043599) (lf 136905574121688) (lf 13825851470)) (node (lf 11745411214) (lf 1761367) (lf 3309875) (lf 128657491050586))))) (node (node (node (node (node (lf 1138823) (lf 15704342629) (lf 1138823) (lf 1138823)) (lf 32439284424723) (lf 52232775720983) (lf 3522871)) (node (lf 783705509597364358) (lf 136901614297241) (lf 121510733455517) (lf 3424627)) (node (lf 84628054252200188107210760) (lf 118211393167559) (lf 1049465172316979368) (lf 10940022812)) (node (lf 352291) (lf 114912858300615) (lf 1121530463204868280) (lf 15436464230))) (node (node (lf 4765048839) (lf 8929061900174174208146) (lf 118761685926038) (lf 3293509)) (node (lf 5570224147) (lf 12550758555) (lf 120960776274080) (lf 3416479)) (node (lf 32437673615379) (lf 7047159881) (lf 893035) (lf 1335326)) (node (lf 1876149) (lf 14027448465) (lf 3187075) (lf 12482797626))) (node (node (lf 1138699) (lf 16443154581) (lf 136903762043033) (lf 3359067)) (node (lf 117108525670547) (lf 499769) (lf 860261) (lf 12214992950)) (node (lf 981886983818403986) (lf 58829174300683) (lf 1666395090623021106) (lf 1425571)) (node (lf 8486322021408760414342) (lf 133605092925651) (lf 3375385) (lf 1876035))) (node (node (lf 86321394720907) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3539303)) (node (lf 47832446984199) (lf 1679555) (lf 128108608413863) (lf 11678187544)) (node (lf 10551681742394114621454) (lf 7315628109) (lf 136905641074869) (lf 15436374118)) (node (lf 129204361715851) (lf 5973385237) (lf 3260709) (lf 136353267253326)))) (node (node (node (node (lf 1204363) (lf 16643981413) (lf 1204363) (lf 1204363)) (lf 92484965266054652776169490) (lf 12617996333166656897094) (lf 3473723)) (node (lf 88520417992841) (lf 1116994424628740264) (lf 995415378645057692) (lf 3342709)) (node (lf 119309428007061) (lf 127008023109831) (lf 59930564976683) (lf 10469531676)) (node (lf 1400995) (lf 114363102478534) (lf 1925339) (lf 102266795671606))) (node (node (lf 10134610055) (lf 3557187605) (lf 66526426882133) (lf 3408207)) (node (lf 10134659219) (lf 4094124061) (lf 120960776274080) (lf 3359103)) (node (lf 50031738740763) (lf 13490512009) (lf 893033) (lf 548894)) (node (lf 1324087979878400006) (lf 1728595) (lf 3285391) (lf 119859250413626))) (node (node (lf 2885902347) (lf 31339772796951) (lf 16711885001) (lf 3539291)) (node (lf 1237015) (lf 175925887434784) (lf 1908965) (lf 14362476630)) (node (lf 85837127663781805736280084) (lf 129206509478091) (lf 1099011914909499570) (lf 12483584058)) (node (lf 12416524425) (lf 120410953375891) (lf 3293467) (lf 15704342595))) (node (node (lf 918828892453707914) (lf 3825655861) (lf 14698569931) (lf 3441003)) (node (lf 100615582834823) (lf 1876169) (lf 1044962122311188646) (lf 13087473688)) (node (lf 10551960965571011592206) (lf 15906513101) (lf 66527500640313) (lf 16241680498)) (node (lf 11611234445) (lf 14832804051) (lf 3211559) (lf 126458199326806)))) (node (node (node (node (lf 1597587) (lf 136354877866086) (lf 1597587) (lf 1597587)) (lf 100617462112403) (lf 12617996333166656798742) (lf 3375425)) (node (lf 936828446616682632) (lf 33539064422427) (lf 6376054863) (lf 3424633)) (node (lf 7969714099905612644488) (lf 8486430125394151096454) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 1384611) (lf 113813011087502) (lf 7852630109) (lf 117659958689846))) (node (node (lf 13355901063) (lf 4094074901) (lf 66526426865689) (lf 3162451)) (node (lf 14161207443) (lf 4094074909) (lf 106994141352965631956762658) (lf 3473791)) (node (lf 102814874558611) (lf 15638143177) (lf 1990771) (lf 14630469662)) (node (lf 127005338443943) (lf 63228026216531) (lf 3416479) (lf 128655343566906))) (node (node (lf 13624254603) (lf 1396146674501730326) (lf 1794139) (lf 3514795)) (node (lf 47830836387863) (lf 811075) (lf 57731273482311) (lf 15436218470)) (node (lf 8117288054694580748428) (lf 129206509461643) (lf 7852679253) (lf 13825761358)) (node (lf 1342104577679573002) (lf 8929188018558074372242) (lf 3408159) (lf 16643981379))) (node (node (lf 1216014781350232070) (lf 66524279136281) (lf 6241869909) (lf 3375473)) (node (lf 118209782145159) (lf 1026937276964864194) (lf 8121032807) (lf 10201374744)) (node (lf 2214846489) (lf 1695823) (lf 1693419987324829752) (lf 12483674170)) (node (lf 11745444006) (lf 16443449557) (lf 3309867) (lf 14630559834)))) (node (node (node (lf 2617368583) (lf 133603213631667) (lf 119311441649815) (lf 3522881)) (node (lf 1204243) (lf 1414163272302936090) (lf 14832836769) (lf 3187075)) (node (lf 1269787) (lf 5973286983) (lf 129207851638955) (lf 128653330300956)) (node (lf 1482921) (lf 1513254010252525640) (lf 208914457788476) (lf 126456051843126))) (node (node (lf 110511187435657) (lf 12416622741) (lf 14564384969) (lf 3408215)) (node (lf 7748434236364146507923) (lf 103916399665309) (lf 8929260084949279064226) (lf 10470162460)) (node (lf 120409073885339) (lf 50033081294923) (lf 63228563054643) (lf 15704342558)) (node (lf 127005875364007) (lf 102157552558725185994768402) (lf 3547567) (lf 14362001475))) (node (node (lf 11476885643) (lf 101717107859607) (lf 50033349713947) (lf 3359079)) (node (lf 47832446984211) (lf 1859779) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 18144022454287) (lf 5436448843) (lf 112434528969722038816768052) (lf 14631067738)) (node (lf 129204361732267) (lf 5973385299) (lf 3522847) (lf 15369617486))) (node (node (lf 113809185431687) (lf 11511308765289750364184) (lf 12839352759550854397980) (lf 3482023)) (node (lf 963870386017198214) (lf 56630687948871) (lf 13282196222757368004680) (lf 133051108442136)) (node (lf 10805813393) (lf 12322848423588720623686) (lf 136905574121656) (lf 14362722390)) (node (lf 96218677297294) (lf 52232775721043) (lf 3359031) (lf 133055537627226))))) (node (node (node (node (node (lf 1204359) (lf 15705350250) (lf 1204359) (lf 1204359)) (lf 63225878470707) (lf 52232641470535) (lf 3211577)) (node (lf 927820697673220230) (lf 136901614280857) (lf 121510733389981) (lf 3473779)) (node (lf 101715631349911) (lf 127007486189767) (lf 1117020815994978472) (lf 11678220316)) (node (lf 417827) (lf 114912858300559) (lf 1990891) (lf 15704899690))) (node (node (lf 9597689991) (lf 1482805) (lf 118761685827734) (lf 3342661)) (node (lf 3422773267) (lf 846779546229620890) (lf 14765719712) (lf 3441021)) (node (lf 50029859659795) (lf 14027399367) (lf 893005) (lf 1425438)) (node (lf 1026919682631073954) (lf 14027432081) (lf 3195139) (lf 13087752250))) (node (node (lf 1812062219) (lf 9002857885867424759956) (lf 16711885013) (lf 3391835)) (node (lf 117108525703317) (lf 4094107681) (lf 893029) (lf 12483428410)) (node (lf 981886983818403978) (lf 58829979607051) (lf 16443662547) (lf 12214255651)) (node (lf 12416524455) (lf 118211795902611) (lf 3522841) (lf 1597541))) (node (node (lf 95118293049483) (lf 101167352037526) (lf 121510733439179) (lf 3342697)) (node (lf 84023517546404981246148614) (lf 1745091) (lf 127008828350631) (lf 100065759117336)) (node (lf 10551960966121102983190) (lf 14027432139) (lf 1103514964915290292) (lf 15704342563)) (node (lf 8633913990596238000266) (lf 7852499029) (lf 3309861) (lf 119861129461846)))) (node (node (node (node (lf 1335435) (lf 16644874360) (lf 1335435) (lf 1335435)) (lf 92487031301390908245950482) (lf 103366625961301253300994070) (lf 3506491)) (node (lf 114909770817679) (lf 1116994424494424216) (lf 6376087639) (lf 3252619)) (node (lf 101715631349897) (lf 118211393151111) (lf 58830516477995) (lf 13087506460)) (node (lf 1466531) (lf 936862535504150670) (lf 1925307) (lf 12214362166))) (node (node (lf 11208351879) (lf 7852171315) (lf 66526426882121) (lf 3457359)) (node (lf 14161191059) (lf 499771) (lf 1859683) (lf 3383707)) (node (lf 85231410240267290920763402) (lf 14564335817) (lf 893009) (lf 1597470)) (node (lf 1324114368157466630) (lf 50033618231379) (lf 3293443) (lf 12483076154))) (node (node (lf 5033385995) (lf 30239992635415) (lf 14564270233) (lf 3244381)) (node (lf 17044108140563) (lf 581699) (lf 1941733) (lf 14630912090)) (node (lf 88521223397517) (lf 113813212455051) (lf 2007157) (lf 1597475)) (node (lf 15637881001) (lf 133605092909203) (lf 3375389) (lf 15705071722))) (node (node (lf 1171471) (lf 66524279136309) (lf 14698504347) (lf 3457387)) (node (lf 118207768879239) (lf 1745101) (lf 127558852591782) (lf 113259898847256)) (node (lf 1318945) (lf 15906611405) (lf 1693419988130267224) (lf 16643981347)) (node (lf 15906218155) (lf 16443416787) (lf 3309863) (lf 128657222615126)))) (node (node (node (node (lf 873787397950750854) (lf 133056611369066) (lf 873787397950750854) (lf 873787397950750854)) (lf 133602945179827) (lf 12617996332616565440534) (lf 3408193)) (node (lf 936836693155233932) (lf 32439015923739) (lf 6376054815) (lf 3449251)) (node (lf 7969822190145161576596) (lf 8486466154191170060422) (lf 1630361895557480490) (lf 10469810204)) (node (lf 1417379) (lf 1712209) (lf 208914994790492) (lf 119858981978166))) (node (node (lf 13356032135) (lf 12416622771) (lf 66526426767385) (lf 3277139)) (node (lf 12013756563) (lf 499765) (lf 106994141370980030466244642) (lf 3506559)) (node (lf 120407060603027) (lf 15638012041) (lf 64329148555347) (lf 827422)) (node (lf 100616656707719) (lf 50033618214931) (lf 3449251) (lf 133053390143546))) (node (node (lf 10403045515) (lf 1396146124410372118) (lf 52233044189267) (lf 3162467)) (node (lf 47832447000599) (lf 1630403) (lf 57731273252903) (lf 15704653930)) (node (lf 8117414157133615939732) (lf 8634004080183119200394) (lf 7852679221) (lf 14362001443)) (node (lf 1342130965958639626) (lf 8929206032956583854226) (lf 3440927) (lf 16644595832))) (node (node (lf 96216999387275) (lf 3825639449) (lf 6241869901) (lf 3408241)) (node (lf 819738705199775878) (lf 1630279) (lf 7047274569) (lf 15369175064)) (node (lf 2214830105) (lf 44535523106831) (lf 136905641238745) (lf 1425475)) (node (lf 96218677297294) (lf 16443482325) (lf 3162419) (lf 15369715802)))) (node (node (node (lf 4764852231) (lf 133602945163411) (lf 118211661586583) (lf 3547567)) (node (lf 1812111379) (lf 1414162721943142426) (lf 14832771233) (lf 3219847)) (node (lf 32437673631771) (lf 7047028807) (lf 15772246187) (lf 133051376877596)) (node (lf 1876137) (lf 14027448525) (lf 1711431637323710524) (lf 128655075131446))) (node (node (lf 756688309946753158) (lf 16443187381) (lf 16711885015) (lf 3424599)) (node (lf 86321931657363) (lf 103916399599773) (lf 8929278099347788546210) (lf 1179678)) (node (lf 120409073868947) (lf 58829174317131) (lf 1666395641519816786) (lf 16241279006)) (node (lf 127005338427527) (lf 102158438002440724053245970) (lf 3383707) (lf 14362894422))) (node (node (lf 13624369291) (lf 100617327796375) (lf 12765570287955625001034) (lf 3408231)) (node (lf 30238650327047) (lf 630857) (lf 1612345298024710182) (lf 10200793112)) (node (lf 18144022421519) (lf 6241755211) (lf 136905641320661) (lf 1876003)) (node (lf 102815948431499) (lf 6241820755) (lf 3178789) (lf 126457662455886))) (node (node (lf 113811198713999) (lf 101717107974297) (lf 14832853205) (lf 3539313)) (node (lf 963870385950048390) (lf 47834057990151) (lf 136904835915977) (lf 136349643374616)) (node (lf 10805780625) (lf 12322848423588720623630) (lf 136905573990584) (lf 14631157850)) (node (lf 1466419) (lf 48934106587207) (lf 3408183) (lf 136354072559706))))) (node (node (node (node (node (lf 1335431) (lf 16241279077) (lf 1335431) (lf 1335431)) (lf 63225610002451) (lf 52232641470487) (lf 3359035)) (node (lf 927837190347636870) (lf 136901614182553) (lf 14832803997) (lf 3506547)) (node (lf 119307817394327) (lf 127008023060679) (lf 1925227) (lf 100066027552796)) (node (lf 811043) (lf 114912858267791) (lf 1990875) (lf 16241770610))) (node (node (lf 11208302727) (lf 3825639475) (lf 118211594469526) (lf 3342663)) (node (lf 5570256915) (lf 1548349) (lf 14765654176) (lf 3473789)) (node (lf 32437673615371) (lf 14564270279) (lf 130307833233580) (lf 12214255646)) (node (lf 1368103) (lf 14027399313) (lf 3227907) (lf 113262180548666))) (node (node (lf 2885804043) (lf 1499191) (lf 14564368537) (lf 3440987)) (node (lf 954862087519248530) (lf 499745) (lf 958565) (lf 1597584)) (node (lf 981886983751221386) (lf 99739700883462732043010058) (lf 16309313747) (lf 12215148598)) (node (lf 11342766217) (lf 133605361361107) (lf 3244315) (lf 1876163))) (node (node (lf 112710479126669) (lf 100617260679318) (lf 14832853203) (lf 3359083)) (node (lf 100615582834835) (lf 1679561) (lf 127558852821190) (lf 102264782405656)) (node (lf 10551960966121102983182) (lf 14832738507) (lf 1117027413064843444) (lf 15704809578)) (node (lf 8633913991695749628042) (lf 7852433429) (lf 3326245) (lf 14362124374)))) (node (node (node (node (lf 1597579) (lf 128658296356966) (lf 1597579) (lf 1597579)) (lf 92487031319405306755432466) (lf 12617996333166656897046) (lf 3522875)) (node (lf 114908697043081) (lf 1531963) (lf 6376087631) (lf 3375481)) (node (lf 119309428007049) (lf 127008023044231) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 1859747) (lf 114363102478478) (lf 1794235) (lf 13087719478))) (node (node (lf 13355835527) (lf 4094107701) (lf 48934106505241) (lf 3490127)) (node (lf 10403111059) (lf 4094124085) (lf 63229100089443) (lf 3408255)) (node (lf 85232590831888008332066826) (lf 15638077641) (lf 860241) (lf 13825064990)) (node (lf 100617059377319) (lf 63227757764691) (lf 3326211) (lf 15369453626))) (node (node (lf 5033517067) (lf 1396146674501828646) (lf 16711884953) (lf 3342685)) (node (lf 17044108140551) (lf 614467) (lf 2007269) (lf 1179749)) (node (lf 121506572181645) (lf 129207314800843) (lf 8121131123) (lf 1597603)) (node (lf 1400875) (lf 8929206034056162730178) (lf 3522845) (lf 16241279043))) (node (node (lf 43432789794827) (lf 3825655833) (lf 990912328639266970) (lf 3539307)) (node (lf 118209782161559) (lf 1876173) (lf 127008761233574) (lf 117657945423896)) (node (lf 18144022470681) (lf 14832738445) (lf 1693419988130267192) (lf 16644333688)) (node (lf 12684992653) (lf 14295916693) (lf 3162411) (lf 133055269191766)))) (node (node (node (node (lf 1006706695) (lf 136355146301546) (lf 1006706695) (lf 1006706695)) (lf 102816485367955) (lf 119311441748167) (lf 3440961)) (node (lf 936836693155233928) (lf 1414163272303001642) (lf 6375989279) (lf 3473785)) (node (lf 7969822186296669536392) (lf 1646665) (lf 15772442827) (lf 15369207836)) (node (lf 1482915) (lf 5436465229) (lf 208914994790460) (lf 12214640694))) (node (node (lf 84122371432583) (lf 16443154611) (lf 14564384981) (lf 3342675)) (node (lf 14161240211) (lf 499741) (lf 133606435250403) (lf 3539327)) (node (lf 102814874558603) (lf 8560262142083443769480) (lf 64329148555315) (lf 1875998)) (node (lf 127005875314855) (lf 63227757748243) (lf 3482023) (lf 136351925076026))) (node (node (lf 11476787339) (lf 101717107957927) (lf 51133398278219) (lf 3309923)) (node (lf 30238650327059) (lf 1663171) (lf 1612345848116297798) (lf 16241524850)) (node (lf 8117414155484147122316) (lf 8634058123378647646346) (lf 8121131093) (lf 14362632278)) (node (lf 102816082665643) (lf 8929206034056095482002) (lf 3473695) (lf 117661569302606))) (node (node (lf 113809185431691) (lf 8120639541) (lf 6241869853) (lf 3441009)) (node (lf 963853893275631750) (lf 47834058006599) (lf 66527500755017) (lf 126454038577176)) (node (lf 88521223381137) (lf 52232104534087) (lf 136904835801273) (lf 1597614)) (node (lf 11745443982) (lf 16443416725) (lf 3277107) (lf 126458467762266)))) (node (node (node (lf 2617434119) (lf 6863008549520194945170) (lf 118761685926086) (lf 3178821)) (node (lf 3422724115) (lf 12685107371) (lf 14564335777) (lf 3375485)) (node (lf 50029859676187) (lf 5973352521) (lf 1062978719843958954) (lf 136349911810076)) (node (lf 1482925) (lf 114912858316945) (lf 3129438) (lf 133053121708086))) (node (node (lf 900812294115631238) (lf 12685058197) (lf 14564384921) (lf 3490135)) (node (lf 99516071190675) (lf 103916332548268) (lf 1876069) (lf 1335440)) (node (lf 120409073868939) (lf 58829979639883) (lf 1666395641519816754) (lf 16643981342)) (node (lf 6715398561535624495238) (lf 102158438020455122562727954) (lf 3244303) (lf 14630469699))) (node (node (lf 13624500363) (lf 101167352135846) (lf 12765570287955625000986) (lf 3424615)) (node (lf 47830836371463) (lf 11953940565911115726914) (lf 128108608643271) (lf 10200834072)) (node (lf 17044242358287) (lf 6241787981) (lf 136905641320629) (lf 1876131)) (node (lf 102816082649227) (lf 7852433491) (lf 3195173) (lf 128656685744206))) (node (node (lf 113811198697611) (lf 136901614297269) (lf 14832853197) (lf 3359091)) (node (lf 1253401) (lf 56630151012359) (lf 136904835915945) (lf 10469228572)) (node (lf 88521156264080) (lf 12322848423588720590862) (lf 1121530463204868280) (lf 1425509)) (node (lf 32439284441139) (lf 48934106587159) (lf 3424567) (lf 15435874405))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x136240dc3c9083d 0xbca40ec181030e 0xc941c7481f865a 0x1ab432d48218726) (w 0x209635685d09047 0x4ac0b248278c26 0x20ae02b80829053 0x20b603e839f071d)) (q (w 0x1a4a30dc5bb0c35 0x20c630b882f8d2a 0x20ce34986950ced 0x1b0225bc4b709cd) (w 0x15b241ac08100f6 0x4ac3d8483789e6 0x1aac2cf48398fee 0x1ab4347483b8b7a))) (q (q (w 0x16d43498570907b 0x20fe35686aa8d27 0x135c420c8230d1d 0x181a421c4f3106e) (w 0x16dc33046078d5a 0x1a3a423c4dd108b 0x20dc2cf883f907e 0x20f641e85fa9093)) (q (w 0x1412425c26904c1 0xac1c8484d8392 0x21461b2881e909f 0x1ab433948538722) (w 0x176a355c6ab10ab 0x7840fd48578b76 0x216e35a859e90b3 0x176c2cf85bb0d6d)))) (q (q (q (w 0x217617a88428bb7 0x59a42fc0cb04c1 0x214c1c948618256 0x218e1d1839090a7) (w 0x17742fac69b0be9 0x93a432c191041a 0xd341c5486784e2 0x21ae11e856690d3)) (q (w 0x21b62ac82af0b2d 0x21be192832d0849 0x87a42ac8550cb5 0x181c309421f846a) (w 0x1886346862090e3 0x193623d82df0c9a 0x52439c1bb09d1 0x1a7a43ac7bd0eae))) (q (q (w 0x19ec31648778b7a 0x18ba43cc6b30c5b 0x16d42ff462f8ca6 0x174643b85d08b6b) (w 0x17fe35086a30c29 0x5243dc48d0e65 0x190a43ec1350272 0x16e4306487f8d5a)) (q (w 0x182635186089103 0x220432448838ba6 0x1d2c43e87aa9103 0x1d6c00a487d8f4a) (w 0x4cc09b875b8f82 0x1a7a43ec87d0276 0x1d2c00a488590fe 0x16c4312474b8f4a))))) (q (q (q (q (w 0xbca443c5e705be 0xc2c1c548898742 0x222623f88889117 0x50a358c6b10b3d) (w 0xbca0a1c1450016 0x12543eb4145873a 0x124c398488d8e5e 0x52446c88d092e)) (q (w 0x1ab42fd475f8ebe 0x20c641885708bf7 0x18f2447c5fb0c25 0x22462ea863d8d2a) (w 0x1ab431c48938826 0x22562da85d48c73 0x1d1e3c787470029 0x225e3c982710fe1))) (q (q (w 0x1a8244cc1bb04cd 0x16e42ec489b8d46 0x1766221857c8b73 0x644302869d0bbd) (w 0x83c2d585f68c0b 0x1d5c0d245ab8bc6 0x187c16f47578fd2 0x6442d885e6913b)) (q (w 0x179e1e584228b63 0x227e0c4818d04cd 0x109a450c1e103e5 0x17f2451c2d505b2) (w 0x6ec0fc48a58c12 0x22a63518644914f 0x215c0b1463b8c76 0x175e31685d69157)))) (q (q (q (w 0x22b639284950ef5 0x1fa2457c2d50629 0xbca458c737092a 0x129c1c582d706ce) (w 0x1dec44981689167 0xe7445948938e4a 0x11fc0a180609167 0x125c39248b586ce)) (q (w 0x21ec39848b78ef2 0x125424887e490f7 0x12543de487b90f6 0x6ec0fd48b98e5a) (w 0x1c7415587b49177 0x22fe15b8704917b 0x13ba460c2b70e35 0x1ff2461c2d505b6))) (q (q (w 0x136a462c73f0922 0x125c3f148c789e6 0x12543f848c98e7e 0x181413d48cb8e7e) (w 0x1ddc00a427b9016 0x227c00a46058e86 0x1d4c00a47439146 0x12bc39d47538f72)) (q (w 0x7da466c73d113f 0x108a467c07f03be 0x10e621c88d1878a 0x1c620e0c1890381) (w 0x234e3d88739023a 0x5a235ac6530d69 0x133c2bd45db8bb6 0x86413048d58996)))))) (q (q (q (q (q (w 0x16dc33c48d781ce 0x199e35686668cf3 0x1a5434148d98d1e 0x236e356867e8d07) (w 0x166a46ec07d0d79 0xb6421048df8a46 0x17fc16548e185aa 0x19ca472c59911c7)) (q (w 0x1a8c2fe48e791b6 0x21dc33f48e98d02 0x23ae347857290ef 0x15bc2ca889b0d21) (w 0x23be0eb81f691db 0x23c616588710531 0x1774479c69b0b41 0x1cfa47ac1910002))) (q (q (w 0x1a8c34048f78a9e 0x23ee46d868e91f3 0x17f42b8840304a1 0x1a042de85b30d1e) (w 0x20f42b844038cfe 0x150420383fb04a2 0x1a8c32e44038806 0x196c26c44078d02)) (q (w 0x205a2d9c5bd09e2 0x1684000465b84e2 0xc9445745a18b46 0x19fe34986a48b47) (w 0x165a33ac89b0ce9 0x153c2a046818a9a 0x94c41e85728d27 0xe4c2d1838e91fb)))) (q (q (q (w 0x23fe29185968b47 0x240e34f8901855a 0x1bf2482c69f11bd 0xa6a483c26f04e2) (w 0x1652484c2cb10e2 0x148c287490b8a46 0x16ee2dd860e921b 0x12ea307c2b10b31)) (q (w 0x180225dc18f0992 0xd3c1c945b78b6e 0x243e2a784028c03 0x7ea488c4f30ae5) (w 0x22941274913839e 0xb2c4478250914b 0x18cc34d85dc922b 0x19ec33649178322))) (q (q (w 0x7da305c60b0cdb 0x16dc33041e983d2 0x198610282988b6f 0x1442334c6a30cd1) (w 0xa5a305c29b0c16 0x1a6c319467b8b76 0x18ce16f83bb0c3e 0x12a4444c47d1111)) (q (w 0x10dc1794919894a 0x246e21384230606 0x247621d83030849 0xe4a32fc6950cbd) (w 0x11fc17946958616 0x24861f882f2923f 0x248e1b4886f0846 0xbca492c05b03ed))))) (q (q (q (q (w 0x109a493c4370876 0x112c1794929861a 0x24b61f582f29257 0x15e42c0823d0ac9) (w 0x24c623e891e925f 0x15e42be81cd0a05 0x24d633685129267 0x7020a2c3a10289)) (q (w 0x24de1338261038a 0x1b8637586e10029 0x16f62de869f0b35 0xb7c00088f30c3d) (w 0x7fc10188f48c3f 0x108c1f584a48407 0x64e0c9801491e7 0x24e62bc84cf125d))) (q (q (w 0x24ee25483690949 0x24f617382ed08a2 0x155c443c8870321 0x129c19684a4927f) (w 0x1de4249877a9283 0x1dec246877c9287 0x148c23b859a928b 0x12e626484b8928f)) (q (w 0xe2a4a4c3270621 0x16ac0c8494b869e 0xda41b780928b57 0x253e0fb86c0929b) (w 0x254624a80d302c9 0x174a4a9c21304c1 0x20fc2b849558d46 0x255e2a7883f8b3e)))) (q (q (q (w 0x11744acc8a90d5d 0xd0430f495b8b3e 0x220c14d495d8676 0x108a4afc11d12a2) (w 0xadc1654961887a 0x20c641882ca92c7 0x1284252817b0751 0x190a4b2c2ed05d2)) (q (w 0xcac02045bd8b7a 0x259e0e5832b8052 0x20a4322c9550c89 0x18c24aac12b08c2) (w 0xe6e1cd82df0c42 0x18861da83ad0c3d 0x18c6226844705e5 0x1182495c4451255))) (q (q (w 0xf524b4c33f023e 0x5924b5c58b0b0a 0x94020496d823a 0x109a020c099012a) (w 0x1541c7496f8616 0x194c343497180ba 0x642343c6490a7a 0x5b416545e58bca)) (q (w 0x25d60be86c092e7 0x9424bbc68f1221 0x13cc26b4979912a 0x103c448816892f7) (w 0x16b432885ec92fb 0x18fa4bfc0010356 0x104c35ac59f0d6a 0x260e357859e9303))))))) (q (q (q (q (q (q (w 0x1a8635086a30d5d 0x1abe2ca86a38b3e 0x165a312c62505bd 0x111449949858d3e) (w 0x262603b86c0930f 0x135a4c5c3a30d81 0x18fa42ac53110aa 0x1a842cd463f8ca6)) (q (w 0x3844c046a18b3e 0x26362dd86b69303 0x14c24c7c59f053a 0x180a419c8371066) (w 0x94435b86038c3a 0xac438249918b3e 0x107c01984229327 0xe3c017838a932b))) (q (q (w 0x2666134856e932f 0x107a4cdc2b10531 0x107a4cec9950626 0x265c18a499f8852) (w 0x10f449943158716 0x268e21e84a09343 0x97c13080310381 0x269e0708164934b)) (q (w 0xdae1b6836b0941 0xbcc49583ed1265 0x25d64ba84509353 0x1b8a355c6ab0b3d) (w 0x1b0413c89ab82fa 0x26be3478573135b 0x13a24d8c0b304c1 0x5b408a49b3836e)))) (q (q (q (w 0x14c433a8594936b 0x13a401a83108ceb 0x213427749b789ce 0x22fc2cc484d89ce) (w 0x26ee0e485029373 0x1b024dec54d0b31 0xe5425389bf82f6 0x270e1d286c09383)) (q (w 0x34c37149c58942 0x271e214844f0826 0x12aa4e4c12b08c1 0xb7a4e5c395137e) (w 0x5d416542df8c46 0x194c324462384f2 0x194e4c6859e8c93 0x9424c6c7811265))) (q (q (w 0x1a40ab49cd81c2 0x27464248782939f 0x117a329c6530531 0x12a24acc59f12b2) (w 0xdea4e9c4a707e2 0xc2c20f49d585f6 0x21e643c859e93af 0x1a7c4dc49d986f6)) (q (w 0x117c32186ad1373 0x190e382848f023e 0x12ea356c98b0941 0x63c25c44bb85b6) (w 0x88e0c682228973 0xf420dfc189037d 0x133c2b243d185b2 0x12f60c784bc8acb))))) (q (q (q (q (w 0x882188c2d50621 0xb641ea4221831a 0x7960c581e487ab 0xf4a1e7c2d9079d) (w 0xb641eb43d385b2 0x70e0c481c287af 0x21aa189c2d50625 0x133c2b3486b899e)) (q (w 0x79e0c581e68acf 0xd521abc2d706ad 0xb5c428435585ae 0x140e265850290a3) (w 0x14a2282c4cb0a09 0x13342934529899a 0x87e0c6821e8a4f 0x25aa4a4c2d51291))) (q (q (w 0x60c0ea496b85b2 0xc06166830083ab 0x13ea1a3c2cf068d 0x131c2ad44fb8986) (w 0x83e0c2820e8ab7 0x82a106c1850419 0x6040d5420b830a 0xefe16883be8357)) (q (w 0xef21ddc2d10775 0x60c0e943bd85a2 0x6b60c081ac83a7 0x12c2259c1870965) (w 0x61c25a44b1830e 0x10e60748438896b 0x2192414c4911051 0x1db413d4865830a)))) (q (q (q (w 0x248e451892284f7 0x22d24b2c48712c9 0x228c48d48b58912 0x2576167895c9237) (w 0x22ca310c2d10c41 0x12544e348b385ce 0x224e4568892938f 0x22d6c5ad0001)) (q (w 0x169400045af8b5e 0x169e2d380008b4b 0x642000c5a90001 0x177c0c845a98bba) (w 0x177e2f081908bbb 0x167a0c8c5e30321 0x1acc2cf45e18d6e 0x171630e85c48b3f))) (q (q (w 0x19522e7c61d0b9d 0x1a6c2f445e38d36 0x17be34d85ee8bd3 0x17722d2c69d0b49) (w 0x1a342d345dd8d3a 0x177e34685de8b4f 0x642000c6710001 0x19442e541918ce2)) (q (w 0x16b632885ac8b97 0x16ba16fc65105bd 0x62400a45af8c22 0x65e0cb80148313) (w 0x520c7c18f0029 0x63400a418b8316 0x6560ca8014831b 0x52308c7230029)))))) (q (q (q (q (q (w 0x1dac00a461d8ec6 0x195638180148ca3 0x52338c76f0029 0x1afc00a468d8ece) (w 0x1e00381a4802b 0x692006c00d0349 0x1d3c0d240118022 0x12ce16984b2834b)) (q (w 0x12d2258c2d30961 0x130425944b585a6 0x12c626084b08967 0x1d7a25ac4c10969) (w 0xb6c25c469b8f8e 0x12f626484bc8d3b 0x6920c7c2db031d 0x1cb430841a58f8e))) (q (q (w 0x18763e4861c8c23 0x1952328c7d10ca1 0x1f5433846558e1a 0x1a363e6868c8ce3) (w 0x269a00ac6c70029 0x12444aa46b3892a 0x1afe1b788b48d6f 0x2602381c16f12bd)) (q (w 0xbbc4594723892a 0x10b421582de85df 0x1d7e17a838a8e9f 0x118c20a815f0701) (w 0x167c454863d0c5a 0x27523b1c9830d62 0x148c2984767867e 0x16143c284f30ed7)))) (q (q (q (w 0x19e44d487890edf 0x1e0c3bb87810b3e 0x22ce454862a8f8f 0x1c1409082b10ca5) (w 0x26ba45ac1fd090e 0xe5425084a70852 0x1de24aac76f09e6 0x19e44aa495f8ece)) (q (w 0x1e2445a859f1076 0x1df43bb878105e6 0x22d63c189450ee6 0x22d24aac1211335) (w 0x1ddc3c082f3130e 0x181c34f8946916b 0x1c1409082b10532 0x16143c286ad090e))) (q (q (w 0x96410f494783fa 0x10dc4a3899c9303 0x1df43c082f3116a 0x12e42c487730a96) (w 0x1c9245ac5850eee 0x261e41d89478922 0x13cc29185310ce6 0xfd43c484a1072a)) (q (w 0x1e0c45a83f30aba 0x1df43bb878105e6 0x15ba45ac5850f0a 0x1a3c2cb899b8586) (w 0x269e4c1883b1136 0xfac25083950f8d 0x22d41e1894507d2 0x161c3bb878105e6))))) (q (q (q (q (w 0x34003818c8f8f 0x1c940958950916b 0x26a60b681790dc6 0x129c3b7c3950edd) (w 0x18244aa87050912 0x251c2cf89830cf2 0x26fc38249af83fa 0x260c304895513ab)) (q (w 0x7f43b989af128e 0x1ddc25c854b0b12 0x1e0c2c2877d0f8e 0x25de41d8976935f) (w 0xce419f838d0ef1 0x4ac0b3846300da 0x276e15582ca871b 0x122422f81210e09))) (q (q (w 0xe3439249dd88e2 0x1dec20582f5071b 0x258a4efc42902da 0x105c1c649e184f2) (w 0x129c250816d13be 0x18fc324876f13ba 0x167c42d86790b72 0xeac3c485850f0a)) (q (w 0x26bc2c48773128e 0x1df43e387830f12 0xe541ce895e871b 0x12244d484a70edf) (w 0x16e430489550e0a 0x167c42d89830c5a 0x263421e877b128a 0x152c2c481fd0ee6)))) (q (q (q (w 0x1f1c3bb84b90f06 0xe342c287850efa 0x35449b87708973 0x2e442d863f081e) (w 0xf4437180050166 0x10f4227877b128a 0x12e41d5898d0852 0xe363e382ed071a)) (q (w 0xf8c18fc31f110d 0x20bc0a585310ada 0x1a9c35285cf0cf2 0x13cc29185990d52) (w 0x122438282b10242 0x1d043ba877f08e2 0x8944e2878506b2 0x5b42c485670ee6))) (q (q (w 0x1f1c17687831276 0xf8e3c4854d0b0a 0x10a43be894713a1 0x13de27b88868973) (w 0x1df43c484b907c5 0x1d9a1f1c38d0a9a 0x2674247877b10f2 0x12841ca839d0ef2)) (q (w 0x16644c3869e8973 0x11c424487050562 0x1e0c3bb84b90efa 0x16143c2877d0f8e) (w 0x16243b9838d0a9a 0x12244c985988973 0x11dc30746a788e2 0x1dbc25389a90e0a)))))))) (q (q (q (q (q (q (q (w 0x1a7c31685b90d4e 0x251441d859f10b6 0x1dcc25c843d0ef6 0x1f1c3c183e30b12) (w 0x15342c287850efa 0x2cc49b43e3871a 0x15141f144b9800a 0x20ec309438d871a)) (q (w 0xa4e149851287c7 0xa6c230850b0b39 0x167630488a91136 0xc52307c5ad0bf1) (w 0x161c1c646a78692 0x1dbe3018250871b 0x59a3b8c11f0d65 0x24322ebc3810bae))) (q (q (w 0xd5a3e3c59f0cda 0xe441c5887980b2 0x261e4eb877892bf 0x25123e3c7c70f09) (w 0x24121e3c3c70786 0xac4090846110fe 0x1dcc23884870e0a 0x2214230498d867e)) (q (w 0xac423b81210b36 0xdec17a884c9327 0x216c3e3862f095a 0x27044b2892b0f02) (w 0x1dcc29189930e0a 0x1df43bc898d067e 0x1e0417985890b0e 0x16143c2838d0eee)))) (q (q (q (w 0xbf417b861e931b 0x270629186a0935f 0x1c1423887850562 0x148c4c949c5890e) (w 0x17462e8859a93bf 0x129a4e2c9c50d59 0x9e416549e39316 0x184c4f1816d055a)) (q (w 0x1e242c487731076 0xfc4223892b0dc6 0xbcc2c2898d138a 0x16243b987770f02) (w 0x123c21b8986931b 0x1df44c683c7128a 0x1e04179838d0b0e 0x22a44c143c78eee))) (q (q (w 0x271623b8968931b 0x22fc23b85bd12d1 0x1a822dec7250e0a 0x1a862388489117e) (w 0xf424f1c9cb0e09 0x5ec25349e58166 0x27a624483a513cf 0x1de24f5c7050d82)) (q (w 0x27b619c833f1116 0x1bc03883990c41 0x27c6033809493df 0x17e42ce822d0419) (w 0x1dcc2d682ad0532 0x36406f845b08ae 0x18fc209840b0b12 0x260c42d87230c12))))) (q (q (q (q (w 0xd1429987410eea 0xcfc3bc838b05ea 0x836392877b0672 0xef4116c5af0c6d) (w 0x13c40d384ec8b3b 0x27ce4e183c68bf3 0x1e120e3c1c7007d 0x142c14d49c19382)) (q (w 0xac44c186a10c12 0x1c1409084890e0a 0x122438289df0912 0x1dcc2c28785078e) (w 0x27b410646a18b12 0x10a41c685850f0a 0x83635089f30942 0x1c1445f84771381))) (q (q (w 0x27aa4fac45102f2 0x1c924fbc46108ee 0x21fc4fb89f98256 0xab413c82cb0c26) (w 0x8344fa843f0dc6 0x27cc25084a702da 0xbb42c287890d42 0x8362c48773078e)) (q (w 0x1c0c0b3850b0ba1 0x1c942e8c2b102de 0xcfc3bc838f00da 0x1c1429189930242) (w 0xd9c24486e30ef6 0x129c227843d08e2 0x1c92350c7851276 0x166c354885702ce)))) (q (q (q (w 0x1c1409082b10a46 0x1a840b684710912 0xcfc3bc838f00da 0x212a381c3390f0a) (w 0x17444f5484b83fa 0x175431e840d08ae 0x1c9409580d302ce 0x1b8c036877b02da)) (q (w 0x1c0c2508429089e 0x1de41c7838b05ea 0x1e1419c833f13da 0x277c382440d8d42) (w 0x21922e8c7850912 0xb2c1da826f04ea 0x22a4309829908c6 0x174c412812b0c12))) (q (q (w 0x277c38289a90e4a 0x113c3bd86e3055a 0x10342e884a11346 0x8344f986a102da) (w 0x14cc3bf85890ee6 0xf1c1c685850f0a 0x8342c3877c841b 0xe361e68426841b)) (q (w 0x109a1e3c9470ef9 0x161c1e3440d861e 0x16e40b2420d841a 0x186c16545d190b6) (w 0x1a86442845e8bab 0x1df44a2848f130d 0x261e1f182ca8e07 0xac409086a10b31)))))) (q (q (q (q (q (w 0x26a62c687728d43 0x165415885230f0a 0x1e242a786a30b32 0x251c238820d0f0e) (w 0x11f43be84870e0a 0x251e3bb878105e6 0x117429e85090b29 0x1a4443f88db1136)) (q (w 0x2562284c54f0d1e 0x277e1d987730242 0x16344f5c2b71381 0x1dec382847113be) (w 0x1e1c23e877d090e 0x1ddc3c082f3041a 0x255429c845e93bf 0x182445489ed8b32))) (q (q (w 0xac441d89830d3e 0x27d63b989f38242 0x1e142dec5230b79 0x275c3bc89f50b1a) (w 0x8343c387811266 0x14e42cc49f78e0a 0x11c44fb89de8a73 0x11f43be848707d6)) (q (w 0xbcc1f883f5128e 0x24ca4efc7770f02 0xfd44a389df0e06 0xbcc1f8847d07d6) (w 0x1b8a381c7770f02 0x1aa40be861b13c2 0x11dc15b85990d82 0x27544a3c16d0a9e)))) (q (q (q (w 0x13c44db878293ab 0x2786016818893bf 0x257242fc1fd10bd 0x14f24fbc2fd05ee) (w 0x236448649fb8a9a 0x23662a784af106e 0x27f6069816f0ba1 0x1ab624786ad0ef1)) (q (w 0x27624ffc9470e09 0x25944ff49d9867e 0xbcc3818789094a 0x8343c387770f02) (w 0x280638184a11316 0x1dcc2a7883b1205 0x1df42c5858f0f0a 0x8343c387891402))) (q (q (w 0x1a8623b86a09207 0x280620780d30e49 0x20fa501c525110d 0x1e1c502c54f04f2) (w 0x1b8c2148789041a 0x1e041798903088e 0xab441849038eee 0x28262a78a0784f2)) (q (w 0x1ab2505c4371159 0xbcc3be8945086e 0x240c38187770f02 0x250e4c589428d5b) (w 0x148c27984af10a9 0xbd445b89d70f06 0xe544a183c1083e 0x162c3c28a0b0942))))) (q (q (q (q (w 0x1e1c3c489030d5a 0x1ddc3c082f3041a 0x1aac29846ad8e06 0x240e1d484a08d57) (w 0x11143bc89650b79 0x1ab43bb878105e6 0x250e1d584228b7b 0x1e1423b858d13e9)) (q (w 0x1e1c4b285bd0e0a 0x1e041798445041a 0x27b22dec6ad0eee 0x16f24a2c4770242) (w 0x111438184a11316 0x1ab43bb878105e6 0x32c1e084228b7b 0x4744fe85d10ef6))) (q (q (w 0x5f438287250dc6 0x5b425083a912ca 0x1114252858f0ee6 0x1c0c3bb878105e6) (w 0x262c2de877d0d5a 0x1ab422287030942 0x16f63bb878105e6 0x16f4250898b116d)) (q (w 0xbcc38186ad088a 0x117a2dec7810eee 0x16f2356c11f08ee 0x2e425c47039276) (w 0x16f424489fe8973 0x262e10687870efa 0x190a4e1c9c30b79 0x190e382854f08ee)))) (q (q (q (w 0x1e244c589c30941 0x1a0c32347038e06 0x1a1e343845c8c8f 0x1a1c2b684af13bd) (w 0x1e1425e833f0a12 0xecc35087730b1a 0x153c3bc87770ef6 0xbc21345098f0e)) (q (w 0x10fc50286e28d0f 0x122428487049317 0x16f44e184a708e2 0x1e244c5820d0852) (w 0x1df4214820d0f0e 0xcfc4ad45098e06 0x7600e83008e07 0x256e27881a709d1))) (q (q (w 0x109420f80b307a9 0x27b6256853e93bf 0x761be801d06f5 0xdea4fac0ef0849) (w 0x16ba4fec35f06ba 0xdfc1bd80490032 0x27b60fe89ec8093 0x1092206c0f30819)) (q (w 0xd7428749ff85ea 0x16c43324a0586c6 0x282e2a7890a8ccb 0x2836277832909d1) (w 0xbca507c30f0849 0xe9c3604a118612 0x166250ac4a11427 0x226c2a0845f0522))))))) (q (q (q (q (q (q (w 0x1ac44c186831152 0x153c4804a1788e2 0x260c44d87890f0e 0x2502480c58b0f0a) (w 0x1c144df8509142e 0x24043be83b30d42 0x1e241b987870a9e 0xb2a480c7730ef6)) (q (w 0x1e240b682ad135a 0x285e17a84e6935b 0x250250cc52b0add 0x8342f0861b135a) (w 0x15642ab8a029437 0x28762cd85990aaf 0x1c1415889831136 0x1dfc50d84710902))) (q (q (w 0x1dcc3c487410eea 0x286e480820d062e 0x118250fc5851201 0x270419f85230526) (w 0x1df43b98a1f0f0a 0x260c33488a91436 0xa4c23889408527 0x8342f0861b135a)) (q (w 0x190a149c7731202 0x1dec1d98789137e 0x240606f895c8c87 0x1c924d6c2fb0815) (w 0x163c3be85090c86 0x14263c3829306e6 0x1e12321c9d50f11 0x25042388a0b0b1a)))) (q (q (q (w 0x14242c7877d0c86 0x1e1c4c1889b0526 0x22fc31145098f12 0x188e36089ab0e0a) (w 0x188a321ca130419 0x16242844623937e 0x149429842938526 0x10a44c54509872e)) (q (w 0x262c31184a49317 0x277a4d5c5e10c36 0xa4a4eac2e9064a 0x26ae3c487871356) (w 0x284e174830713bd 0x16643c282ad1351 0x11c44c1889b1416 0x1e243c3854f1356))) (q (q (w 0x128c1f186229353 0x83421d87890c86 0x12a2311c2931352 0x26a4106843b0c86) (w 0x32c4a142938526 0x250e4df848a8c87 0xba431182930b0e 0xa4e4d4820d05ce)) (q (w 0x14f2311c3ab0a81 0x1bc0b549a98962 0x26fe2d8868a9357 0x120e242848305e5) (w 0x12162ef85f103a9 0x99c13282350445 0x17c61f488508bbf 0x21461db80d90829))))) (q (q (q (q (w 0x286e2738327136d 0x207a50fc3f5125d 0x24ba40fc3f106d2 0xab41654a2189fa) (w 0x28962a985949447 0x6b2513c1fd04c5 0x1ac04945eb8bd6 0xba4197892e80d7)) (q (w 0x1e0425089c30127 0x16bc31449c38526 0x16a42f781d29453 0xac41a185110bdf) (w 0x27043e385230572 0x1c1423887410efe 0x12bc4c186690902 0x28843c187870f0a))) (q (q (w 0x270c23e847f0b7a 0x162c3c082930efa 0x1a0c29e42b98efa 0x13c427349c38d62) (w 0x168409389aa9443 0xbdc1d783b7113a 0x34c4e3840f05fa 0x1dfc2c787730e4a)) (q (w 0xd6421487410eea 0x18fc2dc844f0dc6 0x1ddc3c0892b10b6 0xae421e877b0efa) (w 0x99a15cc7870526 0x9fc2be49ab8432 0x28b614085809457 0x28be17482ed0b79)))) (q (q (q (w 0xbdc20a80a10091 0x12632b865905be 0x7c126834112fd 0x105426d837b0142) (w 0x150402484b105f6 0x272c29885930a7a 0x11c423984770e0a 0xecc3a087750efe)) (q (w 0x27e43b940498a12 0x1a0c024845f0b1a 0x18bc31f86490cbe 0x20ec42d86b10ce6) (w 0x141c3c0892f09e2 0x1e1c1d98a2f0526 0xd9c4d140498572 0x15c043424d86ca))) (q (q (w 0x5f44d1832b129a 0x137c28f86c1074a 0xdcc49d84ff061e 0xca42de836b049a) (w 0x24bc15c845313be 0x1243bd8a2f0f02 0x66c2b240878526 0x21c4d0824d8a06)) (q (w 0x1dec49789df0652 0xae422987810092 0x278a024ca2f0526 0x1652043c47108ee) (w 0x14c404387030a6a 0x20ec3e386730d3e 0x148c15c833f0f0e 0x24bc27880490f0a)))))) (q (q (q (q (q (w 0x12651782930f02 0x26b2043c2190c09 0x18fc500432b8766 0x113c371842910b6) (w 0xa4c21e877b0766 0x12615c87870092 0x28aa15cc6b50655 0x1614024432b8abe)) (q (w 0x1d0606881648a83 0x16c23bac0cb084d 0x250c250477f856a 0x114c10682e70952) (w 0x834225832f145e 0x258a3e3c2930092 0x1204382883b0c26 0x1df425484a102da))) (q (q (w 0x15f4134832f0f8e 0xa4c024820d0896 0x120441d89b89287 0x15343e3877d0942) (w 0x834197844b1286 0x1e123e3c2930092 0x1a7c2ca85230a82 0x1f1c2bc854d1076)) (q (w 0xa4c024820d0896 0x15042388a148a83 0xa4c024820d0896 0xa4e19c875e8093) (w 0x11722a0c2b11289 0x18e443f840b0526 0x250e18584e68f8f 0xbd43c184af09ad)))) (q (q (q (w 0x10923c1c38b1116 0x1812427c30d109e 0x277a302c07b00ee 0xe3a4a2c2e90606) (w 0xccc426494d80ae 0x26b62a7859892ff 0x5a2124c2490add 0x89c43249b981c2)) (q (w 0x278e1b389209397 0x156a2fcc5f90ae5 0xca41c549bf937e 0xf34078842293f3) (w 0x285620b838a9403 0x87a515c34b0715 0x15f42a585890162 0x21e41c8421f8846))) (q (q (w 0x94a43cc30b1116 0x38441445f98bf2 0xb9c181895e9463 0x24b61b3892c9467) (w 0x11ba2fbc5f70415 0x145251ac4270712 0xfa41ea4a3783a2 0x109405989d69473)) (q (w 0x2bc4b74a3b8616 0x25fc2734a3d816e 0x28fe29584d692ff 0x102a520c3b3081d) (w 0x16243c34a438766 0x174c454845d0766 0x34c35b81690ee6 0x2742522c77b0e4a))))) (q (q (q (q (w 0x5cc5224a478a9e 0xe2c03683390e4a 0xc9c371877d0722 0x18c449384710902) (w 0x12a44f484a70b7a 0x1243bc8a2f028a 0x29160bd87770f02 0x107a418c54f1061)) (q (w 0x2872524c303079a 0xc2c4e84a4b8d3e 0x10a43c484510a9e 0xe44193820d0f0e) (w 0x1ddc3c08a2f028a 0x271a526c0490ef2 0x293421e877b0d6a 0x28bc0a2839105ea))) (q (q (w 0x1ddc3c080490ef2 0x34c1d9897c938f 0x10f44c5878892fb 0x10a44be877b1317) (w 0x1dec06985da92fb 0x25f43c3820d0876 0x1b8c3be89c700da 0x34c17a889292fb)) (q (w 0x10f41a4877b0716 0x10a43c087771256 0x18ec20a48938e4a 0x1ad452149c788ba) (w 0x291652286c08d6b 0x10f41858a470f11 0x291e21480490ef2 0xbd452386b50ef5)))) (q (q (q (w 0x129c214848b05de 0x1de451781450952 0x1df43bb87810092 0x25f439246b5948a) (w 0x16642a78789089e 0xecc3e3869f117e 0x514214898b0ef6 0x1e040248779145e)) (q (w 0x1c143be84770eee 0x1c9635a816d148a 0x1e0c3c484f1125d 0x226c2c687851416) (w 0x1ac44c187730cbe 0x1c143be847713e6 0x291424583670a66 0x28bc0a287250942))) (q (q (w 0x1243bc87770f02 0x1e16440829a8f07 0x1dcc0e789dd0242 0x24bc26f858d0a3e) (w 0x14cc4e089470f12 0xb9c18a838b06d6 0x1c94250848b06ce 0x1ddc3c08a2f028a)) (q (w 0xecc45f80490ef2 0x1c143be84770d6a 0x1ad652287830ef6 0xc9c392c4690715) (w 0x28bc0a2847f0b7a 0x1ddc3c080490ef2 0x1b444947738d6a 0x113c1a486e3071e))))))))) (q (q (q (q (q (q (q (q (w 0x1de451781451256 0x5b43bb87810092 0x28bc17389748efb 0xd3c25e84e68f07) (w 0x16f419983270716 0x1e242a789d10f06 0x5143b984a70efa 0x1e040248779145e)) (q (w 0x262c21485330eee 0x119420f47738d6a 0x1df618184658716 0x2914382858b13d5) (w 0x28bc0a284a108e2 0x1243bc87770f02 0x1c9235ac6b50ee6 0x16144af4705860a))) (q (q (w 0x51424584a1064e 0x1e040248779145e 0x8341738a450eee 0x1e1c2c386b50f0e) (w 0xc0c20f40498d6a 0x1c96193895e8d6b 0x24aa3b9c5bb0535 0xfcc2b24777873a)) (q (w 0x1e06090845e8ef3 0x1e0e01880b30311 0x7da3e3c30d0849 0x10fc212489380be) (w 0x251e13c87a0917f 0x7da4bac2b10b35 0x13e4501497d839e 0x270603f838e9317)))) (q (q (q (w 0x274613b82b50595 0xad416582310b31 0x49409485ac93bb 0x122424382f293d7) (w 0xb2a522c4a113e7 0x20b2523c2a904ea 0x343a34a4d8696 0x293e00387990022)) (q (w 0x7da528c07903f1 0x1fc1c9451d8a3a 0x29561f483d094a7 0x219252bc1e303ed) (w 0xfc448f4a598152 0x27961f489e4923f 0x7e252dc36506ad 0x18ec2054a5d8062))) (q (q (w 0x1e64527463b88c6 0x297e1d184a6949f 0x552530c9e90c61 0x136a531c0c10266) (w 0x70a26dc5731082 0x6cc0f948418392 0x19fe134867e94cb 0x299e08f849102cd)) (q (w 0x11ba534c1a703e9 0xe2c1c9881f00aa 0x287c2bc4a6b86a2 0x29b6102853e943f) (w 0x936497824d1265 0x14f2473c8e70a61 0x1e0c2124407880e 0x69c47e4a6f883e))))) (q (q (q (q (w 0x23f627384ef09e2 0x16de12985b709b9 0x2456155826f1229 0x1092538c1a703f1) (w 0x2c40c64a739472 0x70c0cc81e494eb 0x7dc02d81f903ee 0x296e52d839094ef)) (q (w 0x17c61c885f10849 0x109c21183270625 0x15ba53dc3cb14f3 0xd542374a7d905e) (w 0x29fe0dd826486ab 0x2a060c5818903f5 0xe3a035c19f00d5 0x7240df4a839126))) (q (q (w 0x10920dfc4e709de 0x2a16186892907d2 0x13ba452c8a50531 0x88c1304a878616) (w 0x177c0e0819b038a 0x2a2e53984269513 0x932546c4af0a79 0x23544064a8f8606)) (q (w 0x2a4e102824e9523 0x132426589431001 0x1a542f8896e952b 0x105c42945f18616) (w 0x28a41a34a9787d2 0xccc19484249453 0x27fe21489fe9533 0x2a6e016802f09dd)))) (q (q (q (w 0x243a54ec54f0add 0xabc14b490f840a 0x1ddc25342af83fe 0x81448a4a9f894a) (w 0x2a8619488ae922b 0x14fa551c327115d 0x22dc0244aa5895e 0x2aa621e888c954f)) (q (w 0x1c3a555c0e1081d 0x2ab63d3872f023a 0x2abe54d81bd03f1 0x19ee156867b0bc1) (w 0x74e0e985ad0be5 0x202400680070ca1 0x62c0c481f29563 0x2ace0d2800d000e))) (q (q (w 0x7dc0f9805513c1 0xa942c4822093c3 0x2ace0088ab2956b 0x1cdc003800d0c21) (w 0x29f255bc7370022 0x7ca53ec6a509e6 0x28341884ab9853e 0x2af60e281f29577)) (q (w 0xf4255fc2f509dd 0x19642594ac187d6 0xcfc1bd4ac38b62 0x2b1e1e68a78958b) (w 0x240a564c1b904cd 0xba417683e907d6 0x2b2e2a787e09207 0x122a545c5891515)))))) (q (q (q (q (q (w 0x2ad2566c4a51276 0x1e6a567c2a50162 0xcec3104ad1895e 0xa8c0fd433b8682) (w 0x2af614f8abc95a7 0x1a256ac1c503f1 0xba42454ad786de 0x25064a08ad985ce)) (q (w 0x129256dc5230e75 0x15c456ec4710852 0x108c4ca80f495bf 0x2b8e0d88a5095c3) (w 0x2b961d283a705e5 0x12ea52ec02b14b9 0x26ea573c51f0b0a 0x2ba62bd857d0666))) (q (q (w 0xfcc17489bb0b01 0xc7a1f9cae90aca 0x1654298822f06be 0x15c0f2431f8b2e) (w 0x137c20f49bb83f2 0x2bae19f873289bf 0x29d2576c33f08c1 0x97c132807f0102)) (q (w 0x148c42a4aef83f2 0x101e20384d695e3 0xf544ef80050625 0x1aae29186aa95e7) (w 0x73457ac3330a09 0xc9c25b4af78aee 0x13fc27443338666 0xc4400283d0896f)))) (q (q (q (w 0x13fe2fa85a88623 0x17d61d1807d071d 0xc54457836712bd 0x12bc423859e862b) (w 0x1edc21886e6908f 0x1e8421886e492bf 0x2bee01a8a6e95f3 0xea257ec32f0a09)) (q (w 0x21d257fc2e905da 0x21dc2cb4b018e86 0x107c194899c9607 0x15e02b81f2960b) (w 0x99412f80b10445 0x2c26198803e960f 0x7e2585c07f1505 0x161439e405780ae))) (q (q (w 0x2c3e0e481f8961b 0x2c4617383571041 0x16023a0c16f0e81 0x12a2589c41f0652) (w 0xb6c25e4b15924e 0x2c5e1fc887a897b 0x27923c1c2d90f05 0x1f430249e58832)) (q (w 0x278e16b89e28c0b 0x2722496c2d91259 0xaec53149c98922 0x22d600888b494c7) (w 0x2902555c4951555 0x3cc5644a41891a 0x25a624789689593 0x1ab23b3c48f0ecd))))) (q (q (q (q (w 0x123c4e246ad8922 0x275619689d4938b 0x284a430c49110c1 0x12544284b198882) (w 0x26e624a89b890a3 0xbba589c4411625 0x123c15c42ef85da 0x74e0c181d28573)) (q (w 0x2a5a48ac1751229 0x23545744a9785b2 0x1a9e17386a695d3 0x18ea501c4c51405) (w 0x12344e3463b891a 0x262e261898a938f 0x29aa2abc4c50aad 0x130c27b4a6b801e))) (q (q (w 0x1d8e24b876289ef 0x3e607c800501f5 0x290a07dc1a51169 0x11044a248b5891a) (w 0x290e2c78a8a8883 0x1ca381c48f0e05 0x1a1a039c5a70b7e 0x6e42ef45bf8056)) (q (w 0x2a2e1a785f48d0f 0x210258dc4af09b1 0x6aa58ec03509c6 0x7b40f240238046) (w 0xe2a0d5c1f300ae 0xcfc4c941ed9542 0x12d632c84b49543 0x70611180050381)))) (q (q (q (w 0x18ea111c3130849 0x18ee1c782f50672 0x141228cc5190979 0x13ea282c4e9141a) (w 0x1fc30844fb8cca 0x13cc40c46658102 0x13cc40b4a0d9022 0x445404b1f901e)) (q (w 0x3400886709643 0x13ba591c80d000e 0x153c3f74abb9576 0x2c9e19f8514964b) (w 0x152a2b0c5610a95 0x22142cc4b298a9a 0x3bc1304b2b8d5a 0x2cbe1d9853c965b))) (q (q (w 0x2022598c489124d 0x2ac2599c80d0a9e 0x3400886710a9e 0xc5259acb33000e) (w 0x141218ac4a10846 0x84407d4b378376 0x2cee00881889673 0x2cf638e84770ff5)) (q (w 0x1e4a59fc54f0f41 0xfd41264af995f2 0x140c19789f89683 0x2d0e279856e93f3) (w 0x237a5a2c3c91329 0x26f42be4b47856e 0x77c03a81f6937b 0x6d459c82609693))))))) (q (q (q (q (q (q (w 0x3fc1464b4b8062 0x2d3e2c68728969b 0x18425a8c1d703e5 0xc9c4904b5380aa) (w 0x248621184271146 0x2d56016802b04c9 0xcbe197832d0b01 0x84610d82110ac9)) (q (w 0x2d4a10dc1bb00ad 0x3bc36e4b538056 0x2d6647c853e96af 0x97a5adc0f104c1) (w 0x1a8c4d64b5d8376 0x4f609e89e08d47 0x1cea5afc2fb0e5d 0x10b42b64b618b0a))) (q (q (w 0x9425b1ca031316 0x1643704b65840a 0x2cc1c58391109e 0x14fa5b3c425083e) (w 0xfb44ca4b039606 0xe022b2c7790aca 0x1b723bcc85b0c5e 0x2d9a5b4c6ef092a)) (q (w 0xbcc5b48303124e 0x11fc37586f508fa 0x1bc424886dc96cf 0x1ae25b3cb6716d3) (w 0x1ae25b3cb670746 0x125c36e4b6b95ca 0x2d9e5b38b6d8dda 0x4400680070d19)))) (q (q (q (w 0x1c0c54b6f900a 0x1c3a94b718022 0x2dce3ed8011001a 0x1c4a5bac21304bd) (w 0x59c4308b77823a 0x2dee25787f696f3 0x1ada5bbc12b16ed 0x3443774b7d867e)) (q (w 0x1c00a4b7f81c2 0x2bea5c0c00d0022 0x7da57dc0030012 0x4ac37f4b8383ca) (w 0x12443974b858242 0x47c3844b87891e 0x1ca406987a89713 0x34c3c94b8b8dce))) (q (q (w 0x18725c6cb7f0dca 0x20040068011000e 0x2ac60088ab0971f 0x2e46192832d1035) (w 0x94a2ebc4970bad 0x4743a04b9381c2 0x9bc0b982ca972b 0x131c11885e4972f)) (q (w 0x3a4076818a9733 0x133c26585789737 0xbec19f880e973b 0x1ce25cfc37f06fa) (w 0x2caa5d0c6f702e6 0xdfa595c2b708ee 0x1e142304ba385f6 0x2e962c5887a8f0b))))) (q (q (q (q (w 0x26fa0f2c1eb03c9 0x14cc58341eb8462 0x153c2ac8ac2974f 0x2eae00f81ac9753) (w 0x2eb62748b0f0a09 0x115622a83dd0c65 0x1362105c4ff0415 0x8e279897b0046)) (q (w 0x165a27fc35f0a61 0x17a40d646339432 0x17a40114a198b52 0x1442011c5a91046) (w 0x1fc0fb4baf8cda 0x2aea0f1c1e31763 0x2040fc4bb39536 0x2ede1a88782976b))) (q (q (w 0x140a5dcc1270b41 0x2eee2bd857d0896 0x225c5928adf1359 0x15f256fc7ef0fe2) (w 0x6cc25b4bbd889e 0x225c4b98ade896f 0x148c5d7859e92e7 0x1dce3b985e095bf)) (q (w 0x5865b281610531 0x29845dfc3a30951 0x12942438ae494c3 0x27a43188bc18952) (w 0x5c436587111787 0xb2c3778bc582da 0x1fa441d8613172e 0x1b2a5e3c2ad0f7a)))) (q (q (q (w 0xe8c3654bc9977e 0x2f36345855a9797 0x6442a986350775 0x48c095853f0a86) (w 0xab44c1865311f2 0x184c0ac82ca8323 0x18d641d86531322 0x8142fd860702c1)) (q (w 0x5b42278bc882c3 0x2e5c16589730dde 0x584309868f0d3e 0x1cc41568635111a) (w 0x5863c987ef040a 0x5f441d8bbf1119 0x148c2cb86cb0d3e 0x17ee227857d0a9a))) (q (q (w 0x2f1231acbc70f25 0x17424b9c7bd0fd2 0x1bbc4b986530496 0x21ec095863504de) (w 0xab43c985870fca 0x25cc37746358e62 0x4ac329497382e6 0x2f1639887e510f6)) (q (w 0x2f142c585fb0fd9 0x9a444b826f0dde 0x18d43f7820502c2 0x5863d482ad0f26) (w 0x11822fdc4710941 0x25f231ac59b0a16 0x25f60b3829b00da 0x1a9a5e2c06d03f1)))))) (q (q (q (q (q (w 0x69c0f946a7873a 0x215c2dd897c978f 0x2f3e57284a89793 0x2f460be844f0229) (w 0x18c25e9c0dd0b41 0x181c4be4bd5873a 0x2f242f04bd7904a 0xb6016884097b3)) (q (w 0x16a2420c1450941 0x1b40fb45e98bd2 0x188e2a6862297b7 0x1294253844715c9) (w 0x2f7e102865297bb 0x16a45dcc1231771 0x2f4e06b8bd297c3 0x5145f1c92b0951))) (q (q (w 0x24aa5f2c4870912 0x2f9e25384a90912 0x179425885510a7d 0x2e343984be98cae) (w 0x192c19f89c897d7 0x4ac2c28bc90fda 0x2944e54bed8f52 0x29d24e5c29b052e)) (q (w 0x29fc12f805714ba 0x15540c84bef8376 0xfca0c8c2950b2e 0x150a14acae9046e) (w 0x7344d94bf1895e 0x25f6095897c9367 0x5ec13c8bc30ddd 0x20ec30986cb0596)))) (q (q (q (w 0x1ea415687bd0fd2 0x1a8c56e884897e7 0x1bbc3f78b2502fa 0x258c36582790b0a) (w 0x2fcc41d87110c26 0x2b763f587a9055a 0x25f63f2897d0e61 0x23fa5f9c7a90b0e)) (q (w 0x18245f98bf5964a 0x216c4c1869f0b72 0xab456e87ed1076 0x2fba56ec7f10f52) (w 0x2fce15682cb04d2 0x1ea43de8add07c6 0x2fde5d28add82c2 0x115426b831b0ad9))) (q (q (w 0x2a41008a0509ee 0x2a3455289ad07ba 0x199c46d889b105e 0x184c30a86171046) (w 0x8c34f4617895e 0x12bc30b859713a2 0x21ec2c387ef164a 0x1fac5fb87ed0a46)) (q (w 0x91c3aa87e70f76 0x5843f887a9055a 0x2fd2011c77b15ba 0x2e943f6887b0b0e) (w 0x8c5f986151136 0x5843de877b15ba 0x8e3f887a9055a 0x25f230bc48113cd))))) (q (q (q (q (w 0x178442b85bb0b16 0x1dec5d287a9055a 0xab45eb861292fb 0x2eea4f3c7a90256) (w 0x2bbc2cb81af0a9a 0x296256ec7bd0a46 0x2e9614c8a59844e 0x1bc03880a30b39)) (q (w 0x18342dc88611052 0x2fb42318473174a 0x192c56e87d7067e 0x9a45eb8bc90d3e) (w 0x4ac4f382cb17e6 0x1ef43aa87e70f76 0x8c3d482ad048e 0x14cc0b0897d0fda))) (q (q (w 0x1f944be85910e62 0x64456f459d8ef6 0x12bc41d869f0a46 0x1f9c1f18bf30fd6) (w 0x1ea415687bd0eaa 0x161c3f7897d0fda 0x2f640b0859d0ef6 0x1cc43bd87a9055a)) (q (w 0x237c5e585fa8323 0x1ef43f486a71256 0x2fba1f1c7ed055a 0x2f2c23884a115ee) (w 0x226c1f1887311be 0x1ea415687bd0c2a 0x5842c384bd0fda 0x69c2d985808b3b)))) (q (q (q (w 0x2bbc257892b0d3e 0x9a43f586a707c6 0x1fbc2ce82cb17e6 0x1fa4446887b0b0e) (w 0x1fb43d482ad0f7a 0x584011819112fa 0x13cc4cd40238ef6 0xf8e0d78b068323)) (q (w 0x12922cec96515c9 0xe9449545b39256 0x25f60be8bdc8bf7 0x8c4b9c9730e61) (w 0x279e13882ca8047 0x83a56ec2710e0d 0x171c0984ba58c1e 0x7e40244bbb8b4e))) (q (q (w 0x2e925e4c06d034e 0x1225d2c185014a 0x25e43594bcb83ee 0x384361497981c2) (w 0x2f6613585a897af 0x2f7603780711775 0x1ab25f6c08103f5 0x251c3724bf38766)) (q (w 0x35436e4907920e 0x7e24a3c3f9171a 0x345b84bf5835e 0x20245584b71834a) (w 0x1b6413886c29563 0x2fe60c4825e97ef 0x1c3a5fdc12b0ba1 0x2c1a5fec7d90242)))))))) (q (q (q (q (q (q (q (w 0xcfc36a41b7836e 0x1c9c138898697ff 0x3843ca49878e7e 0x49430f4c018fca) (w 0x299e2dc8a669807 0x301616d82d509cd 0x50600180050281 0x1d4a603c12b0f15)) (q (w 0x2fe2604c139026a 0x17040724bf9831a 0x169c2e3812c81cb 0x169e17d84dc825b) (w 0x170600780130c39 0x2ada2e3c0470b59 0x1f7a605c2bd0576 0x2b7438f4c0d8a46))) (q (q (w 0x293c1388b2295bb 0x1c0088654949f 0xecc2a14b23801a 0x7bc0a94c0f840a) (w 0x69c55f41ef857e 0x30461d7861e857f 0xd16094834508c5 0x1eda442c8850b29)) (q (w 0x1aea609c7b11686 0x1d6a60ac6c5023a 0x1fd4008800d000e 0x2e063688b80982f) (w 0x2ab63768aad12a1 0x3c4535818f12fd 0x10344b7830b13ae 0x96c20e84ee881b)))) (q (q (q (w 0x30664bf842494d7 0x306e07880f3031d 0x306260ec13908dd 0x222a60cc30b152a) (w 0x2bf44eb8a13176e 0x2a544a1897f109a 0x2bf628284d10616 0x6da5dbc4d11831)) (q (w 0x132c27341b78336 0x275c1f689de9833 0xc2c2124c1f8616 0x6940038b3a9843) (w 0x20ec4754b3b801a 0x214e16b885291d7 0x25221e4c3c90819 0xe4a206c0330836))) (q (q (w 0x47c3d5485390a6 0x39c4a949498e12 0x26940e08b0692a7 0x203c2a788fe8383) (w 0x20a438948ff9022 0x148c35749a592da 0x2c8e38b8b22960f 0x308e30e89770ce1)) (q (w 0x251a5ccc1811731 0x124c5d14947848e 0x2b162478ac48927 0x1a9a1a2c4910689) (w 0xbac04946a785c6 0x130e26184fa8127 0x2ea227dc1830bdd 0x5dc53045ef830e))))) (q (q (q (q (w 0x1156168845494c3 0x2e7a5d1c1771785 0x614101448d891a 0xfce46a83f28407) (w 0xa523bcc48f0ef1 0x2bc5a9429591aa 0x123e2478aec96a7 0x17ba049c32d0125)) (q (w 0xbc53945ef898e 0x2d7c39c45bf8b7e 0x2bb6069896c94e7 0x114625489d308a1) (w 0x274e3d584770e11 0x1aea5afc16f12d9 0x1fda5cfc6b902de 0x104c5208ba985f6))) (q (q (w 0x12a439284509787 0x8640c64451927a 0x17de00085f68e4b 0x24f647589571419) (w 0x30963f584310ded 0x2fba47fc2b111fd 0x1ce2613c1bb1186 0x1ec437b871915da)) (q (w 0x12bc5814aed8fd6 0x23fc38c4c298a9e 0x76c0fb48ff8f62 0x66e0cd83e29857) (w 0x2bf218fca03063d 0x250c5438bb70392 0xac408e82988393 0x2b9449388f287c7)))) (q (q (q (w 0x1af2479c3a51146 0x26ec0f94afd973e 0x2ab6556872e9377 0x2e7e5c28b770e65) (w 0x2d6a5dbc21916b5 0x1d452b4c2d843a 0x179e07885e694af 0x1ed2617c0ef1601)) (q (w 0x177a618c2cb055a 0x2782619c2670172 0x30d602d800b001e 0x1b8261bc0f11355) (w 0x5dc0a84c2f985e 0x64c0cb8b4c82ef 0x171a5a6cc2f17f2 0xa322e3c5e50032))) (q (q (w 0x2ec0d7823b0216 0xf346168a0104ce 0x2b12085c0f1043a 0xbec3f048b39166) (w 0xba41f48222985f 0x61c2a14c3987aa 0x17c4a64c3b830a 0x2fc61d98bf0929b)) (q (w 0x29042098c2f1021 0x30e661c8a78985f 0x26c261ec1d10535 0x1542d149b18172) (w 0x123c3974c3f80ba 0xedc6084c418e76 0xb2c42582989823 0x1fb230cc6190c1a)))))) (q (q (q (q (q (w 0x24aa425c73b092a 0x125c3ec4c438692 0x2ed25c3cb870e66 0x22344568c458372) (w 0xfec2008406988f 0xe741a4899687f7 0x311c079891d0b7a 0x125c3ed4401988a)) (q (w 0x125c3ee44078e6e 0x1a1c45b45bd8e72 0x311c07980050802 0x265a200c58f0b0e) (w 0x2842624c009028a 0x249c4ca84250786 0x124439c4a118012 0xb9c1064c4b8fee))) (q (q (w 0x284662380f31422 0x10945088081152d 0x311c079830d1252 0x2a14002892907aa) (w 0x311c0798401170e 0x1cdc24887f4861b 0xc36200830d1253 0x1d4a200c0050b7d)) (q (w 0x2b9a2dfc611092e 0x16240114a118a52 0x12443ad4a85962e 0x1dc0bf4b178c22) (w 0x31360a2838a988f 0xe42627c4370836 0x10746264c5180b2 0x78c1e34c4d8786)))) (q (q (q (w 0x3c6288c4c98a7 0x3c1e18145083a 0x106c4348926989b 0x311c5c34c51801e) (w 0x9740fd83c6988f 0x1afc24583f50a96 0x12a41818a45188e 0x2534628841f0942)) (q (w 0x31342c4800f01de 0xc340788b171252 0x8542b04c47970e 0x31462ae89a08ac3) (w 0x7dc0d781d916e1 0x158449486c100ae 0x514493841f070e 0x313462383a3073a))) (q (q (w 0x3c49485850d3a 0xc340788b87162e 0x246a2b0c587150a 0x311e1ce81450786) (w 0x152c21e843710d5 0xf34500886b985a 0xd344e04c2d843a 0xf0c2a482f3126e)) (q (w 0x1fc4c449379146 0x246c1a6838f1313 0x1a746168b17126e 0xc344948c470b0a) (w 0x2a142b0891d1146 0x15862c38b870b0e 0x24de39c88d90e79 0x21d643a84950c21))))) (q (q (q (q (w 0x27063f584950e71 0x1a3c20288db1519 0x23dc1fd88371086 0x1254279873d119a) (w 0xb0c2cb43fb9196 0xfee1fd884a880b 0x65c077828d17f1 0x267a542c30d0326)) (q (w 0x2a342b682f50756 0x208c46d882f12f6 0x13cc257869f0d4a 0x24dc24887fa933f) (w 0x1cea49bcc4b11b2 0x5fa616c7f90922 0x1b440a24c4d8272 0x282a62bc3a318ab))) (q (q (w 0x2ccc4068c59933e 0x200462dc809100a 0x20344cf859498bb 0x317e29188091666) (w 0x1f82630c43d1739 0x125c3ef4c63892e 0x318c39e4c658e76 0x319e1d58a8c98c7)) (q (w 0x31a612683c11339 0x153c54688fb106d 0x23ee214843d1192 0x2a3262cc54f18b1) (w 0x25122cac59510ee 0x319c20f48778876 0x31ae1f7811298cf 0x31b63fd84910e79)))) (q (q (q (w 0x15844e083fb0045 0x136a1fdc58b0b1e 0x9841338269034e 0x11bc02a8743016a) (w 0x313c1c582f5082e 0xc344938349071e 0xa4c42144db8852 0x2ccc25788d90527)) (q (w 0xe2a637c809100a 0x136c638c2d505ae 0x13cc214858b18de 0x2ccc291883289b7) (w 0x52419c4f3100a 0x20cc0a2800f0026 0xc3426d83950746 0x136e21b84290b16))) (q (q (w 0x58c48680cf1451 0x198c32e88570cd2 0x69c30584dd03a2 0x2d438f82670562) (w 0x154338809b026a 0xbd420b846f0236 0xe3c627838b00da 0x129c1ac834902da)) (q (w 0x148c0a28927095e 0x1f5440c86fd0f6e 0x205c39f876d0fa6 0x114c18684db101a) (w 0x10fc1b9858b0b1e 0x31bc40640cf886e 0x12641c582d5123e 0x10a42c580cf08d2))))))) (q (q (q (q (q (q (w 0x19fc13040cf8876 0x1d0c09a80b511fe 0x313c20b8a3500aa 0x249c1a4838f0716) (w 0x10a42c5858f061a 0x1584408854f1002 0x170448f814518e2 0x10ec06788131002)) (q (w 0xfec2b0830d086e 0x11bc6268a84819f 0x108c20f80ef0706 0xe8c1fd85e70782) (w 0x51406784a50942 0x33c25083a30da2 0xb6416a841e82c7 0xc0c62d82f289b7))) (q (q (w 0x11fc23e8467083e 0x58c26d858b08e2 0xfec06784db0ac2 0x12841d186d282c7) (w 0x119c35a82f289bb 0x200426e847f08fa 0xfec06784db02c6 0x58e158870e819f)) (q (w 0xce423787a71812 0x210c46c83ab06ee 0x153c257842911f6 0xbd446d8c6686ef) (w 0xe5429888550ce6 0x11c42cb83770942 0x153c62c8523133e 0x318c46484f3095e)))) (q (q (q (w 0xfec06785bd18ca 0x162c2c78561061a 0xdde24a86bc819f 0x24ac25083a30046) (w 0x163c45c88b10d4e 0x4e400a43fb819e 0x3bc1c1846f02fe 0x5141e08423083e)) (q (w 0x2e7426d89190746 0xfec21e89a30bce 0x24ba09cc0cf061a 0x22c40a2892b03da) (w 0x2e7454741ed9172 0x11a40f6843d083e 0x4e423f847d08ce 0x4e60678561061a))) (q (q (w 0x2c120f6c4db18d1 0x24c49784a108ce 0x2aa426d81ed05d2 0x33c09c888d080e) (w 0x3c458b40cf8ac2 0x21ec1868869084e 0x4c58b4139970e 0x28ac61641ed801e)) (q (w 0x21ec1d58417151a 0xab436243fb970e 0x1706134883109bb 0xd2c2e085f5078d) (w 0x69c61682650b1a 0x106c42188c7095e 0x236c1fd813905ea 0x153c2b6868f1046))))) (q (q (q (q (w 0x249c0a284a702da 0x2e1c43d8429086e 0xc340f68c6d1252 0xf1a09ccc4b09e6) (w 0x20bc4cc43fb94a6 0x67c0cc86770382 0x2b9c29085290a62 0xd4c0f183931056)) (q (w 0x312c279830d0b22 0x12841ce83a3072a 0x31b42a78b870272 0x2a320e0c561019e) (w 0x2a22294c52311ce 0x16340f181c1083a 0xf1458b8529185a 0x312c279887b0756))) (q (q (w 0x4e42508145072a 0x24a418681ed170e 0x15840678c6d0a9e 0x14a662985908383) (w 0xc340788b17170e 0x158409c81c10846 0x2bc2305c0cf10f6 0x182c2c68c2d095e)) (q (w 0xe540e0841f05ea 0x31b443d81390942 0x33c62584f30ac2 0x26457e85c08273) (w 0x231c0d3826512ce 0x313c34782f51046 0x15b4177848906de 0x126424d892713c6)))) (q (q (q (w 0x153c2798429087e 0x30cc0f88ae68383 0xbcc07884b906d6 0x24b41f5896b071e) (w 0x314c58b436b8b1a 0xdac25cc42301e2 0x3164616858d0382 0xc340f6813908e2)) (q (w 0x2e1c4948c6d10ee 0x1584067887b1896 0x5141f584b886d7 0x30b42c681c106d6) (w 0x312c09c847118b2 0x2e1c43b8c6d1252 0x33c0f6856110f6 0x14a458b4139861a))) (q (q (w 0x9341f6842301e2 0x15845c388771342 0x4e4462843d1252 0x70618680cf10f6) (w 0x774032813700c1 0x13c4516800d02fe 0x30b4257852310aa 0xe1c58b81c10b1a)) (q (w 0x3c407782f50706 0x108c20f83950746 0xfb42b189a3153e 0x10f44d0824d07ea) (w 0x21dc0f68139118a 0x312c5c3892918da 0x158418680cf10f6 0x1960788a7a80c3)))))) (q (q (q (q (q (w 0x1ca439e8a090db9 0x10a40838023092a 0x11ba067c8cb02da 0x2cda083c35112e2) (w 0x33c4568a7f1366 0x163c2c58587097a 0x129c250887b00c2 0x99c0dd88ac819f)) (q (w 0xf4c05980b90273 0x706030887b0b0e 0x21d405780b50271 0xc340e0810708de) (w 0x22c44958349088a 0x18443d88b90942 0xbca05ac0cf111a 0x2d423f847d0e0a))) (q (q (w 0x223445888b910f6 0x30644bf40b580c2 0x4e616b8c42819f 0x28ec537818f150d) (w 0x306c1c641c18616 0x28ac42684bd031e 0x70421e843b124e 0xc2c1c882d700b2)) (q (w 0x13441868a951116 0x16fa0eec0b500c2 0x1ca21b5c00f0026 0xab41c6c7a7092e) (w 0x161c2c78c631062 0x5b421488c904f2 0x128421f8b6d094e 0x107a1e9c1dd016a)))) (q (q (q (w 0x249c179830708ce 0xdac1e9847f08fa 0x2d4030830d080e 0x206c50f43d383ba) (w 0x11f4179830709fa 0x2e744d184db08fe 0x2d403083d3087a 0x1af205ac1dd170e)) (q (w 0x22da0eec6c9092e 0x22da1e9c0610376 0x179c2df83d300ae 0x2e1c44680b5093e) (w 0x2bdc53f43d3861a 0x33c20d8aa710e6 0x12f41e984a5087a 0x2e1c44680610b16))) (q (q (w 0x119e57281dc87a7 0xf4e5c3858707a5 0xdac1e9847d08cd 0x2d41868407170e) (w 0x12e61e0814487a7 0x72421e89d709b6 0x2a5405a858b097a 0x14a61e9806109a2)) (q (w 0x275c0e48a6b0af9 0x12f428b83fa8ac3 0x307c0e084250ac2 0xc2c29481ed124e) (w 0x184268830d152a 0xfee05a83d3073a 0x145e3d484950e51 0x6ec277838703f1))))) (q (q (q (q (w 0x1841e980b5115a 0xfec43d858b097a 0xf2421e881a87f7 0xc2c2688a9507f6) (w 0x275a1e4c3d300c2 0x7b40a289270786 0x13441868a950792 0x2d41e9839d00c2)) (q (w 0x161c43d406187f6 0x6da030c3fb00c2 0x125c3c840b59366 0x2db20dbc0610e4e) (w 0x10fc0b6854f140e 0x128425388c90852 0xc361c6888d1346 0xd5600580af06a9))) (q (q (w 0x11ba1b5c00906d5 0x2b84057835506ca 0xd5644680610846 0x19e4127895b0a61) (w 0x1a4c34486850c06 0xf041aa43c984e6 0x127c0ee8ae512fa 0xc341b58407111a)) (q (w 0xd56631858b0b1e 0x28c26084f908a9 0x2d9429f8a0b0a62 0x180c46d889b0cf2) (w 0x1a6434786910d2e 0x153c13983c90ae2 0x249c4648b6d06b2 0x1294214843d087e)))) (q (q (q (w 0x22341fc840706aa 0xe540db820506d6 0xe3425e830d0a46 0x162c6328c630b1e) (w 0x15341d389a086ab 0x30a458181dd1192 0x814203888d055a 0x12bc291838d036e)) (q (w 0xc341aa8c650b7a 0x776631858f0b16 0xc3627881a709d5 0x6da1aac8e30b2d) (w 0xd24493438d84e2 0x9c4372434985ae 0x14841568a0706aa 0x2240bf435580c2))) (q (q (w 0xb544938371029a 0xd241c7838b08de 0x2002044c43f094e 0x153c1aa808918de) (w 0x10fc253816d0852 0x162c25e81dd0392 0x6ac3c4414d887a 0x265c29381990386)) (q (w 0x53440683490112 0x7740e4858f00c2 0x22621e858b097a 0x1a64036811b1155) (w 0x3442b9838f08de 0x1e7c40c834904e6 0x202437d873d141a 0x10f421481dd00c2)))))))))) (q (q (q (w 0x21741c5414d887e 0x1edc1a484af0a9e 0x2243d787b10f66 0x7240a684290b1e) (w 0x10f42c584bd03ba 0x2852044c4a702da 0x2260ee808908d6 0x12543938271121d)) (q (w 0x245437f414d80c2 0x41c2378611026a 0x265c03084950e4e 0x180c1378b64820f) (w 0x41c1d584110c82 0x251c36e838b05ea 0x5344658139089e 0x145c24a87270e7a))) (w 0x18404481611162 0x226214858f03ba 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80274013634694),(14,6775131975356348764950071230414920),(17,14362820694),(22,1049465169229701263),(32,62871522074282909435568268),(36,1425502),(43,11745411211),(48,1499231),(50,69521315270132644193656966),(53,515044718237942536394796777608),(57,23576488605835282509545478),(67,6899906540717149864070),(68,8929215044004532060255),(73,136905439715529),(90,8929264587446643253417),(103,1117019716349272262),(114,118477903405421912725274630),(124,117659959230615),(125,1026919683100868776),(133,74962366902101368617779347),(150,1338782645162543749576811622776838),(156,9187505489833484738763),(158,8080547705428576125083),(160,119857237680263),(161,119859250954395),(162,1026937277300465858),(176,117660227911766),(177,927827290380279867),(187,56825306493165181198278796),(196,873790146729820294),(197,873792345753075846),(198,873796743799586950),(199,124804368777350),(200,1693419988130259005),(201,873791246241448070),(202,873793445264703622),(203,873797843311214726),(205,8929061902373466005673),(210,107214464712872),(213,1067481767030939814),(214,161635054706694),(219,13825204278),(223,8523413684433464967302),(224,69823436044572409723961478),(227,900811744359817350),(228,9150675058678522634447),(233,2435231450148756340742),(234,163834346430474),(238,1089992070801244255),(241,129206509232267),(242,1053944578862850186),(243,1053944579064422538),(244,103915594293390),(245,36272091640017462015500322),(246,119859854753887),(247,544750745893543643508466991252),(257,30225580726326077035724806),(261,30225285555901250278801426),(262,16309092526),(263,11289920815357093109778),(264,1103498469489172659),(269,127005875363979),(271,616567893005251421379734683830),(272,1089971177462849682),(273,69521204589668203077222534),(278,12507189738243388162054),(292,113643491678315715204898855),(294,75264561531095614666473672),(317,9150125523854927757336),(329,515045622718517791443739410507),(330,9187568546273367056551),(343,1414162722278776874),(348,4243215057748501389391),(351,127008760193063),(367,14942313105852063088706),(375,113813212414112),(384,12027736550504451858438),(390,1040455772024938535),(392,65894353330339971014918343),(393,1035941177416278150),(394,318542515164977365302380361366157202210950),(399,4237642502640841575404974045994401460189036578),(405,1121529912375042229),(407,136903225057464),(409,1094503917571219657),(413,2028466291749516073564784185065478),(418,12765628834200420605963),(419,12175256455500821782538),(427,1053962173263995018),(437,13826023519),(443,9664454743),(454,113257818611769),(461,30226244908204568443682882),(477,12470404365078758055954),(478,12470512451469814947858),(479,12470512453668838203410),(483,14631157855),(487,1089990970954121427),(488,981902380739747986),(490,1089990970819895442),(491,1089990970954113170),(497,1414162721943052317),(505,9187568546273367064743),(512,8929206034601757237383),(513,299616552599009877521965965362),(514,208914994790457),(515,15369617503),(518,119310837670039),(540,118211795427475),(544,9187568539678377894089),(552,614088989689740372977409851544),(562,66801232180508277658476742),(563,8412670175645349199967),(577,8412710713539151020189),(578,3911160132179350274058),(582,827014676888993628745944915982),(583,12765628834750780792858),(585,12322888959833724805134),(600,194620672491619),(601,194621209362531),(602,224308023345251),(603,1121523315976298665),(604,68916852360328080130695362),(605,16242229475),(606,16242262243),(609,4427691511731091570722),(621,14497276099),(622,12483428413),(623,8597223194671640666322),(635,299613227610234533880162320418),(637,450391852064268298),(639,1657384043480326221),(641,128108541313192),(642,1117019716348870822),(644,202317119479885),(651,117660227199034),(652,16242204843),(654,129206240796814),(668,14020043460559512240179),(672,940939013525358918276846411805),(683,4464639046922329931810),(685,13724918087124272185396),(690,1103514964042612871),(691,136355885252788),(714,35063092006408789804417106),(718,68916741652839290323050641),(719,3473502),(720,14351864145614343323654),(721,8486466158039661658246),(722,14499438098204019736582),(723,13208332681419566997542),(724,213311967100962),(725,34458075469069042502090770),(726,14942159955973048975366),(727,15089733908562725388294),(728,224856839192610),(729,9187505490382368030880),(730,3449143),(731,31133455732197912253612054),(732,3514655),(733,3547451),(734,126457662455903),(738,3547417),(739,247607957051754753504219119631),(741,3318043),(743,3547421),(744,423355959239458838),(746,238048294404128),(747,23879015370781403396653070),(748,1121530462063755417),(749,423355959239426062),(750,216060746170402),(751,8929061901822569136274),(752,3539038),(753,3187043),(754,222108060123170),(756,162184676409378),(757,215511124467718),(759,66528306053219),(760,8523422700980246069390),(762,113813010899089),(763,1338782651207984607975840436797446),(764,7626953603620156553556564944281622),(765,9187505488733436133521),(767,3121473),(768,1058466322848465038),(769,3547447),(770,113809252556943),(771,3383611),(772,3416379),(775,11326598117525976858630),(776,80273610948638),(779,120410483171473),(780,129361814882669232803545114),(781,3547457),(782,1035908187906162790),(783,2028448957264014187361744988487686),(784,2028466291749516060052333485178886),(785,1666466566462398514),(786,15052993570294320398402),(790,3481935),(791,3514703),(792,1026940025743884441),(793,14021218916007389134904),(794,7708172336237054321208571025776666),(796,3383639),(797,4219253764885110406635521900691482),(798,3449175),(799,3514711),(801,118761684885527),(802,2842911),(803,3039579),(804,3514715),(806,247616118703174372530829410332),(808,1089951383434608754),(809,423371354281492506),(810,702641815480746012),(813,1117021357562339383),(815,3449191),(816,11585073225236054728730),(818,932341339932188702),(819,3383659),(820,3416427),(822,3481963),(824,1116972981198831736),(826,522476937382953040),(828,3481969),(829,51681006338090),(832,208923651833916),(833,3449203),(835,73146875099735434166681735),(838,1053922586415644778),(841,1666398390298755122),(842,1040449725315760270),(845,125903880405126),(846,15705358563),(848,4280068013498871275549),(849,544998783139414076),(851,1035948325181448397),(853,58830852178000),(854,1558295504352436253),(855,63778922938460),(856,3440734),(857,10551929453568162258970),(859,27808651491856696322809878),(863,8154384220769223819403),(880,684627416971264024),(897,481935743771099215),(913,396364600662482975),(914,7158178974346951868550),(928,86441664338046867269173273),(929,7932924192900087103622),(931,819735405792378934),(933,837749804301860922),(935,122408203798455938494070850),(937,927821796849270862),(939,963869287847886934),(941,981864992377716826),(943,114363102478407),(945,27506272499040244306853919),(947,100949254004974105169363023),(949,202317321011280),(951,1950089428668399638),(952,86441553801710807428620317),(953,423371354281426970),(954,118211594469399),(955,9187505488733436240066),(956,409871001766641678),(958,66801232180508277658476745),(959,224856839266338),(960,104575551798932480008347677),(961,116009685147786),(962,232760536037143348928926007322),(995,972895730904776839),(1038,196819561537571),(1039,1026942225639678146),(1040,113813011112078),(1041,3383655),(1042,3383583),(1043,2629919),(1044,10551947470165694996502),(1046,932357836364963985),(1047,3449209),(1049,614091408131742918753139753040),(1050,13892706439),(1051,1693419988130259032),(1052,8486484160886587252763),(1053,3383390),(1054,3088695),(1055,544999332895195192),(1056,8412706208291061620930),(1058,3481959),(1059,4243233078744483151910),(1060,544999333499224152),(1061,128657222615135),(1062,9150625517433353994438),(1063,972895730972352647),(1064,12618090908207934595091),(1065,8412692695292820635790),(1066,3984965150913935835206),(1067,3547423),(1068,1058448728514674830),(1069,3506270),(1071,101167351095319),(1072,10551947470165694996494),(1073,113812742217870),(1074,4206308038458818846738),(1075,1396182408629731366),(1077,601707171408358357520178626707),(1078,1711434386102509621),(1079,118211527385238),(1080,2629947),(1081,1044962122311065775),(1083,1089990971021189321),(1084,70730683825120790760251596),(1085,14631485535),(1086,707150362641645626),(1087,3383643),(1088,2842939),(1089,2580767),(1090,190773052932188),(1091,30226244885683271100694562),(1092,8412710713539755106498),(1093,1040449725382910154),(1094,14362984543),(1095,2629943),(1096,2810143),(1097,111612175433867),(1098,2547999),(1099,1117010367546572857),(1100,1040432131183337622),(1101,3416445),(1102,14315123807345938333762),(1103,1053905541636317214),(1104,129205167055014),(1105,14430003350),(1106,18136064262251954405949466),(1107,127005875363982),(1108,3416411),(1111,1035945575462789254),(1112,15369683039),(1113,12802522322347705884742),(1114,12618090910408166268998),(1116,14362894431),(1117,1040432130981970062),(1118,1089973374874959933),(1119,118210788794518),(1120,128653330300989),(1121,15503745190),(1122,136354072559711),(1123,1612355193964904486),(1124,136353267253343),(1125,136353804124255),(1126,1089999759597133854),(1127,113812004266123),(1128,972895731307430035),(1129,1035930179346415643),(1130,16711983288),(1131,842274297670213779),(1133,3383667),(1134,113811198697502),(1135,208914390679612),(1136,118761685803158),(1138,522468138336845856),(1140,3039543),(1141,544992735825428536),(1142,4464634542775094444088),(1143,102816082665614),(1144,2213875032012842336282),(1145,8412683686441143943313),(1146,30225580694789332557447174),(1147,136347294523422),(1148,3416435),(1150,571996609764109550677930729494),(1152,136128068501605072126751667825461470355474),(1153,117112150016144),(1154,226506576724028),(1155,136351656902713),(1156,2213875032012305465370),(1157,208914994782300),(1158,199018786078794),(1160,1693419987257720888),(1161,96218408665131),(1163,186373932220450),(1165,8412683686994054316182),(1166,118211393167510),(1168,8412710711340798935190),(1169,8412710711340798976150),(1170,96217670467723),(1171,1026940026482163906),(1172,15369715807),(1173,1121521666105114818),(1174,1026942225236975816),(1175,9187568547375831777492),(1176,1026942225773822146),(1177,9187577553475574890696),(1178,1914089222441615402),(1179,599232500292077304751246213194),(1180,1121529363693240532),(1181,14497194144),(1182,74962330076133125312413752),(1183,299616854276976882329386909730),(1184,119860257620124),(1185,1044962122311327951),(1186,8929206035155875651785),(1187,83568722632727),(1188,8043618171433854951451),(1189,1058466322915647686),(1190,114363102224523),(1191,11409686670),(1192,10551929440923711389721),(1193,828762948898070675),(1194,1414180314733232157),(1195,544998783139381304),(1196,423388948615282714),(1198,2028466290842674116885172300431366),(1199,9150422813659485626426),(1200,136903627784342),(1201,175925618802717),(1202,118761551675549),(1204,104576031414278396255133725),(1206,86441664356061815668711446),(1207,1040449725517127830),(1209,14362001441),(1210,1711427238203187229),(1211,544992186069614648),(1212,26296202859679909463449626),(1213,1612355193965133894),(1214,1026941674339901585),(1216,837771247530205330),(1217,3407966),(1218,226507180834876),(1219,9150404767373192331294),(1220,13892706443),(1221,36574027906474746008993826),(1222,2842718),(1223,423370803921633306),(1224,423369154989801494),(1225,3984920108318981578781),(1226,118761685926023),(1229,1693419988130267197),(1230,69521204589670402503540930),(1232,9187577553475574882504),(1233,136903963369680),(1234,708167594684214036332414230550),(1235,544999333834850398),(1236,111838699131638170830815314),(1237,842273746773524627),(1238,1711434386572542012),(1239,16617114724944771795730637837180223498),(1240,116010826260627),(1242,7969822186296669536289),(1243,70126220951341723301773506),(1244,10551929453568162258958),(1245,1053944579131539622),(1246,14020647011086079066172),(1247,36272091640017462015459362),(1248,126458199326815),(1249,522480785271013458),(1250,12765628834200219279389),(1251,27808651550416138681237526),(1252,12765561280205473407007),(1253,777460802746696892727100358698),(1254,11437373169657520209951),(1255,4462635249165255837419295248351370),(1256,175929981050912),(1257,981886983817895994),(1258,1089990971021205705),(1259,1040450275608510671),(1260,3948026620171965292614),(1261,1441184320109936669),(1262,1711543786435682336),(1263,8929206035155875692742),(1264,873794546387083410),(1265,1026942225639629000),(1266,119861331779735),(1267,1441218405239021600),(1268,13758603409),(1269,122407096840658888262115334),(1270,1666456668710273139),(1271,16617195862012035748447704936427544591),(1272,7674768860558251925646),(1273,1026942224498704541),(1274,972895730301067417),(1275,2028466291749552967052931537059858),(1276,1049465170907709608),(1277,1666466560019808338),(1278,12322848430735546228806),(1279,118207567044679),(1280,1094493471136735379),(1281,4021768550024229584930),(1282,1630361895557636173),(1283,4464634531776957775897),(1285,1711434386572664924),(1286,1117025763930816617),(1287,1040450275608019079),(1288,8671005654721527906474),(1289,8929264583050610270409),(1291,127558852821063),(1292,3763586179589405425670),(1293,70126220951343373106135234),(1294,940871003552695536950345957410),(1295,9187568547375831818456),(1296,127008761233513),(1297,175925820325920),(1298,1711431087567896661),(1299,828762947891413043),(1301,1058460275534569670),(1303,1745070),(1304,86441553801713007995387935),(1305,8634058129426297249993),(1307,13355924648406880313355),(1308,1089990971155439762),(1309,1040450275608486035),(1310,1040449725315375251),(1311,1612348596895367238),(1312,12618090910408166268950),(1313,968382784086392978),(1314,8412688189493700214941),(1315,1441184319908610073),(1316,8966090515553747280019),(1317,1020099166066959874543889907746),(1318,1058459725644292241),(1319,9150404814659709632569),(1320,96218408689799),(1321,932356186829086859),(1322,981904030141407378),(1323,129204361502859),(1324,4206308054402073018419),(1325,70730204160228680669446282),(1326,11745288327),(1327,120960171901073),(1328,8412647649397586469009),(1329,8117409665079062012051),(1330,127005338452137),(1331,15827716260403152658446),(1332,96218677100583),(1334,13651113095330338922551),(1335,7969961822627082592394),(1336,11745214503),(1337,1035941169831927838),(1338,873796744135131270),(1339,579425458483194356600140841094),(1340,8486470663288824971398),(1342,1715937986267111480),(1343,1040432681274695830),(1344,7158124910807975280774),(1345,936862533691752587),(1347,1040455773166624934),(1349,1058466322848276625),(1352,15369437304),(1353,11437499272096421175334),(1354,125908511481958),(1355,8412692696942356586638),(1356,128107534688406),(1357,127008760782983),(1358,1693419988063158328),(1360,32644945156215159615086621),(1361,1035947225669755014),(1362,13651113095330943262770),(1363,1687726),(1365,12617969311018801094687),(1366,708163969013839111175342243872),(1367,127008761045127),(1368,1089970077414260850),(1369,1026919682832433320),(1370,56826413423925238221193362),(1371,98967590600734),(1372,103916399616166),(1373,8523413693231168536710),(1374,851283146326794409),(1375,127008760971335),(1376,995415378779332754),(1377,4206317070949995151394),(1378,12322906976431257542726),(1379,73450730012249808406995078),(1380,968374537145409671),(1381,1089984367642452046),(1382,981903480250957980),(1383,56826413423925238221193367),(1384,8486321992267675230262),(1385,842269348727054478),(1386,101716571005070),(1387,995390085313699978),(1388,121510666248348),(1389,15704367134),(1390,1116992773615460380),(1391,58830449524778),(1392,7969961829223346929810),(1393,96218610016391),(1394,1026937277300359313),(1395,1062978720112394410),(1396,1121530463070388391),(1397,981843547941068830),(1398,5801338663746843256998559864307744),(1399,7637825846010816356518),(1401,4908912642396202648349303235002568),(1402,136355079987368),(1403,15638143161),(1404,9150548930945954291766),(1405,118761685573767),(1407,117112015798416),(1408,6752183951195412414550),(1410,70428415467721786926940354),(1411,63778855829596),(1412,941344690761965702),(1413,114363102257291),(1414,15771516958),(1415,128104850071694),(1416,8634058125027780444298),(1417,1121514518809747640),(1418,8412683685894341279904),(1419,981864992377716831),(1420,9187568546825404866761),(1421,13208386729564038815782),(1422,128106460790951),(1423,1117021365884239977),(1424,4624869764775942602002249773301894),(1425,810742502202245148),(1426,1089988765688963158),(1427,13355924648408021327914),(1428,1094498968359288949),(1429,522467590057222173),(1430,968375087236792473),(1431,13651113095330339184727),(1432,8412710712440646025373),(1433,136355684065397),(1434,9150675030637351862389),(1435,9150625516330956480680),(1436,8412557571359201657000),(1437,1026919682631073959),(1438,1089990967061004381),(1439,1116992770998689846),(1440,616568195199830857885591208136),(1441,1693419988130259000),(1442,1094495120471548039),(1443,208914390679581),(1444,102816082436235),(1445,68915671629080378624761991),(1446,614083246406513842272831848534),(1447,15771058206),(1448,102816082665638),(1449,85222285762590),(1450,101167351849095),(1451,968374535332282392),(1452,1878064824006230066),(1453,968375087236792467),(1454,1040432681274720431),(1455,86441664356061265778647062),(1456,16308322334),(1457,7626485627525405692322358319546402),(1458,11437499272096421175318),(1459,121506236194840),(1460,119856968753176),(1461,8412670175644543549464),(1463,1053941280395296874),(1464,1026919682631098536),(1465,927840490828922958),(1466,828762948898177171),(1467,981870484633411611),(1468,708167594684214036332414230542),(1469,8486484121854260568154),(1470,264946977058585753522872246294),(1471,963853886832238615),(1472,98967590600848),(1473,8633913992245572386954),(1474,85768014356507),(1475,14631419999),(1476,6862891406993494630427),(1477,963872585039691799),(1478,963870386016215063),(1479,1035926881885814886),(1480,1094495120404390089),(1481,11437373169657520111647),(1482,86441664356074460052430873),(1483,1441184869798633497),(1484,222109201014823),(1485,7932973744041330139274),(1486,16711983320),(1487,119857236893723),(1488,126454038577185),(1489,1026927378205712529),(1490,282270278373146871828672757766),(1491,6863017558368784269427),(1492,8486484108109022879815),(1493,161635054706711),(1494,9150625516330419536014),(1495,1914089222441812010),(1496,113811198918795),(1497,8523413693231168536719),(1498,113811198886023),(1499,968376736571383955),(1500,117570471193471488694116358),(1501,1825580289944514897476308764278790),(1502,136905573728409),(1503,118761148645521),(1504,8412688181794434162833),(1505,6937153602757642903437406078885910),(1506,11745411087),(1507,11745443879),(1508,6308552719),(1509,11409670238),(1510,15053083660431359901748),(1511,8412688191692320538769),(1512,9187307295161499943057),(1513,117570471175457090184601610),(1514,8412692693643553161369),(1515,819734302857355287),(1516,1747451634826797090),(1517,11745443855),(1518,14955417426364607916704153666395979791),(1519,4243174508307478405146),(1520,247607957310049702933336121350),(1521,9187505483785298264224),(1522,75264044981717607803781277),(1523,9187505483784626897053),(1524,8195009592078595304595242908794914),(1525,963870386016665623),(1526,932341341542989959),(1527,1040438178900009135),(1528,111829881547431942942285874),(1529,12765664862997775114269),(1530,100617059377294),(1531,136351656837177),(1532,7158165463545855164550),(1533,3468397745861227175958),(1534,8043708243427744768027),(1535,1053921483749449803),(1536,8043744286519219970071),(1537,136128068440738034159215693611858126782470),(1538,15571148995),(1539,6863008500583537827867),(1541,851283145185796126),(1542,128656685768782),(1543,111829881506892948957519927),(1544,19109680895795185690677187267669344262),(1545,113648177664765879021682744),(1546,837755302261809179),(1547,981883686357368922),(1550,8117553796212875042955),(1551,74055635715979087561023695),(1552,1040450275608486038),(1553,614087778107247297472865435704),(1554,8486466127797655748697),(1555,127005942538415),(1557,129204361732238),(1558,128657491050591),(1559,6937183316948720518830955654995990),(1560,11807006180546168946720),(1561,8929174493463661822102),(1562,11745321099),(1563,968376736504135827),(1564,599232500292500697545736077446),(1565,203417369329699),(1566,11585037196439035527179),(1567,8486466158036507517062),(1568,104580717400684026562592794),(1570,113811735830663),(1571,73450656225275166661820566),(1572,1026937277166207111),(1573,126458467762271),(1576,75264598424583762018476232),(1578,954878033860771984),(1579,116562259992770),(1580,7932644950479119114332),(1582,74962330094207456266346588),(1583,74962330071681203604086876),(1584,16711983319),(1585,133054732320863),(1586,128656685744223),(1589,65289853522512868277403784),(1590,133055537627231),(1592,13960339651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577759,get4 s2577759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246c004801301e9 0xb641ce8061028a 0x20cc4064107828a 0x10dc0e481071002) (w 0x10a425e843d087e 0x9cc2014107872a 0x23dc39f86dd040a 0x1ddc31887270e7a)) (q (w 0x22e44588517092a 0x2241ce810702c2 0x162c2c781dd00c2 0x11bc53b8a2e8113) (w 0x41e20f83870706 0x163c03083c1132a 0x2240ee84a10b16 0x136c25083a318aa))) (q (q (w 0x2242c584bd0392 0x275c083413583ba 0x2e740a283c1132a 0x163c03084db026a) (w 0x2240ee84a10b16 0x41c1bb8160820f 0x163c04484a10746 0x1e4a044c1dd00c2)) (q (w 0x41e0308727092a 0x2c942a784950e79 0x1c9c2488794826b 0xa4c49b414d80c2) (w 0x312c257854f170e 0x10a425041c398da 0x2e1c43d81c90386 0x12f40448c2d118a)))) (q (q (q (w 0x13641248aa48387 0x19dc41188db105e 0x13cc25785310ce6 0xe540e485231896) (w 0x21ec61684bd0386 0x23142a7814d170e 0x249a0e1c08918da 0x7020eec2d70696)) (q (w 0xb6c1a981dd109e 0x1b12124c1c91116 0x129c0b6858d140e 0x7b449383c7149a) (w 0x10dc0ee8b691892 0x24a443d8429087e 0x124439441dd970e 0xd262c682938f56))) (q (q (w 0x1a6430d82cb055a 0x128c0b682710ade 0x92462584f303ba 0x5344948b8710f6) (w 0x70c63688c50a9e 0x9c40a641c38112 0x1b3424886bc83bb 0x2245c381c30746)) (q (w 0xc408280f48387 0x28ec54384250afa 0x2e1c030830b183e 0xf1a018c87b087a) (w 0x9a42db81a703f2 0xe1c42a84f10b02 0x246c20f80cb05ea 0x312c49984af07da))))) (q (q (q (q (w 0x30b425e85230062 0xe54049814d18da 0x10f426d8145073a 0xd565c3892910f6) (w 0x1a5428d81f50d81 0x41427080f50056 0xc4212857d0af2 0x1841858c1f1476)) (q (w 0xc65c3887b087a 0x2e1c4fc8b0f078d 0x76c56a8b7086ef 0xddc2c083c703ee) (w 0xe0c43d843d1252 0xfb42b1841f070e 0x5141aa80311266 0x24c25283a309b6))) (q (q (w 0x21ec0e1843d1346 0xc60448929170e 0x41a044c00903d9 0x251c5f5410784e2) (w 0x7b62c380308387 0x32c301882f0bf1 0x24344b7866f0cd6 0x33c19c84ad0a8e)) (q (w 0xd56214888b0616 0x6ac0f981e506e1 0x231c0d3820d1616 0x94a0d5c38b05ea) (w 0x2c5c0d383cd0eea 0x7dc04081f30712 0xd3428981cf041a 0x208c33381ab0672)))) (q (q (q (w 0x244434c868f0c06 0x162429183551896 0x10a46168031170e 0x24a404489270876) (w 0x231421f8b6904e6 0x7b40a6887b1346 0x21e41a681c08103 0x20425041ab9116)) (q (w 0x15bc0fe8b288103 0x180c417827104a2 0x13cc298867d0cee 0x1a746288523118a) (w 0xf0c06589d71896 0xe740a28c47124e 0x30b404083950742 0x2240a68929170e))) (q (q (w 0x20601881ed10f6 0x213c44583530381 0x2042c2803083cb 0x148c2ca85bc8063) (w 0x16041d5854d09fa 0xe344648b130afa 0x9a4631803108e2 0x94c186856e8103)) (q (w 0x1aa43528603105e 0xc1c2128a0b0196 0x31940db803108e2 0x29f450541b78a9e) (w 0x11c42a781b70b7a 0x249c632847d05e6 0xc423f836b080e 0x5fc0358288836f)))))) (q (q (q (q (q (w 0xc4240847f00c2 0x41407a80030056 0xf2c2ca854d0afa 0x140429185bd0756) (w 0x13f45828a99066a 0x12a40db88c9125e 0x12f4631847100c2 0x11f41798c650102)) (q (w 0x11fc1b58407124e 0x228a035c58b0062 0x249c004801301ea 0x20343ea82f28103) (w 0xbca0dbc43d0876 0xd3c25e41ed8efa 0x202106c1c91116 0x11fc238806118ba))) (q (q (w 0x162c21f843d0062 0x206035843d041a 0x3172106c30b08c9 0x8342c581ed173a) (w 0x11f423f847109b6 0x161c018806b0102 0x101c1b5846680d7 0x206018806b08fa)) (q (w 0x2a542c58c5f16dd 0x68c0ce81a1173a 0x126423884db1112 0x161c03580310102) (w 0x1a4444d890a80d7 0x41e03581068103 0x162c2b780811095 0x4d423889c109e6)))) (q (q (q (w 0x23b2040c06b0062 0x212c273852309e2 0x204182894b097a 0x22242388135020e) (w 0x11fc45882f3111a 0x1ac45c803108fa 0x140423489f88103 0x232c495892f09fa)) (q (w 0x11f423f82f30102 0x223445c80311162 0x21e2035c58700d6 0x312a040c88b06ce) (w 0x30b425e81c918b2 0x2e1c63688c508e2 0x41e035803110f6 0xa740688b850e65))) (q (q (w 0x9cc30185bb04a2 0x10fc41b8b670d32 0x53443d80310852 0x190c349413580d6) (w 0x1a3c30188db04a2 0x4d40ee856f0d32 0x2b9c14981cf040a 0xd9c1b684890b1a)) (q (w 0xc42a7814d10f6 0x4d60358c4b09e6 0x1a643018b650691 0x1ac0a681dd0ade) (w 0xbcc1f589210196 0x92462584f3026a 0xc449480890a9e 0x2e1c43b8107118a))))) (q (q (q (q (w 0x4d60358c6d10f6 0x2d920f6c06b03b9 0xa4c0f6856f107a 0x32c625858d09e6) (w 0x5141f5892313ae 0x153c08381350932 0x24a45c3887b0062 0x31b44628089029a)) (q (w 0xab446f410780d6 0x162444d8293026b 0x9cc62589110d22 0x10fc4f18b671116) (w 0x5345c384710852 0x30b443d8107118a 0x83603580311252 0x152a124c06b078d))) (q (q (w 0x2c5c1e6831514ea 0x153434e82491616 0x312c27981dd11da 0x21ec5c381070356) (w 0x23140448c2d0a46 0x213c018847100d6 0x1ac43d8b87041a 0x1ac5c3887b1466)) (q (w 0x19f40f6876e83bb 0x13cc2a5853103fa 0x275c2918c4b0d3a 0x311c1e183f50196) (w 0x7741ca8499028a 0x24a45c38031185a 0x41c4628089029a 0x41c2c2806b10f6)))) (q (q (q (w 0x5365a08932820f 0x213c0d580311252 0x2e1c0448107087a 0x87a0eec06b10f6) (w 0xc403083c307ea 0x1ac43d8107087a 0x108c074817e83db 0x20b403f8b17079a)) (q (w 0xbcc1b3838f078e 0x6ac34e81dd03da 0x29142548b87109e 0x22443d8107087a) (w 0x6ae03580311252 0x24cc1fa85850499 0x2e1c01881ab03ca 0x21ec21e80891252))) (q (q (w 0x2b620d5c10700d6 0x213c07a41dd82f2 0x2514524891d03ba 0xc403084a90356) (w 0x21ec083843d170e 0x275c499406180d6 0xe840a283eb07ea 0x224083843d00c2)) (q (w 0x1ac43d8b871252 0x5b425440318062 0x1ae21886ec80c3 0x2260c481930a09) (w 0x2392083c3090841 0x16042bc82690a9a 0x67414488d48357 0x148c28941dd8346))))))) (q (q (q (q (q (q (w 0x1c245a387b283cb 0x1c445a387ec83db 0x87e2c68160841b 0x152a124c43f0949) (w 0x107a149c3eb07ea 0x8ec063429d864a 0x2f2a063c1130232 0x22cc24743078062)) (q (w 0xc263d587a70f66 0xa6c186c1cf060d 0xcd646f87f8862b 0xcd21a4c93b0751) (w 0x226c454833588be 0x2c7453743558062 0x159c0cf8b8286cf 0x108c53a854b0526))) (q (q (w 0x62418983cd09ca 0x16140fc8a6f15f6 0xa4e553858915b2 0x1ecc384898d1389) (w 0xc439487ab0f4e 0xdae01889868627 0xef44ee84c7122d 0x6141b6c59907be)) (q (w 0xd5430982990152 0x174c41286091136 0xab41b58b7716f2 0x16142c483130a66) (w 0xac21243138062 0x1b4189402f805e 0x11c41fc82930627 0x7e4553429382da)))) (q (q (q (w 0xab40b681ab06ce 0xdae2918aa086cf 0x1ccc397873b0dfe 0x2a41b643718062) (w 0xa6c1aa82990306 0x184c44d8609055a 0x2de4054c5d3104a 0xdb6018837116ee)) (q (w 0x14cc1fc836700da 0x1b9a1b3c16d0b0a 0x192c0be88570e82 0x47c4b483778d8a) (w 0x1eac3d387b30e12 0xa4c1b387290f16 0xc42c4858508e2 0x174c30483148527))) (q (q (w 0x73c35f848a862b 0xe0e5fb82ca86cf 0x108c1d583550c2a 0x2ddc18a89a50196) (w 0x18521c4c031055a 0x2b8416583ab06aa 0xab41c4817d120e 0x16141b88b7702da)) (q (w 0x192434f833486ab 0xc414d860d0c0e 0x2c2388354866b 0x5b423883f90626) (w 0x2c7448983348627 0x32c21184250756 0x2ddc18a89a50092 0xc5601882ad06e2))))) (q (q (q (q (w 0xeac1f583670669 0xab418a81aa866b 0x1614189816d08e2 0x11c41fc836d00da) (w 0xc4e0b685850a66 0x1c244e2811f06ed 0x1e2c3d587a70f66 0x161414983130e52)) (q (w 0x1d6a149c0310b12 0x1844346875316fa 0x99a189c0cb01e6 0x108c580854915f6) (w 0x28042c283f90626 0x32c19a8422862b 0xdb403680a9134a 0x14cc23883f9055a))) (q (q (w 0x16141b88b770b12 0x11c40b683150062 0x1a7c0f642938526 0x1ecc384896910fe) (w 0x1ca43d587a703db 0x16242c284710526 0xc560b886ba8527 0xdc45bb80a91349)) (q (w 0x276438d43358062 0xd56018870f0e26 0x1be4376836b0de1 0x5be018837102de) (w 0x32c19a817106a9 0xfe4238853305ea 0x12a41ca858506e2 0x2b341f5841f0846)))) (q (q (q (w 0x47c18443358526 0xcd439487ab0e12 0xe541f5841f05ea 0x11c414984a9159a) (w 0x2012149c5890b0a 0xc263fa87db16fa 0xcd63cc80d10de9 0xd56018812b08bd)) (q (w 0xd521b3c17b0d89 0x29121b5c8290c8a 0xab450e43778da2 0x226c3b28803102e) (w 0x1adc2e982d1067e 0x1b521c4c82906d6 0xd5443f869f026a 0xe2406584230756))) (q (q (w 0x1ada09ac6c90d9a 0xe2621180cb17fe 0xdac2bc80cb1531 0x16141c483ab0a8a) (w 0xc5c09a86c90d9a 0x12740bd86bd06ee 0x1614149847102da 0x1cdc57286bc826b)) (q (w 0x26341aa436b890e 0xc9420f83ab0d9a 0x24121aac0310752 0x4ac247887f055a) (w 0x2b943fa87db100a 0x4d4254836b06aa 0xa4c244848708e2 0xeac38141358b0a)))))) (q (q (q (q (q (w 0xd9c2548325083e 0x1eac3d387b313e6 0x11c414981350f5e 0x186209ac5890b0a) (w 0x226c31a42938c92 0x288c309861510fe 0x27cc13c8bfd1212 0x10ec15687e30dda)) (q (w 0x1f6c3ec843d087e 0xc9601884710fbe 0x1c4c4ba85ff1445 0x1bc44f9852304f2) (w 0xc321aac7f50ffa 0xab41b6878500da 0xdae018833f170a 0x32c19a82ad0525))) (q (q (w 0x1cdc184812b1392 0xcfc238836b13e6 0x1d0a149c47106aa 0x24435f810b004e) (w 0x73c065879d03f6 0x26945ca80490daa 0x1c6c054806d1212 0xdb413c836f0286)) (q (w 0x249c4f98b77055a 0x201439d88170df2 0x10fc21d849b0526 0x11c41fc8499087a) (w 0x4d42c485850a66 0x4d42c283250062 0x1ccc0b88712804f 0x2a60b986da8123)))) (q (q (q (w 0x1bd2085c16f06e2 0x27cc0b7c73702e6 0x9c21f843b0216 0x7b2013c1350b0a) (w 0x4d423887291662 0x1e9c2c287ab0f5e 0x23f2013c589004e 0x5cc189410b84e6)) (q (w 0x4d6009800f0e5a 0x1d1c139810b1845 0x10f421f86eb026a 0x1e940db84290196) (w 0x4c17184db1146 0x2416a82e5001e 0x16142c4802705b6 0x26f2013c03108e2))) (q (q (w 0x2c44c0410b84d2 0x148c442848e826b 0x9ce5ce893283db 0x2432054c1710151) (w 0x5f42544293867e 0x44a189c3a70613 0x1bfa192c0bd01d2 0xd5605486dd02ea)) (q (w 0xdae38786ad0e5d 0x29421b6ca5d141d 0xc40244371837a 0xc3c0de84ee8093) (w 0x4dc0998752861f 0xe260ef818a86ef 0xe361f583f11339 0x25621e3c3f504e5))))) (q (q (q (q (w 0x2bac39d43c98062 0xf7e4f2826087a7 0x2bca18ac3150d79 0xe36013899d071a) (w 0x284a1f5cacb0fc5 0x29a21fdc9f31662 0x180c0b4825300da 0x62a201c03110ae)) (q (w 0x101e1338ac901e2 0x99c13481fd11e1 0x592208c1bb14fe 0xc40b441658062) (w 0x102e018840a82d3 0x5aa0b3c03102cd 0xc4230416b8062 0x1156018845e8843))) (q (q (w 0x104a22ec03108b9 0xc420a44138062 0x103e018840e882b 0xdf222fc03108c5) (w 0xc41bf437d8062 0xdee018837a86ff 0x176a1c0c0310701 0xc44ab44618062)) (q (w 0x1196018896c88c7 0x20ea233c0311321 0xc4350447d8062 0x1246018883e8917) (w 0x178224ac031134d 0xc435844978062 0x13860188982893f 0x167a272c03110b5)))) (q (q (q (w 0xc400e45018062 0x145e018898e803b 0x1502293c0310ba1 0xc44c945298062) (w 0x151601889fc8a83 0x1e022a3c0310cf5 0xc435545498062 0x159e01888468ac3)) (q (w 0x21222cac0311385 0xc43a0459f8062 0x16f601886ae8b6f 0x1a8a2dfc03116f1) (w 0xc432945c18062 0x176e0188b948ba3 0x2f222f0c03115bd 0xc43b945e78062))) (q (q (w 0x17fe0188bde8bf3 0x25da303c0311279 0xc4583460b8062 0x18d60188bc28c2b) (w 0x2bb2320c0311349 0xc45af46438062 0x197601888ea8ca7 0x2fea331c031185d)) (q (w 0x299c27240318062 0x19ae32484e48ccf 0x24c41c6466f938a 0x19de31f8412871b) (w 0x70e5c681c30e4d 0x10521efc3df0a95 0x22042a4467b9122 0xb601681f68a93)))))))) (q (q (q (q (q (q (q (w 0x1f5c3ec83b306d5 0xcfc24687ec86d7 0x5944148b88891b 0x100601584008cfb) (w 0x70233fc1f50091 0x2e8c38e402f805e 0xfee24083fa8d0b 0x1294344c17b0dad)) (q (w 0x1a562c68c308d23 0x288a11ec23d0511 0x122144c861104e 0x2fba34bc26917de) (w 0xb2a34cc79f0fa2 0xe9c36b46978d2e 0x84e1098b5a8d43 0x1f1a351c0f111a1))) (q (q (w 0x163c3fd46a581e6 0x1aae15b871c8d53 0x59a357ca990a05 0x29c30f46b1823a) (w 0x2740b243dd87ba 0x5aa04ec0cd0202 0x215c24b40cd8236 0x292a35bc16b0d6b)) (q (w 0x1a12360c2ad08fa 0x1f44404873d02e2 0x226c27046858dae 0x1c163018b928da3) (w 0x1a1437d81730e79 0x12ae31884aa8d0b 0x1d065f6807f0319 0x6223a1ca5b0725)))) (q (q (q (w 0x99413081b90432 0x1dce0dd84ee8edf 0x2ea01ac0350e85 0xf22064c3cf0192) (w 0xecc22f47758766 0x1916322845e8eef 0x1e00680071641 0x36143828516e1)) (q (w 0x122142c2051149 0x136c3de428790e6 0x1e0657983ce8efb 0x26da323c64708a9) (w 0x19144304785980a 0xecc22a47898256 0x1ea61d9841488ab 0x1906320867d0f55))) (q (q (w 0x103a3e3c2711725 0x119a40dc43101a6 0x5cc4a84823840a 0x20b631f84149057) (w 0x1c3a418c63f09c9 0x12341be483382e2 0x117c1a28c02891b 0xbdc454847508e6)) (q (w 0x1d8c270870305fa 0x13042ca42f7867e 0x61c28a4345898e 0xb3417b483b8306) (w 0x20ec1d98763068a 0xb3619f84e10cd2 0x117c0b583790829 0xd162ea849685ef))))) (q (q (q (q (w 0x14021bcc037012d 0x297402445d5926a 0x20f603380989077 0x2e8a41fc82702c9) (w 0x1602421c7e90f7a 0x140211ec579047a 0x11f44c248478cda 0x179c12948498a46)) (q (w 0x215605c82209097 0x16aa189c44d0625 0x93c12982b50142 0x125c30d86030596) (w 0x16ae11485aa90b7 0x101242ec1e103ed 0x1fb4291857d0a9a 0x1a7c44b8269043e))) (q (q (w 0x1bbc44b844f08fa 0x2fb210fc79304de 0x210c0e14405837a 0x180c38886cb04a6) (w 0x11f4309849712c6 0x87e3c98973043e 0x4c2388c47112f9 0x6c05289eb008a)) (q (w 0x70c0b482510a4e 0xad42f285cb0e62 0x1bbc13782cb12c6 0x25cc3dd87550fce) (w 0x87c0b0828f0f26 0x125c30184e50b72 0x1fa43de87108263 0x141c0988843041a)))) (q (q (q (w 0x11f4365869f0c26 0x4c445087ec8263 0x5843bd821f034e 0x58631784e48263) (w 0xcfc2ea420d86fa 0xaf415d8ab2843f 0x175619f845e8b97 0x1e443ce86ef8766)) (q (w 0x1bbc39e47558f2a 0x1dee39787330e76 0x12923c9c6d10b35 0x171c14d47bb9262) (w 0x13942dc852702ce 0x1e6a14dc4e10c12 0x1d9a2e3c7a11222 0xe5c312476782c2))) (q (q (w 0x153c24548438732 0x19de33b84e490d3 0x8cc47a487585f6 0x40c04e8101002e) (w 0xab43c9409d82d2 0x21e62a785bc8f27 0xe3c1c8832713c5 0x268c21e838c864f)) (q (w 0x94086803c90f7 0x13b41c881c50116 0xc142548581066e 0x276a012c44b09fa) (w 0xeac2ca403d82e2 0x27604e82ca821b 0x1c6a19bc83f0595 0x211c28a44ed88ee)))))) (q (q (q (q (q (w 0x20fe0b8871a8a2b 0x22d42098c010e65 0x221613887b69103 0x26e2444c1710e3d) (w 0x22363cf873d0d0a 0x288a448c88307c5 0x156a447cb65111e 0x1e4c2cb855b87ca)) (q (w 0x225e23e869f055a 0x32c07085f10fdd 0xaa42d448a59012 0x22ae0af8bd30532) (w 0x149c2338bb917b1 0x125c2dd82031156 0x22ae06880308407 0x22e08b808b0229))) (q (q (w 0x15a08bc4610c21 0x2ef437048ad84ba 0x32c08b861102e6 0x844036821904b2) (w 0x45e10c818d05ca 0x21c108c2a103f5 0x1f5a043c11704ba 0x1f843ef87dd17e2)) (q (w 0x84402441178fb2 0x21c12c8b5504ba 0x27a40bd85b2810f 0xbec3d4421193e6) (w 0x21e456808684b3 0x122172c3ed07a9 0x2d642704087810e 0x16ce39e8739119a)))) (q (q (q (w 0x2f9a456c6b510c1 0x5ec39b872d15ca 0x22ce5ce8bce9163 0x2f9a45bc9dd0b51) (w 0xcaa45cc17b0746 0x9fc10a855f07be 0xa0c22785808657 0xc6418e853087bf)) (q (w 0x16c45d8c3e8abf 0x106e20d8aa280b7 0x231655981af1375 0x232616a82d70725) (w 0xd961c983650721 0x54a448c89108c9 0xb9c1ab48cb8236 0x149c42f85d091a3))) (q (q (w 0x21e043826490bf 0xc2c1e680f1084d 0x21e043825e91b3 0xdfa0dac1b50502) (w 0x10dc0db48db872a 0x961d08024836f 0x19213ec27d12a5 0x136c5374065800a)) (q (w 0x239626d899c91c7 0x287a473cc051435 0x136c58248eb973a 0x23c61748c5091db) (w 0x1212003c1a5000d 0x15402d41a58306 0xf7616883dc80b7 0x3042242c3f91101))))) (q (q (q (q (w 0x2e74126488185a2 0x5365ce814c849b 0x106a1c6c4db0719 0xbc447840338066) (w 0x16e001805a8837 0x26e2303c5690c0d 0x1c9a478cbbb008a 0x17ac12748f584e2)) (q (w 0x2ea43f245dd8bba 0x1bc2246c48d06fe 0x29cc46345eb81a6 0x23ee398873f0e72) (w 0x1cfc47ec3b30d25 0x3443ca48ff8e66 0x7bc0aa49058de2 0x1b9c13c87b683df))) (q (q (w 0x1f6409587a69213 0x4ac2ea490b8e5e 0x243e27185808bab 0x59a488c1cd0a09) (w 0xdf22dfc5bf1292 0xab4424491582b6 0x246645485d4922f 0x1cfa106c33f0419)) (q (w 0x22143c5491b91ea 0x1ce45a1873e910b 0x24861388a22923f 0x3a405d49238ffa) (w 0xab415b87089253 0x24ce17d840a925f 0x22620fdc74103f5 0x12b425d854303fa)))) (q (q (q (w 0x24ac2c044bb8a66 0xf1e1f883c68e83 0x69204ec0450139 0xfc614c82970096) (w 0x24d636e82790e7d 0x1cfc214827908c5 0x1cdc57288b10952 0x30c0aa48b18e5a)) (q (w 0x162439e88b1090e 0x1b740b683550266 0xfcc47b810c8187 0x1f439e88cd14f2) (w 0xa7c39c81f70b12 0x302c0d981b1038a 0x94c06581c30576 0x1c9c137849f0b6a))) (q (q (w 0x302c2c681a7035e 0xd8c326410d8dba 0xd540868ab882ab 0x2f9c1d38210821b) (w 0x9e421486068363 0x6c4243873f094a 0x5b42c4873d1162 0x6ce36e872d0e6e)) (q (w 0xdc45a480c30c21 0x30e1aa810d0366 0x2efc4be831313c5 0x1b4446f410d8bea) (w 0x1ccc0e2c4770367 0x163439d82b70b1e 0x24c425343718dfe 0x1cdc38848b18626))))))) (q (q (q (q (q (q (w 0x1cb45d147118e5a 0x30e1b880c30e6e 0x2c5449383a30b39 0x1a74435437193d2) (w 0x280410e83cd11b2 0x21ae46e80488b3b 0x11c4368c6d1168d 0x1cdc39689f30dfe)) (q (w 0x1b4439d48cd96c2 0x1cb44f986ff08e2 0x14a45a748d98e6e 0x24c439984e11152) (w 0x27cc37f84970b76 0x236423e869f0e7a 0x1cdc39688cd11b3 0x23761418bbc919b))) (q (q (w 0x236639b872d11b1 0x233449bc1710e2d 0x24de49b8736927b 0xdf2335c66b091d) (w 0x12bc4bd4947867e 0x2ddc4a4495385f6 0x255e0b8870c9293 0x12324acc26f0de1)) (q (w 0x301c3ca448d82c2 0x1cf453987a892b7 0x254c3fb47a98e66 0x1f963fe87f90fca) (w 0x259e39f84310db9 0x73c4b4cbc70091 0xe4402c81c092d7 0x2192427c84f1116)))) (q (q (q (w 0x173c0a5809f0456 0x48415585f8813f 0x173e0028ac68457 0x143a4b6c2790db5) (w 0x1ec21adc35b06c2 0x1e721b0c7b3095e 0x18bc1c0497195a2 0x25de189893092eb)) (q (w 0x2c9c02582ff0c3d 0xd6c18c83b90762 0x1c0c257848f0702 0x19b4316833f128e) (w 0xd6e27286490a02 0x704185835314a5 0xee6095845e86a7 0x182a4bfcc450091))) (q (q (w 0x20ac37c498184f2 0x1c624c1c7ed0e76 0x2cbc3f34985856e 0x131c26087f3100e) (w 0x1b3447e86d88fcf 0x261e47b891e91fb 0x1ce43998bf10e75 0x99c0e68b38931b)) (q (w 0x1cfa0e6c4cb04ca 0x20a24c7c6fd02e6 0x1a1a413ca23104e 0x294c0244687800a) (w 0x129449e88f29323 0xc540b683130952 0xd540778355087e 0x264e21f84a8927b))))) (q (q (q (q (w 0x265618a831306a9 0x191a4cbc07d0091 0x7f410c86931292 0x26408782608c8f) (w 0x874030863106de 0x4c07383a302da 0x266649b8355062a 0x191c05d88d70285)) (q (w 0x2641d98109021e 0xdbc1e788890122 0x18c4223844f1262 0x25cc0b68061132a) (w 0x4c07383a3127a 0x11c418a8355126e 0x4c4be89990d0a 0x26618a893706aa))) (q (q (w 0xde2087c1710ca9 0xe3a03dc3a300f6 0x43c03b809500a6 0x5b41d1809900f6) (w 0x1eea03dc31506aa 0x245421040998626 0xcfc2c2871a8287 0x1404454862d0286)) (q (w 0xe5423886ff09c2 0x2efc4be84a90e1e 0xd5449b870d02da 0x1221b7c091062a) (w 0x1c3438b816d021a 0x1bfc05483150e1e 0xde60778a7e8153 0x2eb2323c8cf0091)))) (q (q (q (w 0x13a232aca9b037a 0x15ac18f47bb9222 0x89c5f4456b84ee 0x262c1148be891af) (w 0x15ac2a7856f1686 0x1a7c341852505be 0x127c2e088790ce6 0x1c2c380871508fa)) (q (w 0x1c4a488c54f0c2a 0x12c42ca83b10b16 0x8bc4c585b10cb2 0x1c0438a85c110f2) (w 0x153c30a871b0e16 0x153c2cf85710ada 0x15c423e868e8ae3 0x13e44cd45718e3e))) (q (q (w 0x2b3404c86ba8c2b 0x1aea48ac70d0e2e 0x10cc36d891502fa 0x1a3c30a891107b2) (w 0x15c4214847d0b82 0x1aea2b8c71f0a9e 0x11c4386871712fa 0x7438746158ae2)) (q (w 0x189c31283a306ba 0x1c544e885b10d76 0x18bc309870b0e02 0x2d0c21a843309ca) (w 0x5b42a7847d0d1e 0x10c42508395094a 0x10a42b884710db6 0x1c7c30a896d08c6)))))) (q (q (q (q (q (w 0x129c5ea84a48867 0x20419989e2886b 0x9c185838b109e 0xcce21e84a88103) (w 0x108c2be81350a95 0x239209ac3c30aba 0x137c09a429d853a 0x12c42ca41358786)) (q (w 0x16b44ae86570aa6 0x8f21e1c341067e 0x2c9c3b244df881a 0x225a2b8c183030e) (w 0x16c429b86158d16 0x148c15785110a8e 0x125c2dd85010cda 0x1852157c2ad1092))) (q (q (w 0x56412845378b62 0x9ac0ff8a230ba2 0xab424b86030c36 0xf8c095847a8a8f) (w 0x14dc32782050cc2 0xab424b85bb0b62 0x11ee2a3879306be 0x102c3f181c90045)) (q (w 0x18bc286853506f6 0x104a205c5330c7e 0xeec2d6837f0032 0x243422b80a7068e) (w 0x13d4409840b0a86 0x1db4312831d0646 0x18fc317880b0fa6 0x23e4280866d09ca)))) (q (q (q (w 0xab442483e509c2 0x1edc0e885230f26 0x130a0e8c6370c52 0x74416e8a05095e) (w 0x1e4c280866d0a5e 0x1edc29185370b62 0x746405876d0bca 0x7442b0847b0e7d)) (q (w 0x14cc1028661097a 0x202c3b682af0a6e 0x21241f284970b76 0x205c2918793055a) (w 0x151c39f41d18f6e 0xdc20e8c7b703a2 0x288c42d42af82f6 0x13a43cf81a704e2))) (q (q (w 0x13c4506878710e6 0x12f440387690ac2 0x125c30d88190a0e 0x20240d886d685bb) (w 0x11cc24743238fa2 0x12cc32b82df13d6 0x1f3c3b482fd05f6 0x18843b14347900e)) (q (w 0xeee15787ee86e3 0x1bc038837506e2 0xe5c19f88070ed2 0x1b5c40487d10732) (w 0x139432489c50e3a 0xe041a383ba86e3 0x20244e2871d06e2 0x1394324862f0fa2))))) (q (q (q (q (w 0x14043368293067e 0xd1e36b8399072e 0xdc623983ad0e05 0x2f821a3c3470e79) (w 0xb0c4e543ad948e 0x149c051845e8777 0x28e2728649024a 0x2e92031c06306ad)) (q (w 0x11411980170522 0x1acc080810304a2 0x215c2e28603111a 0x1e7c07086850f9e) (w 0x1b5a00bc4310e7a 0x1182080c7871692 0x40e065878717b6 0x1cf2119c26f0689))) (q (q (w 0x1b5a081c6850206 0x148c28983390bea 0x40c0e788150f0e 0xd5e2c685010cda) (w 0x1f84205c523043d 0x40c0e7881506ae 0x40e2c6858f0ff6 0xd1413482710d31)) (q (w 0xd5e3da82ad0f0e 0x8a4107806f0c1d 0x179c452824f0fc2 0x59c06e80d700da) (w 0x215c3e787690a4e 0x1fea06bc4970c06 0x163c06e8ba50252 0x7e40d38253049e)))) (q (q (q (w 0x9a414787870f9e 0x2e9409486a8841f 0x1774114c28f0f9e 0x83c036846101ba) (w 0x9a426888070ed2 0x35c15a84970c06 0x9a4147879f068a 0x7dc0e785f881af)) (q (w 0x1cf408e82b10f0e 0x1ac2107c7b50e3a 0x1cf4107806d0d6a 0x83e3da871d02da) (w 0x83a158c3270951 0xa0c13043278d12 0xed406c82f688f7 0xe4c02f874285ef))) (q (q (w 0x168c02f8b108987 0x8c41a24535915e 0x151e2d8877f1092 0x9c42e2c6850d29) (w 0x1e7c1bc86fa8bbb 0x9a43c3827104f2 0x183e1ce8a2a86f3 0x1cf230ac1611589)) (q (w 0x10f457a46299156 0x32c320873c8c9f 0xea427288f30b72 0x16342c58a1313e6) (w 0xda424e836d06a6 0x1e1c3e88809103e 0x20621a9c7ef0d0a 0x1a14254843d06ae))))))))) (q (q (q (q (q (q (q (q (w 0xdb62c683530fde 0x126c1078a131489 0x20242c6858b06da 0xd4e1a987ef0fa2) (w 0x226c46f83fb0d55 0x11c41a9881509c2 0xd4e3f787d11012 0x20541d587030fc1)) (q (w 0x40c2c684231842 0xd4c3f784a5041e 0x83e2c58b3d0ff6 0x151c23c82311799) (w 0xd145a3884906f2 0x2054270889b056e 0x201c3b4871d041e 0x1a42107c7ef0d0a))) (q (q (w 0x1f82107c20f06a6 0x20540e482dd068e 0x83c21e8685097a 0x163c3fd858d0fde) (w 0x83c21e881906ae 0xd5a107c6850fde 0x18a216ec8190d0a 0x1a5a1a3c7fb0d0a)) (q (w 0xd1c3cf8353855a 0x1a143e8847d0c26 0x1ed416e844f0df6 0xc9c49d43478b16) (w 0x9a41a24347868e 0xbcc1fa857d06af 0xc9c25284a90126 0x24ac3da8685055a)))) (q (q (q (w 0xb741a387d11012 0x1a1411942dd8b1a 0x153442443478f3e 0x9a41388819177a) (w 0x1bec23e86131446 0x2054342879f068e 0x309a1a3c2ad05ba 0x1a14156834706ae)) (q (w 0xa4423343478f0e 0x212a148c527068a 0x1e7c44680e104e2 0x125c3018857041e) (w 0x21cc5a881cc86af 0x2fc5e841cd8376 0x216c328826f0df6 0x75c0d381bd1562))) (q (q (w 0x7dc0fc84b70dae 0xd5c03688190202 0x7343cf80d7111a 0x1ed4081849710ae) (w 0x1a144038769068e 0xb7425e820f0f0e 0x27cc35540d78e7a 0x26fa080c7d11012)) (q (w 0x16641a283d904e2 0x11c408082f313ba 0x201c3b484a51276 0x184c34287d11012) (w 0x1b5a0e6c47d0d3e 0x20243b58a0d0bf6 0x7341ca80d70fa2 0x73623e8673102a))))) (q (q (q (q (w 0x1ed415980710451 0x176c5cb846108ce 0x1bec06885b704de 0x5f439e871d0fc2) (w 0x184c342817b0746 0x1b5c24b885708fa 0x1b4438e41cd839a 0x12845228471041f)) (q (w 0x73440a87d11012 0x11c44f9820e8453 0x83e40a87d11012 0x16dc0b4826f0139) (w 0x5f439e86fb01a2 0x215c34486d70e3a 0x11f424b86130b86 0x8a4214820f094e))) (q (q (w 0x1a1440387cf0ed2 0x5c40c409d839a 0xabc0bd83230fde 0x9bc1a289630e3a) (w 0x1f4440483130df6 0x125c04e82470d0a 0x5e36b847d0c26 0x5c04ec58d064d)) (q (w 0x11f430985dc839b 0x2f8c40c820f802e 0x1f4417386a1039a 0x5f436b41cd9012) (w 0xace2c680168453 0x160c0e7802d03e5 0x1fec38e83f50456 0x24ec49889f305e6)))) (q (q (q (w 0x1e1c3e88809094a 0xacc3da822901ae 0x9a413786fb089e 0x83c40c81cd048e) (w 0x5c23e86130b8a 0x20644c086fa802f 0x1f44404892b0c62 0xb621480d71022)) (q (w 0x22f4090809f0531 0x16ec34288070f6a 0x27e38e8017092e 0x9e436b897d0df5) (w 0x1f4440488190c0e 0x21220e6c0d70852 0xb0c34588df0ab6 0x1a1440387690a8e))) (q (q (w 0x15a413a847d0d3e 0x258c344871c841f 0x73422786fb041e 0x11f404e8613102a) (w 0x205204ec4a70d0a 0x1fec46f809f0b1a 0x122423f869f0202 0x11c4016847d05ce)) (q (w 0xe9436b409d813a 0x6c2016c09d005a 0x9a44b1871d0d12 0x1e1c3e888090ede) (w 0x1b5c23e86130d0a 0x27608180170f3e 0x11c40bd8b470e39 0x15841ca84a10952)))))) (q (q (q (q (q (w 0x2d2440a809d141a 0x1a7c01687870b1a 0x27636b80d708fa 0x1a2404fc4810949) (w 0x1ac4430871d0ff6 0x73c0fb806d0e7a 0x2743da8a230776 0xb43428787100e)) (q (w 0x11f430984e50b72 0x5e00b84970b76 0x167a016c8f102c9 0x5a04ec6fd0a9e) (w 0x27604e80d78b0a 0x10a41a5888b0dee 0x10f437a86eb124e 0x311437041018dda))) (q (q (w 0x182c483859d0092 0xd3421e86fd0852 0x1bd437589270dda 0x99448341038dee) (w 0xbd401988c7034e 0x9a437b843d0dfa 0x2114081860b0716 0x1bb40a284290a02)) (q (w 0x1bdc21b86f50dd6 0x25ea019c43d0dfa 0x51428088450ebe 0x10dc37a86eb0dda) (w 0x1362081c43d0dfa 0xce4422851512d6 0x12bc27981030a02 0x1bf437b8033002e)))) (q (q (q (w 0x2432019c6f9087a 0x140433680cf095a 0xce418586f9087a 0x10dc0a280331116) (w 0x40437a86eb0dda 0x1bd437586ed028a 0x162c3784033886e 0x1bdc214809c819f)) (q (w 0x178c4d4409d887a 0x153c4c585a90762 0x21e423988868203 0x1ba436f822f0202) (w 0x13e424f86830de6 0x262c16f88d68203 0x4042cc859708e6 0x153c37986e90dbe))) (q (q (w 0x127c341847d0d3e 0x1a3c2b680cf09f2 0x5c2a7846308fa 0x1bac49383590852) (w 0x27426885070dea 0x2762c2843d0dfa 0x13c40248873120d 0x118c23e868f0ada)) (q (w 0x162400b84bd0a9e 0x27421e86fd0852 0x4062c38016819f 0x10f437e88490a9e) (w 0x1b9c156809d0df2 0xabc35c4103819e 0x148c2a086db039b 0x1b9c08186f1067e))))) (q (q (q (q (w 0x1be437586f5019e 0x2122067c033013a 0x8c449f41038a9e 0x158432e859f0732) (w 0x10a437986e90dbe 0x1bd4375892706b2 0x13cc04e80330df2 0x33c37b843d0dfa)) (q (w 0x2760fe8b5c8067 0x1b6a067cb911261 0x1ae442f82af023a 0x1b9436e86eb0dea) (w 0xf408e82690bfe 0x1ae415786db06aa 0x1bd4156847d0c26 0x83e00b86dd0dd6))) (q (q (w 0x1b9a114c2c90add 0x7341aa420f841e 0xc20e6c6eb0dea 0x2d1450786f10196) (w 0x24c41b480808457 0x6ac09a84fd05e6 0x2daa040c2ad08e2 0x1bac37a85790aba)) (q (w 0x6ae01984a1041e 0x12840d5813516d5 0x1b9c37586f50102 0x206019820f039a) (w 0x1b8209ac9070689 0x4d450081bb00ae 0x83c0e6822b055a 0x20401986dd0dce)))) (q (q (q (w 0x2a0c37040818dc6 0x280435283a300fa 0x1b9c15681350d72 0x124019820f039a) (w 0xab40858a22826b 0x21040d5c4710217 0x184c34f81350836 0x1b9c01986eb0dea)) (q (w 0x4d604081cd041e 0x1bd420d8b6b1345 0x8ae040820f0dd6 0x27441cc893f1091) (w 0x13cc3b58509055a 0x1ba436f822b0dfa 0x1bdc0e686e70de6 0x1bb433986130102))) (q (q (w 0x1be2115c47d026a 0x8ae107822b0b0a 0x52c50e83e703d5 0x24bc5118599023a) (w 0x9c18b84810db6 0x4d41158471071a 0x11f430985cd0d3e 0x83c29981cd0102)) (q (w 0x1bcc37486df0dce 0x20636e80330dea 0x163437c41358b12 0x138444d88df0297) (w 0x1bc20e6c4710102 0x12bc149420f8b1e 0x1384334814b0457 0xfec4a286f70dda))))))) (q (q (q (q (q (q (w 0x27cc3788135002e 0x73415b86db0902 0x20401986eb0dea 0x1be4337820e826b) (w 0x1bb436d804910ba 0x1ae41d182af011a 0x20436e86eb0dea 0x4d401984a50942)) (q (w 0x20606780268067 0x1ff2046c39f13e1 0x10541d986f10862 0x162400b40cf8826) (w 0x3460688032826b 0xb64170843d11c9 0x73607081308297 0x4c2068c0d116fd))) (q (q (w 0x83e214843d1482 0x7dc117c07d0db1 0xace077828c83ef 0x83640b820d0ff9) (w 0x1ff440b866d0455 0x1f8c2c7858d0a02 0x162400b881303ee 0x1c0c2c9859483ef)) (q (w 0xcfc280866d0a1e 0xb7e19f838085bb 0xb9e03c80750ce1 0x20344448ba3131d) (w 0x1b6439f83178faa 0xd6c2e780168647 0x10243f8830109a2 0x1db440587d30e06)))) (q (q (q (w 0x18b41c080210196 0xc063f1833f0a02 0xc041af84731139 0x4a42d085af0c4e) (w 0xe040b383190042 0x1394230862d0b72 0x202c3e9820d0a02 0x205c3fe833f0eda)) (q (w 0xb9c191809b0fc6 0x1634036858f0db2 0x298a010c22f0e7e 0xaec060815115ae) (w 0xc540a8c19f0266 0x9c4be420d82da 0x8be21f8bbf0132 0x14e2173c44f0131))) (q (q (w 0x11f42e883c90d3e 0x8be3be822e8603 0x5c438682e706dd 0xc541aa844f126e) (w 0x2d1c5b042e782da 0x1bfc388847d0d3e 0x8ba18cc31506aa 0xb9c18c422f87f2)) (q (w 0xc8e0b8836e85cf 0xc8a0a1c33f0285 0x24dc1aa89570132 0x197204cc16d062a) (w 0x13e421683238592 0x11f434f8a1d064f 0x1c8439f8711056e 0x26437f87350e56))))) (q (q (q (q (w 0x24dc0b6822f12e6 0x2661738355062a 0x1242117c4f90645 0x189416485b10ab2) (w 0x8bc1638a1d08e6 0x1c2c38a847d0d3e 0x22c404881710e02 0x255c3188ae506b2)) (q (w 0x10a422383191112 0xc5449b816d0132 0x1ae204cc2e706aa 0x1652117c6bd02e6) (w 0xa62173c3b30a9e 0x16f218cc12b055a 0x117a191c4750a4a 0xbda1a3c1290682))) (q (q (w 0x27dc1be42f7824a 0x81413583f08697 0xd442418c1c869b 0x85610a801686af) (w 0x12f21adc54b002d 0x14cc110435f8a66 0xda629983d48443 0xf5a1b6c533079d)) (q (w 0xf3400b436f8a66 0xdf6299859086f3 0x24e210ec21d002d 0x14cc4ef438d8a66) (w 0x24e2998092873f 0x2c621d4c53313a9 0x14cc22043bb8a66 0xf3e29985de879b)))) (q (q (q (w 0x23aa126c5330499 0x14cc1f943d58a66 0xf662998b3287af 0x14621f3c5331669) (w 0x14cc2b243f38a66 0xa56299829487f7 0x66a0e4c5330391 0x14cc43b419b8a66)) (q (w 0x10c629986628827 0x100220dc41b002d 0x14cc61944018a66 0x111e2998c388883) (w 0x5a05ac5330169 0x14cc0a64027804e 0xfae29983ea829b 0x32223fc5330f01))) (q (q (w 0x14cc3bd40c98a66 0x45e29981168913 0x16ca24dc5331471 0x14cc172449d8a66) (w 0xcae195801685cb 0x5a25ec53311b1 0x14cc3d444d98b3a 0x146629987e68a2b)) (q (w 0x215229cc5330d0d 0x20400b45338a66 0x5e04c80168103 0xda204cc97712f9) (w 0x12bc59345419206 0x156e23b866a8a97 0xd122aec3c50719 0x15244aa4565854e)))))) (q (q (q (q (q (w 0x14042578bae8a93 0x16163ee87df0b07 0x19b410f8b7b0a21 0x159c38c45878a02) (w 0x159c3d845898e36 0x13cc58d45918f66 0x167621f89068b33 0x10f43d0842908c6)) (q (w 0x1e2c32987268b67 0x1c1c22786e50b1e 0x18fc52087950b72 0x16cc098842909ca) (w 0x16f622781c28b6f 0x2d8a2dbc5b30b6e 0x9dc4d6859708f2 0x1c1c3c68745056e))) (q (q (w 0x2cfc23e868f0d3e 0x1e8423185b30262 0x12c223cc4290b6e 0x178c2d08bb9187a) (w 0x134c10582ad0b52 0x1e5c20486930b2a 0x127c341878d0e8a 0x1a3c2b684970b76)) (q (w 0x118c13b854f08fa 0x82e06c80df0852 0x163c3ce89170f15 0x102609884850b16) (w 0x1894326877f0b81 0x82c520840f075e 0x4c41ac8409063a 0x1d143cb843f0c62)))) (q (q (q (w 0x5243c787990f1a 0x139431f872708f2 0x153c23e868f0ada 0x5542cb420b8852) (w 0x241a0aac54f135a 0x10a42b484630416 0x112c10886c28417 0x1e3c3cc820b0f42)) (q (w 0x20c4520420b88f2 0xd660b98726863b 0x102638381710e4d 0x53c23ccae50945) (w 0x1e3c5d1414f818a 0x11e2204c7990812 0xec4f980c50212 0x19c04784aa8213))) (q (q (w 0x1b0a01dc03b13e6 0x53c089408f8812 0x1b920a7c0670c62 0x2f02047c08f06b2) (w 0x241c2e3435982f6 0x2132204c47d0d1e 0x185414982f5095a 0x11e4080879488f3)) (q (w 0x19b420480d70f3a 0x1e4410587990a02 0x2be41ca832d0746 0xabc0bd81b11746) (w 0xcb63cc878f06b2 0x23c39381c30061 0xcb425384810f2a 0x1e643c78ba3055e))))) (q (q (q (q (w 0x4d43c5432d82f6 0x1e3c1ac820b065a 0x1b4230432d8f32 0xcb619686c28813) (w 0x11e65c98a930e51 0x93a0ecc1d91761 0x1652255c2511756 0x135a1d7c3af07ca)) (q (w 0xdb2190c32105f2 0x132c3c243e987d2 0x1392269c4c905d6 0xcfc3fe4595905a) (w 0x115623b84548b67 0x2cfc30d869f0215 0x1154245864b10fe 0x258c38b410b88ee))) (q (q (w 0x1fd222ac16d02f2 0x9b418f448b863a 0x167c5a1842b085a 0x13cc3e1875d097e) (w 0x19e4270889b105e 0x160a136c49f0a02 0x4d43d7431f8a46 0x209431c88291482)) (q (w 0x1ebc24581348b07 0x160c30982cb055a 0x9a43ab817301a6 0x235463086f50852) (w 0x1fd426788dd173a 0x68c0d0819d156e 0x201425782e68917 0x1fd409a858d0b07)))) (q (q (q (w 0x1d5c5c7848b101a 0x16de0ce81a30342 0x1ddc19c8ae70b05 0x13842fc88a9039e) (w 0x4ac1568b8f099a 0x68c0d087570f5e 0x5e40f74583833a 0xf2405b871708e2)) (q (w 0xeac1e880ad0d5a 0x7f4415835b0dea 0x17442c188a90b72 0xab409584e109ca) (w 0x13243ab85b70f5e 0x2adc3fa82f1099e 0x6740d0848b101a 0xbd452941ef8346))) (q (q (w 0x13dc56484d70d36 0xce402487db10da 0x1434285847508e6 0x20141e4845f0baa) (w 0xd6c06b83ab06f2 0x197c454889b03fa 0x127c27085d10bf2 0x1f0c3ae84cf0992)) (q (w 0x40c40243798256 0x221c18d897a8a17 0x11d42cf83b10a76 0xce41f3845f0842) (w 0x1d7426684bf15ce 0x6740d08b8f0f86 0x99a18dc80d0346 0x16640d38ba70566)))))))) (q (q (q (q (q (q (w 0x127c32f831b100a 0x8040fe84e11152 0x73c40683790ba2 0x6741568b8f0bf2) (w 0x1ebc09581a10346 0x7bc2458ab70fea 0xace0d1819d0342 0x9e437a431b8b1a)) (q (w 0xe7c214843f0ae6 0x2014257897b05ea 0x203417884f30636 0x197c41781ef0916) (w 0x2e3c1598135093e 0xa1c0d1819d0342 0x293a0f7c4cb0992 0x10a45c982690afe))) (q (q (w 0x133c24f87230b6a 0x6840d1819d0996 0x6744a187570f32 0x69c0f781a10346) (w 0xace26484cb09d2 0x10fc24784710945 0x94c19a815f02fa 0x13841ca85b51152)) (q (w 0x1fd44028ac5093e 0x6740d181a11702 0x4ac142415f8f32 0x16343d780d7055a) (w 0x5840af42858fea 0x134c6308a4f050a 0x68c0ce82b30fb6 0x13a40d387990342)))) (q (q (q (w 0x285c26484cb03de 0xcd20afc4cb0992 0x293c12980cb117e 0x6840d1819d18c2) (w 0x235452741618f32 0x6840ce81a304d2 0x7742278b9c8567 0xc6e301849683bb)) (q (w 0x2a540af82df0fb5 0x20120afc7f51002 0x18b4463815f050a 0xbd424f85010cbe) (w 0xc6c5c987e902c2 0x1e640ee880d0566 0xf642b7415f83de 0xbd42758b8f09aa))) (q (q (w 0x13240d183b3082a 0x203426581a1033a 0x58631e882f034e 0x28c437a84291369) (w 0x1ebc40d8aab015a 0x4d41d583d10166 0x132431e816106b6 0x20343fa82f1099e)) (q (w 0x68c0d0875701c2 0x94424f81fd033a 0x125c07088570c06 0xa2c0d082b30eae) (w 0x1e640ee81a3033a 0x9a0b0c15f03de 0x1294014803f0746 0x10fc22a81190952))))) (q (q (q (q (w 0xbac0658335117e 0x58423e86130516 0x68c0ce82b303ba 0x179c35b402983de) (w 0xa409a87af0256 0x2002014c15f0fea 0xa41f38b4309d2 0x67415984cb0992)) (q (w 0x57c0d381a10346 0x774406849f105e 0x142a014c73703de 0x20343d782ad0b16) (w 0x163c014810118c2 0xab41a2403f8052 0x91c15987af02bf 0xa20b0c0290b1e))) (q (q (w 0x2a2c3ed41ef8b1e 0x1664463880505f6 0x2e9c0d38b811522 0xd1424f82690cbe) (w 0x132c2648873171e 0xab40b087990052 0x68401f87570f5e 0x1240f7819d0346)) (q (w 0x15b201fc0290202 0x80425284f70852 0x14fc2388a05075e 0xf7c40683e7135a) (w 0x1ebc25782ad02de 0x162c2c78101100a 0xa43e1875d0996 0x1a0c417803f02da)))) (q (q (q (w 0x138444d8669093e 0x6740d181a10eae 0x4042a7826c82c3 0x5843cc81dd101a) (w 0x68c0d087570052 0x2e4c39b4161833a 0x1e6415984e9034e 0x1d5c0b0880110e6)) (q (w 0x68c0ce84cb0992 0x58624f85b50342 0x94c251815d11b5 0x24dc0d382f50902) (w 0x1f6c27484e7156e 0x5b42658801152a 0x118c2148799007e 0x203426481010566))) (q (q (w 0x6840ce802918c2 0x20bc1598b430346 0x1404316849f0b6a 0x6840d1810107ce) (w 0x3184406819d0052 0x13cc114416f82c2 0x20340b78873171e 0x5840808c6107ce)) (q (w 0x132c264849f105e 0xfc0d081a3033a 0x2e4a014c0490052 0x3cc29c403f834e) (w 0x27e0bd809e81e7 0x1b406580cd16a5 0x5863328048819b 0x5be09a858f06dd)))))) (q (q (q (q (q (w 0x10a435e83a30611 0x1cc424f863d081e 0x3da0cec0cb0756 0x2cc0ce80f792fe) (w 0x3de05980f6833b 0x1dc024889314a5 0x184420e86bd0343 0x2cc0ce84190d4a)) (q (w 0x1e0c0c581f2833b 0x1a9405982d900fe 0xc520d1c0490832 0xe4a0eec16d02a6) (w 0x4ac32241a38346 0x224c54041ef9052 0x2cc20c86a505b2 0x20a136c1a30092))) (q (q (w 0x1643c1818b03e6 0x1a9405982d904da 0x12202cc1a30832 0x1a9416c80839502) (w 0x2cc30280b30832 0x96c33f426d80b2 0x17c136805900ee 0x16203bc1a304da)) (q (w 0x1a9403b8bf90342 0x16605982d90832 0x1024540407781ee 0x32c03b80eb0092) (w 0x1de0ce80b305b2 0xd641d1861714a9 0x2cc16c8355045e 0x2e8c00a40f78052)))) (q (q (q (w 0x1dc07b80eb021e 0x1640ce80b305b2 0x1440ee40598052 0x1740a9405180aa) (w 0x17c5d8405380a6 0x5e4029405580b2 0x264402a804880a7 0x2d459b405580b2)) (q (w 0x8c1d5859480b3 0x2cc17a80cb02de 0x3f202ac055083a 0x17602a80b31076) (w 0x1d2a03bc51b03e9 0x7bc3c540b58b1a 0x9c414840eb8f2a 0x125a07bc1ef0ffa))) (q (q (w 0x3ac07b88850806 0x3de03e801481d7 0xe4207ec0b30056 0x3f43a181538972) (w 0xa402e841d05b2 0xa416c815281fb 0x3f607e804882a7 0x2c540b687890169)) (q (w 0x28ac1c5875b0672 0x17420e83ab1296 0x3f4015861100da 0x2d601482d90166) (w 0x2d41ce83851421 0xac017818b032a 0x17420c80b305b2 0x5b4201402f81fa))))) (q (q (q (w 0x129424b8049149e 0x65c0e0874704e6 0x18440c58193032a 0x106402a80b30196) (w 0xfb41c983a1125a 0xbc16c8391028a 0x2d6014805d083a 0x5fc483856502ad)) (q (w 0x76c03484a502da 0x24b41d189a103ea 0x5141f683ef0742 0x2a1a034c02905b2) (w 0x21640a3806900ee 0xe441b283930c02 0xbc05a80ed0092 0x154059878301fa))) (q (q (w 0xbe02e841d0832 0x14418a80530725 0x1af446780ea80a3 0x14425281050bb2) (w 0x51449683ef07da 0xce402f83a10746 0x1fc52981530722 0xbc00180f50092)) (q (w 0x15402e8419083a 0x2cc1d582d90196 0x9a412f402f8052 0x14e5da804880a3) (w 0xbca02ac369004d 0x5d8052 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,8412526041763293757582),(6,9187505471138766872729),(8,1026919682631073939),(10,80274013634694),(11,10469916705),(14,827042477460455760500823244872),(16,1116995523670302840),(17,14362820694),(18,136904701501641),(19,995415378846400626),(20,229),(22,26125345419253054536899987026500122338348176130054),(23,14161666199),(24,409860003831472150),(25,14429650968),(26,70730204160208885702017159),(29,564559296720049967719899046025),(30,1441184320109928477),(31,11437733474670207229983),(32,62871522074282909435568268),(36,174),(40,100617260679225),(41,13892894855),(42,66801195282514881545879698),(43,11745411211),(44,74961924229784845294100595),(45,7896138809287613046923),(46,116561924391106),(48,14497218593),(49,70730204146717879035895949),(50,8486488680436113793171),(53,7600743172038122463310),(57,23576488605835282509545478),(61,932345738648887327),(64,68916926147303275255840882),(65,873778601589293190),(67,1121499123901980838),(68,74961924229789240857280646),(69,65288783350142316842197135),(70,7637875372410832822414),(71,12214255649),(72,119857237147681),(73,136903225057395),(76,1026941124584087697),(78,1040432681274695731),(79,120411020042385),(81,409868250168680467),(84,85767141728284),(97,842269347316768798),(99,534854175943384603354314457224),(100,296761785104262134830914751935056557793395),(102,157240565883023),(103,846825948315481241548315213846),(104,83566574952471),(107,1925234),(114,118477903405421912725274630),(121,7932937721842857205875),(123,7637740256724490731654),(124,117659959230615),(125,1026919683100868776),(128,1794162),(129,66528171876412),(131,7969961829224621981831),(132,564559296720049967720167514249),(133,294034207289297375072718368783974543892506),(134,68916409543874924428599441),(135,5756041752418271371295),(139,7505070978810781986970028349177906),(150,1338782645162543749576811622776838),(152,14362787926),(154,1532018),(156,9187505489833484738763),(158,8080547705428576125083),(160,119857237680263),(161,7018540699151880886181826398527519),(165,1121522765482541251),(166,9187514498132183941235),(167,4624869758730649335564162032574600),(168,56523960509000858683441290),(170,63140784256101981316972237160154890268),(175,3959881760),(176,113809252540446),(177,927827290380279867),(178,1288047087694594070),(179,1288047087694594062),(180,1288047087694561294),(181,1288046537603203086),(187,56825306493165181198278796),(196,873790146729820294),(197,873792345753075846),(198,873796743799586950),(199,124804368777350),(200,1693419988130259005),(202,873793445264703622),(203,873797843311214726),(205,6863017558368448749683),(210,477436539572674570),(213,114859759901114763456241696),(214,161635054706694),(216,9187505476085763776657),(217,7181402172),(218,1121499123834757255),(219,119311441690744),(223,8523413684433464967302),(225,117659959230487),(226,58829979484189),(227,900811744359817350),(228,9150625516333104226419),(230,963870379506655255),(232,1117021362931564599),(233,2435231450148756340742),(234,163834346430474),(236,113811198943371),(241,129206509232267),(242,199018785882154),(243,1053944579064422538),(244,103915594293390),(245,36272091640017462015500322),(246,4280126560844387049498),(247,27506087995559712257204246),(251,9150620991290315456632),(253,62569069307998211073687698),(257,16616688732438838041762871605100363782),(261,119309226369078),(262,6899897515923695812641),(263,103372345032980684209872918),(264,9187505479386580361361),(265,968375087236817043),(266,100617462112370),(269,127005875363979),(270,100617327632498),(271,486447589735653418),(272,819754100241612915),(273,69521204589668203077222534),(276,1693419988130267169),(277,13355960682153648021583),(278,12507189738243388162054),(279,10201727009),(281,32989040082969),(286,9187523502580377649304),(292,120960708771993),(294,9187514495383136436339),(300,103367400792108542871592982),(313,1121530463070650568),(317,9150125523854927757336),(318,100617461899411),(323,127558852821175),(324,3357573164581626568718),(328,2176968032515577339926),(329,1630361895557619791),(330,9187514477788735529075),(333,16616688734915927710245041187701604370),(334,8486475169637500330190),(343,1026938925560864913),(344,8412710707492306550926),(348,4243215057748501389391),(351,127008760193063),(358,4243233072146943696927),(366,4243233075995502854223),(370,1103501769634365555),(371,544998783407841367),(375,113813212414112),(379,856757880895007686586643243027),(384,4243165518150721036314),(387,1392782),(390,1163307),(391,1040455773166362759),(392,65894353330339971014918343),(393,13490135185),(394,10470162465),(395,1116972430234230815),(396,1414180314733232159),(398,517963990832963606),(399,63229100089386),(400,13208332681419567013961),(401,7785373773),(402,65289927079803932852248712),(403,66526292549665),(405,9187496482082192269426),(406,12215099446),(407,136903225057464),(409,136903627767968),(411,2213861508018545573910),(413,2028466291749516073564784185065478),(418,4026990624),(419,12765556771658379026443),(420,7969934805427767476368),(421,454633859402235799525011484646539853447182),(422,777461105199692869803893530679),(425,11806956645352944918560),(426,10470228001),(427,564566854351322172346376364171),(428,1026939475316678801),(431,15705333875),(432,8634112156672665083962),(435,102265387196474),(436,981901281160478835),(437,104580127140965141401460814),(438,981902380739747955),(440,481935193746874447),(443,7600900817820719300686),(445,1504246261309063238),(446,128657491705971),(447,1504246261309030414),(448,1504245711217672206),(449,11807033199946923212832),(452,7158178969948368552070),(454,1121523865061326963),(461,30226244908204568443682882),(463,8043753311868605218931),(468,981902930294153331),(470,53171148235782918179226918447921438726),(471,517967839459205205),(476,12765556771658043711519),(477,9187519000082476769395),(478,12470512451469814947858),(479,12470512453668838203410),(481,1282431700738410423162823065898940926821285894),(483,1121522765885251784),(484,50583642456090),(486,9187460451637516640371),(487,6863013045421294633075),(489,1053962164874338334),(490,1121523865396904051),(491,9187514477788802637939),(494,2028471242300489109506482273075206),(495,136904768413849),(497,1414162721943052317),(500,981904030141407347),(501,1117005965138223182),(504,94904587999884968685109298),(505,15235113075),(509,1103500118286458995),(512,981902925864427635),(514,1040445325121503367),(515,532372856547274895651708911754),(516,78617229123606),(517,58829979639850),(518,119310837670039),(519,1540279456911474710),(520,571983612963129055019895357466),(521,981902930159935603),(522,1540278906820018198),(525,1121522765482598514),(528,1558296054712582170),(536,846820507706404471567714803734),(537,136349911769116),(538,8412706203342050951321),(540,118211795427475),(544,7785363769252576936051),(547,569518312461471699435135221875),(552,614088989689740372977409851544),(558,1558296054712647754),(559,1558295504352788506),(560,17594266599438),(561,66528171720760),(562,10551803340134145040406),(563,30790016974870),(572,93698613726890970654892070),(573,1121496924475826326),(574,413),(575,569518312498392242719450267763),(577,8412710713539151020189),(578,103371201177185291808202822),(580,856725237389638826925274415130),(582,70730646931632084994351118),(583,12765628834750780792858),(584,66528238829624),(585,12322888959833724805134),(586,66528238993512),(587,432),(589,981904029939548275),(590,8634112118189757710366),(591,420),(597,11438305440069220491314),(600,194620672491619),(601,194621209362531),(602,224308023345251),(603,1121523315976298665),(605,111834013960417611940257874),(606,121509457584158),(609,8634058125027579355278),(620,8634044614227690414194),(621,14497276099),(622,12483428413),(623,616564264862611900152912478359),(624,416),(626,428),(630,1053928081825964123),(637,450391852064268298),(639,1657384043480326221),(640,424),(641,128108541313192),(642,1117019716348870822),(644,202317119479885),(650,846820508149536170096906715158),(651,32438948806682),(652,1666451723256750181),(654,129206240796814),(659,17594266632214),(660,114860719424482289627127837),(665,950359589014364275),(666,4746653365566915461945483857084550),(667,36271980932531420316205090),(672,8043730788918236414067),(674,1504253408134668358),(675,1842031078177783840),(676,3394610782212584783901),(677,109412029908202684592807978),(683,4464639046922329931810),(685,481935193209544730),(686,75264192533156598530596979),(687,202317387866183),(688,7181500496),(691,517972787932479526),(693,517290344662091364951878697095259794907170),(696,1630431714076123171),(706,70730646877534465519370282),(707,69521277926230652866912298),(708,70730646652354481600380956),(712,70730646787462470421659686),(714,47834259308566),(716,13208413755560050876454),(718,1117012019029393465),(719,66528238952536),(720,14351864145614343323654),(721,8486466158039661658246),(722,14499438098204019736582),(723,13208332681419566997542),(724,213311967100962),(725,34458075482583139919085586),(726,14942159955973048975366),(727,15089733908562725388294),(728,224856839192610),(729,9150566911256583331915),(730,3449143),(732,3514655),(733,3547451),(734,1121515618589655063),(735,86446239720617418101612558),(736,66528171753532),(741,8412566580757211185309),(744,32989308665882),(746,104576031409769848825667615),(747,23879015370781403396653070),(748,1121530462063755417),(752,7181451306),(754,222108060123170),(755,319503),(756,162184676409378),(757,8043465012764586795031),(759,66528306053219),(760,8523422700980246069390),(762,113813010899089),(763,1338782651207984607975840436797446),(764,32989308600346),(767,517946946456313882),(769,3547447),(770,113809252556943),(772,3416379),(773,66527366414392),(775,129206509478086),(776,80273610948638),(780,129361814882669232803545114),(781,3547457),(782,1035908187906162790),(783,2028448957264014187361744988487686),(784,2028466291749516060052333485178886),(785,1666466566462398514),(786,15052993570294320398402),(790,3481935),(791,3514703),(793,14021218916007389134904),(794,846820508149126327687409426454),(797,4219253764885110406635521900691482),(799,3514711),(800,86446239720617418101612566),(801,708171223601909577270332014624),(803,13893066891),(804,3514715),(806,247616118703174372530829410332),(807,128107669020840),(810,1117019716348928135),(813,1117021357562339383),(814,66527433523256),(815,3449191),(816,11585073225236054728730),(819,409845160357371918),(820,3416427),(822,3481963),(823,481935193209561117),(824,1116972981198831736),(826,522476937382953040),(827,48384350666774),(828,3481969),(829,1292580927314640918),(830,86445058993852977741291542),(831,11409866894),(832,208923651833916),(833,3449203),(838,1053922586415644778),(841,1666398390298755122),(843,11806956645352944926752),(846,15705358563),(849,972895731307700371),(851,1035948325181448397),(855,1049465171444301974),(856,10551803340134145040398),(857,10551929453568162258970),(859,17044175241230),(863,8154384220769223819403),(864,36573695806528027011538978),(887,104576326629737570555781146),(897,481935743771099215),(898,15975272211790069809183),(913,396364600662482975),(914,7158178974346951868550),(928,9187523509178924023992),(929,8634058125027579117706),(931,819735405792378934),(933,837749804301860922),(935,122408203798455938494070850),(937,927821796849270862),(938,7018293144695921571928420030791706),(941,981864992377716826),(947,3948067152569081397327),(951,58639802162356030840946826),(952,86441553801710807428620317),(953,1040455772025577647),(954,517964540790104090),(955,12765664862997775466522),(956,409871001766641678),(958,14497112150),(959,224856839266338),(989,1117019716349010086),(995,11437526309087280939039),(1010,7261716727097430492021553269260367),(1038,196819561537571),(1040,113813011112078),(1041,517946396499173398),(1042,3383583),(1043,3357573164581626568726),(1044,10551947470165694996502),(1045,1288077324264357913),(1048,343),(1049,927827290380050463),(1050,13892706439),(1051,1693419988130259032),(1052,8486484160886587252763),(1054,7674768860558251925640),(1055,1053928081825472543),(1056,8412706208291061620930),(1057,15052993570294656000066),(1058,3481959),(1059,363),(1060,7785504828),(1062,9150625517433353994438),(1064,12618090908207934595091),(1065,8412692695292820635790),(1067,3547423),(1069,282280554242631612774928891936),(1071,55617339480852335115362330),(1072,10551947470165694996494),(1073,113812742217870),(1074,4206308038458818846738),(1075,1396182408629731366),(1076,4464630029828141572125),(1077,13892706334),(1079,118211527385238),(1080,2629947),(1082,463919145969901590),(1084,66528171884636),(1085,616563661211430903971785015490),(1086,707150362641645626),(1088,2332724718724998253256490438705158),(1089,2580767),(1090,1116994974383554617),(1091,30226244885683271100694562),(1092,1116978477548183583),(1095,4243016880121228558358),(1096,2176940998273362272278),(1098,2547999),(1100,1040432131183337622),(1101,3416445),(1103,1053905541636317214),(1104,129205167055014),(1105,14430003350),(1107,127005875363982),(1108,3416411),(1110,409860003831472142),(1111,1035945575462789254),(1113,9187451442788121706641),(1114,12618090910408166268998),(1115,117279825469321911719968800),(1116,9187505483234871058577),(1117,1040432130981970062),(1120,128653330300989),(1121,15503745190),(1122,70730573000523566361731244),(1123,1612355193964904486),(1124,13893132430),(1125,8117288054694178029595),(1126,14832697374),(1128,1053962173196869770),(1129,1035930179346415643),(1134,136905573720217),(1135,208914390679612),(1136,118761685803158),(1137,972895730300936330),(1138,8486475169637500305608),(1139,8560329705974532849870),(1140,3039543),(1142,8597218685024632193230),(1143,102816082665614),(1146,100063678767134),(1147,136347294523422),(1148,3416435),(1149,108208011476515446937927710),(1150,111834788881277649920122930),(1151,111834788881261705122168862),(1152,136128068501605072126751667825461470355474),(1154,8043600154838469697559),(1155,136351656902713),(1156,1116994972370288697),(1157,981897980947316763),(1158,199018786078794),(1159,9187518998981891260583),(1161,96218408665131),(1163,7785504827),(1164,126034464707929516676702239),(1165,136351656124446),(1166,118211393167510),(1167,13873068562588792979486),(1168,1441218405171912736),(1169,96723216136065094663987232),(1170,96217670467723),(1171,1026940026482163906),(1172,64987511238522682488291475),(1173,1121521666105114818),(1174,1026942225236975816),(1175,12483526717),(1176,1026942225773822146),(1177,12618036865563303231567),(1178,136349642858526),(1181,14497194144),(1182,118209782186017),(1184,119860257620124),(1187,12322906976431257542670),(1188,981886983817388059),(1190,114363102224523),(1191,11409686670),(1192,10551929440923711389721),(1193,108203325485547936780312655),(1195,107212852961311),(1196,981868287690743863),(1197,8043618185727237677083),(1198,2028466290842674116885172300431366),(1199,9150422813659485626426),(1200,136903627784342),(1201,175925618802717),(1202,118761551675549),(1203,1116976276444995614),(1204,1392679),(1207,1040449725517127830),(1208,8634112154473641828406),(1209,14362001441),(1210,1932087675817869326),(1212,26296202859679909463449626),(1214,1026941674339901585),(1215,13893034119),(1217,10552591570132613808154),(1218,126454307012669),(1219,13873068562588725870622),(1220,13892706443),(1222,916146359718112981084990226462),(1223,136349643374625),(1225,118211459940505),(1227,13892722831),(1232,9187577553475574882504),(1233,136903963369680),(1237,842273746773524627),(1239,16617114724944771795730637837180223498),(1240,116010826260627),(1244,10551929453568162258958),(1250,12765628834200219279389),(1251,27808651550416138681237526),(1254,11437373169657520209951),(1255,4462635249165255837419295248351370),(1256,175929981050912),(1257,981886983817895994),(1259,1040450275608510671),(1261,1441184320109936669),(1262,1711543786435682336),(1264,873794546387083410),(1267,1441218405239021600),(1269,122407096840658888262115334),(1270,1666456668710273139),(1271,16617195862012035748447704936427544591),(1273,1026942224498704541),(1274,972895730301067417),(1277,1666466560019808338),(1279,118207567044679),(1281,4021768550024229584930),(1282,1630361895557636173),(1292,3763586179589405425670),(1296,127008761233513),(1297,175925820325920),(1298,1711431087567896661),(1299,828762947891413043),(1304,86441553801713007995387935),(1307,13355924648406880313355),(1310,1040449725315375251),(1311,1612348596895367238),(1313,968382784086392978),(1314,8412688189493700214941),(1321,932356186829086859),(1323,129204361502859),(1324,4206308054402073018419),(1327,120960171901073),(1328,8412647649397586469009),(1330,127005338452137),(1334,13651113095330338922551),(1336,11745214503),(1337,1035941169831927838),(1340,8486470663288824971398),(1347,1040455773166624934),(1349,1058466322848276625),(1353,11437499272096421175334),(1355,8412692696942356586638),(1358,1693419988063158328),(1361,1035947225669755014),(1366,708163969013839111175342243872),(1367,127008761045127),(1369,1026919682832433320),(1370,56826413423925238221193362),(1371,98967590600734),(1373,8523413693231168536710),(1374,851283146326794409),(1375,127008760971335),(1376,995415378779332754),(1377,4206317070949995151394),(1378,12322906976431257542726),(1380,968374537145409671),(1383,56826413423925238221193367),(1385,842269348727054478),(1389,15704367134),(1390,1116992773615460380),(1393,96218610016391),(1394,1026937277300359313),(1396,1121530463070388391),(1399,7637825846010816356518),(1403,15638143161),(1407,117112015798416),(1412,941344690761965702),(1414,15771516958),(1416,8634058125027780444298),(1421,13208386729564038815782),(1423,1117021365884239977),(1425,810742502202245148),(1427,13355924648408021327914),(1429,522467590057222173),(1430,968375087236792473),(1436,8412557571359201657000),(1437,1026919682631073959),(1439,1116992770998689846),(1441,1693419988130259000),(1443,208914390679581),(1444,102816082436235),(1445,68915671629080378624761991),(1446,614083246406513842272831848534),(1451,968374535332282392),(1453,968375087236792467),(1457,7626485627525405692322358319546402),(1458,11437499272096421175318),(1463,1053941280395296874),(1464,1026919682631098536),(1465,927840490828922958),(1466,828762948898177171),(1477,963872585039691799),(1479,1035926881885814886),(1481,11437373169657520111647),(1484,222109201014823),(1485,7932973744041330139274),(1487,119857236893723),(1488,126454038577185),(1489,1026927378205712529),(1490,282270278373146871828672757766),(1491,6863017558368784269427),(1496,113811198918795),(1497,8523413693231168536719),(1499,968376736571383955),(1500,117570471193471488694116358),(1502,136905573728409),(1503,118761148645521),(1506,11745411087),(1513,117570471175457090184601610),(1515,819734302857355287),(1518,14955417426364607916704153666395979791),(1522,75264044981717607803781277),(1523,9187505483784626897053),(1528,111829881547431942942285874),(1529,12765664862997775114269),(1530,100617059377294),(1531,136351656837177),(1532,7158165463545855164550),(1536,8043744286519219970071),(1542,128656685768782),(1543,111829881506892948957519927),(1545,113648177664765879021682744),(1546,837755302261809179),(1547,981883686357368922),(1552,1040450275608486038),(1554,8486466127797655748697),(1555,127005942538415),(1557,129204361732238),(1562,11745321099),(1563,968376736504135827),(1565,203417369329699),(1568,104580717400684026562592794),(1570,113811735830663),(1579,116562259992770),(1589,65289853522512868277403784),(1592,13960339651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213202fc029124d 0xa442940698052 0x2ce01489a080ef 0x4205ac0291255) (w 0xa424140118052 0x3f60148a4481d7 0x3ea082c0290be1 0xa454b40fb8052)) (q (w 0x51e0148ae4828b 0x2aca0a9c0291259 0xa459c41578052 0x64e0148b4a82df) (w 0x2f920cec02914c1 0xa44be41a18052 0x7060148be68347 0x2dc20eec0291745))) (q (q (w 0xa409c41f58052 0x9b601489308273 0x32142c02913e5 0xa4003400d8052) (w 0xa2e01485ca800f 0x22e2159c02910f5 0xa410842df8052 0xbae01488c48423)) (q (w 0x1d02178c0291675 0xa40d842f38052 0x436014810c8363 0xac2157c029055d) (w 0xa442042b18052 0xc6e01484348613 0x20204cc0290131 0xa41ab40818052)))) (q (q (q (w 0x4260148108866b 0x53a01dc0290075 0xa41ac414f8052 0x29c11683be8053) (w 0xbec43a859507b6 0x1184293804500e2 0xd141f281ea814f 0xdfa0f5c8490366)) (q (w 0x10fc117422d8696 0xd5e06183148697 0x67c13f8193010d 0x67e20b8aa28327) (w 0xd664eb802f1841 0x1cac16882cf0771 0xd6e21e835885a3 0xb46272864905a1))) (q (q (w 0x5a21b2c60f00bd 0x2f121b7c857178a 0x10dc03b43798376 0x24321bfc30b06b2) (w 0xb4c16787cb108e 0x162c16887be859f 0xb3a168c7a3059e 0x7d2167c2d10b1a)) (q (w 0xc420c9c193036a 0x4a40b341b5882e 0x16341af42d180de 0x51c4d142d3826a) (w 0x1bb441587d68623 0xe2e24084a2870b 0x8ba1cec06d0105 0xec61aa83a1855e))))) (q (q (q (q (w 0xee639681730dd5 0x187a0bac17513b5 0x117422f80450a8a 0x10b4215895d0ef2) (w 0x1d821dfc2cf0766 0xf460c081870b4e 0x2e9a1ecc2cf135d 0x22540b243db96ea)) (q (w 0x110c0e4416584a2 0x72c08a425186b2 0x2f421f8179064a 0x5de03381768397) (w 0x9545cc81a90b59 0xf9e16780e1139a 0xa120a7c03b029d 0x18bc11643ef889a))) (q (q (w 0x108a116c39509ca 0xec04a4403887e 0xc6a01dc3a3012e 0x121c62b409787de) (w 0x25c18dc4a9094a 0x77422681c6812f 0x1408a811104c6 0x39c05e821d0026)) (q (w 0x25e0bc80968223 0x1d3a0e3c2f505dd 0xb3c0004263859e 0xbbe16785ac8003) (w 0x18921f7c2cf0b5d 0xb3c2d04419859e 0x10d616785a4883b 0x280a21bc2cf0c99)))) (q (q (q (w 0xb3c4f5444d859e 0x120e167855688ab 0x2d8a0e9c2cf03a5 0xb3c5e9448b859e) (w 0x12fe1678bb88973 0x2f72264c2cf1749 0xb3c09644cb859e 0x133616786c0825b)) (q (w 0x80a14dc2cf0535 0xb3c1cd4203859e 0x133e16788428737 0x15aa039c2cf00e5) (w 0xb3c1d644d3859e 0xf0e16783c2875b 0xb226ac2cf0bed 0xb3c443402d859e))) (q (q (w 0x556167815489d7 0x542053c2cf014d 0x15456041518016 0xace0a582b280ab) (w 0x25ba106c00b0419 0x17e2167c3590936 0x164435e849b823a 0x73c02b81a70b12)) (q (w 0x294c10d8bb105ea 0x124080858b06a2 0xc2d1421b925e 0x17d402444f786a2) (w 0x86e1a8821b0a17 0x13dc0cf83c10611 0x3ac01784410376 0x1fc5298821066a)))))) (q (q (q (q (q (w 0x4041a8800f0006 0xe2c780490436 0x5b418a810d06a9 0x43603f892481d7) (w 0x9b462b83c108dd 0x1fc1c78821001e 0x1aca086c10d06a2 0x17d20cfc0e10cf6)) (q (w 0x3842ca421b86a2 0x11bc1d586c30d7a 0x4c461a821b04da 0x294c41082f5021a) (w 0xc1a8800f00fe 0x1ecc49088168007 0xc024407f8f3a 0x13c40d38b1a8007))) (q (q (w 0x231a086c58107b6 0x2c9a10dc60b13fe 0x2114280426d83a6 0x78402443359636) (w 0x13de0dc804886a3 0x103a0efc1df0091 0x7e4024440f9062 0x145628a87308a1b)) (q (w 0xf3a29cc1b91141 0x14e4002802b0372 0xae0dc81f901ae 0xd0c51b41b98092) (w 0xa5c025829883f3 0x17441258526852f 0x32c08280228497 0x69602381a48533)))) (q (q (q (w 0x2ea1a1c41d0b51 0x7840df453987d2 0x155e20587528a77 0x1a343ad81f11192) (w 0x35c08081bf09de 0x62c16a818f039e 0x15ae070872c8acb 0x32c2b588a30045)) (q (w 0x81424f85b504aa 0xb5427781a70e96 0x1222b5c18f0316 0x15fe3c785738ee6) (w 0x62c16a818f0ad6 0x1dcc06b81e68ad7 0xb540c7856b0aca 0xb542b941e78316))) (q (q (w 0x1dd22b2c18f0316 0xb84034456b88e2 0x163c0f3406985aa 0x7c43a185568b07) (w 0x14ec0df84ef0d1a 0x62c16a818f039e 0x160c3ad856503ce 0x136c21f80f4837f)) (q (w 0x3dc46441e79146 0x62c3dc80490316 0x13be18f868c81ef 0x4ac29dc2ad0bf1) (w 0x152c3e681e10e96 0x62c0e785010cda 0x6fc30e80f70092 0x4d43d240f78eb6))))) (q (q (q (q (w 0x1d2a0f0c18b0256 0x73c0f081350a76 0x62c39680f70eb6 0x4042c584ee81ef) (w 0x6fc07b861d039e 0xbec4ba84e481ef 0x6fe00980f68317 0x279a0f0c4071592)) (q (w 0x1352203c66110e2 0xb44230803100e2 0x12226ac4e50b72 0x309c02444ef914e) (w 0x155e61580488a77 0xbfe03882ff0701 0x20a4038843501c9 0x10ca072c2d110c2))) (q (q (w 0x10d62b485c108ee 0xb8c1fc81b70ef9 0xb8e03a8048836f 0x31e0638c6b0845) (w 0x17a2b2c1a704a9 0x160e1178009107a 0x18201cc0390081 0x160c0304041887e)) (q (w 0xe4020835502da 0x8bc21d805f00ce 0x5b4030804106aa 0xa1425240398012) (w 0x5b41178315087e 0x10601c83310012 0xdc033c2af06a9 0xec201bc0090082)))) (q (q (q (w 0x15408340418012 0x315c2528481050a 0xe40048005018a 0x10421f80ed0226) (w 0x10fc063803702da 0x140b6804101da 0x2b8c0244037806e 0x106164860a8073)) (q (w 0x54019843f013d 0x15601b861102e6 0xe84240816d0491 0x26202ac055001e) (w 0x3161aa8315001e 0x154062810f0c21 0x26418a4055806e 0x31e00980c586aa))) (q (q (w 0x1204157834b0949 0x5b402a8013018e 0x9c1d4828480ab 0x31e02f831b094a) (w 0x17fa076c00f055d 0x5c43944107973e 0x23c08381138e12 0xcc600b892f127a)) (q (w 0xcc2076c05501da 0x1a8c5a6433180aa 0xfe40a3805f0362 0x17e1d2803702da) (w 0x17c1dc843f09b5 0xabc00981e680bf 0x3b4198805f006e 0xc940e58b0880bf))))))) (q (q (q (q (q (q (w 0x10fc01b816d01d2 0x10fc0b6834881d3 0xb1441140ed90de 0x9c25241cb8bfe) (w 0x4ac07680cb0396 0x154366816d0d8a 0x1af402f822f087e 0x246435e40ed80be)) (q (w 0x1b543628ac50c56 0xbd41d5836901ae 0x23c07784250846 0x10fc0748aff01da) (w 0x8bc18a86cd0d92 0x1561ca805500be 0xdc00a800f012d 0xe8c117831501d2))) (q (q (w 0xbc20f405580aa 0x8ba017c91d0606 0x18202fc16d1326 0x19a030c43f00aa) (w 0x15402f80610772 0x17e1dc83b080ab 0x12a2030c9570e59 0x1df40b68439028e)) (q (w 0x43a033c43f07f2 0x1df403386110052 0xa621f803707f2 0xc5400a80e90951) (w 0xdc0b6843f0052 0x2efc18a402980be 0x5b41d88097087e 0x20fa01bc029001e)))) (q (q (q (w 0x18bc32481430b1a 0x12f4048883309ca 0x15418a83130132 0x1294040839508e2) (w 0x5b41d8843f0952 0xde01b8029001e 0x24ec01b858f018d 0x5b41d8843f0952)) (q (w 0xa6014800f00aa 0x109a01bc0c30091 0x95202ac425028a 0x1184301806d14e2) (w 0x38412a405f892e 0x206102825480cf 0x122061c0cb0c31 0xab411940c783ae))) (q (q (w 0x3b60dd804881d3 0xc82087c6550091 0x50e19d83ef096a 0x1220ebc06d060d) (w 0xae439941e7835e 0xb1639887390e5e 0xc0e18e86350fb1 0x6b418ec2ef0bd9)) (q (w 0xb0e161834c835b 0xb72040c0e10101 0x227c399873b0766 0xb0c51142dd8e62) (w 0x1384304847d0c26 0x1e7416687948587 0x1e545f987068643 0x15ac2514325865a))))) (q (q (q (q (w 0x22d42ca842902b2 0xecc272863f02da 0xa1614284a28663 0x101c19dc32d0e0d) (w 0x1d521a4c2ad10d2 0xab40f5434b8d66 0xda61558344869b 0x1d143c5834d0f39)) (q (w 0x17a425543a18f2e 0xec61f784ce874b 0x2122203c1290c41 0x9e40ba44398bde) (w 0x16e41bc816682eb 0xab4330437989ca 0x32c208443b8f42 0xc64134809c8823))) (q (q (w 0x20a42e98609104e 0x12409582ad0822 0x1f8c4908790813b 0x221423144118f4e) (w 0x25c4af44638f6e 0x12d631d83908947 0x20a4518806d0531 0x10ec30685b910c2)) (q (w 0x63214cc12b0f42 0x32c44c8057043a 0xcda02bc1bb06de 0x12219bc949125e) (w 0x12e42d4437986f2 0x22b401882a9008e 0x1e8410285d10a2e 0x10ee095880b0eda)))) (q (q (q (w 0x12429f84ad00b1 0xde4092824709aa 0x1644f68898897b 0x274425e80cb0092) (w 0x138430d88f90a9e 0x1d243d387b7092e 0x116429344bd813a 0x98c25c801d10f2)) (q (w 0x189c27c852f0a56 0xc8c2b785e50b52 0x118c2a782b50efe 0x16e4317868f05a2) (w 0x2214272847d068a 0x1d243d387b70f16 0xcb421a401d8f5a 0x4ac21d82ad0bfe))) (q (q (w 0x7626884bd003a 0xd4a124c1790491 0x125c30d87ab0f82 0xd4c490879486a7) (w 0x1eac3fe84970c36 0x1f4453401d803a 0x10ee36284358092 0x1f41af851b1175)) (q (w 0x12422cc5f500b2 0x27421d801c897b 0x7421a86cc8877 0x3440b244358876) (w 0xa6614c87b682cb 0xd961ac830b06c9 0x2524238817b14bd 0xecc070819f138e)))))) (q (q (q (q (q (w 0xdfc19c82f50046 0xe8c03e85f50722 0x10d43c580490d8a 0x8140b2419f803a) (w 0x5961ac820b087e 0x8c361820512f1 0x5960958bf702ca 0xdfc01183b30691)) (q (w 0x4ac0b2804900fa 0x10d400e8299033e 0xdfc600888e82cb 0x9c402486cd00fa) (w 0x5943d587fd0f2a 0x165200ec01d086a 0x12ec1d780cb07b2 0xa44b98059095a))) (q (q (w 0xbf445a41658092 0x12c432b826305de 0xb9c19182f7068e 0x18fc324854f059a) (w 0x1edc24b84e510ae 0xecc3d687490f4e 0xbdc1a38164833f 0x18fc24b88570d92)) (q (w 0xd7427088f91876 0xecc272864908be 0x4ac01489730eea 0x16425682e682cb) (w 0x14640b283170092 0x25cc0cf84e111f2 0x596268801d0052 0xa6636681dd0de1)))) (q (q (q (w 0x5cc0b287c10122 0x4ac0e54165803a 0xa44b980e1033e 0x1ff41388822833f) (w 0x23c070819f0f56 0xa44b984d102ca 0x25c1174165803a 0x6ec22c88c3033f)) (q (w 0x740b2807b0092 0xc5e4cb803a85cf 0xc8e3d286c50dce 0x2fdc5b288e911f9) (w 0x23c102802912e6 0x10a41828284868f 0x1f463884b50722 0x4ac02483470746))) (q (q (w 0x23c07080a90646 0x25cc0b683b305ce 0x74014817302e2 0x1bc2142c16506e6) (w 0x1f0404886cd062e 0x5b40b98165050a 0xdfc011401d803a 0x22b4018806d01c2)) (q (w 0xa1604e87b682cb 0x1eaa173c90b06f1 0x1ff43ca827102be 0x24344e88ac2860b) (w 0x4ac3d687b3067e 0x186c26883790ae2 0x19a417380d7092e 0xd4c00e84e1050a))))) (q (q (q (q (w 0x12ac06e831c850b 0xcfc05185ab08ce 0x1e2c44287b313ce 0x180c30d87ad0f6e) (w 0x15c424b885705a2 0xa4a173c4e10cd2 0x28c1f786590966 0x22b4038807f067e)) (q (w 0x186c168857105ce 0x1384334849710ae 0xc16142830485cf 0x186c18282e70821) (w 0x134406b8285092e 0x7406b4285803a 0xc16622805685cf 0xa1402487a5092e))) (q (q (w 0x12218bc09d003a 0xa1400e8497060a 0x2732182c3170f82 0xdfc05180230b56) (w 0x1b142fa807d0672 0x125c1a280490c06 0x1eb43a4878b110a 0xc5e1828285003a)) (q (w 0x22b218ec1650f41 0xa6a1a3c37f00da 0x1c1c01882ab01b2 0x9dc3cb8745065a) (w 0x1c1a018c12b04e2 0xc40b2832d06d2 0xc5c18e83470046 0x412018c305050a)))) (q (q (q (w 0x32c60086cd00fa 0x1e5413882910092 0xc1401887ab0ffa 0x7743734031850a) (w 0x5c082c7a50d8a 0x5960188173003a 0xa164c781dd0db1 0x77437c43058faa)) (q (w 0x6ec46181730daa 0xab421c8292862f 0xa4e27086690d92 0x63c065821d04cd) (w 0x2ecc03a807902d6 0xc5c14988a700da 0x215c01484d10376 0x4ac06b8305092e))) (q (q (w 0xc400e801702ca 0x1f0414c40758092 0x7400b8075043b 0x17e203ac03102e6) (w 0x1b409582ad1226 0x9c45c981a70092 0x59409586b703a2 0x180c4b9808f01c2)) (q (w 0x1d41738029092e 0x7400b821d0062 0x25a03ac03102e6 0x2520b2c22f0d8e) (w 0x17d403e808d00c6 0x5c0b681650746 0x74018807505ce 0xbbc2f9401d8092)))))))) (q (q (q (q (q (q (q (w 0xaa41d2403183aa 0x16602c804880c7 0x80a031c06313cd 0x1d6230806f00e2) (w 0x7203ec2070995 0x804245408d8b16 0x2fdc41186c4812b 0x8141f14165811e)) (q (w 0x7563db87a10e3e 0x234103c35f00b1 0x6ec1ed8bf88527 0xaac125803c8377) (w 0xf623e8613023a 0x40206ec0dd02d1 0x1e9a149c01d0526 0x1184293874900fa))) (q (q (w 0x1f60a4882308ce 0x756497810303a9 0x38406882490045 0xcb40e8827100fa) (w 0x16ec03f81d50902 0x114c23e84970c26 0x404149808d003a 0x28414d407d803a)) (q (w 0x1e5c3a2807f844e 0x47401e83e308ca 0x16e4497834515ba 0x75624b85bb09ca) (w 0x926149878b065a 0xf43db81030f65 0x118a14cc433125e 0x72401187a50946)))) (q (q (q (w 0x92414c835f00fa 0x74214cc08d0526 0xa6414881d184e2 0x724011824901c2) (w 0x1f6046807d06be 0x1ca124c92f0689 0x402052c045014a 0x1b9a03ec01d00fa)) (q (w 0x59441187a50132 0x3840b9808f03a2 0xa4c047802912e6 0x1f600e808d00fa) (w 0x5b404b8a5f045d 0x7403e810082cb 0x1f62c38584803b 0x86a0e8c2ab0935))) (q (q (w 0x11044d881a704d2 0xa460798a79088e 0x4ac25f87f30b51 0xbd42f388c68527) (w 0x1b424f865f00aa 0xce4051807280ab 0xdcc3a183930086 0x9c4031429980da)) (q (w 0x1ffc3b0879b040a 0x127c2da847d0c26 0xb9e25f85a880c7 0x1ac2177cb2d0045) (w 0x13942dc81d1034a 0x641048030834b 0x1ac41f18183008e 0x13942dc81d108ca))))) (q (q (q (q (w 0x8a018c4970b76 0x2a2c3f141d1887e 0xeb423087fd00e2 0x8c4a880d30256) (w 0x9d41f881fd16b6 0x184c3db876d1016 0x9a424b85bb08fa 0x295c3388507068a)) (q (w 0x232a069c0490056 0x27740a785d108e2 0x9ec07380bd0402 0x295c33880d30dfa) (w 0x10cc3d0817b0056 0x202c28380310586 0x184c36c80490faa 0xab41a2847d0d3e))) (q (q (w 0x157c26b402b8f6e 0x28142a9841909ea 0x12bc0d988490a8e 0x19b401588170a46) (w 0x14042dc8679108a 0x204c3db82ad09ca 0x289a015c80b0eda 0xeac4638693034e)) (q (w 0x3bc4fa842305ea 0x14942f282630046 0x274413488851212 0x197c341856f092a) (w 0x13cc21486130d1e 0x1ec42cf847d093e 0x2f62a787ad0e92 0x20dc2f282630045)))) (q (q (q (w 0x34e36f86f70066 0x15b40fe826305dd 0x1d8429585e507e2 0xbba0a7c4c5055a) (w 0x20741f081fd0916 0x53c279883707e2 0x1a3c0188433065a 0x125c2dd849f0cbe)) (q (w 0xd1413b827104d2 0x165c2e08363098a 0x153c156847d0d3e 0xd8c06985230056) (w 0x9dc13c8597098a 0xd142e0868f0d3e 0x2f4156854f08fa 0xa6a015c01d0056))) (q (q (w 0x149c2e880a10402 0x2f615786c48063 0x9a442f40d38f4a 0x22bc02188d0829f) (w 0x311414c80730b46 0x10e024806d06e6 0x8061de83ef0c6d 0x12213ac02b01ad)) (q (w 0x53c1a2407980f2 0x1b34302803a829f 0x53a01dc1790222 0x6a42644111855a) (w 0x1acc5c989cd0252 0x1ec43d5878b110a 0x252213dc02b003a 0x80205ec7a5017a)))))) (q (q (q (q (q (w 0x123c051845f08e6 0x64324806f067e 0x149c27285b902ce 0x28c02a87a68147) (w 0x2f429381670196 0x1eac3d984e50b72 0x743a487b70f62 0x1561fc802b04ea)) (q (w 0x45408c81090d99 0x1f044a4843f02f2 0x9a413c86f101de 0xab409587fd068a) (w 0x28e02a82ad029e 0xdc40c580710761 0x1d243d68767067e 0x17d205ec1250252))) (q (q (w 0x13ec36285130672 0x2f448585230092 0x27443d587ad0252 0x2f623e86130f6e) (w 0x1d9c16883710761 0x1e9a077c7490f5a 0x36406f80ef0086 0x1ecc05e852702ce)) (q (w 0x8c3a487b10f56 0xa4a021c4e50b72 0x1d643fb80a701be 0x4ac23e861313a2) (w 0x2f401d890a817b 0x1ff43e082790de2 0x288c13489490256 0xab40a7847d0c26)))) (q (q (q (w 0x8c27086690086 0x9d4015801d0146 0x256c09589228077 0x1cc07287948087) (w 0x61405080470032 0x17442fc81670496 0x241c07f80430a4e 0xfe402a82ad1446)) (q (w 0x11f430984e50b72 0x274413d40198076 0x1acc19640478f6e 0x8c02381d50086) (w 0x184c2dc85b50032 0xec23e84e5093e 0x165a00cc02b0202 0x3ea015c4c7098a))) (q (q (w 0x9841328215035e 0x96406f83be8077 0x16e415c82fb05ee 0x1394324863f0c5e) (w 0x204c12c87fc8087 0x1eac1568154808f 0x10b4215883904b2 0x5644858635008e)) (q (w 0x11f434f817112e6 0x1a0c28c84e50c7e 0x8b202ac029093e 0xae419883e102ba) (w 0xbec3ba825905ee 0x1db440987fd0fc6 0x192431f85b912e6 0x127c341851909ca))))) (q (q (q (q (w 0x7745d040738052 0x1b4c3e487190143 0x7400c80a382e2 0x36621584d2817b) (w 0x153c2cf8b43085a 0x19cc4b983d1017a 0x197c23e869f0d1e 0xa424f86830a32)) (q (w 0x7400c805500e6 0x13cc04a849481cb 0x1dd42a7869308e6 0x1f643ee87510766) (w 0x15403980e50f4e 0x1a0c23e868f12e6 0x7400c8029093e 0x13cc2a7822880ab))) (q (q (w 0x222404b898e812b 0x25405140e58faa 0x11f4347805501ca 0x188202ac019003a) (w 0x1c40378875085a 0x25cc22f818b02ba 0x10b4480406f8052 0x1bc22b89330b2a)) (q (w 0x18fc17b847508e6 0xbec27286490b72 0x1ba04ac02912e6 0xbec247833f0a8a) (w 0x231a037c02912e6 0xff40b586210036 0x25ca051c3ff085a 0x18ca072c029064e)))) (q (q (q (w 0x282077c2770ab2 0x74050c6d30f92 0x3ee00c8055002e 0x117c0c589ef06f5) (w 0xc1400b40ff85f6 0x1052084c01900aa 0x45617d818b08b6 0x4ac08a83231215)) (q (w 0x25cc0b6815902b6 0x3ec02a801702e6 0x6401484e50c7e 0x37c0a18492822b) (w 0x1bc43a834102ba 0x1394324862f07a2 0x25cc1da849f0cbe 0x14241a080a30052))) (q (q (w 0x11f4339802912e6 0x197c279881d0b72 0x192421083c9093e 0x1ee40ee406f89ca) (w 0x5c03786c9070a 0x42408a84e50b72 0x64014805501f6 0x3bc275406f803a)) (q (w 0x1043d3842d055a 0x1bc23a8473012a 0x11f434f868f12e6 0x424279881d022a) (w 0xa424f865f01f6 0x644015406f8032 0x1a3c0378095898e 0x3ec084847d0d3e))))))) (q (q (q (q (q (q (w 0x10b4391886480df 0xc6426680ef05f2 0xf241da8105055a 0x16ec23e869f0d1e) (w 0x197c279881d092e 0x164c11440a3893e 0x104216839b0a62 0x25cc051847508e6)) (q (w 0x11f4347867302e6 0x25427983730052 0x5c084811500de 0x1a7c34780fb00aa) (w 0x102037c01908fa 0x1424266843707c2 0x13cc23e867301ca 0x5cc037821c8083))) (q (q (w 0x5e00c8055002e 0x643ea82851111 0x1be03080c480ab 0x3642cf40958142) (w 0x19cc3d68c1301ca 0xf4423e869f0d1e 0xa44b9849f0cbe 0xab401580408143)) (q (w 0x114c4b983d10142 0x127c32f847d0d3e 0x5c00c81710052 0x2f402a854f003a) (w 0x10b4215844c8083 0x2d0c2cf849504ee 0x2f4020875109e6 0x11f434789730a9e)))) (q (q (q (w 0x40402a80190052 0x6745d04041802e 0x15603786d30f92 0x28636289170da9) (w 0xe8c1c58429106d 0x162c182854f0142 0x1bc23e868f02da 0x7402080550202)) (q (w 0x37200bc0170032 0x9fc109401980e2 0x30ac5fa80068083 0x182452c8318800f) (w 0x20a441381ef0ba6 0xa040cd4055848e 0x28e47685788143 0x3d205ec8030585))) (q (q (w 0x4c45184db0886 0xeac4fd40c58012 0x1d9206cc8e504e6 0x3760c181870bc2) (w 0x48c12a81810359 0x1ac3f140e5840a 0x1a616d806880d7 0xc0207dc4770a91)) (q (w 0x9643d3410588ee 0x20c4084c7b10f56 0x46660a8526822b 0x48e06880e103a1) (w 0x1f04386848108dd 0xb6408d812b023a 0x2384011412585ae 0x149c35980cb0246))))) (q (q (q (q (w 0x1e9409284e50b72 0x227c47b8a6c8247 0x10ca0a1c7290e72 0x63c0444155812e) (w 0x56e0ed80488113 0x1220b5c1bd0091 0x7c4024418383e6 0x63e0f480488317)) (q (w 0x1220c8ca650091 0x2784024419b95a6 0x6b65778048833b 0x1220abc1570091) (w 0x4f402441af957a 0x6f64778048827b 0x1220e8c1e30091 0x12dc02441d58a3a))) (q (q (w 0x78e187804883b7 0x1220f0c1e10091 0xa2c02441e98ede 0x7c6202804883df) (w 0x12202dc05b0091 0x2d2402441f385d6 0x7ee0fd80488403 0x122109caaf0091)) (q (w 0x8402441f783ee 0x8561c480488043 0x1220ecc1d90091 0xdbc024421d86ae) (w 0x3ae07580488453 0x12202fc05f0091 0x2840244007800e 0x15e02b80488143)))) (q (q (q (w 0x122116c2910091 0x6ec024403b8076 0x12607980488377 0x3ce004800f037d) (w 0x14320dfc02912e5 0x57c394424b834e 0x9d612380171236 0x3bc24184ff09d5)) (q (w 0x226c34784cd123e 0x11f4215842d0cf2 0x13cc305850109c2 0xab439c87350e42) (w 0x6fc123891b04ef 0x9ee00b872904ea 0x304a142c2b1094d 0x5c39f428b8a9e))) (q (q (w 0x188c476427b84f6 0x292148c5810afa 0x1acc4dc89cd0352 0x180c42b87290f62) (w 0x1eb442d8181092e 0x130429f40a58e92 0x6041734293898e 0x26e404086b30036)) (q (w 0xa4621e82908533 0x127c34182930585 0xac610285070537 0x1b1215cc17b0361) (w 0xf340a689a30746 0xb7c36242d9887a 0x4c4070867d05cf 0x91c2c587ab05b2)))))) (q (q (q (q (q (w 0x9ec27285b90f4a 0x1294049814c85b3 0x1b12175c43d0666 0x24bc11986e702fa) (w 0x162c08a417d86ce 0x5f4175813101c2 0x9ec123872905b2 0xa6e102829a822b)) (q (w 0x258405983ed0499 0x456158811485b3 0x1e9408981b10d89 0x6840b2411382da) (w 0x49439641a182da 0x1b3409586bc8563 0x17fc08382b10362 0x44c2c582b1855a))) (q (q (w 0x35c08a816d04f6 0x28c44418318822b 0x9bc06a888e84f7 0x4bc00085c881ab) (w 0x174414b80db01c6 0x624b85bb08ce 0xadc04c82330dcd 0x64428802d0d8a)) (q (w 0x18fc24b885701c2 0x114c3d2874909ca 0xb607088908033 0x141c39487350585) (w 0xe9206dc115011a 0xd1454982a90302 0x1a0c14984970c06 0x11e2097c205093e)))) (q (q (q (w 0x180c07185511432 0x81424b84670922 0x23e41ff8692852f 0x6fc2708467052e) (w 0x1cd4390824711ea 0xa5e39f8729040a 0x36c08a808d09a2 0x3cc28f408d81ae)) (q (w 0x108a06dc2db05ae 0x265c18340f38196 0x153459587088553 0x9bc3738bbd012e) (w 0xbbe3d2808d04d2 0xbbc19b82110d89 0xecc3d2802501c2 0xd6c098858b0f56))) (q (q (w 0x1ca41238115011a 0x1bc404b871285df 0xb613d802d0f82 0xecc04b80fb0dfd) (w 0xb4399872d0dba 0x162c1ad813101aa 0x8141238115011a 0x684075402d85de)) (q (w 0xb5c285801481ab 0x354004800f0026 0xb6046802d01ab 0x274c32084b9116d) (w 0x215c16886c50362 0x125c0be86130d3e 0x1eac3d3872908fa 0xb404687490f5a))))) (q (q (q (q (w 0x3ee23881a2805b 0x162c283829b0059 0x1f1416187a4805b 0xac2016c02d0a0e) (w 0x234089858b02da 0x13ea016c0d7005a 0x49c101408d84d6 0x125c42b89b90d66)) (q (w 0x127c34182050526 0xf9c09381ca822b 0x180c07080810302 0x60610281bf092e) (w 0x1c8415682c90001 0xedc29f8c0f0302 0x127c34184af0a86 0x204a000c1bf040a))) (q (q (w 0xad427d406380c6 0x60404683448303 0x1ecc18f890d009e 0x19a43d687b106c2) (w 0x1c62027c02d09c2 0x9bc01e86f7012e 0x2363e4812f0e72 0x4c2091c1230e59)) (q (w 0x1b7401981a18532 0x215c12380e90aaa 0x14fc14984970c06 0x72e102849f0d06) (w 0x9a413585d90341 0x24bc1a283830d7a 0x215c12380970132 0x81414984970c06)))) (q (q (q (w 0x184c091849f0d06 0x5c47b41a188fa 0x15340d081ca8407 0x127c34184af0a7e) (w 0xb405e808d040a 0xa440e641a1809e 0x1f74031826900ea 0x61c257812f0e72)) (q (w 0x1a0c1028293048e 0x6c08a4063893e 0x4c435e89b90102 0x72c04c844f0146) (w 0x180c42b824701ba 0x15342a183ab092e 0x1a0c05e80630a7e 0x14fc1018205093e))) (q (q (w 0x1a0c09180bd00c6 0x13c102802d093e 0xf3405941158342 0x14fc5f8854d0262) (w 0xf416f8712830f 0x80c0c387330d9a 0x48c04684af0a7e 0x81405e849f0d06)) (q (w 0x13c0168247022a 0x28e21e80a2811b 0x263407083d100e9 0x197c1238131022e) (w 0x127c34182050526 0x1534051820280eb 0x1d42a1853f0756 0x81424f868300c6))))))))) (q (q (q (q (q (q (q (q (w 0xb408a808d017a 0x5c4c6404f809e 0xb424f8683037e 0x22141454063840a) (w 0x1a3c12381130f6e 0x50a03ac04f08fa 0xb406a808d802e 0x127c341808c8147)) (q (w 0x6c436a408d805a 0x5b439d87cd107e 0x50e0b88000822b 0xcf40d484f507b9) (w 0x159c26b85ff11be 0x29cc0fc82ad121a 0x12bc2a181430e5e 0x19a432f847d0d3e))) (q (q (w 0x81414981bf09c2 0x45404a849f0d06 0x1a0c051808d01ba 0xb40278075093e) (w 0xb3400087f6811b 0x6fc4c6811502e2 0x28c102811700c6 0xa403a849f0d06)) (q (w 0x6016804f011a 0x1acc093801b01c9 0x6e04080e11372 0x4bc123801d1235) (w 0x7414b404f89a2 0x121c49781b2803b 0x1294362814708e2 0x1e9421e817d0666)))) (q (q (q (w 0x18e00b802d0f66 0x25c5de892f0d01 0x1e94134826f0dce 0x1d4173824880eb) (w 0x148c3d2847d0d3e 0x20601680170f66 0xdd417a8a210ac1 0x23400c8948811b)) (q (w 0x1e9c0be86c50362 0x4c44dc86b30102 0x1ecc394801700c6 0x41af82470f4a) (w 0x66016849710ae 0xcc5de854d122d 0x206097826f04d2 0xab40ee8099020d))) (q (q (w 0x4c400d86bd0dba 0x13c13781230102 0x91c00c812f017a 0x180c42b800109a2) (w 0x5a00cc02d092e 0x7200dc7290226 0x600c800109a2 0x11141dc8147045d)) (q (w 0x11c425284a7089e 0x408a82ad11be 0x1a7c00c816d0036 0x1ca2000c02d08fa) (w 0x1d40524019802e 0x4c434f852306e6 0x15a40f5892f01a6 0x11f400c87ad0e92))))) (q (q (q (q (w 0x91c000802d0f66 0x1e9c19f80a6803b 0x11427d8513003a 0x4c407089b90d66) (w 0x16e429187b101a6 0x91c270866909ca 0x15a40f5892f056a 0x43d687490032)) (q (w 0x76394802d0f66 0x1444359804d0301 0x18c2598131121a 0x148c394801d09a2) (w 0x138433484e50b72 0x7ac3bf8659048e 0x1ecc00080190ad2 0x6601687490f5a))) (q (q (w 0x6200ec3c70949 0x4041e940198036 0x5e40d584a48037 0x1c041a6404d889e) (w 0xf4026871b0e2a 0x9d42b480190002 0xb423e869f0c26 0x1c8439a834c807b)) (q (w 0x1b7c1a6404d8e76 0xab4074802b0df2 0x13423e869f007a 0x400c82750ad2) (w 0x13e432e403d805a 0x17bc50282630832 0x21242d885e507ca 0xab407788df09a2)))) (q (q (q (w 0x1cec390873504ee 0x91c00b891b0e7e 0x138444d86690032 0xf40df847d0d1e) (w 0x16f4233404f805a 0x11c411881ff094a 0xac2cd88490a6e 0x37408a82ad0a46)) (q (w 0x138444d804f0ad2 0x5b400c8001048e 0x6016803d0052 0x4200cc86b0a19) (w 0x232404180410aae 0x22b4366402b92fe 0xaa016c06d132e 0x7640f9402b83a2))) (q (q (w 0x26244cb8014807b 0x18e0ad8182809f 0xe8203ac26902bd 0x14d43a140818ad2) (w 0x89c0d2408d860e 0x47415585d1068a 0x1e540908104812b 0x1c1c155858b01ae)) (q (w 0x28e000878b065a 0x20c003827d1269 0x1cb40dc81d1130e 0x28c00b847d0d1e) (w 0x168a003c01710d6 0x2840dc802b03aa 0x1a8c126402b8146 0x1a052c43d079a)))))) (q (q (q (q (q (w 0x25c384402b8056 0x118433380a51716 0x1e9439487ab0e96 0x744015806d005a) (w 0x28c003858b0372 0x35c01589970d7a 0x11cc21684d2800f 0x11741018987106e)) (q (w 0xce41a787330766 0x1cd4390873f037e 0x11f434f868f0ce6 0x139432480170e72) (w 0xac28586bc8057 0x35c00380d5002e 0xbd451f850e800f 0x142c4cb88630672))) (q (q (w 0x138432f86690d86 0xae3cd84af093e 0x1e740158081002d 0x43938001000e) (w 0x2c6c0d380188057 0x1ce424f84f30cbe 0x1c00b873f0e76 0x3c41e589608103)) (q (w 0x95c12d80ba8147 0x140c13982f307ee 0x11a425083090126 0x1a9c09c846d08d6) (w 0x143404180a30b46 0x25fc464837d0006 0x288a001c0a1000e 0x1b5408680a784d2)))) (q (q (q (w 0x186c32f86c50da6 0x1a9c24b849f016a 0xdf402780130146 0x25fc0408003132e) (w 0x1af2001c0070056 0xab40d9893501f6 0x1ca439d872d02be 0x1afa027c007002e)) (q (w 0xc2462b805d129a 0x136420d802f0106 0xc003897f087a 0xbe464804f0056) (w 0x25fc017803d0119 0x1c34e81010656 0xbe0158003009e 0x6340c480510511))) (q (q (w 0x13643ad81610e96 0x4042b4897f036e 0x2e2a01ec98900da 0x1ca423085bf012e) (w 0x14624b88570f4a 0xf4028802d0099 0x15a4080802f00da 0xac0018007009e)) (q (w 0xe8c4cb82848007 0x5b406a80170d7a 0x48408540038006 0x162c10587950766) (w 0xc1b2802301ae 0xcb4383878f0f16 0xc43c540078002 0xe8400087970e8a))))) (q (q (q (q (w 0x1c9c00b811d0ad2 0x1e2c19687070556 0x1af2003c001000e 0x1c00b80d7097a) (w 0x21842f5402b8006 0x18c55b402d82d2 0x288c3098825005a 0x9a4141827f0d8a)) (q (w 0x1b44cb89890376 0x162c06b84ef0142 0xd9401181b90056 0xc00380ed1186) (w 0x3b400b80188057 0xb600180070033 0x15dc07e817f0951 0x26241c381bb0506))) (q (q (w 0x13bc2b98287132e 0x25fc07688c306be 0xb401280070056 0x15c24b40258006) (w 0xae07688c30e52 0x265c35e809d0d99 0x94080802b09de 0x1e003897f0006)) (q (w 0x1c04780d50031 0x1c9a001c0030002 0xf3a003c0170002 0xcd401181a700ca) (w 0x1cbc2c5873b12a6 0x5c39c873f09e6 0xc0038501108a 0xefc10488fe8033)))) (q (q (q (w 0x23ec162801f05f6 0x1ccc11685150046 0x22a439a87210032 0x211431684e111f2) (w 0x1c272863f0a02 0x1ca439c872f0e7e 0x261a00cc0170006 0x254c0118b5704f2)) (q (w 0x1cbc39f858b0e76 0x5c39c847d0d1e 0xc0038501108a 0xabc37f401f8032) (w 0x7c28a8b5702ea 0x18fc35e80190196 0x1cb423e84e50c26 0x5c001873f0e52))) (q (q (w 0x303424a4007800e 0x2114279895307d6 0x1ac21840198a02 0x309431a401f8fb2) (w 0x33c00f82fb008e 0x4741558030803f 0x1e5c393832d0e0e 0x96000878b0e8a)) (q (w 0x258435783c10719 0x11c45a3402b887a 0x36438483a71346 0x1b143d98361055e) (w 0x1a7c21e814b0b16 0x1c24f868308fa 0x25438d402d8006 0x268a017c8030e76))))))) (q (q (q (q (q (q (w 0x12bc06c83a70356 0x52c21e82af005e 0x11f434f84970c36 0x1282018c49f0d06) (w 0x1a0c21e80d90126 0x46435e403d893e 0x1b54257803d0902 0xac065802d0062)) (q (w 0xc012858b0142 0xabc369402d800e 0x52c29388d30063 0x32c01680030e72) (w 0x1c01280a10056 0x1abc2ae84468057 0x12421e80a112c2 0xac0018007004a))) (q (q (w 0x1bfc2948732805b 0xe3201ec6410e52 0xabc4b2854111da 0xc0a5843d007a) (w 0x192401680cb01e2 0x139434f88570b76 0x1c012847d092e 0x151445b402b8056)) (q (w 0x1c42178881083a 0x118443a8595008a 0x2645c586e70a4e 0x1e9c17d86c510a2) (w 0x1d243d687a50e52 0x140431680230006 0x11f434f84970c36 0x1baa016c4e50c7e)))) (q (q (q (w 0x113c396812512a2 0xf60bd809f0362 0xc3dc80991559 0x9941348248808f) (w 0x10a405385808093 0x13c402480cb10ea 0xbec2b384d7034e 0xf401784af008e)) (q (w 0x215c30d8501108a 0xbe012858b092e 0x159c0d380a704c9 0xc36482fb0daa) (w 0xe32023c4970c36 0x32c43a842912ca 0x12bc26b84f1008e 0xbec28088450daa))) (q (q (w 0x462023c0030d92 0x69c02380490196 0x1b2417d86d50ace 0x8c016802f0d7a) (w 0xc012858b0056 0x264321402d800e 0x1ec43e48023007a 0x125c42b802d0da6)) (q (w 0x992016c0070056 0x2e2c141847b052a 0x18fc01181090196 0x1baa017c00309ca) (w 0x494281895107be 0x24bc0a7403d85c2 0x215c01e82b9173e 0x14a437f403d892e))))) (q (q (q (q (w 0xf439687330572 0x16ec01180250142 0x192423e869f092e 0xb4003802b09ca) (w 0x1b340958110808f 0x9401780470d7a 0x1e01680070056 0x9c18840258202)) (q (w 0x156c04a402b8836 0x1e443ca895b0e0e 0x1e2c3cb8727065a 0xb601280030002) (w 0x68c37f81750065 0xc013872d055e 0xbe24b861b0e52 0x1cfc49a89670c15))) (q (q (w 0xc4c46681a2808f 0x11e02380498e5a 0x1cfc35e802f0046 0xbe0128007002e) (w 0xcfc32480c300a9 0x1b3c36a812b0baa 0x1b2415686bd0d9a 0x268c14e83ab0d8a)) (q (w 0x10f4013814b0056 0x9400380d70006 0xe5c07f4027805a 0xae419f87671292) (w 0x1ca43d387ab0f66 0xc3a487ad0f4a 0x139432485010c5a 0xae40b1814e8057)))) (q (q (q (w 0xc39787b91216 0xa04065803a809f 0x1c01e86410332 0x125c42b802d004a) (w 0x1f141a687cc8077 0xf44026803b0572 0x21142b4802b009e 0x35c01380230a02)) (q (w 0x1c012802f005a 0x374367834c8047 0x15a401186c50daa 0x8e003802f01ae) (w 0x15a406b834d101d 0x1ec43b087ff002e 0x1e00380230e72 0x1ca400380750a75))) (q (q (w 0x8e00b80010e4e 0x149c2e8807f0689 0x1c9c383811d0556 0x1e2c3a28797065a) (w 0xae449740258002 0x11f4309869709ba 0x8e0038023004a 0x8c16d82d50afd)) (q (w 0x6fa003c001000e 0x1c00b8739008e 0x60a011c0170d7a 0x404780ed07e6) (w 0x2c34000808f00b2 0x9600380170046 0x2b6c256801b0a1d 0x3b4103853b0f76)))))) (q (q (q (q (q (w 0x1cec000808f0e5e 0xc00385010cda 0x6e0118025002e 0x23740d183f51165) (w 0x8e0d88355089e 0x2bfc197893b00b9 0x8bc0e0844f0506 0x6c0b68003062a)) (q (w 0x8c0008007011e 0x1c047801b02da 0x148406d401b8002 0x11c40f686750f9a) (w 0x153427887c1072a 0xf7c04f84a9094a 0x5c092844f11ba 0x1cb403083b9002a))) (q (q (w 0x4003808f02da 0xc00787b90f4a 0x600d80090026 0xe272863f0605) (w 0x2003c28f0001 0x163c00040178b1a 0x8e18f88128037 0x205c58f865b1539)) (q (w 0x9623e868f0f3a 0x2013c2170001 0xd44000402b8576 0xbe09f8000805b) (w 0x201dc13b0001 0xa8c000403d826e 0x1360998000808f 0x2027c2a50001)))) (q (q (q (w 0xa7c0004051826a 0x15e063800080ab 0x202cc1df0001 0x86400040618542) (w 0x19615e800080c7 0x2035c00710f9 0x1c0e940758c8e 0x2064d5800080ff)) (q (w 0x2049c19b0001 0x2b3c00040959486 0x2760d780008133 0x13ea04fc16f0001) (w 0x4f400040a1800e 0x29e0de80008147 0x205ec0070259 0xddc00040c3976e))) (q (q (w 0x34e61b8000818f 0x206bc1e90001 0x21c00040d983de 0x36e1008000810f) (w 0x201bc0370001 0x7dc00040dd82a2 0x86010800081cb 0x2074c20d0001)) (q (w 0x87400040ef842a 0x3f6392800081f7 0x207fc1930001 0x1c136410185a6) (w 0x655a8000800f 0x1af2082c1e5102d 0x1b403c810782ce 0x1e633f849710ae))))) (q (q (q (q (w 0x42614081e7010d 0x42e4b88b3f0a79 0xd641a803500a5 0x14e2cc88670f35) (w 0x161a086c31f0f35 0x148c03e41118a46 0x25a4029407d804a 0x40c153804f03fa)) (q (w 0x39442284970c06 0x14e00b80250a02 0x4143f185b3102d 0x44e15486bc820b) (w 0x5c08bc7e50fb1 0x2f5c23041198766 0x4866068584823b 0x265c0468059060d))) (q (q (w 0x265c053412392fe 0x7d413f8086814f 0x49608480570316 0x3fe02b80ff01dd) (w 0xcfc25782ff000d 0x261a093c2d1000f 0x199c482412b91ea 0x4b627285b902d2)) (q (w 0x4be39c831f0e75 0x315c1848153071d 0x1fe2099c3c5028a 0x42a09ac7f7063e) (w 0x2341d9806d1372 0x1a0c27285b90262 0xc44c2410b893e 0x92c28088450b32)))) (q (q (q (w 0x73c01280230206 0x199c0aa80d08047 0x434011806d02d2 0x4d427285b9004a) (w 0x1b43334023839e 0x4d4011810a8063 0x5c02c81cf025e 0x70c06740238036)) (q (w 0xd401140cf8262 0x8e02c801b002e 0x1f201ac0d10e0d 0x6c00b8023039e) (w 0x5a409680348047 0x1cca01ac4e50b72 0x1ce439d872f0a96 0x144011805280fb))) (q (q (w 0x1ccc56d821e8047 0xcea029c73b0e5e 0x59c4dc8c01023e 0x13942dc813108c2) (w 0x1c1c4e287908217 0x4b63ca832d0f3a 0x41a086c10d0f39 0xb92083c06d132e)) (q (w 0x5041114137816e 0x4e621f82af0626 0x1e7209dc0470045 0x1cfa09ec7a10206) (w 0x41c183412b8256 0x41e08d84e50b72 0x253a09fc13b0046 0x32c068806d0272)))))))) (q (q (q (q (q (q (w 0x4b429381670262 0x4ec011811b0696 0x5c27286490b72 0x1a3c095801b027e) (w 0x232011c05108fa 0x1acc036832d0282 0x4c403a811b02ce 0x23d44b186fe8257)) (q (w 0x1acc09641398e7e 0x4c427286490b72 0x4fe01b86bc8277 0x1d0a0a0c04d0339) (w 0x1b4a0a1c41505ea 0xbd42618997063e 0x3841d9863f082a 0x94097813509ca))) (q (q (w 0x6c0e7808f037e 0xc520a2c023002e 0x5141838997033e 0x13400a41458046) (w 0x25c24c8450802b 0xa40b681650636 0x5160a28050828f 0x9409082cd0269)) (q (w 0x19b401181bf00fa 0x6c00b81450a02 0x1fdc16687dc80fb 0x941388019130e) (w 0x11f4347808f037e 0x39400d8145002e 0x66011807d039e 0x8e18a8171006d)))) (q (q (q (w 0x142012c03b00dd 0xb7439740198032 0x159433f403b8e72 0x180c230806d0d86) (w 0x4b4068806f892e 0x50a03ec4e50c92 0xecc08580e100da 0x18fc09a812f021a)) (q (w 0x346098807509ca 0x24a41d189cf02fd 0xbb41f689a301de 0x5342b183f707f6) (w 0xf3417580b3049a 0x18402a80d1087a 0x5c03a81cf00ae 0xb62086c0190036))) (q (q (w 0x118421e83cd0196 0x1b44cb86bd0216 0x6c00c810d060e 0xea423f829c821b) (w 0x50c1f680b28287 0x50e21e83a9053a 0xba41ea8329073d 0x10f40a182b31346)) (q (w 0x964166880e8287 0xc340a2c1350242 0x4b408580e100da 0x4c4272863f1152) (w 0x138400c810d0286 0x50c01d801b002e 0x6c00b8019021a 0x4c409d8488821b))))) (q (q (q (q (w 0xc1c1c3841e8277 0x53402381371346 0x4de21e83cd0166 0x34409581cf0225) (w 0x34627285b9026e 0x46c06881430275 0x5c27088a9021a 0x346028801b0032)) (q (w 0x11c408a82c70365 0x5c086c16d094a 0x19da089c01901a2 0x2d40e18003038e) (w 0x44c00d8429089e 0xa40df816d0032 0x2dca001c05101a2 0x305c5c78b6f0456))) (q (q (w 0x1ddc19f84ec8033 0x25644b140b58eea 0x3f412f40d18e26 0x9a40ab807503ce) (w 0xa9c0158065068a 0x30405d411392fe 0x79c0c5828d0266 0x78406180f10826)) (q (w 0x3bc02c809700a2 0x202095c00312fe 0x1b40c581690196 0x3bc097812b011a) (w 0x6c0e7805900c2 0x5c02884e50b72 0x3f2040c00312fe 0x204027812b80ea)))) (q (q (q (w 0x206001897f0226 0x79c05d823b03e9 0x32c0f080c30266 0x1b4293808d1622) (w 0x4d40978667023e 0x15c02c806101de 0x6c00b897f039e 0xc02880810866)) (q (w 0x9e459680328103 0x13c153834504d2 0x1b40b489348067 0xc1c0c480cb01ce) (w 0x9a40d6826100ea 0x25fc02782a7068a 0x20409584e50b72 0x232040c00312fe))) (q (q (w 0x1640778125014a 0x39e001805112fe 0x107c12d83870a19 0xb944d1858112c2) (w 0xf34059814d0a06 0x424028843d014a 0x324222801c814b 0x5fc0c4827f1282)) (q (w 0x32c23d826701ae 0x25fc046806d02d2 0x14435e84e50b72 0x48c073804f01b2) (w 0x42400b801b014a 0x7603a80030102 0x18c0fd82570529 0x5c04080e7003a)))))) (q (q (q (q (q (w 0x7600d800300a2 0x35409f814700f5 0xc00b801b003a 0x13dc200850c803b) (w 0x86c36940818006 0x1c4c240a58db2 0xd1405282af1182 0x30c07881a704d2)) (q (w 0x204077809b01a6 0x18bc422866d05a2 0x48427285010b72 0x5c00e8135025e) (w 0xc01481cf0036 0x10c1e1400780a2 0x123422f80730732 0xecc0ae815901be))) (q (q (w 0x192431f81bf028a 0x1404336857109ca 0x1a0c28c81350242 0x23f43654043893e) (w 0x1fb408187f08103 0x9a406b80cb003e 0x139431f8051068a 0x4444c1401f8006)) (q (w 0x7c15a85e508aa 0x15c427285b90076 0x1a0c28c85010cda 0x7e00b8051093e) (w 0x4d40df82f70085 0x192431f85b90242 0x32c114404389ca 0x11cc51240a584ce)))) (q (q (q (w 0x1c424684cf0a5a 0x1a7c01d85b1003e 0x1404336857108fa 0x14424f86830a32) (w 0x894001827d002e 0x2ce27b8188803f 0x2940f38019003e 0x48409a805900ae)) (q (w 0x10c280866d092e 0x73c00380510076 0x5c001801d0036 0x3f401c8080803f) (w 0x1a0c00f81fd013e 0x1640038051093e 0x1e00d800300ae 0x60c27b825d088d))) (q (q (w 0x394014803300c6 0xc4219401f80a2 0x2940f380d9060e 0x79c04e825e8063) (w 0x10cc01580650032 0x125c027803102e2 0x6602885010cda 0x36c0c184f701f9)) (q (w 0x45c00c81fd0102 0x2114341801f0076 0x1c0288501093e 0xc00b801d0036) (w 0x1fb409387ea800f 0x19b40a28135037e 0x6c2dc862f0c7e 0x48427285010196))))) (q (w 0x9fc0208261025e 0x7d404f809b00a2 0x5c0e7805701fe 0xf5a00cc0030212) (w 0x2941348ae90482 0x7e1538497068a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6936795525814429106322),(1,15436628150),(3,136354878472346),(6,1121498023584948377),(8,98967590600851),(10,707150363313127558),(11,235),(12,1121522764878463147),(13,219),(14,126457730318490),(15,616563659772440734535581433887),(16,16644169848),(17,10469253149),(18,14698111009),(19,12148170899),(20,1761313),(21,12685058205),(22,1925291),(23,14698111115),(26,65893172486485227199520782),(27,9731055646),(29,70730646931632093450362910),(30,10537361547),(31,11437733474670207229983),(35,1400987),(36,10268844062),(38,10537361555),(39,103366039781530),(40,114),(41,1053962173396893726),(42,1548459),(43,1417387),(44,1400971),(45,963884131992952971),(46,116561924391106),(47,247725469443809302),(48,1466539),(49,12282388627),(50,12684992669),(51,11437373169107428753439),(52,16644890819),(53,86322065752154),(55,55012397333996524976463894),(57,5030607100017743308116209690730522),(58,1695883),(59,977397681265098894),(60,765703205178048538),(61,932345738648887327),(62,38884340952088693929535527272669511711),(63,23640708038662),(64,111834788881316134773481522),(65,873778601589293190),(67,136901547188390),(68,9150625498736287105158),(69,65288783350142316842197135),(70,579425459663930110096941596806),(71,12214255649),(72,119857237147681),(73,11141341326),(74,118210788769938),(75,113812473880729),(76,6936795525814429106327),(80,54979071401994),(81,120409543753883),(83,13892952209),(84,85767141728284),(89,873798944232194186),(90,856725235101832721025060167706),(94,10276976397484404739489798),(98,136903627661494),(99,927827845304074318),(102,157240565883023),(103,846825948315760501563214159942),(104,96722109052231582134755360),(106,16711802913),(108,12684951709),(109,1187979),(110,815239504021577872),(116,99515668496417),(117,113812473872417),(118,15503646887),(119,106664104706182),(121,118761685925911),(123,94018043199622),(124,117659959230615),(125,10469253150),(126,873798945037435014),(128,227),(130,109416937314146673646043178),(131,113810863251488),(133,8043744286515327655950),(134,136904902901793),(135,136354945843335),(138,136904902000673),(139,7261716727097430492021559376371802),(140,7261716725888061932530358509297747),(142,6715263409007521685518),(146,136901479981199),(150,104580717454789900360925215),(152,14362787926),(156,11807033199947728289822),(158,9150639002936018436150),(159,270366),(160,106664037687451),(161,9187514496482849439859),(163,74962034874232036142587937),(179,1288047087694594062),(181,15503515783),(187,61964384938171274156474513),(193,1392806),(196,873790146729820294),(197,11476983951),(199,12684992654),(200,15503540393),(202,873793445264703622),(203,873797843311214726),(206,106664037671058),(218,65894464010804413272228039),(223,704545),(225,117659959230487),(226,58829979484189),(228,9150625516333104226419),(235,1392655),(237,136904701657257),(241,127008761372807),(248,127007485935751),(250,98967590625448),(261,119309226369078),(263,103372345032980684209872918),(264,1121506271398437009),(265,15503999111),(272,819754100241612915),(277,13355960682153648021583),(281,32989040082969),(286,9187523502580377649304),(296,8523413693780991352947),(330,9187514477788735529075),(343,118210520391825),(348,136902218064017),(351,127008760193063),(358,4243233072146943696927),(359,69823509831548701609443443),(369,9731956875),(376,98967590600871),(379,856757880895007686586643243027),(387,1392782),(400,579421831557859770564293869599),(402,104580126996799920915529759),(406,12215099446),(417,3689583020615439302662),(418,4026990624),(429,136904701567183),(431,15705333875),(437,104580127140965141401460814),(438,981902380739747955),(448,1504245711217672206),(454,1121523865061326963),(462,873778601320824847),(463,8043753311868605218931),(477,9187519000082476769395),(492,2028456387322359838346022978994186),(500,981904030141407347),(513,118211594100886),(515,16617195862012035563948715911994892294),(516,78617229123606),(517,58829979639850),(518,119310837670039),(519,48384350765078),(537,136349911769116),(547,569518312461471699435135221875),(560,17594266599438),(578,103371201177185291808202822),(580,856725237389638826925274415130),(587,432),(590,8634112118189757710366),(591,420),(609,8634058125027579355278),(623,616564264862611900152912478359),(624,416),(626,428),(635,12282290311),(640,424),(642,1117019716348870822),(646,1360014),(652,1666451723256750181),(659,17594266632214),(665,950359589014364275),(668,4422102624257213091369524367876211),(669,15503655095),(672,8043730788918236414067),(685,481935193209544730),(690,1396207697397170198),(697,127008761233591),(718,1117012019029393465),(732,3514655),(734,1121515618589655063),(747,23879015370781403396653070),(748,1121530462063755417),(769,3547447),(776,80273610948638),(781,3547457),(791,3514703),(799,3514711),(804,3514715),(807,128107669020840),(820,3416427),(822,3481963),(823,481935193209561117),(833,3449203),(838,1053922586415644778),(841,1666398390298755122),(857,10551929453568162258970),(859,17044175241230),(887,104576326629737570555781146),(897,481935743771099215),(898,15975272211790069809183),(929,8634058125027579117706),(931,819735405792378934),(952,86441553801710807428620317),(954,517964540790104090),(989,1117019716349010086),(995,11437526309087280939039),(1048,343),(1058,3481959),(1137,972895730300936330),(1139,8560329705974532849870),(1147,136347294523422),(1148,3416435),(1155,136351656902713),(1159,9187518998981891260583),(1165,136351656124446),(1187,12322906976431257542670),(1200,136903627784342),(1201,175925618802717),(1215,13893034119),(1220,13892706443),(1227,13892722831),(1244,10551929453568162258958),(1267,1441218405239021600),(1310,1040449725315375251),(1340,8486470663288824971398),(1347,1040455773166624934),(1373,8523413693231168536710),(1375,127008760971335),(1403,15638143161),(1425,810742502202245148),(1463,1053941280395296874),(1485,7932973744041330139274),(1502,136905573728409),(1547,981883686357368922),(1568,104580717400684026562592794)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577759 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x113c35c82110db5 0x4340b981710896 0x7c0274031802e 0xa54043401f80a2) (w 0xcc12b81828067 0x50c01d8031003e 0x1c00c80510036 0x1e00b801d0006)) (q (w 0x3340494019808e 0x41c003401d84ce 0x265c00a401f8032 0x4fc02d808d00f6) (w 0x1c4bf801f0052 0x5600d80170006 0xce00c819d000d 0xcc05780b714f1))) (q (q (w 0x75c0b34033800e 0xcc020c03b0073 0x1c08d801d09ee 0x5427285b90032) (w 0xce00180170036 0x13401e80b30039 0xcc09f81710866 0xc27285b9000e)) (q (w 0xce47b849c803b 0x1fb2021c4f700f1 0x45c1b580b50ab6 0xbc01e8433088e) (w 0x149c065804301fa 0x139432480190236 0x1c0318501108a 0x740fe8033002a)))) (q (q (q (w 0x1ca001c003002e 0x6fc01281190d26 0x5401980030052 0x2114341801d03fa) (w 0x1c08d8501093e 0x102001c051002e 0x16e400f801b0286 0x64003811b09ca)) (q (w 0xea003c0170006 0xa406a801b0062 0x1440018017000e 0x1dc44f387fc8007) (w 0x10cc09c82b7027a 0x33c15f8252800f 0xcb404b81c3120e 0x18fc30d8603000e))) (q (q (w 0x4c427284970b72 0x5c1af80030392 0x5c405440158036 0x51c075401981f6) (w 0x14400b80150036 0xc08780ee803b 0x1b3200fc01706be 0x9636a86c90816)) (q (w 0x9415789630865 0x9624b861b04e2 0x94098803f1575 0x14c096810504e2) (w 0xd7c0e780030036 0x125c30184e50c92 0x5c00e85010cda 0x1f1a012c01f000a))))) (q (q (q (q (w 0x2aec0298105034e 0xa40df808f0036 0x19b400f8005004a 0xd7c24b85010c06) (w 0x5c00e81cf0006 0x84183400580a2 0xbc200ec34504e2 0x10ca00fc0650056)) (q (w 0x7400f80218046 0xa9c0c8813d0a0a 0x14027810100a2 0x18400ec003002e) (w 0xc03a80888047 0x17f447c8080804b 0x4c435e80e104aa 0x29c361835f0392))) (q (q (w 0x69c01280270022 0x7c400d81910a0a 0x8c00e81fd0006 0x100a012c01706be) (w 0x1bc2a0807d0196 0x7f404480db0d7a 0xbe1af8003021e 0x108c105859d049d)) (q (w 0x7f401780b90162 0x14140d384970c06 0x246a017c35f0006 0xc6127825501c2) (w 0xbc0988007065a 0x7f40018505034e 0x8c00d835f003a 0x180c30d84e50b72)))) (q (q (q (w 0x64400b8025092e 0xc2003c0230006 0x125c3018505034e 0x7f4001801706be) (w 0x1c04781bf003a 0x14401180030322 0x2a1c0c584c2800f 0x130a00ec02d0616)) (q (w 0x8e016850d09c6 0x1c1a012c3210f21 0x1e743c887950cde 0x11dc3ba402f8e4e) (w 0x28c00340318e66 0xf40444033800a 0xe201dc003009a 0x16e400280070236))) (q (q (w 0xec37f403f89ca 0x1224098855b03c6 0xfc39d87330e5e 0xcc00a84e50c92) (w 0x46c001801706be 0x5040104015800e 0x1600a8005000e 0x1ac06386ef0d19)) (q (w 0x1e08d804d007a 0x14ea002c00500a1 0x1408080ed0f76 0x20c424240058006) (w 0x4c42c080158852 0x3e429c823c8043 0xbd4010800d0476 0x9c02c80230e86)))))) (q (q (q (q (q (w 0x7402b81db03ea 0xd7c00180050036 0x158c1b64021805a 0x8e01382450176) (w 0x8a019c4610d79 0x32c0e1800d017e 0x8403689970066 0x7d402a801b003a)) (q (w 0xc016835f03b6 0x91200ec00500ae 0x10942138575015a 0x83c0684021804e) (w 0x70c2be863f0c36 0x90c2728497005e 0x8401180c1017e 0xd7c0ed81f509ce))) (q (q (w 0x15400d8057005a 0x2ea010c003000a 0x160412188e7082e 0x9c01084e30af6) (w 0xb41af81db03ea 0x8602b8003000a 0x8e0bb817901b9 0x8c1b580710685)) (q (w 0x1a0c0c280450a32 0x17c29384610c92 0x14c272849f004a 0x1741cf813101f2) (w 0x73c27384fd0aea 0x15400d809b044a 0x158c05580cb003a 0xb41af81db03ea)))) (q (q (q (w 0x8e00280570006 0x8c271840d0b01 0x9c01080ab048a 0xd7c0ed81f500aa) (w 0x7400280570006 0x1c140124021805a 0x1092011c053092e 0xe32019c4e715ee)) (q (w 0xf1401984e3036a 0x238a019c3bb0176 0x137a01dc4e715ee 0x4c4019803b09c6) (w 0x9a4006823b0046 0x1640e781a70042 0x76c0fa801b004e 0x15c001802d06be))) (q (q (w 0x12010c01d000a 0xd402940238572 0x8c019c02d039e 0x15f4121808b0047) (w 0xb41af81db03ea 0xc002801b00ae 0x2e6c011403580da 0x1b400d8059006a)) (q (w 0x3415c80328047 0x1b4042864f0046 0x84274850d1576 0x3bc02c801b003a) (w 0x14016835f03b6 0x4c2006c0570006 0x84c0014015802a 0x1200ec02d06be))))) (q (q (q (q (w 0xb3400c402181aa 0x6c15c81150122 0x340df80e9006e 0x76c0fa801d01de) (w 0xc002802d06be 0x3d2006c04700ae 0x65200cc2cf04a2 0x2c8a00ec18f1312)) (q (w 0x745b78c17038a 0x5c00082a701b2 0xc00d800d0322 0x7403a8196803b) (w 0xc1ad8004803b 0xb608e86bc8047 0x4c4053830700da 0x340c880110046))) (q (q (w 0x42c35e40338006 0x7201ac30700da 0x265c01640338066 0x5417a807700da) (w 0xfa405d80f90892 0x9042be80230262 0x9c027823f0472 0x34002801d0066)) (q (w 0x36400040158036 0x764b080048003 0x2f2011c0670049 0x122412a804b01c6) (w 0x8c390872700a6 0x139424b86490c06 0x740988abb034e 0x13c04c81fd0a66)))) (q (q (q (w 0x404d801100ca 0x52400b835f0322 0x5400d800d0006 0x150407984608003) (w 0x63c171806d0d7a 0x1421e82c1032a 0x238c134890e8023 0x4400581830596)) (q (w 0x125c30d8003054e 0x2582005c005087a 0x2c02780990a66 0x5400d800d000a) (w 0x12436e400b8002 0xd403682330216 0xbc02782a7031e 0x40058abb05e2))) (q (q (w 0xd7c0c880150036 0x460068003002e 0x14c244804b00fd 0x954011809b01c6) (w 0x69c00881fd0442 0x192430181311576 0xbc27284970016 0xc000801706be)) (q (w 0x60a000c0150036 0x176407a809509c6 0x2e00180050af6 0x2aec0d385bd04a9) (w 0x82c24b86030016 0x9c11b82350afa 0x14015804f03fa 0x3400081010006))))))) (q (q (q (q (q (w 0x12c050400b802a 0x14644dc80530912 0xc1c036843d0262 0x89411c82410afa) (w 0x139432485b9005e 0x1592008c49f0d06 0x10f45de8abb0386 0x7f411b82350afa)) (q (w 0x125c3018011009e 0x2c00b8101005e 0x1400d80150002 0x1022000c00d0006) (w 0x20c308813101c2 0x13401e80190e8e 0x6c00b835f0006 0x28f400c400b8002))) (q (q (w 0x5635983248023 0x192400a80310dfd 0x4409884e50b72 0x5c1af801b0016) (w 0x2e000811b0006 0xe7419f8abf0bad 0x31c0c486110d1a 0xc026803d00d6)) (q (w 0x16e401c40118236 0x11dc620401589ca 0x192400a87330dfe 0x5c1af801109ca) (w 0x400d800b0236 0x5ac0c14001801a 0x7f4011813e8017 0x180c0d3801f009e)))) (q (q (q (w 0x452008c1bf092e 0xdac04880fb059a 0x2aec27286490022 0xd7c0c8801b0042) (w 0x40df8029002e 0xc002800d0016 0xdac05a80908023 0x842728649000e)) (q (w 0x4408d801b002e 0x2c00081bf0052 0x60288003001a 0x3b428681250305) (w 0x600180050002 0xb5400040038012 0x1e0078000800b 0x2004c0130001))) (q (q (w 0x1d34000400b85ae 0x3e3e28000801b 0x1c001800901ed 0x15cc06280688007) (w 0x1e00281010002 0x101c38183e1081d 0xe641cb82fd07b2 0x1adc4a383810252)) (q (w 0xbdc31780e1067e 0x1394324863f0b72 0x1ef40eb800f001a 0x15cc00387cd0f1e) (w 0x1cb400d87c1002e 0x1400180010f72 0x8ac02840038202 0x1384334801b0f82))))) (q (w 0x1f243dc80170f9a 0xe4c001c0010006 0xa002c00b000a 0x2001c005132e) (w 0x30d8e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h24 h31 h32 h55 h56 h59 h62 h79 h112 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577759 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4142,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1242,Z2175,Z3577⟩,⟨Z345,Z1429,(R u112 Z2359 112),Z3835⟩,⟨Z588,Z1770,Z2693,Z3941⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1984 u55 55),(R (R Z3122 u123 123) u128 128),(R Z4027 u23 23)⟩⟩,⟨⟨(R u1 Z103 1),Z1285,(R Z2218 u111 111),Z3635⟩,⟨(R u1 Z420 1),(R u125 Z1491 125),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3874⟩,⟨Z628,(R u34 Z1811 34),Z2753,(R Z3961 u79 79)⟩,⟨(R u82 Z912 82),(R u112 Z2042 112),Z3317,Z4048⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1332 82),Z2257,Z3724⟩,⟨Z491,(R (R Z1552 u96 96) u126 126),(R u34 (R u18 Z2551 18) 34),(R (R Z3900 u8 8) u23 23)⟩,⟨(R Z666 u79 79),Z1867,(R (R Z2935 u59 59) u61 61),(R Z3981 u23 23)⟩,⟨Z966,Z2091,Z3424,Z4084⟩⟩,⟨⟨Z244,(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3789⟩,⟨Z531,(R u98 Z1730 98),Z2624,Z3921⟩,⟨Z737,(R u34 Z1917 34),Z3001,Z4005⟩,⟨Z1064,(R u34 Z2128 34),Z3491,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1254,Z2185,Z3591⟩,⟨Z381,(R Z1441 u96 96),(R u112 Z2370 112),Z3841⟩,⟨Z606,Z1781,Z2706,Z3945⟩,⟨(R u82 (R u65 Z859 65) 82),Z1997,(R u127 (R u125 Z3163 125) 127),(R Z4032 u23 23)⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1293 18),Z2223,Z3670⟩,⟨(R u1 Z426 1),(R u32 Z1501 32),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3879⟩,⟨Z633,(R u98 Z1828 98),(R (R Z2805 u120 120) u126 126),(R Z3965 u79 79)⟩,⟨Z937,(R Z2060 u120 120),Z3323,Z4054⟩⟩,⟨⟨(R u1 Z207 1),Z1343,Z2265,Z3739⟩,⟨(R Z511 u66 66),(R u32 (R u24 Z1623 24) 32),(R u98 (R u82 Z2577 82) 98),(R Z3906 u8 8)⟩,⟨Z671,Z1880,(R u125 Z2957 125),Z3985⟩,⟨(R u82 Z1000 82),Z2102,Z3446,Z4092⟩⟩,⟨⟨(R Z296 u66 66),Z1394,(R u125 Z2310 125),Z3803⟩,⟨Z542,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3926⟩,⟨(R Z749 u31 31),(R u98 Z1942 98),Z3071,Z4011⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3498,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4155,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1262,(R Z2194 u59 59),Z3613⟩,⟨Z401,Z1453,(R u63 Z2398 63),Z3859⟩,⟨Z612,Z1794,(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R (R Z2009 u111 111) u119 119),(R (R u125 Z3175 125) u126 126),Z4038⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1303 18),Z2233,Z3691⟩,⟨(R u65 Z446 65),(R u62 Z1510 62),Z2511,Z3883⟩,⟨Z643,(R u98 Z1838 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3970 u79 79)⟩,⟨Z949,Z2070,Z3328,Z4059⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1364 u31 31) u59 59),Z2273,Z3756⟩,⟨Z518,(R u34 (R u1 Z1668 1) 34),Z2594,(R Z3911 u8 8)⟩,⟨Z718,Z1893,Z2969,Z3993⟩,⟨Z1043,Z2112,Z3460,Z4098⟩⟩,⟨⟨Z318,(R u32 Z1401 32),Z2329,Z3823⟩,⟨Z554,(R u98 Z1742 98),Z2647,Z3930⟩,⟨(R u32 Z780 32),Z1955,(R (R Z3094 u59 59) u64 64),(R Z4017 u23 23)⟩,⟨Z1167,(R u98 Z2154 98),Z3521,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4165,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1273,Z2200,Z3618⟩,⟨(R Z405 u88 88),(R (R Z1470 u31 31) u61 61),(R u112 Z2472 112),Z3864⟩,⟨Z616,(R u34 Z1800 34),(R u125 Z2744 125),Z3955⟩,⟨(R u82 Z906 82),(R u56 Z2017 56),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4043⟩⟩,⟨⟨Z173,(R u82 Z1325 82),Z2253,Z3716⟩,⟨(R u65 Z452 65),(R u62 Z1519 62),Z2537,(R Z3895 u8 8)⟩,⟨Z653,Z1852,Z2922,(R Z3975 u79 79)⟩,⟨Z960,Z2083,Z3337,Z4080⟩⟩,⟨⟨(R u65 Z233 65),Z1370,Z2285,Z3774⟩,⟨Z525,(R u98 (R u65 Z1694 65) 98),(R (R Z2616 u55 55) u59 59),(R Z3916 u8 8)⟩,⟨Z725,Z1905,(R u62 Z2978 62),Z3997⟩,⟨Z1052,Z2117,Z3465,Z4104⟩⟩,⟨⟨Z332,(R u32 Z1413 32),(R u62 Z2348 62),Z3829⟩,⟨(R Z561 u79 79),Z1754,(R u56 Z2664 56),Z3935⟩,⟨(R u112 Z816 112),Z1971,(R (R Z3118 u123 123) u128 128),(R Z4022 u23 23)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2170,Z3560,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4143,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1247,Z2177,Z3579⟩,⟨(R Z347 u79 79),Z1430,Z2362,Z3837⟩,⟨Z590,Z1777,(R Z2696 u120 120),Z3942⟩,⟨(R u18 (R u1 Z836 1) 18),Z1985,(R Z3123 u128 128),(R Z4028 u23 23)⟩⟩,⟨⟨(R u1 Z104 1),Z1286,(R (R Z2219 u111 111) u123 123),Z3639⟩,⟨(R u1 Z421 1),(R u125 Z1493 125),(R u112 (R Z2483 u111 111) 112),Z3875⟩,⟨Z630,(R u34 Z1813 34),(R u62 (R u56 Z2755 56) 62),(R Z3962 u79 79)⟩,⟨(R u82 Z914 82),(R u112 Z2046 112),Z3318,Z4051⟩⟩,⟨⟨Z194,(R u82 Z1334 82),Z2259,Z3733⟩,⟨Z492,(R u32 (R u24 Z1617 24) 32),(R u34 (R u18 Z2557 18) 34),(R Z3901 u8 8)⟩,⟨(R Z667 u79 79),Z1868,(R (R Z2938 u59 59) u61 61),(R Z3982 u23 23)⟩,⟨Z967,Z2093,Z3432,Z4088⟩⟩,⟨⟨Z275,(R Z1391 u123 123),(R Z2302 u61 61),Z3792⟩,⟨Z532,(R u98 Z1731 98),Z2630,(R Z3922 u23 23)⟩,⟨(R Z745 u31 31),(R u34 Z1922 34),Z3007,Z4006⟩,⟨Z1065,(R u34 Z2132 34),Z3493,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4149,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1256,(R Z2191 u59 59),Z3594⟩,⟨Z384,(R Z1442 u96 96),(R Z2380 u126 126),Z3849⟩,⟨Z607,Z1789,Z2710,Z3947⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3164 125) 127),Z4034⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1296 18),Z2226,Z3682⟩,⟨(R u65 Z434 65),(R u32 Z1503 32),(R (R u112 Z2487 112) u128 128),Z3880⟩,⟨Z634,(R u98 Z1829 98),(R u56 (R u24 Z2872 24) 56),(R Z3967 u79 79)⟩,⟨(R (R Z938 u20 20) u23 23),Z2064,Z3324,Z4055⟩⟩,⟨⟨(R u1 Z211 1),Z1344,(R u112 Z2266 112),Z3741⟩,⟨Z512,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),(R Z3907 u8 8)⟩,⟨Z694,Z1881,(R Z2962 u123 123),Z3986⟩,⟨(R u82 Z1010 82),Z2103,Z3447,Z4093⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1395 32),(R u125 Z2319 125),Z3805⟩,⟨Z546,(R u98 Z1737 98),(R Z2644 u123 123),Z3927⟩,⟨(R Z750 u31 31),(R u98 Z1943 98),Z3091,Z4012⟩,⟨(R u82 Z1108 82),(R u98 Z2148 98),Z3500,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1264,(R Z2195 u59 59),Z3614⟩,⟨(R Z402 u88 88),Z1455,(R u63 Z2399 63),Z3860⟩,⟨Z613,Z1795,(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨(R u82 Z901 82),(R (R Z2010 u111 111) u119 119),(R u62 Z3194 62),Z4039⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1305 18),Z2239,Z3697⟩,⟨(R u65 Z447 65),(R u32 Z1512 32),Z2512,Z3884⟩,⟨Z650,(R u98 Z1839 98),Z2912,(R Z3971 u79 79)⟩,⟨Z950,Z2076,Z3331,Z4060⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1366 u31 31) u59 59),Z2276,Z3763⟩,⟨Z519,(R u34 (R u1 Z1669 1) 34),Z2597,(R Z3912 u8 8)⟩,⟨Z719,Z1894,(R u62 Z2971 62),Z3994⟩,⟨(R (R Z1044 u22 22) u23 23),Z2114,Z3462,Z4099⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z1404,(R u62 Z2335 62),Z3826⟩,⟨Z558,(R u98 (R Z1745 u66 66) 98),(R u56 Z2652 56),Z3932⟩,⟨(R u32 Z783 32),Z1958,(R (R Z3096 u59 59) u64 64),(R Z4018 u23 23)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2157 98),Z3524,Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1274,Z2205,Z3619⟩,⟨Z406,(R (R Z1471 u31 31) u61 61),(R u112 Z2474 112),Z3866⟩,⟨Z618,(R u34 Z1801 34),Z2745,Z3956⟩,⟨(R u82 Z907 82),(R (R Z2033 u8 8) u48 48),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4044⟩⟩,⟨⟨Z185,(R u82 Z1328 82),(R u112 Z2254 112),Z3718⟩,⟨Z455,Z1532,Z2538,(R Z3896 u8 8)⟩,⟨Z654,Z1854,Z2932,(R Z3976 u79 79)⟩,⟨Z961,Z2086,Z3339,Z4081⟩⟩,⟨⟨(R u65 Z237 65),Z1375,Z2294,Z3784⟩,⟨Z528,(R u98 (R u65 Z1695 65) 98),(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨Z726,(R u34 Z1906 34),Z2989,Z3998⟩,⟨Z1053,(R u34 Z2119 34),Z3467,Z4107⟩⟩,⟨⟨Z333,(R Z1418 u20 20),(R Z2351 u48 48),Z3830⟩,⟨(R Z563 u79 79),Z1763,(R Z2671 u20 20),Z3937⟩,⟨(R u112 Z818 112),(R Z1979 u55 55),(R (R Z3119 u123 123) u128 128),(R Z4023 u23 23)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2171,Z3572,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1248,Z2181,Z3582⟩,⟨(R Z348 u79 79),Z1436,Z2364,Z3839⟩,⟨Z597,Z1778,(R Z2699 u120 120),(R Z3943 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1988,(R u127 (R u125 Z3161 125) 127),(R Z4029 u23 23)⟩⟩,⟨⟨(R u65 Z115 65),Z1288,(R (R Z2221 u111 111) u123 123),Z3641⟩,⟨(R u1 Z423 1),(R Z1494 u95 95),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3876⟩,⟨Z631,(R u98 Z1826 98),(R u62 (R u56 Z2767 56) 62),(R (R Z3963 u23 23) u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u112 Z2052 112),Z3319,Z4052⟩⟩,⟨⟨(R u1 Z205 1),Z1337,(R u112 Z2261 112),Z3735⟩,⟨Z498,(R u32 Z1618 32),(R u34 (R u18 Z2560 18) 34),(R Z3902 u8 8)⟩,⟨(R Z668 u79 79),Z1872,(R u125 Z2944 125),Z3983⟩,⟨(R u82 Z998 82),Z2094,Z3439,Z4089⟩⟩,⟨⟨Z281,(R (R Z1392 u95 95) u123 123),Z2307,Z3800⟩,⟨Z536,(R u98 Z1732 98),Z2636,Z3923⟩,⟨(R Z747 u31 31),(R u98 Z1932 98),(R Z3016 u126 126),Z4007⟩,⟨Z1074,(R u34 Z2134 34),Z3495,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4150,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1259,Z2192,Z3595⟩,⟨Z388,(R Z1446 u96 96),(R u63 Z2394 63),Z3854⟩,⟨Z608,Z1790,Z2719,Z3948⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2006 u111 111),(R u127 (R u125 Z3165 125) 127),Z4036⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1297 18),Z2231,Z3684⟩,⟨(R u65 Z441 65),(R u62 (R u32 Z1504 32) 62),Z2488,Z3881⟩,⟨Z639,(R u98 Z1836 98),(R u56 (R u24 Z2875 24) 56),(R Z3968 u79 79)⟩,⟨(R (R Z940 u20 20) u23 23),Z2065,Z3325,Z4057⟩⟩,⟨⟨(R u1 Z212 1),Z1355,(R u112 Z2267 112),Z3745⟩,⟨Z513,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),(R Z3908 u8 8)⟩,⟨Z699,Z1882,Z2965,Z3990⟩,⟨(R u82 Z1011 82),Z2106,Z3451,Z4094⟩⟩,⟨⟨Z300,Z1398,(R u125 Z2322 125),Z3806⟩,⟨Z547,(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z3928⟩,⟨Z777,(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64),Z4013⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3505,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4159,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1265,(R Z2196 u59 59),Z3615⟩,⟨(R Z403 u88 88),Z1464,(R u63 Z2401 63),Z3861⟩,⟨Z614,Z1796,(R (R Z2726 u55 55) u61 61),Z3953⟩,⟨(R u82 Z902 82),Z2011,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4040⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1316 82),Z2243,Z3703⟩,⟨(R u65 Z449 65),(R u62 (R u32 Z1513 32) 62),Z2513,Z3885⟩,⟨Z651,(R u98 Z1841 98),Z2920,(R Z3973 u79 79)⟩,⟨Z951,Z2077,Z3333,Z4062⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1367 u31 31) u59 59),Z2277,Z3765⟩,⟨Z522,(R u98 (R u65 Z1689 65) 98),Z2604,(R Z3913 u8 8)⟩,⟨Z720,Z1901,(R u62 Z2972 62),Z3995⟩,⟨(R (R Z1046 u22 22) u23 23),Z2115,Z3463,Z4100⟩⟩,⟨⟨Z329,(R u32 Z1406 32),(R u62 Z2337 62),Z3827⟩,⟨(R Z559 u79 79),Z1746,(R u56 Z2653 56),Z3933⟩,⟨(R u32 Z789 32),Z1965,Z3111,(R Z4020 u23 23)⟩,⟨(R (R Z1178 u88 88) u119 119),(R u98 Z2160 98),Z3553,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1277,Z2211,Z3620⟩,⟨(R u1 Z411 1),(R (R Z1473 u31 31) u61 61),(R u112 Z2476 112),Z3868⟩,⟨Z621,(R u34 Z1802 34),(R u125 Z2746 125),Z3958⟩,⟨(R u82 Z909 82),(R u112 Z2039 112),(R u62 (R Z3202 u61 61) 62),Z4045⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1329 82),(R u112 Z2255 112),Z3719⟩,⟨Z486,Z1534,Z2539,(R (R Z3897 u8 8) u79 79)⟩,⟨Z663,Z1855,(R (R Z2933 u59 59) u61 61),(R Z3978 u79 79)⟩,⟨Z962,Z2088,Z3341,Z4082⟩⟩,⟨⟨(R u65 Z238 65),Z1381,(R Z2297 u61 61),Z3786⟩,⟨Z529,(R u34 Z1719 34),(R (R Z2620 u55 55) u59 59),(R Z3919 u79 79)⟩,⟨Z729,(R u34 Z1910 34),Z2994,Z4002⟩,⟨Z1057,(R u34 Z2122 34),Z3488,Z4108⟩⟩,⟨⟨Z336,Z1423,(R u112 Z2356 112),Z3832⟩,⟨(R Z564 u79 79),Z1764,Z2681,Z3938⟩,⟨(R u112 Z821 112),(R Z1982 u55 55),(R (R Z3120 u123 123) u128 128),(R Z4024 u23 23)⟩,⟨Z1235,Z2172,Z3574,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1251,Z2183,Z3589⟩,⟨(R Z352 u79 79),Z1440,(R u112 Z2368 112),Z3840⟩,⟨Z598,Z1780,Z2700,Z3944⟩,⟨(R u18 (R u1 Z840 1) 18),Z1991,(R u127 (R u125 Z3162 125) 127),(R Z4031 u23 23)⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3651⟩,⟨(R u1 Z424 1),Z1500,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3877⟩,⟨Z632,(R u98 Z1827 98),(R (R Z2801 u120 120) u126 126),(R Z3964 u79 79)⟩,⟨Z917,(R u112 Z2055 112),Z3321,Z4053⟩⟩,⟨⟨(R u1 Z206 1),Z1341,(R u112 Z2262 112),Z3737⟩,⟨(R Z510 u66 66),(R u32 (R u24 Z1620 24) 32),(R u34 (R u18 Z2561 18) 34),(R Z3905 u8 8)⟩,⟨(R Z670 u79 79),Z1874,(R u125 Z2955 125),Z3984⟩,⟨(R u82 Z999 82),Z2096,Z3445,Z4090⟩⟩,⟨⟨Z288,(R (R Z1393 u95 95) u123 123),(R u125 Z2308 125),Z3801⟩,⟨Z541,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3924⟩,⟨(R Z748 u31 31),(R u98 Z1936 98),(R Z3017 u126 126),Z4008⟩,⟨Z1075,(R u34 Z2137 34),Z3496,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4153,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1260,(R Z2193 u59 59),Z3596⟩,⟨Z392,Z1447,(R u63 Z2396 63),Z3858⟩,⟨Z611,Z1792,(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3166 125) 127),Z4037⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1299 18),Z2232,Z3686⟩,⟨(R u65 Z443 65),(R u62 Z1507 62),Z2499,Z3882⟩,⟨Z640,(R u98 Z1837 98),(R u56 (R u24 Z2878 24) 56),(R Z3969 u79 79)⟩,⟨Z948,Z2067,Z3327,Z4058⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1363 u31 31) u59 59),(R u112 Z2268 112),Z3749⟩,⟨Z517,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),(R Z3910 u8 8)⟩,⟨Z715,Z1892,(R u62 Z2966 62),Z3992⟩,⟨Z1023,Z2111,Z3458,Z4097⟩⟩,⟨⟨Z315,(R u32 Z1400 32),(R Z2324 u111 111),Z3809⟩,⟨Z548,(R u98 Z1740 98),(R (R Z2646 u119 119) u123 123),Z3929⟩,⟨Z778,(R u98 Z1949 98),(R (R Z3093 u59 59) u64 64),Z4014⟩,⟨(R u82 Z1119 82),(R u98 Z2152 98),Z3517,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4160,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1267,Z2198,Z3616⟩,⟨(R Z404 u88 88),(R (R Z1469 u31 31) u61 61),(R u63 Z2402 63),Z3862⟩,⟨Z615,Z1799,(R u125 Z2743 125),Z3954⟩,⟨(R u82 Z903 82),(R u56 Z2014 56),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4042⟩⟩,⟨⟨Z172,(R u82 Z1323 82),(R u112 Z2250 112),Z3706⟩,⟨(R u65 Z450 65),(R u62 (R u32 Z1516 32) 62),Z2525,Z3886⟩,⟨Z652,Z1850,Z2921,(R Z3974 u79 79)⟩,⟨Z952,Z2080,Z3335,Z4063⟩⟩,⟨⟨(R u65 Z232 65),Z1369,Z2281,Z3773⟩,⟨Z524,(R u98 (R u65 Z1692 65) 98),(R (R Z2615 u55 55) u59 59),(R Z3915 u8 8)⟩,⟨Z722,Z1903,(R u62 Z2977 62),Z3996⟩,⟨Z1051,Z2116,Z3464,Z4103⟩⟩,⟨⟨Z330,(R u32 Z1407 32),(R u62 Z2339 62),Z3828⟩,⟨(R Z560 u79 79),Z1751,Z2655,Z3934⟩,⟨Z814,Z1969,Z3117,(R Z4021 u23 23)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2163 98),Z3559,Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1282,(R (R Z2217 u111 111) u123 123),Z3632⟩,⟨(R u1 Z414 1),(R u125 Z1482 125),(R u112 Z2479 112),Z3873⟩,⟨Z622,(R u34 Z1810 34),(R Z2749 u119 119),Z3959⟩,⟨(R u82 Z910 82),Z2041,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4047⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1331 82),(R u112 Z2256 112),Z3722⟩,⟨Z488,(R (R Z1548 u96 96) u126 126),Z2541,(R Z3899 u8 8)⟩,⟨Z664,Z1866,(R (R Z2934 u59 59) u61 61),(R Z3979 u79 79)⟩,⟨Z964,Z2089,Z3385,Z4083⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3787⟩,⟨Z530,(R u34 (R Z1729 u2 2) 34),Z2623,Z3920⟩,⟨Z735,(R u34 Z1916 34),Z2995,Z4004⟩,⟨Z1063,(R u34 Z2125 34),Z3489,Z4109⟩⟩,⟨⟨Z342,Z1424,(R u112 Z2357 112),Z3833⟩,⟨Z565,Z1765,Z2682,(R Z3940 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1983 u55 55),(R Z3121 u123 123),(R Z4026 u23 23)⟩,⟨Z1236,Z2174,Z3575,Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
