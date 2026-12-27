import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2546911 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816082665643) (lf 5436465225) (lf 3490135)) (node (lf 113810124972175) (lf 11289920813158069854226) (lf 51133398278219) (lf 102265050841116)) (node (lf 10330428900450144256008) (lf 103916399648939) (lf 59930564976683) (lf 10330428900450144256008)) (node (lf 87421577519247) (lf 5973352521) (lf 3449251) (lf 87421577519247))) (node (node (lf 13355901063) (lf 4094042157) (lf 133605092925651) (lf 3539303)) (node (lf 82209907429036952849072136) (lf 3825639475) (lf 6241869909) (lf 1425454)) (node (lf 102815008792731) (lf 12685107381) (lf 15906717900) (lf 102815008792731)) (node (lf 1482921) (lf 50033081278475) (lf 3227941) (lf 1482921))) (node (node (lf 11476885643) (lf 11142112670088899674150) (lf 16443416787) (lf 3424627)) (node (lf 14161240211) (lf 30239992635415) (lf 1859683) (lf 126457662455886)) (node (lf 8043618172539944263826) (lf 1548465) (lf 134156727763122) (lf 8043618172539944263826)) (node (lf 100617059360903) (lf 1679437) (lf 3359031) (lf 100617059360903))) (node (node (lf 43431850270727) (lf 3288670225) (lf 12617996332616565440534) (lf 3359103)) (node (lf 47832447049751) (lf 3825655849) (lf 127558852821190) (lf 47832447049751)) (node (lf 8117414157133615939724) (lf 47834057990151) (lf 206715166064696) (lf 8117414157133615939724)) (node (lf 15637749927) (lf 52232104534087) (lf 3342661) (lf 15637749927)))) (node (node (node (lf 9799024774) (lf 129205167038635) (lf 114912858284177) (lf 3490139)) (node (lf 113811198697611) (lf 133602945179827) (lf 12765570287955625000986) (lf 128653330300956)) (node (lf 17044376608779) (lf 103366643826858) (lf 1630361895557480490) (lf 17044376608779)) (node (lf 87421510402190) (lf 14564270279) (lf 3383707) (lf 87421510402190))) (node (node (lf 109962438189190) (lf 12684992683) (lf 133605092909203) (lf 3457387)) (node (lf 7674638256168252850316) (lf 7852204085) (lf 6241755165) (lf 119858981978166)) (node (lf 102814874558603) (lf 12685058205) (lf 202317387923504) (lf 102814874558603)) (node (lf 30239724216359) (lf 120410416455883) (lf 3244331) (lf 30239724216359))) (node (node (lf 15944059559947) (lf 97318524510375) (lf 16443482325) (lf 3375481)) (node (lf 2080563219) (lf 11437260579116744491030) (lf 194621209395299) (lf 1785946)) (node (lf 1286173) (lf 1515681) (lf 958579) (lf 1286173)) (node (lf 819750800968704134) (lf 5167996941) (lf 3522871) (lf 819750800968704134))) (node (node (lf 25840603750411) (lf 97318524493969) (lf 118761685926086) (lf 3473791)) (node (lf 100615985488007) (lf 466985) (lf 127558852591782) (lf 100615985488007)) (node (lf 18144022454295) (lf 118211393167559) (lf 208914994659388) (lf 18144022454295)) (node (lf 12416524425) (lf 12322848423588720623686) (lf 3162443) (lf 12416524425)))) (node (node (node (lf 4764852231) (lf 129205167022219) (lf 50033618231379) (lf 3162467)) (node (lf 113811198828687) (lf 102816619585683) (lf 121510733439131) (lf 113260301500446)) (node (lf 50031738724379) (lf 102816283967642) (lf 129758144315562) (lf 50031738724379)) (node (lf 2214846481) (lf 15638077641) (lf 3473689) (lf 2214846481))) (node (node (lf 2885804043) (lf 12684992653) (lf 1089990970819895442) (lf 3408241)) (node (lf 5570256915) (lf 16443154611) (lf 121510666338508) (lf 113262180548666)) (node (lf 120407194820755) (lf 4228341807) (lf 64329148424243) (lf 120407194820755)) (node (lf 56628540203047) (lf 120410282221707) (lf 3359023) (lf 56628540203047))) (node (node (lf 95118293082253) (lf 96768768688294) (lf 48934106587207) (lf 3473785)) (node (lf 5838725143) (lf 100617327796375) (lf 16242262243) (lf 1917034)) (node (lf 51129237069845) (lf 1679561) (lf 958517) (lf 51129237069845)) (node (lf 1384489) (lf 15906480331) (lf 3473723) (lf 1384489))) (node (node (lf 43433863667727) (lf 797232803100295312) (lf 1777753) (lf 100065222246416)) (node (lf 819742003734659206) (lf 1531963) (lf 7047274569) (lf 819742003734659206)) (node (lf 86440483642843358226989070) (lf 118211393151111) (lf 3162371) (lf 86440483642843358226989070)) (node (lf 32438747504683) (lf 113813078204559) (lf 3457359) (lf 32438747504683)))) (node (node (node (lf 10134610055) (lf 1053944578930204810) (lf 63227757748243) (lf 3408231)) (node (lf 1187857) (lf 837769598330101906) (lf 120960977617050) (lf 126454441230366)) (node (lf 50029859659787) (lf 4094124077) (lf 7315742765) (lf 50029859659787)) (node (lf 10805829777) (lf 15638012041) (lf 3473695) (lf 10805829777))) (node (node (lf 10403029131) (lf 1433647) (lf 7852433491) (lf 3506545)) (node (lf 10403111059) (lf 16443220149) (lf 6376087583) (lf 126456320278586)) (node (lf 120409073868947) (lf 4228243487) (lf 1666395090623021106) (lf 120409073868947)) (node (lf 96218610196615) (lf 129207314768011) (lf 3506479) (lf 96218610196615))) (node (node (lf 25839664226315) (lf 1450033) (lf 52232641372183) (lf 3391869)) (node (lf 30238650327059) (lf 100617260679318) (lf 1612345848116297766) (lf 30238650327059)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 7047159865) (lf 85837127663781805736280084)) (node (lf 7046766601) (lf 14832738445) (lf 3547567) (lf 7046766601))) (node (node (lf 87420906365063) (lf 63225878454323) (lf 729173) (lf 126453501706256)) (node (lf 963870386419851398) (lf 11584834534455804051498) (lf 15638003880) (lf 963870386419851398)) (node (lf 86441664369572064459407374) (lf 1035941177416278150) (lf 3293443) (lf 86441664369572064459407374)) (node (lf 58827831894059) (lf 114363102445710) (lf 3359063) (lf 58827831894059))))) (node (node (node (node (lf 1138823) (lf 96218878664843) (lf 5436465169) (lf 3359067)) (node (lf 113811198713999) (lf 11289920815357093109778) (lf 51133398278171) (lf 113260167282716)) (node (lf 10330573028833030750228) (lf 103916399583387) (lf 1630362445917470794) (lf 10330573028833030750228)) (node (lf 87971601793174) (lf 7047094345) (lf 3482023) (lf 87971601793174))) (node (node (lf 13356032135) (lf 7315234829) (lf 133605361361107) (lf 3359083)) (node (lf 114910844690577) (lf 4094074931) (lf 6241869901) (lf 102266795671606)) (node (lf 120407194837147) (lf 12685107373) (lf 15906472108) (lf 120407194837147)) (node (lf 1482925) (lf 12175256455500821782538) (lf 3309861) (lf 1482925))) (node (node (lf 13624369291) (lf 11142112670088899674126) (lf 14295916693) (lf 3473779)) (node (lf 14161436819) (lf 11437260579666835947558) (lf 63229100089443) (lf 128656685744206)) (node (lf 8043618172539944263818) (lf 1548449) (lf 1099011914909499570) (lf 8043618172539944263818)) (node (lf 127005875364007) (lf 5436448843) (lf 3408183) (lf 127005875364007))) (node (node (lf 25840603766799) (lf 11879702701) (lf 119311441748167) (lf 3383707)) (node (lf 100615985488019) (lf 3825655849) (lf 127558852821158) (lf 100615985488019)) (node (lf 8117414155484147122316) (lf 56630687883271) (lf 7852630077) (lf 8117414155484147122316)) (node (lf 12416589993) (lf 43435743043599) (lf 3162439) (lf 12416589993)))) (node (node (node (lf 1105927) (lf 102816082649227) (lf 114912791199944) (lf 3244381)) (node (lf 96217938911367) (lf 102816485367955) (lf 12765570287955624935450) (lf 95668115193886)) (node (lf 32437673631771) (lf 103366643826842) (lf 129207851638955) (lf 32437673631771)) (node (lf 1318945) (lf 15638012103) (lf 3293453) (lf 1318945))) (node (node (lf 109962438246537) (lf 15906218155) (lf 133605361344659) (lf 3506539)) (node (lf 7674638256168252833928) (lf 12416622771) (lf 12839352759550854397980) (lf 1490998)) (node (lf 120407060603019) (lf 12684992669) (lf 202317119488048) (lf 120407060603019)) (node (lf 56628003282983) (lf 129206509478091) (lf 3309867) (lf 56628003282983))) (node (node (lf 9887797112474236461066) (lf 97318524510351) (lf 14832803989) (lf 3408249)) (node (lf 5838659603) (lf 101717107957927) (lf 133606435250403) (lf 126458467762266)) (node (lf 33537319477275) (lf 1450145) (lf 7852679221) (lf 33537319477275)) (node (lf 1035923583082487942) (lf 6241787981) (lf 3359035) (lf 1035923583082487942))) (node (node (lf 43432789794827) (lf 11879702673) (lf 118761685926038) (lf 3506559)) (node (lf 118208171532423) (lf 12416639157) (lf 127008761233574) (lf 118208171532423)) (node (lf 18144022454287) (lf 127007486189767) (lf 208914457788476) (lf 18144022454287)) (node (lf 15637881001) (lf 12322848423588720623630) (lf 3244363) (lf 15637881001)))) (node (node (node (lf 9597689991) (lf 837765199746654346) (lf 63227757764691) (lf 3309923)) (node (lf 6420178585566483398790) (lf 133603213631667) (lf 120410684874907) (lf 117658348077086)) (node (lf 32437673615379) (lf 1548349) (lf 129207784521898) (lf 32437673615379)) (node (lf 2214830097) (lf 14027399305) (lf 3522841) (lf 2214830097))) (node (node (lf 5033287691) (lf 15906349229) (lf 1744981) (lf 3441009)) (node (lf 5570453523) (lf 12685090997) (lf 121510263619740) (lf 117660227125306)) (node (lf 102815008776331) (lf 4228341791) (lf 1666395641519816786) (lf 102815008776331)) (node (lf 56628540137479) (lf 129207314800843) (lf 3408175) (lf 56628540137479))) (node (node (lf 112710479126669) (lf 96768768688270) (lf 48934106587159) (lf 3187075)) (node (lf 3691175943) (lf 101167352135846) (lf 1892455) (lf 1982578)) (node (lf 51131384569883) (lf 1745097) (lf 134706483601589) (lf 51131384569883)) (node (lf 3825541159) (lf 14832771277) (lf 3506491) (lf 3825541159))) (node (node (lf 87420906365067) (lf 1466419) (lf 5973401685) (lf 102264245534736)) (node (lf 963857191810515078) (lf 33539064487963) (lf 7047274537) (lf 963857191810515078)) (node (lf 86441664369572614550798358) (lf 127007486173319) (lf 3187075) (lf 86441664369572614550798358)) (node (lf 58827026571307) (lf 114363102478534) (lf 3490127) (lf 58827026571307)))) (node (node (node (lf 11208351879) (lf 1053944579064422538) (lf 12470404365078758055954) (lf 3424615)) (node (lf 44531361898509) (lf 1089971177462849682) (lf 120960977551514) (lf 128653464518686)) (node (lf 50031738740763) (lf 4094124061) (lf 893005) (lf 50031738740763)) (node (lf 10805813393) (lf 1663051) (lf 3490079) (lf 10805813393))) (node (node (lf 10403045515) (lf 26941189349415) (lf 6241853525) (lf 3539313)) (node (lf 12013723795) (lf 9002857885867424759956) (lf 6376054863) (lf 128655343566906)) (node (lf 120409073868939) (lf 12685090977) (lf 133605898215603) (lf 120409073868939)) (node (lf 127005338443943) (lf 981897982156300426) (lf 3522863) (lf 127005338443943))) (node (node (lf 43431850270731) (lf 3288719405) (lf 12617996333166656897094) (lf 3416479)) (node (lf 47830836371475) (lf 1515577) (lf 1612345848116068390) (lf 47830836371475)) (node (lf 121508719763613) (lf 47834058006599) (lf 206715971502168) (lf 121508719763613)) (node (lf 11879653543) (lf 15906480269) (lf 3178821) (lf 11879653543))) (node (node (lf 96216999387271) (lf 32439284424723) (lf 729161) (lf 128652524994576)) (node (lf 3825393685) (lf 11584834534455804051482) (lf 1925227) (lf 3825393685)) (node (lf 88521357615255) (lf 1035945575462789254) (lf 3326211) (lf 88521357615255)) (node (lf 58827026554891) (lf 113813011087502) (lf 3408215) (lf 58827026554891))))) (node (node (node (node (lf 1204359) (lf 129204361732267) (lf 5436416017) (lf 3391835)) (node (lf 96217938911371) (lf 102816619602099) (lf 51133398212635) (lf 119857237147676)) (node (lf 1269787) (lf 102816351084699) (lf 1630362445917470762) (lf 1269787)) (node (lf 87971601793166) (lf 99135754527527676485877768) (lf 3514795) (lf 87971601793166))) (node (node (lf 7305658333200028598407) (lf 90673421238059478307651596) (lf 133605361377491) (lf 3391851)) (node (lf 6493974569610265067656) (lf 7852171315) (lf 6241869853) (lf 113261912113206)) (node (lf 102814874558611) (lf 12685107357) (lf 202317388120144) (lf 102814874558611)) (node (lf 12081004712) (lf 12175328513094859710474) (lf 3326245) (lf 12081004712))) (node (node (lf 13624500363) (lf 11142112670088899641358) (lf 14832836821) (lf 3539315)) (node (lf 116560313360530) (lf 11437260579666835947542) (lf 194620672491619) (lf 133054732320846)) (node (lf 8043618171440365453450) (lf 12416589985) (lf 133605831098546) (lf 8043618171440365453450)) (node (lf 127005338427527) (lf 6241755211) (lf 3424567) (lf 127005338427527))) (node (node (lf 43432789811215) (lf 97318524526737) (lf 119311441748119) (lf 3408255)) (node (lf 118208171532435) (lf 466999) (lf 1044962122311188646) (lf 118208171532435)) (node (lf 8117414157133615890572) (lf 12027664488512367419398) (lf 208914994790492) (lf 8117414157133615890572)) (node (lf 11879653513) (lf 52232104534031) (lf 3342663) (lf 11879653513)))) (node (node (node (lf 1543626759) (lf 129205167055019) (lf 114912656949392) (lf 3318163)) (node (lf 113810124955783) (lf 133603213615283) (lf 12765570287405265141786) (lf 100066161770526)) (node (lf 50029859676187) (lf 103366643761306) (lf 129758144512202) (lf 50029859676187)) (node (lf 2214846493) (lf 13490512009) (lf 3490065) (lf 2214846493))) (node (node (lf 1138699) (lf 12685025453) (lf 981902380739747986) (lf 3539307)) (node (lf 1204243) (lf 12685058227) (lf 121510733455517) (lf 126456051843126)) (node (lf 120409073885339) (lf 851282596235411612) (lf 1990771) (lf 120409073885339)) (node (lf 56628540153895) (lf 113813212455051) (lf 3375405) (lf 56628540153895))) (node (node (lf 86321394720907) (lf 97318524477583) (lf 1761367) (lf 3424633)) (node (lf 2080563207) (lf 101717107957911) (lf 15705358563) (lf 128657491050586)) (node (lf 51129505521691) (lf 103366442483872) (lf 7852679253) (lf 51129505521691)) (node (lf 1035927981128999046) (lf 14027432139) (lf 3391803) (lf 1035927981128999046))) (node (node (lf 25840603750407) (lf 11879686289) (lf 118761685827734) (lf 3539327)) (node (lf 118209782210711) (lf 12416639145) (lf 1908841) (lf 118209782210711)) (node (lf 18144022421519) (lf 127008023060679) (lf 778303) (lf 18144022421519)) (node (lf 15637749897) (lf 12322848423588720590862) (lf 3359055) (lf 15637749897)))) (node (node (node (lf 11208302727) (lf 1053944579064430763) (lf 63228026216531) (lf 3342691)) (node (lf 7600770206283894702214) (lf 133602945163411) (lf 120960977617098) (lf 119857371365406)) (node (lf 50029859659795) (lf 33539064504349) (lf 1941613) (lf 50029859659795)) (node (lf 88521357631633) (lf 15638143177) (lf 3490077) (lf 88521357631633))) (node (node (lf 2885902347) (lf 15906218125) (lf 5973385299) (lf 3457393)) (node (lf 10134659219) (lf 12416622741) (lf 6376087639) (lf 119859250413626)) (node (lf 120407194820747) (lf 4228309039) (lf 1666395641519816754) (lf 120407194820747)) (node (lf 10847144907794660253702) (lf 120410416439435) (lf 3440943) (lf 10847144907794660253702))) (node (node (lf 918828892453707914) (lf 96768768655502) (lf 52232775720983) (lf 3219847)) (node (lf 5838659591) (lf 101167352135830) (lf 57731273482279) (lf 128658296356966)) (node (lf 51131384602653) (lf 1745101) (lf 16443408564) (lf 51131384602653)) (node (lf 3825606697) (lf 15906513101) (lf 3522875) (lf 3825606697))) (node (node (lf 96216999387275) (lf 32439284441139) (lf 5973401673) (lf 113259361976336)) (node (lf 963870386419851410) (lf 33539064422427) (lf 860233) (lf 963870386419851410)) (node (lf 86441664369572614550798350) (lf 127008023044231) (lf 3195139) (lf 86441664369572614550798350)) (node (lf 58827831877675) (lf 936862535504150670) (lf 3162451) (lf 58827831877675)))) (node (node (node (lf 13355835527) (lf 1417261) (lf 12470512453668838203410) (lf 3457383)) (node (lf 44532435656719) (lf 1089973376486105234) (lf 120410617757850) (lf 133051511095326)) (node (lf 87421711769747) (lf 4094074909) (lf 892973) (lf 87421711769747)) (node (lf 160532187676712) (lf 50033081294923) (lf 3522847) (lf 160532187676712))) (node (node (lf 11476787339) (lf 26941189349391) (lf 14564368595) (lf 3359091)) (node (lf 14161207443) (lf 1499191) (lf 6376054815) (lf 119860592590926)) (node (lf 6862900449933387776138) (lf 1548473) (lf 134156727894226) (lf 6862900449933387776138)) (node (lf 100616656707719) (lf 1053955576194228362) (lf 3162419) (lf 100616656707719))) (node (node (lf 17043571204103) (lf 3288719401) (lf 12617996333166656897046) (lf 3473789)) (node (lf 30238650327047) (lf 3825655861) (lf 1612345298024710182) (lf 30238650327047)) (node (lf 6936696433977169445004) (lf 56630687899719) (lf 206715971502136) (lf 6936696433977169445004)) (node (lf 12416524455) (lf 1695823) (lf 3227973) (lf 12416524455))) (node (node (lf 113809185431687) (lf 63225878470707) (lf 14564360392) (lf 86871887822876)) (node (lf 5972959255) (lf 11584834534455803985946) (lf 59930565173323) (lf 5972959255)) (node (lf 88521357615247) (lf 1646665) (lf 3350935) (lf 88521357615247)) (node (lf 10994520702001000833034) (lf 1712209) (lf 3424599) (lf 10994520702001000833034))))) (node (node (node (node (lf 1204363) (lf 102815948431499) (lf 114912858316945) (lf 3473755)) (node (lf 113810124955787) (lf 100617462112403) (lf 12765570287955625001034) (lf 1277980)) (node (lf 17044376608787) (lf 846779546229620890) (lf 1630362445917274154) (lf 17044376608787)) (node (lf 87971601760398) (lf 14027399367) (lf 3547567) (lf 87971601760398))) (node (node (lf 1140924423) (lf 11879686315) (lf 120410953375891) (lf 3441003)) (node (lf 7674566190327676371080) (lf 4094107701) (lf 6241820701) (lf 117659958689846)) (node (lf 120407060603027) (lf 103916399665309) (lf 202317388120112) (lf 120407060603027)) (node (lf 1368103) (lf 12175328519691929477130) (lf 3211559) (lf 1368103))) (node (node (lf 7453250302387237781643) (lf 11142112669538808283150) (lf 16443449557) (lf 3252619)) (node (lf 1237015) (lf 11437260579666835849238) (lf 194621209362531) (lf 1753174)) (node (lf 8043618172539877081226) (lf 1515697) (lf 2007157) (lf 8043618172539877081226)) (node (lf 127005875298439) (lf 7315497035) (lf 3473719) (lf 127005875298439))) (node (node (lf 43433863553039) (lf 11879702697) (lf 118211661586583) (lf 3441023)) (node (lf 118209782145171) (lf 466997) (lf 1044962122311188646) (lf 118209782145171)) (node (lf 1302559) (lf 12027736546106405347334) (lf 208914994790460) (lf 1302559)) (node (lf 15637815465) (lf 52232104501263) (lf 3490121) (lf 15637815465)))) (node (node (node (lf 2617368583) (lf 129204361715851) (lf 1728595) (lf 3514795)) (node (lf 113811198697607) (lf 133602810945683) (lf 121510733439179) (lf 102265185058846)) (node (lf 50029725442059) (lf 846779546229620890) (lf 129758144512170) (lf 50029725442059)) (node (lf 18144022470673) (lf 14564335817) (lf 3522833) (lf 18144022470673))) (node (node (lf 1812062219) (lf 15906250925) (lf 1089988771796639890) (lf 3375473)) (node (lf 3422773267) (lf 12148170901) (lf 121510733389981) (lf 128655075131446)) (node (lf 102815008776339) (lf 4228341815) (lf 64329148555347) (lf 102815008776339)) (node (lf 30239724199943) (lf 129207314784459) (lf 3391789) (lf 30239724199943))) (node (node (lf 112709673787531) (lf 96218744414351) (lf 52232775721043) (lf 3449251)) (node (lf 3691241495) (lf 101717107859607) (lf 16242229475) (lf 1884262)) (node (lf 33537051025429) (lf 178126521466952) (lf 958549) (lf 33537051025429)) (node (lf 1035927981531652230) (lf 14832738507) (lf 3440955) (lf 1035927981531652230))) (node (node (lf 43432789794823) (lf 11879653521) (lf 118211594469526) (lf 86871082516496)) (node (lf 118209782145159) (lf 101717040857256) (lf 860263) (lf 118209782145159)) (node (lf 17044242358287) (lf 127008023109831) (lf 25636356158) (lf 17044242358287)) (node (lf 1400875) (lf 12322848423038629232654) (lf 3440975) (lf 1400875)))) (node (node (node (lf 13355786375) (lf 1053937981860438154) (lf 50033618214931) (lf 3359079)) (node (lf 7600842263877932630150) (lf 133603213598867) (lf 990912328639266970) (lf 1294366)) (node (lf 32437673615371) (lf 4094124085) (lf 893035) (lf 32437673615371)) (node (lf 10805829789) (lf 14564270217) (lf 3408159) (lf 10805829789))) (node (node (lf 5033385995) (lf 8707709976289488486540) (lf 6241820755) (lf 3482023)) (node (lf 12013707411) (lf 16443187381) (lf 6376087631) (lf 1523770)) (node (lf 120409073901723) (lf 4228309023) (lf 1666395641519685682) (lf 120409073901723)) (node (lf 100617059377319) (lf 129206509461643) (lf 3457327) (lf 100617059377319))) (node (node (lf 1171471) (lf 96218677297294) (lf 52232641470487) (lf 3375485)) (node (lf 5838921751) (lf 101167352037526) (lf 1612345848116297798) (lf 5838921751)) (node (lf 51131384569869) (lf 14228750536) (lf 7852466233) (lf 51131384569869)) (node (lf 7046897705) (lf 15906611405) (lf 3350935) (lf 7046897705))) (node (node (lf 113809185431691) (lf 63225610018867) (lf 729175) (lf 1179664)) (node (lf 963870385950048390) (lf 32439015923739) (lf 860201) (lf 963870385950048390)) (node (lf 86441664369572614550765582) (lf 963883583378350214) (lf 3227907) (lf 86441664369572614550765582)) (node (lf 32438747488267) (lf 114363102478478) (lf 3342675) (lf 32438747488267)))) (node (node (node (lf 11208417415) (lf 4094009387) (lf 120410953392339) (lf 3506535)) (node (lf 82209907429036952849072140) (lf 1482805) (lf 1810525) (lf 100067235512366)) (node (lf 87421711769739) (lf 4094009373) (lf 130307900154029) (lf 87421711769739)) (node (lf 1417385) (lf 58829979639883) (lf 3178789) (lf 1417385))) (node (node (lf 13624270987) (lf 25841409253391) (lf 14832804051) (lf 3391859)) (node (lf 12013756563) (lf 31339772796951) (lf 6375989279) (lf 1687630)) (node (lf 8043492070650799079562) (lf 12685025441) (lf 134156727894194) (lf 8043492070650799079562)) (node (lf 127005875314855) (lf 1053962173263995018) (lf 3309875) (lf 127005875314855))) (node (node (lf 25839664226311) (lf 3288719377) (lf 12617996333166656798742) (lf 3539325)) (node (lf 47830836371463) (lf 3825655861) (lf 127008828350631) (lf 47830836371463)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 206715971371064) (lf 8117414157133615939732)) (node (lf 11342766217) (lf 44535523139599) (lf 3293509) (lf 11342766217))) (node (node (lf 96217938927759) (lf 63225610002451) (lf 1794139) (lf 100066027552796)) (node (lf 3825393673) (lf 11584834533905444192282) (lf 59930565173291) (lf 3825393673)) (node (lf 88521357582479) (lf 5973286983) (lf 3416479) (lf 88521357582479)) (node (lf 10994736874783114616842) (lf 5436465229) (lf 3473751) (lf 10994736874783114616842))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8236bc42508d1 0xd5a36cc67704be 0xe1c1fb46db871e 0x18c12146dd87f6) (w 0x1b8633186168dbf 0x186c371c64f0b69 0x1b9e27786ce8dcb 0xc2a374c03d0125)) (q (w 0x193c32646eb8172 0x1bb608d86b68c9b 0x16c2377c4cb09c1 0x13bc2ad45b18cc6) (w 0x1b2c08d86b88de3 0x1bd6335856e8de7 0x1be62cd86f78b0a 0x19842b746fb82ee))) (q (q (w 0x1bfe32486fd8b12 0x1922380c6630c91 0x198c2e547038dc2 0x1c1e2c1861c8e0b) (w 0x77416a470989ba 0x1c3637f86f08e17 0x1252380c7010b81 0x1bfc2ae470f8766)) (q (w 0x1c4e0f084f88e23 0xfe238ac4250929 0xf3436d47178032 0x18ba38dc3f90e33) (w 0x1986330871d8cc6 0x1c7e203840906ad 0xdea390c0bf0a89 0x1672391c3fb0dba)))) (q (q (q (w 0x183c2c6459d8b0e 0x1c9610682568b1b 0xb52393c1b10481 0x16c431747298526) (w 0x1cb614983088e57 0x166237fc6ff0abd 0x612397c5b70c6e 0xfe2398c1870172)) (q (w 0x31c16a47338812 0x1b1c25a86c88e6b 0x1ce608d81748e6f 0x126a38dc71b07f5) (w 0x12e434b473b8076 0x7e4121473d8d92 0x1d060e284e88e7f 0x16f23a1c2970011))) (q (q (w 0x674140859f0ca6 0x16f607681888503 0x108423584470a79 0x1d1e15b85548e8b) (w 0x1d262a883170acd 0x1d2e12e84f70a4d 0x1d361c3838f08d9 0x149430bc71d0c2d)) (q (w 0x1d461a481868e9f 0x177238cc43d0e31 0x12ac1a7860b0c8e 0x17760e184e28957) (w 0x195a305c0910309 0x18dc2f847538b12 0x17ce30785f28be3 0x180a3aac5810b89))))) (q (q (q (q (w 0x16142e946038cc6 0x1d6632d85cc8eaf 0x1d5c304475b8b2e 0x1d7630186568eaf) (w 0x16941a7857d0bc1 0x1d861b783f28ebf 0x16da333c6670add 0x21c35f47638b06)) (q (w 0x12ec36347658012 0x195a3b4c7650ecf 0x244350476b8b62 0x5023b7c6bf0edb) (w 0x17020a0c143000e 0x1c0416341438cc6 0x17f632785fc8ee3 0x19242fcc6630bf1))) (q (q (w 0x1dd631b86688ee7 0x9142dbc56f0b6e 0x16ee2c385ba8eef 0x166a3bcc65b0cb1) (w 0x21c0c245858b0a 0x244129459b8266 0x1df62ed834e8ef7 0x15f60ce857d0b49)) (q (w 0x6122d2c3b50935 0x12f434b477f810a 0xc2c02083088f03 0x1e1610580088f07) (w 0x4bc00447878d42 0x2140c447898266 0x834288478b8266 0x1e3e04881888f1b)))) (q (q (q (w 0xbec3c8c7590b85 0xd240c147938592 0x1e5e3a985ec8f2b 0x60a3ccc4cb0a1d) (w 0x196c302479b8262 0x1e7e26585448f3b 0x117c26d87070bfd 0x1e8604483f88bff)) (q (w 0x1252371c6e30b89 0x70c12b47a3876a 0x1e9e27784da8f4b 0x1a6a3d4c7810d8d) (w 0x1a7634e87ab8986 0x1b4c3d6c4c30da1 0x1a1c08686c88f5f 0x1ece10582528f63))) (q (q (w 0x1cbc0bb47b58112 0x19aa3dbc339048a 0xa14184466b8c1e 0xf3420647b98642) (w 0x1eee1fc83fb071e 0x1b2231ac5830c69 0x148a3dec687094a 0xd5420647bf87aa)) (q (w 0x15242af47c186a6 0x1f1633186228f87 0xdcc1fc47c78c92 0xc6c0fc82fc8f93) (w 0x48c35b86870f97 0x1f362b68105026e 0xbbe0cf81a305dd 0x1f3e1cd840f0939)))))) (q (q (q (q (q (w 0x19023e8c72b0a4d 0xf341df46418c9e 0x188e38e86228fa7 0xef2331c6630c79) (w 0x1f5624c849d079e 0x161c32247d78122 0x1aa40d886ca8fb3 0x1f76331862e8fb7)) (q (w 0x1f7e31f865b0b85 0x1d4e2b487530c79 0x15823f0c37107f5 0x188c28347e38c92) (w 0xff41fc46238a52 0x192e3bc864a8fcb 0x1f9e35f84b70d91 0x167c3f4c6530ae1))) (q (q (w 0x18fa3f5c19d0002 0x198c32447ed8cb6 0x14d43ef82c48fdf 0x115416247f18ada) (w 0x15fc32485c30abe 0x15b431e863f0b12 0xb14380855e88ab 0x115429b8457089e)) (q (w 0x69c26e444f8ada 0x18fc32d861888ab 0x115c22c853909ba 0x15cc2b8800088af) (w 0x15c60cb818488b3 0x159a2b9c7790c61 0x152429b463d8a8e 0x1fce3c882c88c7f)))) (q (q (q (w 0x1fd6369827d05f2 0x15823fbc1310011 0x862380c2c70e02 0x196c2d947f9844e) (w 0x12ca3fec5cd0ff7 0x4dc24c415b82b6 0x20060d882c68fff 0x200e2b6827d05fd)) (q (w 0x1752402c1b1048d 0x31c0c445878b0e 0x201e04687688bab 0x195a404c1b109b9) (w 0x202e17d87058e0a 0x171a406c08d030d 0xc4435b480f8b06 0x144a408c27304fa))) (q (q (w 0x205602088138086 0x1a1c18d880b0ad1 0x9f4004811d0f7a 0x1cf42b687890d6e) (w 0x1454287480b820a 0x20661d983fa902f 0x1f7e16187df0a6d 0x206e01e803f0a25)) (q (w 0x113e13e8549089d 0x1d9c39b83b30d7d 0x207e2778560903b 0x1a5a2f6c71d0bd9) (w 0xecc38ec6bf097e 0x7bc12b48218e7a 0x94a412c1a71047 0x1d9c35f4827841a))))) (q (q (q (q (w 0x1b643e882429053 0x20123e8c56d0d42 0x2f40c148058ada 0x167a416c49d1057) (w 0x20be0ce85f50ca6 0x18a2418c1390931 0x20ce2e886378c6e 0x1adc0fc88030a12)) (q (w 0x8b412948358da6 0x76c129422d8452 0x203e407861c906f 0x20e62b684dd0586) (w 0xbf241dc27d05f5 0x1892419c5071066 0x161c17c483d8cb6 0x1cae3958242907f))) (q (q (w 0x1892272c1df09c9 0x2343b247fb8ff6 0x210e3f3884187ba 0x17d2422c12f0d6d) (w 0x194c2f445f58ca6 0x211e12c82548bd3 0x1582424c3b30939 0x69c163484b89da)) (q (w 0x213e28b856a909b 0x2146046801f0311 0x11ac1bcc38906f1 0xf8426e485388de) (w 0x1604312861b0a12 0x91c2d985b50afe 0xf862b684c303f2 0x14a2312c4250939)))) (q (q (q (w 0x193c30d48558a2e 0x193e38581ca8c37 0xfea372c6e509b5 0xec1fb470b86de) (w 0x94c020818490af 0x7c011846e90b3 0x217604883f690b7 0x130c2e487d90a71)) (q (w 0xf3c24c47d98592 0x217e0988188879f 0x149a38cc71908d9 0x13fe12084d909fe) (w 0x902430c37108dd 0x9cc16c48638dc6 0x157c3f7853690cb 0x1c0c26c47ef8a92))) (q (q (w 0x13542824867903e 0x16cc31485270482 0x16242bf85830c5e 0xbf42e585cd0ba2) (w 0x7e42b6831b0a2e 0x15fe23b855e89ab 0x14da2e5c2730621 0x9f418d86298ea6)) (q (w 0x1e463c882c48ea7 0x203e26d880f058d 0x18bc2da861d09fd 0x171c2c485810b06) (w 0x13bc16385c10b8a 0x13fe0d8856d05ca 0x1606295861709b5 0x15aa2c1c6370a0d))))))) (q (q (q (q (q (q (w 0x7e428b82430ed6 0x2441fd45898ada 0x171632782d88b83 0x9f43c84617817e) (w 0x176a327c56d1006 0x176e1a780010fd2 0x1dae13a827b0fd5 0x6123c8c2b90aa9)) (q (w 0xa4c16c47e980e6 0x21ae149831090d3 0xb223afc75f0339 0x218e0d8856d10c6) (w 0x11aa436c0bd01ed 0x112429e486f884a 0x21ce211849910e3 0x19c243ac3b307e5))) (q (q (w 0x127243bc69f00c6 0x3440b943cf879e 0xa4c2a24879897a 0x21f626f84ce90f7) (w 0x165a143c28705a9 0x152437f487f8cb6 0x220e3ce86649103 0x176a442c56f090e)) (q (w 0x13a2443c39d0742 0xbf2444c391070e 0x21e608588790eb6 0x126424a80430779) (w 0x223609b830a9117 0x4dc24e850b0621 0x224628b8502911f 0x5e00b838d0051)))) (q (q (q (w 0xccc0b941e983d2 0x21fc302438d8236 0x105c20885da8c0b 0x2410181a48823) (w 0xc2243fc1c50376 0x5ca449c2b10572 0xa244ac3330216 0x225e05580a90026)) (q (w 0x95a44cc36f08dd 0x10c42b4837906e 0x226e149853e90af 0x21aa44ec1230309) (w 0x19ac300486b8422 0x227e22f866b8ade 0x15ba450c6f90719 0x196c33248a38cca))) (q (q (w 0x159432cc56f0cb2 0x17862f0834e8ccb 0x182234fc3370d3d 0x1dd430e46f78dee) (w 0x19a42b7461d8ade 0x1d3e3a784d68cd3 0x227a300c60f0c01 0x19b23bac0e1066e)) (q (w 0x227e2b782ff0b0e 0xc6c17d87050ad5 0x17262ec85c8914b 0x229e2b782c50cda) (w 0xfca454c0d705ca 0xfea455c3f7003a 0x22b643083710032 0xb22457c31b05f5))))) (q (q (q (q (w 0xac42aa48b18b92 0x72a459c53d0a8a 0x22d616982d5003e 0x5ca45bc4cb1165) (w 0x19842b748b981c2 0x22ee27784d68cc3 0x13aa45ec2ed05a5 0x1c4c27548bf86e6)) (q (w 0x196c451471389c2 0x230617e85cd8b9a 0x15a2461c11b05fd 0x177c1a748c58a8e) (w 0x177e3078608869f 0xb12304c13b0939 0x173417d48c781c2 0x1a2e34f868a8b9b))) (q (q (w 0x1a7e2b788830911 0x60a441c3250615 0xdbc23448c98176 0x23360d384d89197) (w 0x5d23b9c77308b5 0x210c39e48cf80ca 0x234622487909087 0x1ea2469c76f0f51)) (q (w 0x12e41c647698ed2 0x22e619b88b8871b 0x21e23c9c32f0f25 0x15e400048798666) (w 0x15ee2bd80008af3 0x22bac5750001 0x167c0ce40018aee 0x167e2d0819c8aef)))) (q (q (q (w 0x8920cec5a30339 0x16b411245a18b5e 0xe162f38384844b 0x16822b7c66d0add) (w 0x183c2ca45a18cb6 0xe1630783848b2b 0x164a2c7c5d90b1d 0x194c30845938bb2)) (q (w 0x16b632985e28b47 0x22bac6550ae9 0x191c2cf40018c8e 0x162e306858a8b3f) (w 0xd3a2bcc60d0af1 0x175c2bd434f8c1a 0x16be3b388d28af7 0x1f2a2ebc4bd1171))) (q (q (w 0x63443c45d98662 0x179e25e87748bc7 0x1bc2306c35907e5 0x444457460f8ee6) (w 0x191e1cf88848c23 0x85a1c0c3810ebd 0x8a410b46538082 0x30432ac3110616)) (q (w 0x1984294465b800e 0x16fe2bc85be8cdb 0x15123b9c43f10e1 0x122a3bac53f0882) (w 0x1294088856b0eba 0xd6c2ed47cb8636 0x1984292435b86c2 0x21c631a852886c3)))))) (q (q (q (q (q (w 0x85a43cc783042d 0xc441918885807a 0x22e60c288af8616 0x234e29485730acd) (w 0x150246ac57b0bed 0x1be40b948d7881e 0x236e002814491b3 0xb5246ec70505f9)) (q (w 0x19b246fc29501c6 0x103c24c466d8a2e 0x11ba470c45d020a 0x39400448e386ea) (w 0x239e3bc861891cb 0x18e23aec75d0911 0x1d742b446398bbe 0x15923aec31b0222))) (q (q (w 0x1de4243853309fa 0x23a6301848889fb 0x15a430885310911 0x23b6115852291d7) (w 0x23c628688ef8a26 0x1cd2479c01b0011 0x1e40c3473584e6 0x1bc43e3889091eb)) (q (w 0x1d723e3c5490986 0x146c3af475d894a 0x4d43fb48f78a3a 0x15ec2f283668fef) (w 0x23c61d988f091f3 0x23ae252811111d5 0x23ee08684a50911 0x159247ec01d08dd)))) (q (q (q (w 0x2f421848ff8a2e 0x14d2480c46d08d2 0x132c28649038982 0x241e1b684e8920b) (w 0x24261e583c507d1 0xfa4019800d0af5 0x9cc481403387da 0x14cc059841a9217)) (q (w 0x3bc471441b8a6a 0x24361c4847c91c7 0x39c2a0846f088e 0x24461ac846c921f) (w 0x14fa47fc54911fd 0xe2c27149138a8e 0xdd4236491589d6 0xc34156829a922f))) (q (q (w 0x10ba48dc3111233 0xb5248ec49b0182 0x37c443491f817e 0x248e1af845a9243) (w 0xc3232dc0c30cb5 0x1492492c3230412 0x2402493c3ff0a36 0x126a494c35306da)) (q (w 0xa4c16943bd877a 0x244e26089129257 0x12be25784ad06ad 0x143428983d711d9) (w 0x24b6075891691db 0x722497c0eb08d9 0x24c627184e10046 0xb6416b82ab0539))))) (q (q (q (q (w 0x24d607481c71267 0x144c28f80410425 0x3bc48b451f8a1a 0x11141e986da926f) (w 0x247648e84948db7 0xa6a49cc1270931 0x24ee184830d017e 0x24f633386410a65)) (q (w 0x19ae33584151245 0x1252491c0cf02e5 0xd5a49fc3d707a2 0xa4c45a494187a6) (w 0x251600180f09287 0x23aa306c39b0c19 0x183424348eb8636 0x18362fc860308b6))) (q (q (w 0x23c447683551239 0x251e1b784e0923b 0x1c3a4a4c0810309 0x8ac109494b887a) (w 0xdc438b846c929b 0x253e03b83fa8e2f 0xe963be85e90749 0x110622484410e1d)) (q (w 0xfda2f4c3b31239 0x24761db8513007a 0x15a24a5c4451295 0xe5438949518a92) (w 0x2556070817692a7 0xa02306c4150c19 0xe6c1fb42818542 0x256627684e892af)))) (q (q (q (w 0xfda4adc05707ed 0x39c235495d876e 0x10a4235495f8852 0xfec021818492c3) (w 0x259614b831092c7 0x24e24b3c37307f5 0x10f421849398856 0x11b405e88ca92d3)) (q (w 0x2e444c496b86de 0x254c270496d8182 0x25be1ea835692a7 0x116a4b8c41508b9) (w 0x38c0c14973882a 0x25de13982d292eb 0x1362315c5f30c55 0x2040c349798982))) (q (q (w 0xe540f384f892f7 0x15442a788f692fb 0x2606265871292ff 0x260e00f80bd0011) (w 0x12724b3c3b312cd 0x2616213846f07e2 0x224c3c20d0621 0x132c28949898082)) (q (w 0x263613582549317 0x94a4c7c31b0ad5 0x10f438d499183de 0x264e430837108da) (w 0x265627a84f711ed 0xfda4cbc2110621 0x45c2bd49998112 0x4642bc499b8226)))))))) (q (q (q (q (q (q (q (w 0xab4188499d822a 0x4b4186499f861a 0x111c21e853c9343 0x269603d82549347) (w 0x268a4d3c20d0619 0x2241fd49a98996 0x20dc0e682569357 0x21f24d7c20f135b)) (q (w 0x1fe412b49b18a5a 0x30424a47f984aa 0x19342ad49b38936 0x26de04883f8936b) (w 0xeea4dcc28d0611 0xeee289850f07a2 0x5a4ddc2970615 0x5e05380a903ca))) (q (q (w 0x29e2b0870309b5 0x2ac0f68399112d 0x241426588ee83cb 0x1c0e00e846c8733) (w 0xc22477c1bb04a1 0x3da4dec30d017e 0xdac1ab49bf800e 0xfa41e385249383)) (q (w 0x18bc30f85f307fe 0xec00443c78dc2 0x1cf4233849d0172 0x1c741f887a906e2) (w 0xa7419e830c87d3 0x1aac16b82d90556 0x22431286a10362 0x1cf4004803d0076)))) (q (q (q (w 0x1b3c1f88371034e 0xfa43d4871d06de 0x16144ad817087d3 0x1c742b682fb0ba6) (w 0x15a40f788dc82e3 0xffe26685470a22 0x9f436985450a82 0x127c36d831b02e2)) (q (w 0x15b41d4893f1366 0x25b423580bf020a 0x1ea438e84270172 0x1adc09386870d2e) (w 0x95a0b8c73d0272 0x20e40f786a1034e 0x1ebc327883504fa 0xb941cd83f10da6))) (q (q (w 0x111c4d986d10a82 0x5c41ab84451296 0x1a1c35b80cf031a 0x2fc09c81050d2e) (w 0x25b4367846b024e 0x2e4237836906b2 0x1ea438e873d084e 0x1d344b741718d56)) (q (w 0x1aaa327c8750a1a 0x14e40d8883990ca 0x18bc2dd8663048a 0x22432c56d0c76) (w 0x256e24b88dd8172 0xc6c2ec8705109d 0xdc403e83f89387 0x271e0d384ea938b))))) (q (q (q (q (w 0xd5c4e4c4450931 0x27360d382449397 0x273e07380ef0011 0x22b44ad49d18f52) (w 0x22b639e871d0f52 0xfec36d803b092d 0x22b24adc3b507e6 0x1b8422a48ad8db6)) (q (w 0x2222ac65705b2 0x27324e9c089011e 0xf5448e49cd8b76 0xdc41b4800906ae) (w 0x208438e850d0f52 0x27543df887493ab 0x133c28685130456 0x1ea42138425083e))) (q (q (w 0x275e410873d0e3a 0x1c3c43a86db08d1 0xa942cf85ea93b3 0x172c29c42a58746) (w 0x18bc28a85288747 0x11b22cfc5b10a22 0x9122e5c4691306 0x69c380459f8b3e)) (q (w 0x276e27084eb09da 0x50c27486491095 0x2ec00482c510b6 0x276c268854104e6) (w 0x27642b6844705ca 0x27443558471018e 0x1cf41b788cb12b6 0x50e38e87a91132)))) (q (q (q (w 0xb942af81a70ee1 0x151c1ab839509d2 0x15b431285410752 0x27443558471018e) (w 0x6400480bb12da 0x232c4ad81430e36 0x1ea444c873d06de 0x22b43b047718e3a)) (q (w 0x13841ca83570752 0x256c0a1877109a2 0xdbc44c88cb13b2 0x50e39e871d0f52) (w 0x256c23788ad07e5 0x1c7439e87a908d2 0x50c3e386ce8ee3 0xe6c23889d90da2))) (q (q (w 0x11a439e871d0ee2 0x192440f47718f52 0x1dc63b886d2903f 0x2ec425c0190011) (w 0x268c2a2871b115b 0x11bc266895b0ee2 0x1c743d489d908d2 0xffa234c1430e7a)) (q (w 0x1adc2a285410636 0x1a1c0048139017e 0x127c1e984af10ae 0xf3c49f8495020a) (w 0xdc40a1856d0752 0x1ea438e846906d2 0x145445243ff8e7a 0x10409d85110d6e)))))) (q (q (q (q (q (w 0x1a1c05c82730012 0x12b42358541020a 0x252c2208625093e 0xdc42b688210e1e) (w 0xda41ff83570e7a 0x11063d4871d08d2 0x11ac05d87a30011 0x13344d187750ee6)) (q (w 0x1cf41ff83570882 0x11a41b483710286 0x11aa1ffc7a90e3a 0x110605d80bf1392) (w 0x42c41a89ad0d41 0x1b3c3d786d10d6e 0x1dc618886ab0d2e 0x20d612a83410615))) (q (q (w 0x20d435b810b1005 0x13740d381b10d42 0x18b431385870c36 0xfc43b881ef0a12) (w 0x274424e86ab0736 0x12b423586870172 0x1a5c3698359088a 0x1b3c1ff87af0da2)) (q (w 0xdc400484410286 0x1ea439e871d08d2 0x1374370881e888b 0xb5416c82db034e) (w 0x5c4235877188e2 0x110422284990172 0xffc3d783590e7a 0xdc400481430d9e)))) (q (q (q (w 0x111638e87a908d2 0x15a440fc31b0d0d 0x1a1a452c49f095a 0x4140858497095a) (w 0x9e4279882e892f 0xbec26b841b03ea 0x161c370866305fa 0x1a1c32f86570636)) (q (w 0x1e042b684ad114a 0x1524219873d08fe 0x182435b84970f46 0x1b443d78445076a) (w 0xd640a186cf0e7a 0xffc369871d08d2 0x10446e441b8d2e 0x144c24e846b0867))) (q (q (w 0x1cf420d88211296 0x1c743d4846906e2 0x106e0a183ff099e 0x11161d488ed0e1d) (w 0x1adc18d8455109d 0x2e409c80bf02e2 0x12bc42b86870012 0x127424a849f07a6)) (q (w 0x1ebc368837106b2 0x106c1ab83a9088a 0x133c3d4846906d2 0x1b3c1ff871d0e7a) (w 0x1dc00441438286 0x136411d850482e3 0x18d438386370a4e 0x7ec0f982a487ff))))) (q (q (q (q (w 0x224429c85330356 0x1f1433182450486 0x215431d862f0b76 0x133c32786d10f5e) (w 0x11fc1ee856d09a6 0x119421286d3081e 0xd5c1e083fd00ae 0x1a8424983f3071e)) (q (w 0x24047807d0db2 0x107c38d84270076 0x50c3d484630e7a 0x16ec12141f38e3a) (w 0x14ac288863b03de 0x13a427584ed09a2 0x1a8436c81f30d9e 0x23c00d807d07aa))) (q (q (w 0xff41c7800906ae 0x1c6c1f980570076 0x109c38e856d0926 0x118c39e841f084a) (w 0x126a0f9c1430f52 0x254a0fdc73d1042 0xa960a187a908c6 0x109c38e89d30e35)) (q (w 0x1ea4231873d083e 0x169438e43c18286 0x215220dc1f30e7a 0x1194369840f10ca) (w 0x1b3c3d786d10d42 0x50c21284d1054a 0x7cc0fd87a90e7a 0x1f1a1e0c3c10db2)))) (q (q (q (w 0xf041fe83f30736 0x106c004801b00fa 0x11c436984270e3a 0xa9436786d108c6) (w 0x1cf40a1842509a2 0x15c0f981fb0f52 0x1cf420f871d0e36 0x7ce0a187a908c6)) (q (w 0x7ee42a81f90e55 0x64152c73b0011 0x50c213846d07f6 0x1c740f987a90e7a) (w 0x145c373874e8783 0x275436887af0d9e 0xd641b786cf099e 0x109c38e83fd0782))) (q (q (w 0x1ea40a1841f084a 0xa941fb43c18e7a 0x109c38e83c10e2e 0x7cc3d4873d0286) (w 0x190c31b8890854b 0xe6c369840f0a72 0x222436787af0da2 0xea41ab83690b96)) (q (w 0x7cc38e83b5083e 0x1ea439e8143084a 0x85a1e0c2a51042 0xc441858229106a) (w 0xf04139827d0d6e 0x208424984250da6 0x109c00480190b96 0xda423689d10d56))))))) (q (q (q (q (q (q (w 0x50c20f83a906ae 0xa941da81f30f52 0x2438b871d0e7a 0x1c740f982a5076a) (w 0x1ea439e8143084e 0x1c7403e817083e7 0x1ea439e8143084e 0x190c1d186b682e3)) (q (w 0x1f441ff81ef03f2 0x7cc24886d3081e 0x10944eb87af0da2 0x1b3c3d4873d0286) (w 0xa960b880570d42 0x18842dd86d90489 0xfa404484dd0d42 0x241ac805702e2))) (q (q (w 0x1ebc45583f307ee 0x15b43b086cf13ae 0x1ea421284270e3a 0x1cf40a181f3091e) (w 0x1b9c28b82a482e3 0x123c36e89d70da2 0x7cc1e983570e3a 0x1cf40a18171083e)) (q (w 0x69c2cf42a58f52 0xff4270888909a2 0x6437482a50722 0x123c212856d0dba) (w 0x18c36c874d06d2 0xd5c20486770d42 0x50c20f81f307a6 0x1c740b8873d0f52)))) (q (q (q (w 0x274c1fd42a58d2e 0xf4c1ab8369054a 0x107c0f9848f02e2 0x1c7439e8143084e) (w 0xf3c4e541438f52 0x11bc235838902e3 0x394213813103e7 0x2442d780090fce)) (q (w 0x50c11c80850116 0xe8e072885e854b 0x4dc3fc849310b5 0xebc00480eb0312) (w 0x1f9c41483a30762 0xd2c12a43c18286 0x3ac0c3885b07d3 0xe8c1ffc1350012))) (q (q (w 0xa940a188290fce 0x1d5417282c28837 0x94c0f788030b9e 0x704355827d0696) (w 0x109436983e9034e 0x2407581870836 0x41409b81350d6e 0x1f9c41483a30ada)) (q (w 0x207a20dc143054a 0x1d4a222c7e7095e 0x126c207849f0a92 0x6140cb8687079e) (w 0x1aac3f386250da6 0xf0420d818901da 0x11560a18829054a 0x1e1c24d83d9008d))))) (q (q (q (q (w 0x3ac00484550d6e 0x8e41e0841b0312 0xa943f388290746 0xd2c12943c18286) (w 0x107c24e804507b3 0x240c283c106ae 0x6243f383a301d6 0xffc0a18829054a)) (q (w 0xe8c1e08357083e 0x50c15287e71052 0xd2c4c888028783 0x12cc022849a87ff) (w 0xd4c1a8834b04a6 0x3ac00481850782 0x106c0c487e70746 0x65c0a18829054a))) (q (q (w 0x50c152841b030a 0x106e09980088783 0x50c4c98189108a 0x25a423644558d6e) (w 0x125e075800888d3 0x4dc42281330e6e 0x1adc0a18187030a 0x241a587b4895b)) (q (w 0x1adc1e080eb01ca 0x1cdc0a182a5095a 0xf04152873708aa 0x13ce05d800888ab) (w 0x1ed412a830b10a2 0x4dc0c4834b0686 0x50c35b84ad08aa 0x250222ac3c1054a)))) (q (q (q (w 0x14ce24e849b087e 0x170442e859f870e 0x50c00483b5026a 0x20743fc45a58782) (w 0x3ac010801f0b82 0x1f022d7c1430006 0x1fd2051c3f90146 0x112434385410636)) (q (w 0x94c0f78499095e 0x31c2b683530146 0x2e40c280bd0176 0x1fe40d380e30d56) (w 0x169400380e5103a 0xf0422a82f10b5e 0x862051c143054a 0x1fe44d681cd033e))) (q (q (w 0x12640cb84b28c9f 0x61405e80a30286 0x16bc2d283a90172 0xa941e0845505e2) (w 0x18f415d40a38286 0x98c34381a50636 0x94c0cb833f068a 0x1de428b850703de)) (q (w 0xb242e385c30c6e 0xd5c43986d304fa 0x6ec051836b09be 0x1b443fc81a70c9e) (w 0x15b41cd881d0752 0x2ec0728007018e 0x61407186ab016a 0xbc42d785a50172)))))) (q (q (q (q (q (w 0xa940a183c108aa 0x169405c80bd093a 0xbc41e082a50b5e 0x115c3f940a388aa) (w 0x15b413e84c307fe 0x14f41588298816b 0x2d415dc6d30a8a 0x1b44266885b0d8e)) (q (w 0x1aac2e083b30926 0x7140e080230d9e 0x4c400483e9034e 0x6240c38105026a) (w 0xf0415281430146 0x193a051c45505e2 0xf6205ac9ad0082 0x50c0c481870082))) (q (q (w 0x10a439043ff854a 0x62426683ff0012 0x28c39b89930286 0x51222bc2a50782) (w 0x1696385896d0086 0x11bc23583590ee1 0x51231ec0bf0182 0x1b4c261863d07fe)) (q (w 0x169436780b508ae 0x50c0c4845505e2 0x28c39b89930da2 0x2205ac2a50782) (w 0x2d408e8457823e 0x28c39b83c11326 0x2d615281430312 0x17042d2c7d307f1)))) (q (q (q (w 0x95c02087f88c7b 0x26b41a282d48c9f 0xf04004896d017e 0x61c0c480a30e6e) (w 0xa940a1825307fe 0x1ba638c83f88cbf 0x1c3e1b888610b82 0x11f43e081990285)) (q (w 0x11bc1b4846b030e 0xffc38780090182 0xf0415281430312 0x202a1b4c0a30e6e) (w 0x1d4416a86ab0a92 0xfdc28585450da6 0x197c05f80c106d2 0xffc05a81890012))) (q (q (w 0xf0405187370e1e 0x61205ac143054a 0x2412b804107d2 0x16bc051873701ca) (w 0xf0422a82f1016a 0x15c21b4c2a50286 0x39400483ff823e 0x16bc05187370286)) (q (w 0xf0422a82f1016a 0x7bc1ec4571854a 0xa942b6875905fa 0x1b242b886870222) (w 0xb1a1ecc0a308aa 0xf642e1865f85ca 0x1aac1b481a70ada 0x31c051873701da))))) (q (q (q (q (w 0x1a1c18d8143016a 0x26b21b4c4550ae2 0x10c02085c106de 0x3940048369030a) (w 0x1cdc05a85af01da 0xf0422a82f10146 0x22051c143054a 0x61c0c280eb026a)) (q (w 0x20a43f381430746 0xa96072879a816b 0x15121b4c42710a5 0xac42a243c1884a) (w 0x1512158c4250a7a 0xac621282b10532 0x213a1ecc20b1235 0x1fdc0a144558ae6))) (q (q (w 0xb943e145718fce 0x16be1a1830c8ae7 0x1c3a2e0c1c305ad 0x258a387c09101d6) (w 0x7840e4471d810e 0x185a390c4e109d6 0x61c0c18843011a 0x25b40c1461781da)) (q (w 0x3ac0c3472b81ca 0x1cac42180090e77 0x1f9c0a1836f0e3a 0x28c30b472b8e6e) (w 0x50c39587370fce 0x9141ac86e48c2f 0x20406086d908de 0x394398818300ae)))) (q (q (q (w 0x6c439b87e70ada 0x1aac37380a30d42 0x50c39586cf0c2e 0xb941ac880e8dcb) (w 0x31c07580090e3a 0x1b9c3728843030e 0x1b3c30b86ab0362 0x1f9c0a1856d0e56)) (q (w 0x185e05186a10e6e 0x9cc13e82d90d55 0x14441eb84b28dcb 0x1cae3fe82f887af) (w 0x28c36c473d8486 0x3ac00480730e9b 0x20a40c180e5016a 0x1c84367474f8286))) (q (q (w 0x13440fc88630ea7 0x31c05186a10da2 0x127423386d31022 0x189448d86b70e9e) (w 0x394004803f007a 0x60c07686ab01d6 0x185c0a180b51052 0xb942a487f08e9f)) (q (w 0x31c3a785130982 0x189435586d31022 0x3ac004803d007e 0x60c07680e5016a) (w 0x1d3e30b81431052 0x1d3c2b880790e99 0x20e23b8c143016a 0x16cc3ac82ff1006))))))))) (q (q (q (q (q (q (q (q (w 0x15b40fc87710486 0x41402b80a30d42 0x1b4c00d81370d6e 0x15c400e846f084a) (w 0x50c05a874f0302 0x14323b8c8290c2e 0x13043c0c513129a 0xbec2e786410a72)) (q (w 0x24cc355827d0636 0x109436987710da2 0x74237840f0926 0x60435b86870036) (w 0x48c09a81310ae2 0x2d43a78105026e 0x185c051856d1052 0x1fdc41640b58286))) (q (q (w 0x50c043808d0012 0x60605a86170766 0x61c1fd80210fed 0x185c1d98181030a) (w 0x2d20c0c0b50286 0x6143fb802107f6 0x1d3e0a181870c2e 0x1f3428b85830ba1)) (q (w 0x12b40fc874f0736 0x28c3508617030a 0x12b60c086d10286 0x90c3a7c7fb0a0d) (w 0x1adc0fc86d90a2e 0x15b424e88b90736 0x60436880a30d42 0x2f405d808100ae)))) (q (q (q (w 0x21c00487f70306 0x185c05a84ad011a 0x3940c140b58286 0x12b61b784ea8303) (w 0xd441d4853307e5 0x1dc61ac84dc8c2f 0x167e1fd859f07ed 0x1c823cdc1350309)) (q (w 0xa7416a47a986de 0x24cc0e581a103ba 0x1f0e1a482d68f5f 0x50c3e3c1990db1) (w 0x13523e6c0a3016a 0x47c34386a1020a 0x28c00481330d6e 0x160226ac7cd0286))) (q (q (w 0x28c35081b10dce 0x16061fe84d30f9a 0x184428a88710ba1 0x1aac2e282730a22) (w 0x5ec051856d0b02 0x1b240218041016a 0x4cc35b811f0d0e 0xff426987cd0286)) (q (w 0xfec1ac800910ae 0x2402184d50da2 0x1c2c36781430fee 0x15a226ac0090086) (w 0x13042a384dd11ce 0xb0a2c0c5450a82 0x16543aa815901f6 0x18443c985d30b9e))))) (q (q (q (q (w 0xc6c2c086d304fa 0x4140c5856d094a 0x50c0bd846f06b2 0x1a840d886c9016a) (w 0x1b3c34386ab0146 0x50c0bd80a30b8a 0x47405f80c1016a 0x1fdc26a896d108a)) (q (w 0x50c0bd89930286 0x97c33940fb816a 0x135613e853682b3 0x1b441fe84c11239) (w 0x1b9c27f852b09b2 0xb1c2e386350e0e 0x6c43e684d30ada 0x1a8407d85bd0d56))) (q (q (w 0x39400480c70146 0x1aac172814301d6 0x6240a180fb0b7a 0x222c0c14301f6) (w 0x1fb429b4595876a 0x13fe3e684fe8ba3 0xb0a2e9c5bb0481 0x97c42a479384fa)) (q (w 0x50c0cc87d18cee 0x14243e2862f016a 0xe6c2d786b703f2 0x11405a83f907fa) (w 0x241db86d10982 0x16f4075872101ca 0x28c1b7814301f6 0x3ee2c086cf0e16)))) (q (q (q (w 0x22623e9c0a30d41 0xfe43e980fb0e32 0x1604367836f0e16 0x1c2c374889881f7) (w 0x118c38d458186de 0xdbc2744463887a 0xe541c5846c8dd3 0xe540f6802a8717)) (q (w 0xdd448b802509d2 0x9140d381b10d9e 0x1afc33b80670ada 0xae05180fb0d42) (w 0xdd4288849308dd 0x7bc0fc86d10dce 0x1adc2b880a30d42 0x145429587e7026e))) (q (q (w 0x66433b84030a52 0x1f3435f80b50286 0x7b43b582fe83db 0x14a4111804903b2) (w 0x18bc04f80a10a56 0x16e42d887590b1a 0x19c201802b0b66 0x15b43e681990cee)) (q (w 0x28c35080b50316 0x1adc2b8800b020a 0x48c34386bf026e 0x50c07d87e70312) (w 0x142441e86188057 0x130c1f383e509ba 0x216c21286d307c2 0x28c35087e7034e)))))) (q (q (q (q (q (w 0x2863e180b48093 0x1e020ecc0670489 0x216c21284cf0146 0x7b63f380a1038e) (w 0x7b436881f90091 0x71c42d86cf0926 0x1afc01586ab0142 0x15c405186a10d6e)) (q (w 0x50c0c48135026e 0x1b5a015c0fb0fce 0x157c1ab847106da 0x9cc2a085470892) (w 0x31c2b682e5058a 0xf3c24c80ed0d56 0xac0bd80fb0fce 0x172432680b50286))) (q (q (w 0x1334284862d0c4e 0xe6c07682b10982 0x28c35081f905e2 0x5ec24e83b90da2) (w 0x3940758009016a 0x3ec3f381430056 0x11141b687208093 0x142417c84c30d9e)) (q (w 0x171c2e186370eb2 0x134413e82e5058a 0x15b40fc80490da6 0x1aac06380a30d42) (w 0x1b441cd849901da 0x2d40bd849d0772 0xac07280eb0012 0x12607d87e70286)))) (q (q (q (w 0x11402485af0d6d 0x2d40bd87e7093a 0xac07280eb0012 0x1f62024c0fb0286) (w 0x13443a9856d0362 0xab418682110da2 0x28c35082730536 0x1aac05a817b018e)) (q (w 0x394075800901da 0xac233840f0286 0x1f9c02484250da6 0x1de44a840a181f6) (w 0x15720f6c3130b86 0x13b42a489510c96 0x7b416381a709ce 0x127c189856d05ca))) (q (q (w 0x7b440086ce8447 0x1a842b682e50446 0x134424d849f0146 0xc441858211008a) (w 0x2d40bd80c70142 0x3ac00480ed0d56 0xac233814301ca 0x1f9c02484250da6)) (q (w 0x1fb431f40a181f6 0x15b417282c50b86 0x1adc13e840f018e 0x1aac21286d30142) (w 0x1240a1802b01da 0x1a1a015c0fb0fce 0x2d40a1831b032e 0x2862a485348093))))) (q (q (q (q (w 0x15b417c85cf0c82 0x12405186a103f2 0x1b9400d85c481f7 0x5fc05180fb04e6) (w 0x130c0a180b50056 0x9f439540fb8d9e 0x12407d86ab100a 0xac02b856d03f2)) (q (w 0x3ee36780a30d42 0x1fb428487cf0a71 0x130c40285b3107a 0x11041e7815a83db) (w 0xab414d84271062 0x7b40f78311061a 0xac0be80570d56 0x28c3508143016a))) (q (q (w 0xde20adc7e70da6 0x88e237846b003a 0xfc24d849f12a1 0x2d40a1817d0012) (w 0xab618987e70056 0xab400d833b05ad 0x5f4188830d0522 0x195c07d86b702b6)) (q (w 0x88c20785390cc6 0xac05a814302fe 0xab636986cf0986 0x11c44a885630abd) (w 0x126c23682db093e 0x69c1cd801d05ae 0x91c28485050012 0x195c15681ef007a)))) (q (q (q (w 0x198c2dd86370c92 0x56c29c86450c86 0x1a840be80570ada 0x88c213840f0146) (w 0xac05a814302fe 0x3ec35b86cf0986 0x22ba0adc7e70da6 0x3ec35b815b04e6)) (q (w 0xac0be80a30da6 0x3ee27d8143016a 0x15ca0adc8ed0935 0xab640285b50c9a) (w 0xb6423686ab08e2 0xf4004801b003a 0x15c139831103de 0x1b3c05186a102fa))) (q (q (w 0x88c21286d3084e 0xac05a814302fe 0xab435542ff8fce 0x1b3c05186a100ae) (w 0x5fc11184250da6 0x1f9c01580b50286 0xb6c3f742ad88e2 0x11b423882ad05ae)) (q (w 0xf4004801b003a 0x1b4c213840f03de 0x50c0bf8223084a 0xbfc3f3802b016a) (w 0x195c40b8566855b 0x103c2a485370cc6 0xc4c17f84cf0da6 0x3ec36882ad061a))))))) (q (q (q (q (q (q (w 0x1f9c0bf8223084a 0x50c05a802b02fa 0xab6119852281f7 0x6c413e82e50fbd) (w 0xbfe05186a10ada 0xde63d7801b1265 0xde4355854905fd 0x1b3c05180fb0d6e)) (q (w 0x10943698427081e 0x2d40a1817f0446 0x244207dc7e70056 0xf410d42ff88e2) (w 0x6c00e84ea8437 0x11ac1b6817086f3 0x1242c4417188de 0xd0c368830d0d6e))) (q (q (w 0xf402b819707ae 0x1a84039867704be 0x5f424d849f0146 0x50c05a803f0fce) (w 0xf86276852687af 0xf5a1f2c36d08d9 0xfc0be849d083e 0x50c05a802b0fce)) (q (w 0xf9e2b6873c87af 0x13a4220c38b08f9 0x245c00e801b083e 0x5f40b884270012) (w 0x5fc07d83d70fce 0x3ee05a81430056 0x21021ebc42909a1 0x2d40bf817d130a)))) (q (q (q (w 0x11160a1802b01f6 0x11b223ec25f0fa5 0xbfc2b0456388e2 0x5fc27782e509b6) (w 0x16d430d864d016a 0x20433b847d048a 0x1f4c0d8814301f6 0x15c601580570ada)) (q (w 0x133c23783f10f01 0x171414882950186 0x28c36785710d56 0x23404380b502fe) (w 0x1114421814301f6 0x10f422045738056 0xdbc44c896b09d2 0x2d40a1817f0ae6))) (q (q (w 0x1114015884301f6 0x22641eb84ea8883 0x1f0c35543d786de 0x11041eb86cf0ae2) (w 0x2d40bf84451086 0xf5e0a1802b01f6 0x50c01580810e99 0xd0c185444181f6)) (q (w 0x14e413e86b7088b 0x28c15e87210982 0x30c207836f02fa 0x2444c84290da6) (w 0x5fc07d808d010e 0x16cc3f680b50286 0xf5c0d38441048a 0xac02b856d0fa6))))) (q (q (q (q (w 0x15c61a482d48883 0x226406184410d56 0x5fc04680870012 0x50c01580fb016a) (w 0x130c3c086d08883 0xa4436781a709ba 0xd6414a86d3099e 0x1714061846f07e2)) (q (w 0x240518441039e 0x5fc046808707ae 0xac07d80b50286 0x16ec23e8244839f) (w 0x1f4c33b81cf0c42 0x69c04080570ada 0x50c01580fb07ae 0x4c405e81888057))) (q (q (w 0x3a4071800881f7 0xf5e01084ea839f 0x15c2220c003137d 0x167a23ec49d0186) (w 0x167a26ec829103a 0x10fc24d4573876a 0x21522c6c609085e 0x2224206445588aa)) (q (w 0x20a43e48617081b 0x4dc0c48021003e 0x16c601587370286 0x137601584dd0e6d) (w 0xfec2cf83730fed 0xac39b88290286 0x162424f849a8b6b 0x50c2da805702fa)))) (q (q (q (w 0x1f4c0158737016a 0x213a2c4c0490f9a 0x195c08182fd02a2 0x18b43e285930b0e) (w 0x1b3c2c4839b0a0e 0x15b40fc851709fe 0x35c02487d30316 0x1b1c23b80b505ca)) (q (w 0x6c443341038056 0x130426586cf0dce 0x126a0a8c2e50fa6 0x13fe47888ed0a3e) (w 0x207422786d302a2 0xb9423b81030da2 0x28c0a181970d0e 0x1b1c39b8829016a))) (q (q (w 0x40e35582f10056 0x5fc046847d0ed1 0x1cdc41480b502fa 0x25ba0a8c1430056) (w 0x20a41fb86dd0f82 0x207428881510056 0xac0f781f90da2 0x50c0cc81030fa6)) (q (w 0x5fc2b8444f816a 0x2223ec143016a 0x62407480e30ae6 0x1d6417e810508fa) (w 0xf9c12182730b66 0x1f4c39b88290ada 0x40c024802b0f9a 0xb5a1f3c44f0286)))))) (q (q (q (q (q (w 0xd240bd87f70046 0x20a405a859f07f6 0x50c081802b0e6e 0x25da1f3c3e700ae) (w 0x161c12082f9034e 0x141c316847d8b76 0x2d42b683490a2e 0x40c02487cd0fa6)) (q (w 0xecc368839b089e 0xac414873707ce 0xb4c07484f28093 0x30c16a410385ae) (w 0x40c42889830012 0x20a424d8499076a 0x12435b8143026e 0x6221f3c02b0e6e))) (q (q (w 0x7bc02b831105a2 0x113e0d38241048a 0x182428fc43f085d 0x40c0718293076a) (w 0x13722b8c2d705a6 0x213c368881d02a2 0x113c2d98779093e 0x4dc41483e70ae2)) (q (w 0xac02486b70e6e 0x15b40a187d30f9a 0xb443b2818882a3 0x544189830b0522) (w 0x1d9c1f3857110a2 0x1adc0a181371052 0x54601587370092 0xa4416688070311)))) (q (q (q (w 0x1cdc0a181371052 0xcec18543e78056 0x4dc05a815107ce 0x1cdc02486b70286) (w 0x7b43a941518056 0xecc1f886d109a2 0x30c0f786d3093a 0xc2c18682730e86)) (q (w 0x1adc09b87d30146 0x54435587370092 0x2343b2808700ae 0xac3b381431052) (w 0x85a0f6c0b50686 0x62418882290882 0xc042d7433b826e 0x54405a80a30676))) (q (q (w 0x1adc09b81ed09ba 0xac39b81430092 0x13cc0cc85b08147 0x218c367859f076a) (w 0xc2c186827303de 0x7b40c480c70146 0x1adc09b81510d56 0x2d40a187cd0092)) (q (w 0x1f4c01587371052 0x1260d886ce8057 0xbe2051c0bd0a81 0x2d61978275062e) (w 0x6120a1c5170acd 0xf442894151823e 0x1c433741ed8a1e 0x18c33a430180ce))))) (q (q (q (q (w 0xfb2180c3010d22 0x100c295431786be 0xce419a868c8677 0xfc603886fa87cf) (w 0x1172024c0490d55 0xab4186444f81c2 0x15ba156c1ed0a1e 0x15e42d544dd907e)) (q (w 0x6920fec1fd0ae3 0xc422c4c26704c6 0xec4794593826e 0x1a2a2d5c25304a2) (w 0x4cc18643e787ce 0xc344de85aa8b63 0x21542f683ea8b67 0x16d62b68403073e))) (q (q (w 0x170e29f87750e8d 0x171e042808b0011 0x20342e7c0910395 0x6c2e745ed830e) (w 0x185e48a83768b9f 0x138a30cc4cb09d5 0xacc18446218996 0x78c0ee82508567)) (q (w 0x18b605f82d88c4f 0x8b6100822d0619 0x1ada159c2ab0565 0x238c11146438f12) (w 0x192e21281448c8b 0x190a33ac0ed0ea1 0x173a345c6a10662 0x70c34545cf9132)))) (q (q (q (w 0x19d40ee85cf0446 0x2406080bf05b2 0xec3a8422381da 0x1e52111c0ed0446) (w 0x1ada111c22301da 0x61c04586a10662 0x88e07682230692 0x1aaa2e7c01b0ea1)) (q (w 0x88e111832f865e 0x19d62be8615098d 0x1ada345c11d0301 0x3ac20d42238446) (w 0x88c0c3818501ca 0x60609781808dcb 0x88c0c085c70dc9 0x216c01184688dcb))) (q (q (w 0x1b961a486e48e33 0x1cae075808b0311 0x2421387d70745 0x83410581370e56) (w 0x1cf60e082d88e6f 0x223a6c17d0619 0xc323a9c07300f2 0xcd43554765826e)) (q (w 0x152436247678d42 0x61401e830c8d8b 0xcd435047698266 0x10c443487668f5f) (w 0x1b94237846d087a 0x61c00d801d0302 0xd240758183026e 0xcf43b447c38446)))))))) (q (q (q (q (q (q (q (w 0xd240c087c30012 0x22b418542238446 0x18923e1c769030a 0xe7420847cd807e) (w 0xa2c183439d8742 0x98c13381a50642 0x1e5c1f547cf8496 0xc2a3cbc403109e)) (q (w 0x171c0c247d39192 0xeea3ebc7670242 0x171c3b343bb841a 0x7c0c345c7830a) (w 0x2404587250fb3 0x1f9e2a388d68fbf 0x4cc3b387df0da1 0x18e424547df8b8e))) (q (q (w 0x1ef41cf840310aa 0x1b242b686bf0cee 0x1f5c0c380210c7a 0x171c09b8133020a) (w 0x96404587df09f6 0x188a31cc76704d6 0xd32311c39f0806 0x954181801f0ea2)) (q (w 0x22c2e386390b56 0x171c09980090ece 0x171c09781848b8f 0x1c41587d48c73) (w 0x1f4e09787d28ea3 0x1b4433b839f0f2d 0x1ef42b680570ede 0xc4c03f82390d92)))) (q (q (q (w 0x8343a887d3064a 0x4bc3b386390122 0x232418846398b8e 0x171e2e3812f0c72) (w 0x18e634b83370d55 0x4e424e80c30615 0x171e2e386388f2f 0xde43e9c1c504a9)) (q (w 0x1f7e0dc89a48faf 0x1fbe00c801f04a9 0x75415383cb0701 0x159c2b285250442) (w 0x11428643818a4e 0xf410c45658a1e 0x7740cf862704aa 0x13bc29347f183c6))) (q (q (w 0x4f6021813c8fe7 0xd823fac39f0915 0xe5427c43618a2e 0x14123fec1eb0ff7) (w 0xe24377480183f2 0xb942ae4389872a 0x200e2148008872b 0xb52402c3b90011)) (q (w 0x1dd42aa48078b86 0xecc1fb45558a7e 0xb4c03d84f29017 0x19a203dc25505ae) (w 0x13e2384c4c30e12 0x18b44ba43918722 0x11dc363462d81c6 0x22372c6e5101f))))) (q (q (q (q (w 0x11ac16a80850186 0x204607685bd0e56 0xa7240bc03d04a1 0xa7616b82d30176) (w 0x1040c3834b0b55 0x3040e08009010a 0x3b4408846b05ae 0x1a5c23886e5101e)) (q (w 0xcc4350832f0666 0xcac19481a48dcb 0x205e40b82549023 0x20760f381e104a9) (w 0x1b7240fc7890b79 0x248a1dfc351077e 0x2143d94821831a 0x20a609781888f67))) (q (q (w 0x20a400481330311 0xc3410584f29053 0x12643de482b8616 0x344353482d893e) (w 0x113e25e844e8d4f 0x1cf2417c4b512e1 0x12e447d473d81de 0x20d625f88ce9063)) (q (w 0x255239cc4b90e71 0x1449a44bd897a 0x19ae25b866a9073 0x1d42322c0190c89) (w 0xcc423e47518262 0x3d400280f888fb 0x3e6199873881eb 0x12f239cc4b512e5)))) (q (q (q (w 0x1c1ec44bd866e 0x191e25b864687b3 0x183231ec0910c79 0x6447e44b5896a) (w 0x20fe26184d88c1b 0x167a420c00311b5 0xbac0d248438766 0x38c143484585da)) (q (w 0x214630a84c8850f 0xb5400480c310a5 0x6416b485f8446 0x47608e897490c7) (w 0x16aa432c3bf06f5 0xb5c05f81c11312 0x16aa433c22305aa 0x15b42ff48718082))) (q (q (w 0x138c48a84f88bff 0x22be0458696914b 0x81426882950012 0xb6417688a5108a) (w 0x944197833305ae 0x141245cc255102e 0x1f1632487c50a2e 0x1b942a085470abe)) (q (w 0x81426084d10d36 0xbb417581a5114a 0xb4c07180bd05b6 0x22e400c84f30012) (w 0x954128881703de 0xb4a45cc32f0666 0x2114456c2d7115a 0x94412a84cd040a)))))) (q (q (q (q (q (w 0xccc45748c9902e 0x2f42a248af8012 0x22bc14a82d9119f 0x22e4464881704aa) (w 0x1f142b048af865e 0x1a6434e869b09de 0x1a7616d86e50666 0x1e523e2c35f0d8d)) (q (w 0x2407182d9017e 0x81434e808b065e 0x7bc12a88171172 0xcbc42288af04a2) (w 0x205c12a832f115a 0x1e5619986968d3b 0x25d2456c2870349 0x542457c0e3123e))) (q (q (w 0x21442c4151810a 0x21660e088af0012 0x13bc05387c50d7d 0x88c16d81a70dca) (w 0xb3c0e181b70bda 0x1e54197869d10b2 0xcbc34e81c30d9e 0x1b1c39c86c8859f)) (q (w 0x1b4c3c788670262 0x187c46f80e30c02 0x29c26d800905b6 0x21741298359008a) (w 0x100c35f876f136e 0xcc437386cf0cee 0x70c0e081a70dca 0xb3c0cc832f0d3a)))) (q (q (q (w 0x16f41bd42cf87fa 0x11402083fb0dba 0x69442282868bdb 0xdec1df8287840a) (w 0x6244338131036e 0x94c2f6800901c6 0x1a740e081c30122 0xa1c31e437b865e)) (q (w 0x38c0c4813106f6 0x24412985ed0012 0x1a740e181c1036e 0x1c42f4287865e) (w 0x104c2f0437b81c6 0xe14369803308b6 0x3fc46f85f30c02 0x17fc16d861f078e))) (q (q (w 0x1b1c1af80a709b6 0x15b437386cf0d7e 0xdec056832f0dca 0x1a740e181c1034e) (w 0xce14382cf065e 0x2b607688670b79 0x116c2ad84390ef9 0x18043248459070a)) (q (w 0xf1c06580d501fe 0x17fc053861f0dc2 0x241af802d0f4e 0x15b437386cf0d7e) (w 0xcc16781a70dca 0x1a740e082870386 0x2b419740a7865e 0x2405386c7010a))))) (q (q (q (q (w 0xcbc34e81c10066 0x29e29d84ce8067 0x1a8419980330d2d 0xcc435040338662) (w 0x1141138212815b 0x13a2065c799120a 0x3a400440d586b2 0x40c0e0800881ff)) (q (w 0x73c0c38345115a 0x100c13182670ede 0xcc19783310cee 0x2b4019826b015a) (w 0x69c37385fe839f 0x95c06386c70d9e 0x1143c785bd0f4a 0x26dc42e885706b2))) (q (q (w 0x9ac33b84030d7e 0xcbc37281cf010a 0x73e1fe80ad0066 0x84e33b84030d7d) (w 0x73e19981cf0d2d 0xb4a143c31b12a1 0x26d431942cf8512 0x143c0f685228663)) (q (w 0x1b94198852a8667 0xcc60e7803304b2 0x1c8a1a2c61709d5 0x12721bdc003076e) (w 0x6121c2c4d10a76 0x20bc36343bf8696 0x10e636983c78d92 0xd2c16b824d030d)))) (q (q (q (w 0x2b4019832f068e 0x150c36945ed8f2a 0x69c26c84c10a5e 0x103c370832f05a2) (w 0x31c31785f908ba 0x151c372856d0bda 0x2b40e186cf0662 0x2b40e186e7065e)) (q (w 0x1b9c2954331865e 0x70c0e782590662 0x1b1c19780ad0066 0x1e5419785ed01da) (w 0x95c02083be839f 0x2b40198009010a 0x1e542f680e901c6 0xb52019c1cf065e))) (q (q (w 0xd2c0c340ad8446 0xcbe10685b2839f 0x69204ac03b0129 0x1ee2198c3230642) (w 0xefe19081a310f2 0x170a2b6c2e90ebd 0x6fc26645ed8526 0xa4c49585ff8aaa)) (q (w 0x187e1fe88548c2f 0x23da319c02101e5 0x76c4954405880a 0xa140d2469d9286) (w 0x14be29788908dcb 0x26f41868043027d 0x1d7e277855c8e73 0x171a3b7c34b0b65))))))) (q (q (q (q (q (w 0x109429e47958696 0x424083857a8f4b 0x9b413786e4820f 0x24ac00f82d48213) (w 0x1fbc00447b98526 0x158a42cc0bb0f8b 0x6c4314563803a 0xccc117850e90bf)) (q (w 0x219e12f866e90c7 0xfda43cc0e705a9 0x1b92456c03d008a 0x22e616a82d7037e) (w 0x15a232cc65912a1 0x177c32b84890fce 0x19622b4c6f50dfa 0xff41f647e78056))) (q (q (w 0x235e13388ee9193 0x235a46dc1390b55 0x11d42ad48e7841a 0x1c0247dc8f7132a) (w 0x1c06172847701ae 0x692162c27d0589 0xfba313c2b30c4e 0x189247ec6f50be6)) (q (w 0x692488c041008a 0x6c4352491f85da 0x42c34246a58d82 0x7e43a7873e9247) (w 0x7e4419474f8066 0xe7c36448338066 0x46c49149338d7e 0x24d6063846a9247)))) (q (q (q (w 0x19f23c9c0330f25 0x1a9a33ec1110236 0x64433b46a7819e 0x90c39780f88323) (w 0x9cc45a472f8066 0x1cbe031872e927f 0x7ca2e9c5d30add 0xe3c36b41f3884a)) (q (w 0xcc3344387870e 0x1b5e07082c6871f 0x11aa2e6c0330b99 0x29c188494189e6) (w 0x182409d82110a26 0x247c104872c814f 0x1d1a304c33d05d6 0x640c14747888e))) (q (q (w 0xb542e782d8923f 0x28c16a45cf81d2 0x13cc051494b852a 0xf6e1ed85228147) (w 0x25360e982a90339 0x1afa4aac6eb0011 0x1814418496380e2 0x57402984b092d7)) (q (w 0x180421c405382be 0x135620a84d492e3 0x1b524b9c3390d2d 0x91439f86af0362) (w 0x25de28b88008dab 0x261618482cb04a1 0x262619182070e59 0x19b24d2c2930a81))))) (q (q (q (q (w 0x69c45249b58806 0x26fe0dc8254936f 0x272608d806302e9 0x1bf2397c1f90e5d) (w 0x1f0c0c149cb8056 0x2746407870c8f87 0xccc43182330b65 0x144a4e9c20d0a1e)) (q (w 0x84444949d58772 0x1ca449585551306 0x17b444d829310f6 0x224e30984c690f7) (w 0xc2a44dc1c5117d 0x2074452428b8516 0x1a9c34948bf89c6 0xb8c16f857c93af))) (q (q (w 0x276e40786fe93b3 0x1704169801d09e5 0x79c0f5881d102e 0x17740e184eb114a) (w 0x207602b89568bbb 0x94a30ec61d09b1 0x277640d8957841e 0xd3203dc81700f5)) (q (w 0x18dc28249df8626 0x278e1d989b293c3 0x5d2053c3b9014d 0x70412a49e580e2) (w 0x47c3f449e790be 0x27ae1da898293d3 0x1dba4f6c3b31155 0x65c3e1476f8686)))) (q (w 0x11624f7c3250242 0x27841c749f1822e 0xff442e49f38a2e 0x4140c4485d8736) (w 0x15143ba842c93eb 0x15ac280848a885b 0x264602b89908a03 0x4fbc05704a9)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(11,7674741838959682371724),(21,95),(25,516155),(36,126456051392551),(41,539805937133561809179447034001),(61,6789226074625692450961),(74,7600770212331275804806),(80,203417369460786),(81,9003105565702706249862),(83,1058472370967634059),(86,7932924208294122405951),(90,1414162722278776874),(101,73450951463264431780536494),(106,127558852329543),(122,117659959279767),(124,10551947470165694996494),(125,986404327542382734),(127,824246153117843594),(129,828762947891486858),(131,1841989291971141638),(132,842273747646161041),(142,824246703410618515),(158,7490215850328657715346),(160,981886983952629915),(161,208914994782268),(168,788217906391654539),(172,837748699420827695),(173,1058470171944501402),(184,8523382168583801094294),(192,968376734960574611),(200,9663946783),(206,222104838832168),(231,97317450596494),(236,91276814245717717129936913),(242,8597119583838905966732),(244,13356179593),(246,129207784546474),(249,1094495120403939478),(253,32341717432998739663249422),(254,17531121683048928624328710),(265,13825605713),(269,1053944579064422543),(273,118209916428351),(274,124523344187269095199424524),(278,842269349196808334),(320,34456489031063754745643026),(323,1711431086493884445),(325,846779546430816403),(334,8929061902373466046630),(338,986406526632845459),(342,1058470169796755610),(344,73450582456316567458594962),(345,102816753819818),(349,8338874179505261527154),(354,93695994050526330485137430),(359,1094475876803190950),(375,12416630957),(383,118207567044679),(384,927828394320977935),(395,100949106390486919353589774),(407,1058449279075877039),(408,12685107368),(409,129207784276138),(413,1657381842778980369),(418,8523413693231168536710),(423,222656742391880),(429,26297235985448724523532298),(432,481942341042176062),(436,69521315270132641979064454),(444,127008760782983),(445,8671005660219421343883),(448,940945655312424625848357388345),(450,8634098664021563957402),(451,1094495120404390089),(452,1094503917571219657),(453,128107534688406),(454,10551947470165694996502),(455,28454928443),(456,15638077608),(458,206715971502135),(460,1094503917571113162),(462,27506272503543844001349638),(465,986406526565638286),(466,32039633624114613744893962),(477,71032730812578761746538634),(478,70730278001249820706291850),(479,8633918500243850543278),(480,1094498968963571890),(483,12618554848791562485782),(487,120410617782426),(491,1040455769877831815),(492,8929066404873044705419),(493,15906209933),(496,202325776760880),(498,1040450275608436886),(499,100067236364351),(500,96218408820878),(504,28412671625756449282711574),(511,87421711663243),(514,4021768554971092287505),(518,1040446426579255440),(520,27506272503542194532073478),(525,842260551895761030),(534,8966135553199758000274),(537,94018647285894),(540,12618662937388286410774),(544,117659959222411),(546,102816283893914),(551,12617969311018801094687),(554,481935743032721456),(555,716158662817759366),(556,213856219643910),(561,977399330801049742),(564,73148055835491134084399250),(574,1072111691360620170398830813226),(587,968361341193699466),(597,3431499767861029175324),(598,1040455773166624934),(599,121510733349021),(602,1022601344229814078840305811543),(606,10551929453568162258958),(618,111829918476942290041921591),(622,3468267142023601340458),(626,8560329705973257412745),(633,98416425255046),(638,69293514628531661270652851772896010322),(639,71032730817082912136446126),(640,7708172336237054321208571025776666),(655,1089992620221554834),(663,13355969693751217643594),(665,986403230916870298),(682,133605830852786),(689,968356392854413401),(690,129758144512139),(692,601692659760069931654302892058),(694,3099395317541129060396),(695,28991799358),(696,164378196393990),(697,986402128183541899),(698,216055242899462),(699,213308745809960),(700,222652312666118),(701,224851335921670),(702,224853617901608),(703,206715971362872),(704,1040449725315334286),(705,1914089222441615402),(706,3514655),(707,3547451),(708,12081045679),(709,3318029),(710,599229175598864247485581377675),(711,3547409),(713,986391134678106271),(714,986402131471908998),(717,932347937941610635),(718,3547423),(719,986402131404865678),(720,126034501461787381667807244),(721,3187043),(722,70730204160228680669446282),(725,792729753094414482),(726,3187015),(727,102815747023002),(728,846779545692659851),(729,846779546095444138),(730,32342123337931753961693198),(731,20334755902),(733,3547439),(734,968374535870169230),(735,168776242905094),(736,1040432681274695830),(737,133605830893746),(738,8486326530506415587462),(739,102816552321087),(740,3547447),(741,972895730300936330),(742,423371354281492506),(743,100617260621959),(744,1878064824006098994),(745,3468267135425726201894),(746,87421510336535),(747,10551929453568162258970),(748,11585037195888474431514),(749,3099395317538511470598),(750,127008761110703),(751,3514715),(752,224306009833544),(753,3210003717241516056605),(755,396364600662482975),(756,8929282601847367581903),(758,1094498966815842487),(760,3481935),(761,3514703),(762,3187027),(764,3383639),(766,3449175),(767,73450877442072918235619495),(768,3514711),(769,3383643),(770,2842911),(772,1094503914618167479),(773,932341340871843994),(774,118211594018951),(775,35062649221490179557703750),(776,11584965139944509423645),(779,73450877460089516103991465),(780,1094503917571063974),(781,3449191),(782,3837386691975584399398),(783,202324166139952),(784,1094503917638443174),(785,32644945142697761582694417),(786,1094495120404332698),(787,842274846889312426),(788,4280162589640801878066),(789,2974031),(790,824250002012627091),(793,963879732268687506),(794,3481969),(795,3481963),(796,12215107647),(798,70730204160225930347012234),(799,203417369329714),(800,3449203),(801,87421577379898),(802,7933045820878834753671),(803,3948017612972844769342),(805,601703846640862854327546560650),(806,3449209),(807,8633913992245169840270),(809,1053937981860438171),(810,8633918497494601515146),(812,517965640368635964),(813,1053958323832209555),(815,1396149973036613654),(816,24763940926),(817,3383667),(818,522476936711864382),(819,28186492990),(820,28454928446),(821,34760417753075723381891134),(822,481936842544365616),(826,4206317070397085155368),(830,711654509138894875),(837,968361891486474387),(846,73450729886136926427553966),(847,3468402267056396288026),(850,8486430115490425069607),(851,117659958239255),(866,133054732345422),(874,6125867125761139547940346212507662),(875,93694961032856553415557151),(876,11678122033),(877,14832836817),(878,113813011112078),(879,91276186993368266130579473),(880,3383655),(881,2548015),(882,842273747646120104),(883,1884265),(884,1044962121573064870),(885,846779546229465235),(886,102260688543771),(887,1094503917638443206),(888,206715971493976),(889,8486484160886587252763),(890,28723363902),(891,23287545918),(892,19261014078),(893,3468267126628559273998),(894,27716730942),(895,522469239727571000),(896,468422194163540006),(897,972895727079514247),(898,3121467),(899,3481959),(900,34760565381074805980643366),(901,1040449725315760270),(902,522474187932762174),(903,968387731083485319),(904,522474737688363064),(905,127008761249990),(906,1094495670428688586),(907,972895730972352647),(908,73148055835466941607329927),(909,977397681265098894),(910,932353985255563403),(911,116562259992721),(912,8523413684433464967302),(913,8486466158039661658246),(914,1058448728514674830),(915,91277699689437103546294314),(916,1094477526137757846),(917,968370137823658119),(918,1094478076094898346),(919,264946673646399610962649014289),(920,87971601735822),(921,932355637073027214),(922,101167351095319),(923,8080642281020750913695),(924,65893947393870761792094364),(925,968361891486351495),(926,968374537145409671),(927,91277847263391892245962766),(928,1044962120431952007),(929,1094477525801844870),(930,1094498968695120022),(931,16443449529),(932,208914457518133),(933,202317387653161),(934,6936818038314403881103),(935,32644945066125572801159182),(936,8634062628074900676755),(937,87420973490319),(938,3449143),(939,2842939),(940,3416379),(941,2580767),(942,4280068013498871275549),(943,206715971493944),(944,1040449725382910154),(945,3481903),(946,986391685037899935),(947,12215238719),(948,846779545021571211),(949,17833685210871661313736710),(950,113810124955694),(951,102816082641057),(952,1612398074918617126),(953,133605831188693),(954,133605831123122),(955,3468267135425726169102),(956,3416445),(957,932341891634380959),(958,213310893555784),(959,788217906391629963),(960,8670987639222433071242),(961,103366643826827),(962,842269349062525062),(963,842267148361449518),(964,102815008776326),(965,842269348257251467),(966,1062978718233223343),(967,932341340804694166),(968,16443408573),(969,11437499272096421175334),(970,102816552460351),(971,986399381686542483),(972,1094504467595583658),(973,986376289995833483),(974,3416411),(975,1094503917571162290),(976,936862535235526795),(977,990912328639307915),(978,1099011914909573335),(979,196819494158374),(980,69823804979453883109982342),(981,8633787858466026315806),(982,128650578813027),(983,11677458487),(984,119857236664347),(985,842269899086880907),(986,932347939015483531),(987,232747236229651964539936358414),(988,1094477526137757831),(989,977394931881607310),(990,14631010397),(991,15906513068),(992,14295900304),(993,846779545021571226),(994,792729751819272330),(995,95668317446193),(996,1040445877024571527),(997,3984920108318981578781),(998,8966104026349072146571),(999,6899879516919020281999),(1000,1657403834890846255),(1001,1040428282691043463),(1002,8634062630277010899082),(1003,1040455770549117063),(1004,752189109372567687),(1005,8486484158686758821927),(1006,3039601),(1007,792729753027223687),(1008,968387732895285383),(1009,226506375364664),(1010,113812742193233),(1011,63228093120572),(1012,720663361889640587),(1013,1918659564040838266886),(1014,3416435),(1015,96768768532615),(1016,1053944579802652841),(1017,202317388111920),(1018,104576031423286146071388186),(1019,120407194820742),(1020,8633913992245169733770),(1021,15638143144),(1022,15638143161),(1023,990912328639144095),(1024,13355929156955920621615),(1025,1094492921112117382),(1026,1058466322579603590),(1027,1094498966547349654),(1028,13208332681418425950255),(1029,1058466322915647630),(1030,932333094467453063),(1031,1753177),(1032,12684951709),(1033,1058470168655782027),(1034,129207784136843),(1035,96768768655499),(1036,1058466322848465038),(1037,129207784038539),(1038,114363101437967),(1039,7932942225441410891910),(1040,86441664369585258934542362),(1041,96218408665131),(1042,96216797241383),(1043,1058448728581857422),(1044,842260551560183942),(1045,6936818041062713122950),(1046,115459191160925),(1047,12618090910408166268950),(1048,1558295504352436253),(1049,32644945066126123295170586),(1050,86441110967250403264249873),(1051,96218677321870),(1052,8929264565456209174663),(1053,94904919870141509616984090),(1054,3416427),(1055,13208386729564038815782),(1056,981886983818403975),(1057,1058466322848104590),(1058,12416639148),(1059,96218408665137),(1060,1058466323049865370),(1061,83022926962826),(1062,11437733460926311882774),(1063,208914390679612),(1064,224308023345251),(1065,8486470663288824971398),(1066,202317320814640),(1067,114363102093451),(1068,806241102067851402),(1069,118211594215559),(1070,932341340804096075),(1071,101167351849095),(1072,968389382498336903),(1073,129207784317098),(1074,4746653365566915461945481910894726),(1075,711647909250457630),(1076,1094477526070509718),(1077,8966176068551893532811),(1078,963886330949066886),(1079,1094495120471548054),(1080,792729752087707787),(1081,1094498968963555482),(1082,1058466322915647686),(1083,6715398548333900587023),(1084,968375087236792467),(1085,1094503917235429559),(1086,133056142303399),(1087,8523206506205483950226),(1088,517965640100200504),(1089,102816283861146),(1090,1053937981860438159),(1091,27506161805062804009533446),(1092,127007620407462),(1093,8634067138824709456076),(1094,986391685037965471),(1095,71032767710572707816292511),(1096,199018786078794),(1097,222109000056931),(1098,86441664356061815668711446),(1099,62871522110316105037914252),(1100,1040449725517127830),(1101,1040455772629491847),(1102,986376289995956366),(1103,3468267141473241481242),(1104,28413114347620815381717014),(1105,27918057534),(1106,127008760987814),(1107,3468267139824309649430),(1108,423386197889835058),(1109,114363102478471),(1110,114363102224523),(1111,828762947488833683),(1112,15975159621249294188566),(1113,133605831114962),(1114,8486331036855090659496),(1115,1094503917571178706),(1116,8523238036351483216022),(1117,196819494387782),(1118,100617260703910),(1119,1040455770481934478),(1120,3468267142023601274906),(1121,94904034426425421198606367),(1122,208923651702844),(1123,93694961032856553415655455),(1124,12323366345242449592334),(1125,1040450275608510671),(1126,1612380482799722594),(1127,1094498966211584147),(1128,16443482301),(1129,522476935772078128),(1130,186368428949510),(1131,127005338452137),(1132,3468267126628559306774),(1133,8080516174183870578843),(1134,85222285721734),(1135,1094475876803010707),(1136,846817485871376203669716557846),(1137,1040449725516931207),(1138,968361341193633926),(1139,1058472918575866025),(1140,15237433993832704917530),(1141,7708172398799740258523926007078941),(1142,129207784677578),(1143,1040428282691272873),(1144,1058470171944542412),(1145,91819019985034),(1146,720663361621205127),(1147,490938543704014888),(1148,30830486416546749686562822),(1149,113643307179340436815118376),(1150,3468343710914586329102),(1151,208914927673436),(1152,8929206035155875692742),(1153,1666456664482406450),(1154,1094504467595583690),(1155,1044962121573015718),(1156,12322848430735546228806),(1157,1666456668710273139),(1158,14564360391),(1159,73450250396906093196755091),(1160,1094495120404078731),(1161,133602609111139),(1162,127008761258150),(1163,1040450275608019079),(1164,73146911988722182323912850),(1165,8929066404872709161106),(1166,1058470171206344843),(1167,720663361889624199),(1168,1845914700889494800027447644577810),(1169,981870484633411611),(1170,129205167038618),(1171,202317119479885),(1172,8929264583050610270409),(1173,1094477526137757862),(1174,1040450275608092807),(1175,972895730300870791),(1176,8560329705972183711912),(1177,119860592730187),(1178,118761685925911),(1179,1040450275608289415),(1180,1094495670428213395),(1181,8929070911221921120426),(1182,4280162592940142247998),(1183,8486331036854822174771),(1184,7969961829223145488518),(1185,73450729886136926427529384),(1186,819742003734659211),(1187,1044962122311327951),(1188,932333094467485841),(1189,1099011912090706067),(1190,1819518574713471015),(1191,932356186828841099),(1192,208914927550524),(1193,127008761389254),(1194,6936818042711779131526),(1195,1058442681200525451),(1196,127006881923177),(1197,8080651300866537078923),(1198,1058460275534053515),(1199,1094493471136735379),(1200,1094493471136465043),(1201,113252852031503),(1202,1094477525197996179),(1203,8671010166567827783815),(1204,1089990971155439762),(1205,1292583126337576989),(1206,1040449725315375251),(1207,130306356682952),(1208,15828396406213748391958),(1209,10603716655),(1210,824246703410593939),(1211,1630361895557357615),(1212,1612413468148555814),(1213,932333094467453073),(1214,15638143153),(1215,64328745680936),(1216,1094503917571080390),(1217,116009685147786),(1218,56826413437437686773571754),(1219,1058448728716075162),(1220,1094477526070567051),(1221,1094503917571096746),(1222,96218408689806),(1223,1711427238203187229),(1224,96768767647759),(1225,968387729405624455),(1226,59930430832692),(1227,1058448728715903115),(1228,936862535503962251),(1229,1842004685268148230),(1230,1824007878944710662),(1231,102816485294234),(1232,986391685037899933),(1233,133605831155925),(1234,1099011913835569335),(1235,1058449279075868826),(1236,1094503917571219669),(1237,932356186829086859),(1238,8486322025257252274310),(1239,71032878224384719387189382),(1240,124807925784691),(1241,120960977551507),(1242,3948026613573687312401),(1243,127008760987687),(1244,1094478076094881962),(1245,1094478076094660755),(1246,103366643761299),(1247,792729753027199111),(1248,1040448076048335047),(1249,3948017595378309505050),(1250,968388282986668167),(1251,127008761233447),(1252,5801001906877113450976767297970193),(1253,3383358),(1254,15975632503058324643854),(1255,118209782145162),(1256,963834098844680254),(1257,129207784399023),(1258,1058470171944239243),(1259,963870386419318807),(1260,224853953536044),(1261,963834098240438328),(1262,1058470169058599051),(1263,101166882226237),(1264,1914089222441812010),(1265,1058466873409659027),(1266,708130115142863273691581767706),(1267,828762948562706567),(1268,720663362090967179),(1269,8080624277619236724887),(1270,1058466322915647623),(1271,12550660253),(1272,14351832618768288333830),(1273,481939042507120682),(1274,87421241901083),(1275,96768768655375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546911,get4 s2546911 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546911 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276a4fcc0dd08b1 0xcc41d49db8056 0x27ee2a3875e9077 0xd3237cc6f91069) (w 0x6a416148358572 0x5bc16449fd85c6 0x244c2b349ff848e 0x44c4f849139002)) (q (w 0x6bc0d4857713e3 0xbe405a89ff0632 0x161c2e485bb113e 0x27e2500c0330ade) (w 0x132426c49f981b2 0xcc0fc84dc9407 0x281612e897e89bb 0x281e2bb85a30989))) (q (q (w 0x674262854b0a69 0x14541f0454b8c26 0x1a42bc43e189c6 0x132c1a24a0980da) (w 0x206c020859e9417 0x8bc2884a0d8a26 0x7e417c4a0f844e 0xbe405782809423)) (q (w 0x2162140c03305fa 0x70c2e082d3102e 0x216626185388b83 0xb5a509c07101f1) (w 0x28560bb81a7018e 0xa0a50bc03f141d 0x23c12a42838b7e 0x152420a86288b7f)))) (q (q (q (w 0x18a613982930da6 0x1f4a057c0af0505 0x23c12b4283811e 0x99613282528fa7) (w 0x5da50cc1a701a9 0x1dda50dc0d100e2 0xec09f47778362 0x31c4e682d6943b)) (q (w 0x17324e6c6fb0ade 0x6fc14e4a1f84e6 0x288e103830c9443 0x4fe0018005027d) (w 0x22512c2590151 0x1732513c129024a 0xa341854a2984fa 0x1b0e28b86c29457))) (q (q (w 0x28b613e84150a71 0x28be0d380c7058d 0x230a518c9f102f1 0x6c441f48c383f2) (w 0x28d60e488a49467 0x19dc109806703f5 0x68c1384a378d7e 0x1c43474a398342)) (q (w 0x63c3434a3b8d62 0x18ce05d8632947b 0x241250aca150489 0x229251fc98b0456) (w 0x112c0624a418596 0x3ca062c15d02c2 0x22d416982d5038e 0x586136834c81e7))))) (q (q (q (q (w 0x17f4470444b8336 0x14a2470c66711b2 0x21ea521c52b132a 0x18cc2754a458996) (w 0x6fc26582d705a6 0x127429d88ec8c67 0xb441e04a478936 0x132c45288b70e8a)) (q (w 0x8c4294745884a 0x22429c2d708de 0xdbc46580e712b6 0x14424adc8e31132) (w 0xcac2254a498f7e 0x112e26f846e8657 0x119c2754a4b85ae 0x111c4654a4d8a76))) (q (q (w 0x10241ab84210a82 0x1dc38583f9079a 0x232a1e6c36f0012 0xb4452684e90ff6) (w 0x39c077836f079a 0x29364a9846c879b 0x293e44c836f0a76 0xa40f4839708d9)) (q (w 0x171400d899283d3 0xe5e16c88070996 0x17160d085ff1179 0x137c0e3880308dd) (w 0x6944c489cf10d2 0x200e03b870a8bff 0x253a434c36f1499 0xe441fc48bd876e)))) (q (q (q (w 0x24a44f58760929f 0x254c38983911196 0x27ae452836f128e 0x288227fc3b309fd) (w 0xa141df4a218342 0x294649281a4949b 0x144c43e84691495 0x844528813b0086)) (q (w 0xb5c0e38009050a 0x22142c2d50522 0x204e49282091026 0x21f6192819b0699) (w 0x144a525c36f08d9 0x1bf43f14a518422 0x28ec08d86bc8fc7 0x25cc0bb817300e2))) (q (q (w 0x11ac486846e94a7 0x295627787e2921b 0x170a38dc36f0e35 0x10944ad4a419482) (w 0x295e12d819c92b7 0xf361e68a4f05a9 0xc2c184843305a9 0x174c26089b68867)) (q (w 0x244a4dbc1f913e6 0x137432b883d04e6 0xd32489c6fd1146 0x198419d4a59865a) (w 0x89c431466184be 0x296e408834d04e2 0x297645a82890349 0x6840cf826f14b1)))))) (q (q (q (q (q (w 0x297e11c8a5c94b3 0x1a120a1c5490285 0x2072342c895071a 0x145c332481d87fa) (w 0x298e03189cc94c3 0xb4c3c1801f12a9 0xd3419581091172 0x26240d24109864a)) (q (w 0x29142e283bf0012 0x84400443bf8526 0x586191816092ab 0x224c4c3b70011) (w 0x61c08f8a6590be 0x10c51f4a678306 0x2440d85bd034a 0xb5c14481c7037e))) (q (q (w 0x132c46f80ed05aa 0x24043895c947f 0x214c48688610f82 0x285c0c2486181da) (w 0x241a6811f04e2 0x299a486c1971022 0x6644f488df01fe 0xb4409a842c81ff)) (q (w 0x240398187030a 0x132c51f88a5038e 0x1cc3cd42d191be 0x240e381028f37) (w 0x285e07488f48207 0x61a533c5490e19 0x29023a9c75301da 0x21c2c04a418996)))) (q (q (q (w 0x14ee29d84e694d3 0xec04b896d0011 0x140e5862c92db 0x2a41c980288397) (w 0x25b40c34029814a 0xf6a054c0ed0306 0x3b40564235846a 0xbee01982fa815b)) (q (w 0xbe217ec03305f9 0xcc30842f98066 0xf6e019873e8727 0x27a218bc4bb062d) (w 0x2ec3754611832a 0x1cfe19b88208dd7 0x7ea051c0050145 0xce44e441fb8066))) (q (q (w 0x12ee25d8a1a9043 0x227a3bbc3350eed 0xcc36a489f8066 0xfc625f83f08dab) (w 0x23aa460c0331181 0x68430b48eb8066 0x23f625b88fc8c2f 0x28da25fc4bf0df1)) (q (w 0xce44ff46f98066 0x27a6265853c9393 0xb1236bc3370dad 0xcd44fe42c58066) (w 0x231e19b88c693fb 0x284225bc4b70fe9 0x12e441047f58066 0x12ee19c84ba8973))))) (q (q (q (q (w 0xfc2410c0331185 0xfc2c643f18672 0xb540bd84449187 0xef2222c3490526) (w 0x1f54217843f06aa 0xc341138884877b 0x4841928185069a 0x48419287c2885f)) (q (w 0x644618008910b 0x4dc0c2818312ea 0x4cc43585c49187 0xa4c1df80091286) (w 0xc2a1dfc8df0f72 0x4841928183059a 0x2401e85ae859b 0x3b416a829110be))) (q (q (w 0x1c6440f45af8b7a 0x16bc076817d026e 0x3b416b82d50522 0x7423445af8692) (w 0x8ac0d244698c1a 0x1c6611382168457 0x61c01d88af14c9 0x1b424a1c0ed0306)) (q (w 0x1de447f49ff8a2e 0x16343de84390bf6 0xc3410880450da2 0x1b1c23b81970686) (w 0x240bd80c70da6 0x159a071c0e301d2 0x1de4253855b132a 0x228c32c82e70c9a)))) (q (q (q (w 0xcc18d88810cce 0x55c47f40e98a92 0x18c42c78779013e 0x19c29488d30c76) (w 0x1b6433b86bf0426 0x27e28b85490472 0xff436888750d91 0xd6426184150d7e)) (q (w 0x136429b833b0a56 0x1b84331863509b6 0x1b3c2ad86490ca2 0x190c51141578dce) (w 0x55c45c81c70206 0xb5c1398291034e 0x38c1a4834305aa 0x8e40cc86d90cee))) (q (q (w 0x1b4c07486b70a92 0x65c34386c708ee 0x153c174840481c7 0x1584293852b0aa2) (w 0x1f9433641578ab6 0xd6437786d10df2 0x1b64063817f08be 0x244a202c0330472)) (q (w 0x136e019831b0a2e 0x242e6881b13e9 0x201c01188df04e6 0x132c377834909c6) (w 0x1b9c20284db0da2 0x19342fe815709da 0xc6c1c786670c6a 0x38c22286b70066))))))) (q (q (q (q (q (q (w 0x65c34382390db2 0x1b1c23b81990cee 0x1e743f684fc81c7 0x1b640318a14880b) (w 0x23e2222c2390cee 0x117c03680690832 0x12ec27a817708ba 0x11dc386855b01a2)) (q (w 0x15bc2ce86fd0c92 0x62c25dc6670bfa 0x1b1c34b86d30a92 0x159a26dc0e312e6) (w 0x13f628b88ff02a6 0xc2a2a7c12d1105 0x103c14989a511a2 0x42c22e88e10d6e))) (q (q (w 0x236430081050f62 0x19da2b0c6870dea 0x1bec2b080630336 0x25cc0c5880f01a2) (w 0x136c07186970d8e 0xa4c08586b681c7 0x31c2c282d502ea 0x4f226dc6fb0dea)) (q (w 0x151424c8495052a 0x1d8c2c28444827b 0x25cc34b86690dea 0x7e412f867a8ac3) (w 0x60c40686428b1f 0x17e435f8439018e 0x1bc4307864906be 0x1b4c36386c9082a)))) (q (q (q (w 0x10e617888c3101e 0x10e435b803313a1 0x12d221cc6d30a92 0x101432b86310c3e) (w 0x1ef40c9809f11fe 0x1b6433b85490d0e 0x101636484150472 0x1b4420282cd085d)) (q (w 0x18a418842cd8472 0x4cc3b482110626 0x10be4578102880b 0x1f0c324810511d1) (w 0x10bc16d833d0afe 0x22143de4405880a 0x38c40782cd080a 0x1b1c36484150a92))) (q (q (w 0x10e436786d31186 0x26dc36842cd81c6 0x1a1c4578a21121a 0x203c4ed80e905b6) (w 0x20e436c86d30a92 0x8e407184390d9e 0xb3616686b70066 0x6144ba80730011)) (q (w 0x18440044073942e 0x1d74343811d080b 0x190c3fb86c9082a 0x1b22039ca1700e6) (w 0x1cc166442f91d6 0x38c36386d30a92 0xb3623b86b280e7 0x203c06889710de9))))) (q (q (q (q (w 0x1cc4b986c70d2e 0x1b4c3de86588873 0x1b9c0848686896b 0x156c16d8191031a) (w 0x1b1c40789db0976 0x1a5c2a486fd0c92 0xc944d0457f8da6 0x25cc071857e8bf3)) (q (w 0x63444a457f80e6 0x9641e58a428bf7 0xca4332834d0956 0x288420981a511f6) (w 0x1b9c27a845d0656 0xb6c17382e90d0e 0x3a42ad80d10322 0x18bc40784bb13b6))) (q (q (w 0x199c2fe86fd0c92 0x3a636985490d6e 0xa7451c83290699 0x63c1228687034e) (w 0x19dc36c844500c6 0x3a434b418f8472 0x1cc4b980e30d8e 0x1ce2bf843908fe)) (q (w 0x117c417835f0d95 0x117c06a86e681d3 0x19242fe880f02ae 0xe3c37e86670c6a) (w 0xb5c35b80c70066 0x79c0ed86771256 0xd34363825904de 0x35603980e305da)))) (q (q (q (w 0x25dc3a587490ce9 0x100c18b429d8a2e 0x7ee20181fa8827 0x89c34e8a45042d) (w 0x173c3214439868e 0x20f445183390d2e 0x130436885170a0a 0x10e41a685ed0c12)) (q (w 0x1cb43c1830b03de 0xce611c82f10526 0x145c4db87f30d9d 0x10e61c786350066) (w 0x132c16a88cf01e5 0x9c452e828905a2 0xfe2079c347034a 0x1afc1fe898910be))) (q (q (w 0xa5419d852b06b2 0x22d437384c11176 0x19dc06588630d9e 0x9b41178227141e) (w 0xd1c21c86d101e6 0x18d4071823904b2 0x1cc35b838f0e0e 0x3ce14e86d08197)) (q (w 0x1f8c37384ef1482 0xb6c422880f043a 0x18dc32b80cb069a 0xcc1c786fd0c6a) (w 0x14b407183390d6e 0x1f8a065c0d500e6 0x69206ac80f0dce 0xcf419183210c2e)))))) (q (q (q (q (q (w 0x1adc0198912844f 0xc4c3688517044e 0x1b9c260861c844f 0x21ec4b981a70d9e) (w 0x8e41df892b148a 0xd744bf89d0845f 0x132c36787f31176 0x11f40f783330982)) (q (w 0xe3c38386350066 0x15da138c1d1033e 0xb9c1b1823d1462 0x1b3c06a845f0502) (w 0xaf4407863301a2 0x1d6433385fd0a5a 0xcc37a85851146 0x3fc34b825b03a2))) (q (q (w 0x67c19682710db2 0x1b1c18982390342 0x8bc35b80330ade 0x1cc065833d044e) (w 0x19dc1be889681a3 0x55c174897f07fa 0x8c43f9870d0a56 0x297436786e701aa)) (q (w 0x1bf4324838f0c6a 0x3fe40786b70066 0x1e640abc2330665 0x7bc07f81d18996) (w 0x15bc189823908fa 0x25e207fc6b70066 0x8cc140850f0476 0x1b3c37380d50452)))) (q (q (q (w 0x14b415e823914ba 0xcc45187590626 0x8a612d825d0d6e 0xb440f785e30d2d) (w 0x1b1c189822903a2 0x1b6435b838f0e0e 0xe4c36441d18472 0x1a1c0e880fe8453)) (q (w 0x89c11780d11022 0x1cc071833d0682 0x70c45240738196 0x1b4c53386ce8197) (w 0x19dc51e869681a3 0x1b4c0a186d081c7 0x50e37e865701ff 0x1a1a0e8c22312e5))) (q (q (w 0x1f7429b4223831a 0x1b9c139840f0676 0x1afc16a88530a92 0x3b43e386770da6) (w 0x1b9c388422f8332 0x1552118c6d30a92 0x8ce14984cd149a 0x8f63de85690d91)) (q (w 0xd92138c25f0cf1 0x10bc34342818bca 0x2814292429d8da6 0xb46277855d0a56) (w 0x15f430981ab1405 0x15742a885e1069e 0x18d43838649124e 0xe3c37e847b08f2))))) (q (q (q (q (w 0x1b9c35f8a55043a 0xe020d5c6cf034a 0xb9c23d847911ee 0x298c34b42e985d2) (w 0x66c0cb86d90cee 0x29a404f432d8316 0x1b4434386d30206 0x3b405681990522)) (q (w 0x27aa04fc18b12e6 0x251c256886903c2 0x3fc18e857c815b 0x18bc32b85e10e96) (w 0x1bf423d84790952 0x1524440821d14c2 0x1a1c36981a50a2e 0xc6c0a140ff8da2))) (q (q (w 0x7ea0a1c6870d6e 0xbb451041e184be 0x1b4453486f883f7 0x6643e381030d6e) (w 0x1c5210ec8df01da 0x20cc24f87bd0736 0xc6c08585171386 0x1a1c35b86970da2)) (q (w 0xc6c08582fa8673 0x262440189ce8677 0x19144b4891686cb 0x61c3a9813712da) (w 0xdf607681810306 0xec002864b0c19 0x137c3a38542877f 0x18b44af829508de)))) (q (q (q (w 0xec1df80090852 0xefe0768183030e 0x1afc33b86d91369 0x15e42a5442f8da2) (w 0x7dc0f882f709ee 0xf6c12181750aba 0x1fb416d80cd0192 0x1bec2dd859d0c92)) (q (w 0x15bc37e88a3139a 0x256c36440c98a92 0x115c0c144458e5e 0x115e41c80ed023a) (w 0x32223ec5bb07b5 0x1adc36986d90322 0x14ec16c40c98d42 0x245c0e383750ffa))) (q (q (w 0x47c0c380090c1a 0x3b44a1811d0306 0x1adc37c86d0823b 0x2a641c80a885b3) (w 0x4764a1811d077d 0x1b22143c4a5050d 0x230413981110782 0x1b4418d81f909ba)) (q (w 0x1a8426686b70d0e 0x4f43b988b2877f 0x9cc410413d884a 0x151c3d2853f0d92) (w 0x199c2c3864d0aba 0x1b4434b86e70ade 0xbe2254c4cd0d6e 0x1a82255c31303de)))))))) (q (q (q (q (q (q (q (w 0x13de2d784bb80e6 0x19a43bc863505d1 0x1524174c0d11146 0x149636982310dce) (w 0x13dc350853792e6 0x27c043842e89ef 0xa44142881f0206 0xb5c16a81bf038e)) (q (w 0xd240768199032e 0x13f44f286be813f 0x152426886d1015a 0x228c3bc86f50b0a) (w 0x21e44aa41038da6 0x103c13988e30612 0x228c3f6893d0a6a 0x5d40668106850b))) (q (q (w 0x185435f807107e2 0xa1426084c5015a 0x1614343810309f6 0x1a5c2b086f50336) (w 0x1b4c2a4809f12e6 0x134c1a483430316 0x27e35084bb09ee 0x1ee4185878311b9)) (q (w 0xd2404f82930e52 0x744118409f8686 0xba411840cd85b6 0x1524066894312e6) (w 0x1a84083c6d30dce 0x220e8c4bb013e 0x6045348285901a 0x1582174c0ed06fa)))) (q (q (q (w 0xd9435f437d81c6 0x39c0c6810307e2 0x58445c80c701de 0x1a5c4b9868706fa) (w 0x5860c885608207 0x40e34b81030212 0x26f4184890b1025 0xb2c18541098412)) (q (w 0x134407f84e3144e 0x11c427689370212 0xcf42af855d034a 0x40c16d82eb05da) (w 0x228c33387ed0c9a 0x1b4c2a482e912e6 0x1a840e884bb013e 0x1a844b9823c81ff))) (q (q (w 0x21ac1898325020a 0x1ca44e7834d014e 0x8cc30489430d3a 0x12ec07f8293013e) (w 0x29342ff8554813f 0x12ec04f8a450b8a 0x8ba04fc0ff0526 0x14dc14e814309fe)) (q (w 0x133c0668107065a 0x161c37a85df00e6 0xcc45187790ade 0x29e04f86a10d6e) (w 0x1fdc12280570b79 0x1f1c16b829d034e 0xcc0768839032e 0xcea066c6a10d6e))))) (q (q (q (q (w 0x66c34385fb0e6a 0xd2406686970ac2 0x16141c787630316 0x15bc2c386f50bbe) (w 0x1adc01988a30ef2 0xa9414e40cd8d42 0x1adc22b80a90ea6 0xb6c4e782d48153)) (q (w 0x2654288855d0772 0x9e4253851503de 0x19642b382fd04e6 0x50c18d810b0676) (w 0x177c2a48687053a 0x1de42b785870dea 0x1b4c333864d1146 0x229207fc6b70066))) (q (q (w 0x90c0d382f71206 0x1afc038824502f2 0x31c07780e706ca 0x1afa081c6d30066) (w 0x91402b80710b02 0x1b4408182d7034e 0xca41a682590872 0x15240c7832b034a)) (q (w 0x1bd42c2838f0ec6 0xcc36988a30fda 0x322081c1fb0d6e 0xcc350867700c6) (w 0x41406240c98d6e 0x41e06380e702f2 0xdbc05588c90d7d 0x41c23681e906b2)))) (q (q (q (w 0x324028802900ae 0x1bfc0d28471126e 0xb6c1758347067a 0x2a434b80ff0206) (w 0x29c26981fb019a 0x16142ef85870ef2 0x1bd42b788a30be2 0x1cc3698549071e)) (q (w 0x27c35086b70066 0x9cc2128228814f 0x66446f82d510c2 0x1afa054c34901da) (w 0x1c413980c7072e 0x1a5c26d833b112a 0xcb41df86870152 0x29c039818b0692))) (q (q (w 0x15bc2c386f50b0a 0x27c35086b70066 0x72c2b180088153 0xb6c176803b14aa) (w 0x3b44a181870306 0xcec52c893e8193 0x15bc2c3868706fa 0x1a8434b86b70066)) (q (w 0x3b60b08696819b 0x89c52f826f0699 0x1b24402862481ff 0xb4a081c1050236) (w 0x15c13980a503be 0x134081817905f6 0x31c07780e70012 0x40c2e640a58066)))))) (q (q (q (q (q (w 0xb540de8273052a 0xd3418980a505ae 0xcac07f8a5d04de 0x1bd42c280cd01da) (w 0x1adc019856f0b0e 0x22ea052c6a10d2e 0x13041f980cd86b2 0x1c5c004891d076e)) (q (w 0x257c16881ab07fa 0x12a4238847b09f6 0xb6c17582ed14aa 0x193405480c9014a) (w 0xe3c33386350e0e 0x1adc01980730d9e 0x29c296809f0d42 0xd2451f821c814b))) (q (q (w 0x1de428a898e8153 0x1a1400485970aca 0x32606380ef01ce 0x1afc19d875b1425) (w 0x32416a886904e6 0x4f436487bd0193 0x1adc19c86870996 0x2a434b83490316)) (q (w 0x1a8403980a7014a 0x111416c40ed813e 0x3fe33b86b70da2 0x69c2b2863507c1) (w 0x5dc3db80090b32 0x40e06380ef01ce 0x16e436485850971 0x69c0df82450e8a)))) (q (q (q (w 0x3fc265810305ae 0x66c33b86d900c6 0xd24054869701da 0x1adc01980730316) (w 0x294053809f0d42 0x1ef40c680c88153 0x1a1c265813d0d92 0x47434b86b70672)) (q (w 0x1cc05280a70152 0x3fa064c09f0d42 0x1afa076c6d90322 0x5dc364807112b6) (w 0x12a07fc033071a 0x168430983c90b16 0x3cc263831904b6 0x1de431a89770a0e))) (q (q (w 0x145c2cb8599107a 0x20ca025c6d103f2 0xe6c02180c50626 0x1afc1e6870b0342) (w 0xcc0bc805700e2 0xe1c51240f3809a 0xe6c01f84af0e9e 0x1b2421286250932)) (q (w 0x3cc082816b0236 0x264026804b01fe 0x39c004802d01da 0x1adc35080c701de) (w 0x145c0a484d30a5a 0x1b6437c404b8da2 0x293c14481a50656 0x12c16b82d5037e))))) (q (q (q (q (w 0x12e35b86a10da2 0x1b640c880630205 0x5c4c040998cee 0xcac29187bf06a2) (w 0x206c2b282350132 0x132c07780e70012 0x6941958a5a802f 0xb5c16a81bf0512)) (q (w 0x32402584cb002e 0x47434b86b70066 0x1cc05280a70152 0x31200bc09f0d42) (w 0x39c00480290076 0x12e17682eb01de 0x86c11b83d50a41 0xa60f480290156))) (q (q (w 0x71c1ba87fd09d1 0x1440258029126e 0x290419e833901da 0x5c1a382ed108a) (w 0x294054811d0d2e 0x27c3508073014e 0x279c3c2876e802f 0xd32014c34b0692)) (q (w 0x924184404b90c6 0x8040d2405185a6 0xbb419e898500e7 0x14204cc2eb068e) (w 0x14613182670dca 0x279c01482910865 0xb5a014c051069a 0x6dc40b82d309e6)))) (q (q (q (w 0xa41a0833113ce 0x2572014c0170132 0x94a028c3b71492 0xa5443c4099808a) (w 0x94c2d587cc813f 0x1d44ab40a59222 0xcc40780d0814f 0x262436840a98d6e)) (q (w 0x84c28b80890e46 0x24367852b0fe6 0x22404c8722818b 0x69c3d3835f0d7e) (w 0x240628259102e 0x151c4e840998d9e 0xd7c35f40c59296 0x69c02287a70e46))) (q (q (w 0x1d4135807b04a6 0x1b1c36780090132 0x704167858880f7 0x2a4062807b13ce) (w 0x1bf431786e7002e 0x1b3c01986670c36 0x149203dc0290d6e 0x26601486b70066)) (q (w 0x145c044895d0da1 0x14ac3f983fd0426 0xff43d082128153 0x13044ee86d106c2) (w 0x69c3d384d906b2 0x2a60548259102e 0xff428389991265 0x145c1b081ef008a))))))) (q (q (q (q (q (q (w 0x1d405286d104a6 0x24054826b014e 0x228c41e86fd0c5e 0x162203ac6670c36) (w 0x1d439e89e70512 0xcc03d8099013e 0x5c35b86cf0dce 0x1fb4451407b8052)) (q (w 0x1b4c01985490a6a 0x13042c482890d6e 0xb4c2ee85c104e6 0xa400b807b0386) (w 0x257c14a890e80f7 0x1c0c12a40998852 0x26403a81c10fde 0x295411880d508e2))) (q (q (w 0xb6c00b86cf0dce 0x1adc019807b068e 0x27cc36840758052 0x94426081ef040a) (w 0x69403a81c30196 0xbac1a382ed0d6e 0x5e00b802900f6 0xa61d988ed1365)) (q (w 0x24d203ac20f13a9 0x218c129407b88e2 0x216204fc81b0133 0x83c04f40a9882a) (w 0x10c01d8722813f 0x2fc0608544818b 0x3261b486c68183 0x1632065c00508d1)))) (q (q (q (w 0x1252068c0070276 0x18fa06ac88b0762 0x35c4eb40e7881e 0x3be03381e081db) (w 0x1a8a079c0eb11e9 0x3fe357867f0bb2 0x612081c20b1359 0x2340c441079036)) (q (w 0xf54286410981d6 0x4f60c88696823b 0x12dc0a1c02b0ded 0x63e07584f282c3) (w 0xac0198a1f0ad1 0xd441a984b08357 0x6c42db8246836f 0x4440d541bd8056))) (q (q (w 0x6cc3d341ab8636 0xb8c0d682c68383 0x1b2450986968387 0x1a0c4188690838f) (w 0x19e40d886708397 0x1ce146807283a3 0xc2a0efc0cf07e1 0x1caa039c30d00e6)) (q (w 0xac34f41e18242 0xa1c382839283d3 0x5ce015817283f7 0x116a0bbc02b02ed) (w 0xac0ba42098056 0x5e6015817882eb 0x122210dc02b0915 0xac243421d8056))))) (q (q (q (q (w 0x8a6015845e844f 0x1172117c02b08c1 0xac24642318056 0x8de01583ea8467) (w 0xfba11ec02b07d9 0xac37d42878056 0xa4601587b6851b 0x2252149c02b1101)) (q (w 0xac45342958056 0xb3e01588a8853b 0x15ba168c02b0dfd 0xac33342d38056) (w 0xb5e01588a285ab 0x19a216cc02b0de9 0xac44f42e98056 0xbb601588d885d7))) (q (q (w 0x1f2a196c02b11d5 0xac48443398056 0xd1e01583608683 0x24f21a4c02b0e11) (w 0xac38643618056 0xda6015873e86cb 0x17321bec02b0cc9 0xac4da43878056)) (q (w 0xe4e01589f2871f 0x13721cbc02b0a01 0xac33643b18056 0xf260158a00877f) (w 0x1dda1e6c02b0ba5 0xac46043d58056 0xfae0158a2887c3 0x29821f6c02b14a9)))) (q (q (q (w 0xac33043ef8056 0x10ce01584b4885f 0x1f8a074c02b01d1 0xac52944398056) (w 0x5e0158016888b 0x8a2015c02b1141 0x3b434644578c02 0x6c0e640ed8d4e)) (q (w 0x1176032817688b7 0x117e10687390a25 0x213a065c0190195 0x16741694461893e) (w 0x265a243c17908d3 0x1de416b44898266 0x123600388708917 0x13e224ac20d106d))) (q (q (w 0x7e417544a78342 0x25cc12f86de8953 0x22400444b182ce 0x16941fd44b58fa6) (w 0x4e405e87d48973 0x118618984608977 0x82c11688370349 0x104c315850489b7)) (q (w 0x13de0e2882889bb 0x8ca27ec41503d1 0x18141194501882a 0xace159893a8a2b) (w 0x85410b804501a1 0x1ae41ea86a281a3 0x105410e42158daa 0x148620a822e843b)))))) (q (q (q (q (q (w 0x149629589cb0c5d 0x6aa1aec35d09ad 0x81413241ab894a 0x135e30082d884cb) (w 0xb5a29bc48b0acd 0x1c40bc453b8ba2 0x5e41f1822e8a87 0x4341b443e38466)) (q (w 0x122e245884e86d3 0xc322a5c58305d1 0x98c2d9455b864a 0xba2191c2010646) (w 0x145c29b455d8c6e 0x94c22d82508a6f 0xfe41d489c088b7 0x1f4a1d4c71f07ee))) (q (q (w 0x17cc16c455f838a 0x152e1cf854a8ac3 0x158e18586530611 0x1274444842b11e5) (w 0x112438f45658a66 0x4c405f80930a82 0xfec2b284910012 0x6c206409387e6)) (q (w 0xf4c1fd809300fa 0x1d8c174409387e6 0x91c2c7815887a7 0xc441e98159848a) (w 0xe143508889034e 0x1c844c583e70a66 0xf404380770076 0x15c1f980930006)))) (q (q (q (w 0x115c16c409387f6 0x1cea1e9c35f070b 0x15241be43e78116 0xc7418f8576881b) (w 0xc7e2ae8508863b 0x115e24482111231 0xbaa244c8b105a5 0x25ac1b4449184fa)) (q (w 0xcee3ad833a86d3 0x8a411784350839 0xcde19b86968abb 0x1f522b2c3b31419) (w 0x15a600381390cb6 0x15be01980cf0055 0x28722bec8ef099d 0xb2c0e440bf817e))) (q (q (w 0x16c200dc01b03ba 0x1bac0c442cb8422 0x160e03882868aff 0x1b3a2c5c0630521) (w 0xd7c290458d8f5a 0x3e623480f88a43 0x162a015c0330055 0x59c33b86d9027a)) (q (w 0x163e201823c8b17 0x121e0b38337090d 0x8a22ccc0330d6d 0x8c1f4422981ae) (w 0x20ac1a587ee8b43 0x1ed43e2417b82f6 0x169419f817a8b4b 0x5ec1a186ea82f7))))) (q (q (q (q (w 0x171a0bdc2bd0b8e 0x1dba2d0c2bd0b42 0x168425c85a5841a 0x1e2c09b812f0012) (w 0xaf42e3817b0312 0x2e40c3417b8122 0x166215ec0910c16 0x1ebc35f869702f6)) (q (w 0x168600b86aa82f7 0xc062417b82f6 0x16be00b8638818b 0x1a5a0bdc17b02ce) (w 0xa52148c6d90522 0x6644bd433b8676 0xc0e18188da8b63 0xf04212844b0999))) (q (q (w 0x28e00380a28897 0x3522d9c3350e4d 0x1c25d40d58f46 0x16de311817a8977) (w 0x11122dac5b502f5 0x4cc26d444582ce 0x115e003845689b7 0x2920dec3350379)) (q (w 0x21426d40a5800e 0x16e610682ac89b7 0x26fa2dec5d70d8d 0x23c4a745c1811e) (w 0xdcc3a0828303ce 0x24b41ba89528507 0x171638f89c486e7 0xfde36e896f07ed)))) (q (q (q (w 0x76633b86d903b1 0x1adc36481ab0d0d 0x15862b084128b9b 0x14ce01d803f0a65) (w 0xa722e7c0cf0d51 0x174634b82e5019e 0xe40b245d38d56 0xb4201cc1470282)) (q (w 0x46c358414185ca 0x1ada0b2c6910d7a 0x1a5c36486ab0ade 0x816102845a8adf) (w 0x1aac2eec0cf05d9 0x1b444ff854a8bc3 0x1a622f1c6c90d7e 0x84c11b45e58ebe))) (q (q (w 0x17ee4b186968bdb 0x6460c8845d0ced 0x82201cc03902bd 0x12d412b420986be) (w 0x126c28f849c88bb 0x14341158512896b 0x11ec173856c8457 0x9f40fd42e788f2)) (q (w 0x11e600184b883f7 0xc2211bc39f046d 0x1a0205fc30d017e 0x248c35a810d0cfa) (w 0x14360fc83e088f7 0x75e0eb81d309b1 0x2452289c4cb0181 0x132c1b683890b96))))))))) (q (q (q (q (q (q (q (q (w 0x1dd44d1894086db 0x8c23c451f8842 0x11e60488257135a 0xa1a2b6c1f90b65) (w 0x135c11745cb8be6 0x18163a189868bff 0x26e2304c3211455 0xedc4d5460d8642)) (q (w 0x26a41c48356876f 0x48c48f889c8713 0x1b442c688908c1f 0x17962a485e48c23) (w 0x1e0230bc97105b1 0x180411843ab8756 0x2f405c88488c3b 0xc04481028c3f))) (q (q (w 0x13c45680468207 0x11e03b8857075a 0x22ca027c0a312c1 0x28e060842b10e6) (w 0x22fa1d6c01f07ad 0x22921ebc379038a 0xfb2271c4e303d6 0x55c287462388e2)) (q (w 0x16cc504889282af 0x131a314c1f907b6 0x6742d18a09037a 0x18a412d825d0aee) (w 0x22622d1c1f912ee 0x21c004842901ca 0x5c2314c71b011a 0x1094158813101ca)))) (q (q (q (w 0x1534262836082e3 0xe7c2bc88870c26 0x23941a2454d8742 0x13ac12b80210416) (w 0x18b600b87668c57 0x61c0c481971081 0x1834267463181d6 0x83441385890132)) (q (w 0x1f3c2be83308133 0xeec00489a712ca 0x834042808b02fa 0xb2c4de80088afb) (w 0x1c9404c833f038a 0x171c106857d104e 0x5c0bd83dd0b5e 0x18b4019847f0d6e))) (q (q (w 0x89c058821a8597 0x18402d860303fa 0x16d42db821f0c5e 0x19dc1cf845510aa) (w 0x8e401986d113fe 0x65c3de82cb0c5a 0xf740cc821308fe 0x5c2cc85c702f6)) (q (w 0x1e542cc405b8b5e 0x26442834061802e 0x18b42f88637046e 0x1841ee81990426) (w 0x16bc0bd8517073e 0x18600b85990b8e 0x116406980270201 0x2c4087814f063a))))) (q (q (q (q (w 0x197425b82270ad6 0x98403085910c0e 0x19dc34386ab00b6 0x5ec368839f0a2e) (w 0x1ef40cc818b0596 0x5c2cc85c7032e 0x1aaa013c47f0b5e 0x5c013805b85ca)) (q (w 0x18638086aa804f 0x34e36881610d7d 0x5dc0b9805d13e1 0x6640c241018066) (w 0x2864163410f8102 0x5860468630829f 0x1c920fec0211031 0x8a2130c01f0032))) (q (q (w 0x36c1f1422988ee 0x76c27440db882e 0x28bc0c341db83ce 0xb2e048834483cf) (w 0xc3218ec5f70ab9 0xe6c0f7849b08c2 0xf8e28b88910a0a 0x52e0a6814b12a1)) (q (w 0x14da0a6c31b0fcd 0x7d428244558a92 0x10fc2a041f58a32 0xc6c1c344598892) (w 0xfac241853a870f 0x11862a4827d0fce 0xf22241c6190da5 0x9ec2d143c983f2)))) (q (q (q (w 0x16ec31b827d04ea 0xf2616982e90792 0x1821e0c3c10da5 0x18602486cf09de) (w 0x19dc07080630521 0x1b1a148c6ab0092 0x1514369451981ae 0xc5413c82fa8a6f)) (q (w 0xc56207861c84f3 0x12222a2c0650825 0x30c2c9456b84e6 0x2594369457d8faa) (w 0x1dd43c889ba8b13 0xa5e14b80c10a7e 0xdf6251851b06f9 0x27a206dc11501b5))) (q (q (w 0x12222a9c8b70aa6 0xcd4248827d047e 0x109621286d28913 0x1b4a144c2890da5) (w 0x14fc369428f851e 0x14f629e86d28a7f 0x1b4a2a0c5410da5 0x1d0c36944cb8996)) (q (w 0x134629684d08b23 0x10c214dc52d0535 0x108436944318a5a 0x108e21186d28843) (w 0x1b4a215c42b0da5 0x189436944298852 0x133e29684ce8b27 0x1b4a2d1c8730da5)))))) (q (q (q (q (q (w 0x14b448045b5916e 0x180e48286d28b6f 0x1b4a303c52d1251 0x14b42f446199302) (w 0x189649c86d28bd3 0x1b4a158c2b10da5 0x14b448d43998732 0xf6629683d88c67)) (q (w 0x1b4a31ac9bb0da5 0x155436945c38b86 0x18ee48886d28aab 0x1b4a322c86f0da5) (w 0x10b436941f383e6 0x192e4c586d2885b 0x10ca056c52d0159 0x291c36944338a5a))) (q (q (w 0x32e29680ca8ca3 0x1b4a052c0a50da5 0x1c5436940c18182 0x1ce03986d28ca7) (w 0x1b120d5c1ab0da5 0x14b406846598a5a 0xef629683bc81a3 0x24ea159c52d0565)) (q (w 0x1e7c369465b8a5a 0x188631086d28cbb 0x115a049c0930da5 0x14b44b444578a5a) (w 0x112e22586d28cc3 0x12d22e6c5cd0da5 0xdb436944b58a5a 0x182630486d286db)))) (q (q (q (w 0x1b4a306c60d0da5 0x144c369417182e2 0xe261c486d28a27 0x1b4a314c6290da5) (w 0x1814369404f809e 0x147e28f86d28c0b 0x1b4a296c52d0c2d 0x282c36940a38146)) (q (w 0x116622c86d28c2f 0x1b4a14bc2970da5 0x2442c045538aa6 0x17c401382e88cc7) (w 0x1afc36489330bda 0x18dc29785888ccb 0xba435b864303de 0xce41f786470a96))) (q (q (w 0x1436889ff1266 0xce636480270d7e 0x1adc0a4832d0b99 0xb5c3bc879d0eb2) (w 0x18c20a4c6c9004e 0x65c0a8432d8116 0x5260a4868687df 0xfbe196800907de)) (q (w 0xcfc0d3856b060d 0x1ecc12b8185018e 0x1e1c32180850f16 0x5c35582390012) (w 0x1ef4069430785e2 0x78438781050e4a 0xc1c0e2872b0116 0x786364802707de))))) (q (q (q (q (w 0x24b4274897d04a9 0xc1e04581c506ea 0x9540118623125d 0x1adc01982e50696) (w 0x5c355872b026e 0x3ac0c383070d9e 0x9c16b43078116 0x1b4449982330f3a)) (q (w 0xfbe09b81050d92 0x18f2297c0270d91 0x216a2a5c00306e2 0x4dc002892f0cc2) (w 0x103c1f7456b8046 0x16ac182856b0a6e 0x152c00281c5099a 0x61c1a5872b026e))) (q (q (w 0x61c1f4808b01d6 0x61c2d2808b01d6 0x18121f4c08b01d6 0x69426d88e7099e) (w 0x8343c4899f0646 0x136e1f489d307df 0xc32219c52f0865 0x1aa22a5c6350f0a)) (q (w 0xd0c2a54027804e 0x24cc308454b87d2 0x15ae17486370da2 0xfa43c7810311c9) (w 0x18cc1ec857c8b4b 0x16ae26d80170e6e 0x16942d5852f0ad5 0x15ae2a584db002e)))) (q (q (q (w 0x1ef4343833903c1 0x13442b580ad0b56 0x78626d81970a96 0x7843bf81810011) (w 0xfa420d41e187d2 0x8ca0f0c1e1025e 0x10943ea41438286 0xc6c1cb82fc8673)) (q (w 0x26ba17ec111094a 0x95a1cbc003010a 0xb1c16281a70c76 0xe8c00481350baa) (w 0xfa613e829c8747 0x106e17484c313c1 0x1a8a252c4ef107d 0x136e35d86b91466))) (q (q (w 0x12a2202c0f30809 0x1bc0bc454b84fa 0x169626b882e8ad7 0x274a2d5c2730a81) (w 0x18c1ea46118996 0x18d611186968c47 0x22244c489090d 0x39424b46318c62)) (q (w 0x1e6c1528008892f 0x974122463781e6 0x5b44fc85770352 0x13144a685348c8f) (w 0x30405d81f28ccf 0x16aa060c2b10782 0xe0c1ae42b18a8e 0xabc05b829a86bb))))))) (q (q (q (q (q (q (w 0x178a05bc30b02be 0xcd401343838a5e 0xcd61728292804f 0x95a1e0c20d09a1) (w 0x22fa2d5c08b038a 0x11043c542cb8596 0x157c1e0889a8883 0x4bc1a1857e8783)) (q (w 0x11041e08009057a 0x18aa1e0c091002e 0x61c2688789038a 0x9843c445e3830a) (w 0xd2c0c281870bc6 0x12ec1c145e38782 0x9540e284f701ee 0x7bc41383c1002e))) (q (q (w 0xb2a07bc5e304a6 0x22c47381bb09a2 0x3dc165c321034a 0x13de1f784d08977) (w 0x1d3400b82b30699 0x13dc1a2824f049a 0xf0407b84bb0116 0x93620a853a81ef)) (q (w 0x106a159c0170c65 0x97c31143458a2e 0x12ee26b82308783 0xfd603b871f07e9) (w 0x1adc1c6811b0a29 0x5c07a438d8d92 0x2f42e280f081eb 0x135e07a8421002e)))) (q (q (q (w 0x31c34b80490b15 0x7c24184d70d42 0x2f400b80f108ce 0x4f42b744f781ea) (w 0x3c427b826109ae 0x1c5a26bc0bd002e 0x2f400b80f10f82 0x119423384d70b6e)) (q (w 0x58c23d44f781ea 0xa6c1768105061e 0xccc0ab82350346 0xe320abc4cf0a1e) (w 0x9dc0ce4163818e 0x26744e4825d04b6 0x1b2435580490b66 0xb4c17685bb0b92))) (q (q (w 0x5ec0b182610d42 0x1b3c00580c707ba 0xf740bd815703de 0x16dc21f8443018e) (w 0x641fd839b08ca 0x5c078869708ce 0x103c07a84d7017a 0xbb4082855a8017)) (q (w 0x1aac1c683690d0e 0x1b2406383dd02f6 0x1a5c00584ad0a16 0xfec1cd8983081e) (w 0x2f400b80f10032 0x50a005c0f508ce 0x50e192815f020a 0x46c41d87570465))))) (q (q (q (q (w 0x50c01c86b70626 0xe6c34b86c90446 0x1aac078801907f6 0xf740bd800b0316) (w 0x110c00b80bd081e 0x119c26b85b7087e 0x13dc45e80f508ca 0x1efa005c0f508ce)) (q (w 0x144444481c9033e 0xedc01e8533099e 0x21d440c83b30aca 0x109440c80190012) (w 0x119c00b80bd0016 0x2f4425400b81ea 0x3d423383fb0073 0xf04252867a81e3))) (q (q (w 0x1aac0d882d50c36 0x1ea434b81438d9e 0xc1fa89ab0d42 0x5c1ee817b01e2) (w 0x1094268841f08ce 0x1a82078c00b01ea 0x208c28441438286 0x163416b883d0da2)) (q (w 0xf740bd84d1095a 0xf740bd80390286 0xed44c184ad0736 0x5c00584d101e2) (w 0xfe20a1c0f5084a 0x119c0a1871f0072 0x3d407883b5083e 0x7bc319868e8073)))) (q (q (q (w 0x20f429c850904fa 0xb5416b87ab0c82 0xe4346869b0d32 0x124c1da8983095a) (w 0x109426880f10736 0x2f420783dd02f6 0xe600580f5002e 0x2f400480190971)) (q (w 0x2c07a803908ce 0x2e05e8017128a 0xe633983c90cf5 0xf740bd880f0975) (w 0x3c6363840f018e 0x2c07580bd0b29 0x50e24b800a81eb 0x1a1c35b81110465))) (q (q (w 0xc3416c85df0d92 0x1140c281970686 0x5ec0a180870086 0x3d41cd840f07ba) (w 0x15b2078c00b01e2 0x19dc36786b704be 0xb4c2dd86ab0da2 0x84233886c81eb)) (q (w 0x21c0044111802e 0x44405e83fb0032 0xffa005c00b01e2 0x8ec2584019810e) (w 0x9c19a86aa81e3 0x44615585c2804f 0x21320a1c0d70cbd 0x123440b803d0baa)))))) (q (q (q (q (q (w 0x10ac3ea41578432 0x5f43c980090cca 0x69c0e28057010a 0x9443bd825308b6) (w 0x1aac16a87550332 0x67c01986d1002e 0x1754098814882bf 0x69c127887f058e)) (q (w 0x1aac35b81970066 0x13041c94163802e 0x15c2c7835909d6 0x19dc35f816304aa) (w 0x1d5416c85f30332 0x7bc35b803305aa 0x35c33186c682c7 0x9540d382c7018e))) (q (q (w 0xb543aa81630122 0x1adc01980170d56 0x1fbc4c9851882c7 0x9540d381cd058e) (w 0x112c363419d8122 0x175406b8273028a 0x1e4c16180050fde 0x69c12781cd058e)) (q (w 0x32400441cd8066 0x22c0bf86650826 0x1afc0e6825500ae 0x80c0b186cf033a) (w 0x66433b819702be 0xb543aa82d90be6 0xcc36880170d56 0x3260cf81a30d6e)))) (q (q (q (w 0xe6c49985930d8d 0xb1c3c985ed01ae 0x69c35f805702fa 0x55c128877b04a6) (w 0xb542f987550192 0x1adc019819905b2 0x32636880170d56 0x240abc7511265)) (q (w 0x214045807f0bda 0x1b4416c85f300ae 0x57e35f86b70066 0xb543aa81e70c9d) (w 0x5c35586b70066 0x2034010863c82c7 0x190c36487bd01a6 0x171c0908133026e))) (q (q (w 0x34e082801705e2 0x34c0b1809102bd 0x34c305815e81a7 0x17cc0ab85ec82bf) (w 0x240af85c705b2 0x15c042808b00fe 0x182c35f80170da2 0x1fe069818501a6)) (q (w 0xbf436483070745 0x5c35581e10d6e 0x34e1ee817b0122 0x7bc1df885d0a0d) (w 0x69c12a825704b2 0x34c36380d7058e 0x1d542c38657107a 0xb4c4e582d70bbe))))) (q (q (q (q (w 0x1aac4ff82d905aa 0x1fc0cb8687002e 0x1b441ee817b0122 0x1f544c1818881a7) (w 0x94c3d981ef0706 0xefc3b2852e82af 0x57e12c833f0492 0x55c0f781370705)) (q (w 0x84c368815f04a6 0x55e069807f0332 0x4dc039857f0779 0xcfc0f7820b0706) (w 0x55c12a825704ce 0x55e069807f03c2 0x3240198259071d 0x1b440ab80c98d6e))) (q (q (w 0x1afc03f81990cee 0x324368415781a6 0x1afc03f81990cee 0x53c2c740c981a6) (w 0x17cc3aa84ed0d9e 0xb6416a83470ac2 0x53e35f86770da2 0x3dc367858d09b9)) (q (w 0x15f421581ef0402 0x35c0a7852f0faa 0x27fc06481e10d8e 0x5c35586d10426) (w 0x34c35f81990cee 0x2403f817d00ae 0x1fe0ab80850116 0x1fc02dc01700b5)))) (q (q (q (w 0x1d7c45286ce80ff 0xa32042c4d10a92 0x95c1358057027a 0x22fc36740c984a2) (w 0x34e12c824b0fe6 0x7bc28284c10a7d 0x69c4ff80850192 0x19343aa883d058e)) (q (w 0xaac06782d505ae 0x1a5c3558337056e 0xb6c00b86d100fe 0x1d7c2a3853c810b) (w 0x170c36782990186 0x80428284c109c6 0xb6c00b825103de 0x13042aa414f84c6))) (q (q (w 0x220abc1ef0a0a 0xe6c49984291356 0x130426f889108de 0x55c22d81c50aaa) (w 0x1b1c13980c70896 0x69c36b82c3058e 0x98c16d8697029e 0xb543aa864d13fe)) (q (w 0x2140d282d7107a 0x5c355807f066e 0x1e4c35b414f8da2 0x1b3c4528323034e) (w 0x53c26885490ebe 0x69416a864d0eaa 0x1aac03f8337010a 0x220a042c2db002e)))))))) (q (q (q (q (q (q (q (w 0xa342438223020a 0x9cc4fb814f866e 0x1a5c06783370ba6 0x78c03f80170d56) (w 0x2143f8808503ba 0x14fc41a8554810b 0x7bc1c984c101a6 0x9cc16381a70192)) (q (w 0x1a5c2e982e5019e 0x272c31782d50eaa 0x34e00b86ab066e 0x1ada0abc2590fe5) (w 0x1b4404289ff01a6 0x9cc2e840d380fe 0x5c0afc6ab066e 0x141426088a482c7))) (q (q (w 0x1b3c30681ef0492 0x99c13187f3034a 0xc0c1f1417d84b2 0x122c2aa87bd0982) (w 0xd341898321064a 0x27fc069816302fa 0x20f44e586570c5e 0x1fc19b808505ae)) (q (w 0x34e36880170d56 0x1b5c07085590709 0x2b41ac81a70d8e 0x13b410984e1114a) (w 0x1fcc29388550d9e 0xd3412c826704d6 0x34c26884550626 0xb544e587550c5e)))) (q (q (q (w 0xcdc368808513fe 0x1fc34b80170d56 0x5d40828072810b 0x1afc10983df0fbe) (w 0xa5c1cd80091156 0x20f41a2850707fa 0x7bc10583470b0a 0x1b9c4ff82d905ae)) (q (w 0x1b3c1a1834b0ede 0x5c3558337099a 0x2140c5807f0d2e 0x21a42de40738da2) (w 0x10343648383090a 0x1e1437582970f2e 0x141c260839b0fae 0xb5c2c2883d0a0a))) (q (q (w 0x1dbc4ff81ef05b2 0x1aac19b83430696 0x62c03f8697002e 0x1ce03986d1010a) (w 0x1afc33b80650bd9 0x1fe40d3814280cb 0x64435f859f076a 0x1b2402b86870336)) (q (w 0x16143aa81050216 0xb54176802b051a 0xcdc36380e105b2 0x62c34b80170d56) (w 0x1fc04280730d6e 0x13044ff850281a7 0x5c2c980c10736 0x130c0fa41638da2))))) (q (q (q (q (w 0xb8416e81b50aee 0x58c13e82c50592 0x40402e85750b4e 0x1b24343819b0cee) (w 0xa5408281170226 0x1aac176802b051a 0x161435b818b002e 0x20f416a875505b2)) (q (w 0x1aac06786d105ae 0x1aac19b8239002e 0x2140398697002e 0x107202ec0d300fe) (w 0x17fc21a80b111aa 0xbc037835f07a6 0x292a039c28d05da 0x13fa042c8cb0016))) (q (q (w 0x23c4c940b18996 0x21436d876081a7 0x68414489308203 0x6fc14c41638996) (w 0x132c31081630456 0x1ac08c817482c7 0x5fe193828a82fb 0x27b20c8c5dd0d2d)) (q (w 0x47647883b3023a 0x67607580790311 0x1254116899f0349 0x67c10241bf841a) (w 0xdbc2f386c6839b 0xe241f241e386b2 0xdb430c41e786ae 0x16d20fac00306ea)))) (q (q (q (w 0x132c00384290a3e 0xa6425381628407 0x15540d08a3482c7 0x7b41e8820f02c6) (w 0xaec21081e706a2 0x7d410180090996 0x79c210846a82c7 0x29440b141e78712)) (q (w 0x79c265800907a2 0x180c00b81f50406 0x7d41018009008a 0x11626581e703da) (w 0x58e36380c70b01 0x1adc31681e10b5d 0xd0c44640338066 0xf743ea83bd0186))) (q (q (w 0x110409b85c702f6 0xcc2d780170b32 0x6fc16584ce82f7 0x5ec4e989a7124a) (w 0x166401985af026e 0x1fa019c52f0c5a 0xfba019c0330c22 0x1fc4e980990116)) (q (w 0x1d9c00b86390066 0xf5c0044033802e 0x1d626580750146 0x166203fc42b0011) (w 0xd042ed40338066 0x23f41138233005e 0x105423a8473110e 0xcc16c40a38066)))))) (q (q (q (q (q (w 0x79e01982d282f7 0x241a0f6c03308d1 0x10c15642058716 0x10e108864b0996) (w 0x9cc3bc88c50a81 0x38414a833b0b2e 0xb04117420f8636 0xbe210cc0330692)) (q (w 0x12ac1a642238626 0x394022422784a2 0xcc0d881428457 0x92601982d0846b) (w 0x90a122c0330489 0xcc12042438066 0x91e01982468483 0x5da0b9c03302e5))) (q (q (w 0xcc0ba41778066 0x5e6019817882eb 0xb0a125c033058d 0xcc164424f8066) (w 0x9de019828c84bf 0xa72144c0330525 0xcc167428b8066 0xa4e01989ca851b)) (q (w 0xb5a14ac03305a9 0xcc17442978066 0xb0e01982ec853b 0xd22163c0330cd5) (w 0xcc1b042c98066 0xb3e01983648597 0xefa168c0330fcd 0xcc25f42d38066)))) (q (q (q (w 0xb5e01983cc85ab 0x10ba16cc03307d9 0xcc21c42dd8066 0x7a601981e885c3) (w 0x13f20e1c0330385 0xcc0ac42e98066 0xbb6019840c82b3 0xc7a17ec03307a5)) (q (w 0xcc0ec43038066 0x506019814083b3 0x3e2183c0330ba5 0xcc2f040f98066) (w 0xc7e0198524861f 0x14b2193c0330a99 0xcc1e443358066 0xcfe0198460866f))) (q (q (w 0x1821a2c03306f9 0xcc06d40618066 0xd1e019845481b7 0x17fa0a6c0330299) (w 0xcc1f443498066 0x3d601980f48697 0x15aa1a8c0330a85 0xcc24543618066)) (q (w 0xda6019841a86cb 0xe21b6c0330c8d 0xcc0a140398066 0x32601980c88287) (w 0x5f2039c03300e5 0xcc0c8417d8066 0xdf601985a48323 0x92a019c0330499))))) (q (q (q (q (w 0xa2a126c1e70b92 0xcb2124c2490562 0x78407b42b183c2 0xbd617a824281ef) (w 0x56602b807702b1 0x1c2c00180411359 0x167c00b8089076a 0x172196c089076a)) (q (w 0x10412b84df0aca 0x22419687231356 0x2242cf83b50006 0xe43374089876a) (w 0x1a8414886968073 0x21c03b813c8523 0x18cc07a432d8ae6 0x159401e8077000e))) (q (q (w 0x164c24d8101099e 0x2243508573076a 0x3c40e840f5802e 0x21c03b815910ce) (w 0x1aac070869681e3 0x24c1ac86c70692 0x5c2b980870112 0x103c07a8007096a)) (q (w 0x24e1da849d0936 0x79c2dd80f10429 0x15cc02b80890d42 0x1aba049c093002e) (w 0xc34070831306ca 0x15cc01e805704ee 0x127c07a86c7065a 0x5c1da80930936)))) (q (q (q (w 0x3c607082768127 0x15cc04380930d2d 0x24c32582908127 0xcb407a86c7096a) (w 0x15cc03b803d010e 0x22400b83b5000e 0xa640d187be80ef 0x133c1fb865308b2)) (q (w 0x1594288880b06f6 0x10400b83b5000e 0x1e03b813b0076 0x1614070887702e9) (w 0x3d607682c28127 0x1c26680c10189 0x31600b80770276 0x161c095810501fd))) (q (q (w 0x5c03b813b03ce 0x3fe04486a1000e 0x15ec27882810591 0x152c35c84db0362) (w 0xb0c06780fe8203 0x157207fc077020a 0x1dac2fa8363001a 0x180412e86c70aee)) (q (w 0x304151827b0442 0x14340bd81bd05ae 0x7e40d8854b05d6 0x1a3434d86990d1e) (w 0x1a020acc4cd08fe 0x1b1c0708489031a 0x4140ac80ff0d56 0xb400b80890d42))))))) (q (q (q (q (q (w 0x1c062812b026a 0x97a0c6c0770276 0x1b40d8810104fe 0x122424386b90d76) (w 0xa5430d81e70b92 0x96c13c836c83a3 0x40410a86bb0d12 0x74406c80dd02da)) (q (w 0x161c30d818d089a 0x3140f382950b76 0x1c0ac80ff0d56 0x1a8400b802d07ba) (w 0x4ec09581050112 0x18d2003c077026a 0xb603b81350256 0x31603b81350d2d))) (q (q (w 0xea40bd80930585 0x1c2c36381050112 0x1dc01d83b5000e 0x24e062802d002e) (w 0x12a4357820f0d11 0x11242a082730d6e 0x24c21180d5093e 0x4ac08280890d42)) (q (w 0xec38586c70276 0x192c062802d002e 0x1c03b8041076a 0x1adc13e833a8083) (w 0x4ec09580e10d0e 0x1b1c02080c5005a 0x1dc01d83b50e16 0x1e00b86ab000e)))) (q (q (q (w 0xb600389e30011 0x1e9a01dc3f10d41 0xa72020c2d905fe 0x187203bc83f0e0e) (w 0x504145817b0a62 0xbea044c2e501ae 0x170a01ac2f9006a 0x1f6400440938996)) (q (w 0x35626582ba818b 0x3fe1af85cb02f5 0x97a080c5c903cd 0xbbc19541598b92) (w 0xaac2a0418d802e 0x1a2c20241d1856e 0x6424b8284841f 0x3bc36840198d16))) (q (q (w 0x32c0fa40ef8d6e 0x1b3c36c83d48197 0x1a8407780cb042b 0x24318808b00ae) (w 0x1aac0908123023e 0x83c33b868b002e 0x47e0c580190d7e 0x1a8400b82150d55)) (q (w 0x48e172834a8243 0x1adc07781210c96 0x83c33b80170d56 0xfc01e8057018e) (w 0x125c0a886a1030a 0x6435f811f0306 0x125c01e855b0316 0x62c08f8183030a))))) (w 0x7f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(3,14698537099),(5,14161666199),(11,183),(12,968387730076852381),(13,833264349032538255),(19,981884782043136047),(20,1058470171944542355),(21,409860003831472150),(22,1058466873409659014),(25,522480784801194034),(26,1414163272303001611),(28,70729023347899136326623248),(29,783669768019501078),(31,118208171581473),(32,13208837113166208368678),(33,1058472918575571058),(34,1058472920454709362),(35,936862535705043083),(36,126456051392551),(37,8670987631525717426336),(39,1098997070763810930),(40,8670902054335764611211),(41,539805937133561809179447034001),(45,57),(46,1917103),(48,126456051720239),(50,1504315534903689247),(57,282281462117727569246406565910),(58,1058472920723349618),(59,517972787999858726),(61,118211593576471),(63,986404326132990066),(66,127008090284239),(68,63227824889911),(73,1058472918441672818),(74,7600770212331275804806),(76,1058472368820052110),(79,129207784300683),(80,203417369460786),(81,57495885427258946542957251502866055174),(82,8080642274973436698738),(83,1058442681200550027),(84,111829881547431942942285874),(86,1040455773166624883),(87,34456525915544701768908806),(88,71032915284523648158122098),(90,1414162722278776874),(91,544750443698991235197847158899),(95,65893393987035604224016527),(96,8338914727845095194738),(98,6161933183980342984842),(100,6457126129005064609814),(101,8671010166018608849031),(102,196825936879714),(104,70730241085226080816947315),(105,968387731083411591),(106,71032915243979706371031154),(109,856757880895007686586643243027),(113,86871888756769),(115,203423812050994),(116,846820508149126327687409426454),(118,117659959279639),(119,1053944572688064529),(120,391843406298734606),(121,968361891486376071),(122,7896026205543435853850),(123,8523238031402942586995),(124,409860003831472142),(125,986404327542382734),(127,463918595677175822),(128,311),(129,8486434621845811880075),(131,8670987616130876784779),(132,968387730009702535),(135,113810125045905),(136,124257230561394),(142,1058470171944542343),(145,63225878470678),(158,10604380193),(159,981871590655615111),(160,7785349175),(161,170430141227046),(164,14631256220),(165,1711431082534215707),(166,63228093095965),(167,56523849819473134292746254),(171,202322018664551),(172,1950088878576943126),(173,1058470171944501402),(175,12215279774),(176,8043748803869186187399),(177,1040445322906222615),(178,8043708259925788049435),(184,571996610539296194023231053938),(185,1288047087694594070),(186,1288047087694594062),(187,1288047087694561294),(188,1288046537603203086),(189,428),(190,10551947481160811274251),(191,842272646657949843),(192,968376734960574611),(198,11611119761),(199,968372336846889098),(200,86865109843994),(206,968361341395017863),(213,62678270173213),(219,14832845001),(222,463901001343385614),(223,1058448728514576526),(224,1612345296145539079),(225,1396172513025007638),(227,86446239594474299149639712),(229,104579684166878301086433358),(230,8671005642625155195053),(231,97317450596494),(232,115461137539186),(235,1612345298024603689),(236,11142617126025870827558),(237,127006882013353),(239,355814610286411807),(240,118210050777247),(241,8523328116583991533599),(242,8597119583838905966732),(243,432),(244,50583642456090),(246,287),(249,986406526230118514),(250,1058472920454586482),(253,517963988886544413),(254,8670956116771471474823),(257,8671010164364777930866),(258,1040449724912812182),(260,12618036865563303231567),(263,968361891486474385),(265,13825605713),(268,6936868843000473018281953585455155),(269,1558296054712582170),(270,12765664863547799822362),(273,1414234190802993194),(274,124523344187269095199424524),(275,777481961752963220729441509426),(276,188022327394359),(277,8671010164365583343730),(278,842269349196808334),(279,1540278906820018198),(280,1540279456911474710),(281,1558295504352788506),(282,1396172515172605999),(283,12322906976431257542670),(286,1504246261309030414),(288,1360113478899417126),(289,1360113478899417102),(290,1360113478899384334),(291,1360112928808026126),(292,7748145969697802084374),(293,1396146674501730326),(294,30790016876566),(295,1396146674501828646),(303,1396146124410372118),(304,1058448728514551943),(306,1058442131310518414),(312,1035907085977919535),(315,17594266599438),(321,127007485976711),(323,1504245711217672206),(324,7718240312),(325,30790016974870),(326,5838921778),(327,99517816004722),(329,413),(330,420),(331,416),(333,819754100241612915),(334,424),(338,986406526632845459),(342,1058470169796755610),(344,981902928012107911),(345,842266599142604915),(349,8338874179505261527154),(350,932341340871843987),(353,17594266632214),(354,11437499272096421175318),(355,4243215057748501389391),(357,63779392733266),(358,117660227149882),(359,7785472088),(360,7718273084),(361,7181303856),(362,355801964828901393),(363,26391433527334),(364,6912933944),(366,57179906629649),(368,6980042808),(371,48933368176684),(372,517964540790104090),(373,32438948806682),(374,7718404188),(378,91276150149420264703877134),(380,1414163272303001642),(382,463919145969901590),(384,927828394320977935),(385,58830449360938),(387,12215107634),(391,100057705865242),(394,1932160244524965910),(395,12322888959833724805134),(398,1010262439420710375717817466898),(399,6979977264),(401,12550791341),(403,2332729671694044334416522490560518),(407,1058449279075877039),(408,12685107368),(409,129207784276138),(410,981902374229180438),(411,481917599413035039),(412,70730241089747271422132338),(415,517963988953686071),(416,1504253408134668358),(418,7785373773),(419,7718395964),(420,47834259308566),(421,517946396499173398),(423,222656742391880),(424,10551893420373029634070),(429,26297235985448724523532298),(430,13208332681419567013961),(432,10551893411576601034759),(436,517973337956999210),(441,1040455773166231687),(444,127008760782983),(446,517963990832963606),(448,940945655312424625848357388345),(449,128657491869738),(451,32438948700186),(456,15638077608),(458,206715971502135),(459,8671005642625087955083),(460,1058472919716937842),(462,27506272503543844001349638),(466,32039633624114613744893962),(468,8523382166934332252302),(469,71032730763038616022532234),(470,127008760848519),(472,481918149437308975),(477,71032730812578761746538634),(478,579422134970316159343226077299),(483,12618554848791562485782),(487,120410617782426),(491,127008761045127),(492,6899902034917157068915),(493,11142315338119512449038),(496,32989308600346),(499,968370137890807943),(501,517946946456313882),(504,355810211233259542),(520,27506272503542194532073478),(528,118211795902578),(529,120410819158130),(530,120410953375858),(532,118211661160562),(533,120410684416114),(534,8338910223695174844530),(536,981901281160478835),(537,119857237352508),(546,708167596529302768272017711126),(551,12617969311018801094687),(555,71031291804385585078034547),(558,932341341542989970),(559,581900130816564151434351984796),(561,977399330801049742),(572,579425459663898571157869510815),(574,15975362285431414972430),(577,1058472919313989746),(579,247715023680618510),(580,34758794277445106609111062),(584,517946396431958042),(586,1058448728514699406),(587,118208171532426),(594,1612351895698726950),(596,481917599077490714),(599,121510733349021),(602,8080637785666051260531),(603,12765628834750780792858),(604,8634058125027579117706),(606,10551929453568162258958),(613,129208120270962),(615,15436898419),(616,15705333875),(618,111829918476942290041921591),(626,8560329705973257412745),(633,98416425255046),(639,8670987648569691291822),(640,12765664862997775466522),(649,1058472916428152946),(656,103367400792108542871592982),(667,124258908258418),(671,134155586650226),(672,134154512908402),(674,12322888959833657303057),(677,4243233054552609906714),(679,120409074057373),(681,1058472920119418994),(682,124256894992498),(685,102815746990234),(686,846853145309220564801958363154),(687,1040445325121503367),(689,8633923006042299809964),(692,8634062628076712738963),(696,164378196393990),(698,216055242899462),(699,213308745809960),(700,222652312666118),(701,224851335921670),(705,12322780866295170981919),(706,3514655),(707,3547451),(708,842266599142613106),(712,842271545871089778),(713,986406529451376754),(717,932347937941610635),(718,3547423),(719,986402131404865678),(720,54),(721,1017933926604423282),(725,1040427732599824519),(726,3187015),(728,113810125013137),(729,11142297321521979711530),(730,1058472920253874290),(732,1058470169796796570),(733,3547439),(735,932341891634348167),(736,932341891634372743),(740,3547447),(742,119859250954354),(743,981884780364947479),(747,10551929453568162258970),(748,11585037195888474431514),(751,3514715),(754,13872987458213014601758),(756,8670987648570161225843),(760,3481935),(761,3514703),(764,120409073991837),(765,113260301246479),(766,3449175),(768,3514711),(770,71031291772857637833588850),(771,8523377665534265466995),(772,102816485163122),(773,932341340871843994),(774,102816485294194),(775,986376289995956359),(776,1058472918575865970),(779,71032915262005098922950770),(781,3449191),(783,1058466322848080019),(784,1058473471284396146),(786,990912325082046578),(787,842274846889312426),(788,69823472938063306794721394),(793,6899902032168378056819),(794,10604478497),(795,986406526632845457),(797,986406527370879090),(798,70730204160225930347012234),(799,203417369329714),(800,3449203),(801,87421577379898),(802,986407080079573106),(807,8633913992245169840270),(808,8670956114024571551858),(810,8633918497494601515146),(812,113257550340174),(813,6936818044912748806259),(814,1058472920119394418),(816,981904029939548275),(819,67133519155187911042231414372339908647),(837,968361891486474387),(850,8486430115490425069607),(865,128656685768782),(876,11678122033),(881,2548015),(883,1884265),(884,1044962121573064870),(886,102260688543771),(889,8486484160886587252763),(899,3481959),(901,1040449725315760270),(905,127008761249990),(908,1053939631262097546),(910,932353985255563403),(912,8523413684433464967302),(913,8486466158039661658246),(914,1058448728514674830),(920,87971601735822),(921,932355637073027214),(924,65893947393870761792094364),(928,1044962120431952007),(936,8634062628074900676755),(938,3449143),(943,206715971493944),(945,3481903),(946,986391685037899935),(949,17833685210871661313736710),(950,113810124955694),(952,1612398074918617126),(957,932341891634380959),(958,213310893555784),(961,103366643826827),(963,842267148361449518),(964,102815008776326),(966,1062978718233223343),(967,932341340804694166),(969,11437499272096421175334),(971,986399381686542483),(973,986376289995858059),(979,196819494158374),(980,69823804979453883109982342),(984,119857236664347),(989,977394931881607310),(990,14631010397),(993,846779545021571226),(996,1040445877024571527),(1000,1657403834890846255),(1005,8486484158686758821927),(1007,792729753027223687),(1008,968387732895285383),(1012,720663361889640587),(1013,1918659564040838266886),(1018,11585037196439035723823),(1021,15638143144),(1023,990912328639144095),(1024,13355929156955920621615),(1028,13208332681418425950255),(1029,1058466322915647630),(1030,932333094467453063),(1031,1753177),(1034,129207784136843),(1036,1058466322848465038),(1038,113804889907215),(1042,96216797241383),(1046,115459191160925),(1051,96218677321870),(1054,3416427),(1057,1058466322848104590),(1059,96218408665137),(1060,1058466323049865370),(1063,208914390679612),(1064,224308023345251),(1073,129207784317098),(1074,4746653365566915461945481910894726),(1086,842274297200484497),(1089,102816283861146),(1095,71032767710572707816292511),(1100,1040449725517127830),(1101,1040455772629491847),(1106,127008760987814),(1123,11437373169657520209951),(1126,1612380482799722594),(1131,127005338452137),(1133,8080516174183870578843),(1142,129207784677578),(1143,1040428282691272873),(1148,30830486416546749686562822),(1149,113643307179340436815118376),(1151,208914927673436),(1162,127008761258150),(1163,1040450275608019079),(1168,1845914700889494800027447644577810),(1170,129205167038618),(1171,202317119479885),(1188,932333094467485841),(1196,127006881923177),(1203,8671010166567827783815),(1217,116009685147786),(1219,1058448728716075162),(1222,96218408689806),(1225,968387729405624455),(1229,1842004685268148230),(1231,102816485294234),(1238,8486322025257252274310),(1240,124807925784691),(1246,103366643761299),(1250,968388282986668167),(1251,127008761233447),(1257,129207784399023),(1260,224853953536044),(1263,101166882226237),(1265,1058466873409659027),(1271,12550660253),(1272,1751932692720738310),(1277,206724628537400),(1278,1396146124410445865),(1279,1917037),(1283,3911169165217732329512),(1284,1823983689688825871),(1289,86441553765684210439553055),(1299,102814874558598),(1302,111829881506892948957519927),(1309,7600896314764337471503),(1323,1819482840048721960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546911 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x60432187e90011 0x17208fc0f305e2 0x522053c26b014e 0x19dc0c5811f0c6e) (w 0xfe01f86870326 0x4860f881f70fd5 0xd2a0a4c1fb0d0d 0x13a07ec28901fa)) (q (w 0xa4c238864913f6 0x13e10186cf05b2 0x13a0a8c325065d 0x1f7c00482e50696) (w 0x9ac0a886b7014e 0x51c029404f80ba 0x7442108429084a 0x694194834d056a))) (q (q (w 0x9ac0a880a7031a 0x1adc027812300ba 0x17413580cf02a2 0x62c09e86350d2e) (w 0x13e01f80170d56 0x1724029c0490495 0x1adc07e81e70126 0x122049c6ab05ca)) (q (w 0x7c1c8850b09ce 0x27143f083710496 0x15c2fd85c91326 0x414513848703ce) (w 0x33c049830b0612 0x13c350803f0d2e 0xca400b86ab05ca 0x7e0c681a50556)))) (q (q (q (w 0x1b442b183370d6d 0xca41a682ab003e 0x1aac0c5818d034a 0x1a5c02786a1002e) (w 0x132c029401f807e 0x9cc2b186b680a7 0x1a8400b8307066e 0x67c19e86d10d2e)) (q (w 0x1b4419b86968127 0x1aac049887d0d6e 0x13c350803f002e 0x14c2aa4093803e) (w 0xb94139827d0b92 0x33c00b830703ce 0x5640f340538d2e 0x14c35040a78092))) (q (q (w 0x5c355803f009e 0x7c43e86b70342 0x12412640538126 0x5c1a5862101fb) (w 0x12437485fa8247 0x1724139824b029e 0x48c35b81e7060e 0x14c16d81eb03ba)) (q (w 0x1a5c067801f0126 0x1a8401f80170d56 0xabc3c1401f809e 0x136194804d02ba) (w 0x289c026817f0011 0x136136826f034a 0x13a43fd860709f1 0x92c0d3804906ea))))) (q (q (q (q (w 0x153a029c1e70b92 0x33c00b805302be 0x92a029c2e50d2e 0x1b3c02485b30dc6) (w 0x18340f7821703ea 0xb94026800300a6 0x1a5c0678259002e 0x9b413786a1034a)) (q (w 0x1a8400b80fc8007 0x14e19b86d0809b 0x1adc1a5804d03ea 0x33c17286970d42) (w 0x13c00f80030d2e 0x62c00b86ab007e 0x3f602986b68127 0x154c02284670905))) (q (q (w 0x16c1a5804d01fa 0xc35b80930392 0x9b434b81a5019e 0x1aac0c5801f04de) (w 0x13c350803f002e 0xfc09e803f0c6a 0x122451d84868007 0xa2403d82c4803f)) (q (w 0x104063824a807f 0x281c29a40418362 0x49c004404d93fa 0x79a027c0e30256) (w 0x16e36886b708fa 0x1ee236866108dd 0x83a049c1050921 0x118c23740e3832a)))) (q (q (q (w 0x17ac1d340fd88da 0x16b41b341238002 0x1bc4cd41278efa 0x45608a82c28257) (w 0x9020a3c27d04bd 0x1a820a7c1d503a6 0x80435041518646 0x57611686a082b3)) (q (w 0x9220bfc4950d41 0x1a820c6c17b062a 0x21441ae4193837e 0x1a820cac39d0af6) (w 0x3a435e41a18c22 0x98c0e640e986fa 0x1bb436441bf802e 0x1ac08b84868393))) (q (q (w 0xb8c0da85a70aea 0x172413e82c504be 0x3840a341b583ce 0x13242bd8614828f) (w 0x74619b86cc839b 0x31c07080450d8d 0x11c404282cc808b 0x44239812683ab)) (q (w 0xd241be817906fe 0xf140f3859d06a2 0x10540bd85df0466 0x11c1d5412785d2) (w 0x1ccc3894047880e 0x77624381e300ae 0x3520f5c57103fd 0x132c2d184230a26)))))) (q (q (q (q (q (w 0xdac20483f283ef 0x8064e3814683f7 0x1b1a101c0dd02ed 0x4ac161421583e6) (w 0x3642bd412b84ee 0x97a095c12b01ba 0x39c24c421785ee 0xbb42b3849f05e6)) (q (w 0x852073c1050a92 0x48a10ac0c701c2 0xc5c14383c3006e 0x148406f80a2806f) (w 0x1614163835f01b6 0x5ec2ef86010be6 0x48e23a84108147 0x5b4037806b05fa))) (q (q (w 0xc363823301fe 0xd2423a892081ff 0x128407f84810412 0x161430080db0946) (w 0x1b1c1af817b0bbe 0xd0407f42098006 0x1b1c1af84b7073e 0x3c3d340ff8006)) (q (w 0x11d422881790822 0x65418b422188a6 0xbf41d0816d01be 0x5ec2ef85f301fe) (w 0x1b1c20b82950c36 0x249c1d082210006 0xa4c31780030d8e 0xa5430d84ef0b0a)))) (q (q (q (w 0x5ec2ef821b03d2 0x2cc2bd831c81bf 0x5e41b0822f00d6 0x1572035c6010b0a) (w 0xdc2fb85ef0bfa 0x5a40b581131336 0xde00186c706be 0x1b22037c06f0405)) (q (w 0x1a82015c6b70056 0x59c0e380b380ba 0x1afc0bd8585008a 0x5c35586b70056) (w 0x44c00781b4808b 0xb0c222825f02ca 0x5ec2c2816704ee 0x3e13e82950eaa))) (q (q (w 0x1a840ff84fb00b9 0x87c0bd85851426 0xc400085a907d6 0x124406c80dd01f2) (w 0x3c2e786bf0236 0x1adc02284d3002e 0x9f418340018b42 0x3e0b380170d6e)) (q (w 0x4022c07500b9 0x1afc067800f0076 0x1adc4ff88008003 0x5c00086aa8077) (w 0x3e00785a08003 0x1b4426381f90605 0x266c421839b0c2a 0x15c03681050b3e))))) (q (q (q (q (w 0x1a840f684bd0bae 0x168400084d3008a 0x1d635b86c7001e 0x168407cc2e50491) (w 0x2264063808508e2 0x1d4000800f084a 0x69c4ac82e08003 0x1684067802a801f)) (q (w 0x203c0f140018002 0x4355800309d6 0x51c0d3802b802e 0x1b1c14a875509a2) (w 0x5c00086ab0006 0x105436440758d6e 0x3fe07083590692 0x59635a81d506f9))) (q (q (w 0xaa442481210125 0x6bc0d4840f0832 0x19040a385390a6a 0x9f414a828b0eaa) (w 0xc36386b701c2 0x5c27f84c10d56 0x1d603a86a10002 0x1b1c14a87550401)) (q (w 0x5c00086ab0006 0x130451686c88127 0x1b1c14a86410126 0x5c00086ab0006) (w 0x1aac07080ff02ca 0x400186c7002e 0x263203ac0750127 0x103c424804f0106)))) (q (q (q (w 0xac26084d10a72 0x19040a381a70506 0x59c13e82950eaa 0xc36380170d56) (w 0xae35b80750002 0xecc25781fb0279 0x1d626080a0809f 0x90a015c02b0125)) (q (w 0x24e0f385bb0242 0x96411d82230699 0x131415485348143 0x185405083db0126) (w 0x51c0d781a91336 0x19042dd858705b6 0xa2c0b581130eaa 0x9f400f829503ce))) (q (q (w 0x3840c584d302ce 0xc36380170d56 0x7e35b802b0002 0x89c13380751149) (w 0x161c16d8147034e 0x79c14587550c82 0x3840c5827d052a 0xc36380170d56)) (q (w 0x7c35080010d6e 0x15e430a8666803f 0xbe4089899b03e2 0x9f41f587f5006a) (w 0x79c2c382950c82 0x5ac17a402b835e 0x62c050802b0912 0xb6c0f385870b76))))))) (q (q (q (q (q (q (w 0x51c13e80e10516 0xc36382950eaa 0x22015c0170d56 0x126421183a900fa) (w 0x16a01ac0070c4a 0x1d6350816b0db2 0x123c03ec80f01f1 0x41401a84af03f6)) (q (w 0x1aac00186c701c2 0xd600f80170002 0x15c1d4842300f9 0x7c0708035090e) (w 0x435580030d8e 0x7e43684035802e 0x1141f086a10162 0x7c343810b0636))) (q (q (w 0x1d4031848680fb 0x59c35080b10072 0x11400186c701c2 0x4355807d006a) (w 0x74201ac01f002e 0x131c01d40398236 0x12a413d8a090c26 0x121c14b883d09a6)) (q (w 0x1b1c368803901c2 0x48a01cc6ab0006 0x1b2410d82330946 0x11c1cc839b03ba) (w 0x1b4265817b0bbe 0x1a84070848700d2 0x1140318676808b 0x1a8401c81c9090e)))) (q (q (q (w 0x1b1c00b86ab01c2 0xd400f80010006 0x14fa01cc05d006b 0x444147834d0572) (w 0x95413281bb034a 0x4f4265808304d6 0x132c04f889b0012 0x62c0b380350072)) (q (w 0x121a01ac01f0002 0x14c35040398bf6 0x91a022c0170d56 0x24540d3825f05ee) (w 0x5ac0ad83af06ae 0xa543aa80e1020a 0xc36381e70b76 0x1a8407081670072))) (q (q (w 0x11e00186c70996 0x14e207880f089d 0x40fb80470d55 0x5c00f8045006a) (w 0x59c0e48038808f 0x1b1c00b86ab01c2 0x1a8401a80010006 0x69c1134039808e)) (q (w 0x1d54145825f05b6 0x11e0f38587052a 0xe2031c2db13bd 0x14c32e407580ba) (w 0x18043aa825f04e6 0x185c0d3817b052a 0xe403a84cb07ae 0x1b1c00b86ab01c2))))) (q (q (q (q (w 0xd400f80010006 0x6c40a340018d6e 0xc36386ab0056 0x96c3b5401f802e) (w 0x174022402b84ba 0x12444128146806b 0x121c02b82950eaa 0x4367403981c2)) (q (w 0x9dc00887a6808b 0xa5430d80dd0366 0xb6c0d687928023 0xc641a689f10aee) (w 0x9ac0cd806f0626 0x19435f80b505f2 0xccc1cd83b303de 0x42c343810502b6))) (q (q (w 0x133c00b86ab04fa 0x5ec2f98585037e 0x79c2c382950eaa 0x31c28580c880a7) (w 0x59c06081f30b26 0x210c35f406f802e 0x38425e807300ae 0x13640d3806f0d8e)) (q (w 0x444cd86150992 0x161430d80530dce 0x1aac0e4817b052a 0xd427d8001002e) (w 0x46022811b020a 0x364018821f03d5 0x3600683eb0922 0x109426080cd08dd)))) (q (q (q (w 0x1b1c0ba800d0182 0x3842c2861b018e 0x1b3c0bd82950586 0x13ec00080170d56) (w 0xc600880350472 0x16140ba800d0d55 0x13ec00b817b0586 0x360088239006a)) (q (w 0x18544c684c91199 0x5f416a812b0cee 0x5d402b82950c36 0x5c355817b0b0a) (w 0x1e9c16082ea808b 0x3f44d6835903de 0x1b1c02286bf01a6 0x1b3c36486e701c2))) (q (q (w 0x31c0ba80570d56 0xa5416185850c36 0x5c018800d02f6 0x4401a84fb0002) (w 0xfc4352825e801b 0xbdc01585b28023 0x210c00886c10063 0x9dc1f8805700da)) (q (w 0x1d540828117042a 0x460f385bb052a 0x11608d80170b9d 0x9dc12f806d0061) (w 0x45c37987db008a 0xa543aa80170236 0xc600081e70b76 0x1a8413e80cf014d)))))) (q (q (q (q (q (w 0x1160068001002e 0x400b80110061 0xd400b8045061e 0x5c355800d0d42) (w 0x2124047807e801b 0x6f2008c0071086 0x192018c1b1042e 0x9ac2f4815b0736)) (q (w 0x1a8401c8047020a 0x62c267827d003e 0x17cc35586c701c2 0xc14a875502f6) (w 0xd7c0e04045802e 0xde00186c7006e 0x41401b80110d7d 0x11a008c47f09f6))) (q (q (w 0x1514035867704d6 0x5ec2f980e106be 0x8c423852a806f 0x202c40c872307fa) (w 0x15c01b86bf0766 0x62c3738011090e 0x11fc35586c701c2 0x186c149862f0d9e)) (q (w 0x4600b8003052a 0x1b1c070816b0061 0x1dc440c40318006 0x1b403485fb039a) (w 0x9ec018848700ae 0x4435080a70092 0xa543aa861b008a 0xd427d81670d9e)))) (q (q (q (w 0xc36380e10002 0x4600b800d0d56 0x7c35081c90071 0x1d5400886ab0d8e) (w 0x5c0068003052a 0xf84031824a803f 0x94c12a81ef034e 0x14aa018c2950eaa)) (q (w 0x9ac3738677013a 0x1aac0c5803104b2 0x15c00b82930c5e 0x7c40eb876a806f) (w 0x9ec12582d7039a 0x12403680690056 0x186c01b86a1014e 0xa5400f84870eaa))) (q (q (w 0x13ec00886cf0392 0x1b1c0708001006a 0x5c00686ab0006 0x92c15080ae8003) (w 0xbc0d8806d04be 0x600086b6801b 0x17240b9800d02ed 0x252434b400d8b3a)) (q (w 0x1a5a008c001020a 0x84004401f8002 0x16c4040861f1032 0x12a015c007003e) (w 0xb1418981ef05b6 0xbe26783eb0922 0x1b1a018c26b0061 0x1c740a280e300c2))))) (q (q (q (q (w 0x202436740358172 0xc4350803506b2 0x1adc01782bb0982 0x186c0f385c9002e) (w 0x2040158011052a 0x16c405c800b018e 0x1b1a017c01f1292 0x14e409081610832)) (q (w 0x218c02884c10012 0x74c1a681af04da 0x97c0f782db054e 0x124416286a10626) (w 0x1adc01883eb04fa 0x2c05c802f01aa 0x16c40408949018e 0x172400b802b003e))) (q (q (w 0x4414a864103ce 0xaec260803a8057 0x1adc01886a10a96 0x204063800b0e62) (w 0xac36886970b62 0x20f400080170022 0x187c0c1400b852e 0x31432740118262)) (q (w 0xae3058091057a 0x24406808d03f9 0x141a008c0070022 0x7e41ed8529103a) (w 0x1b4401586a10db2 0x1a5c35b801113fe 0x79c2dd8001000e 0xa5c41e82930c5e)))) (q (q (q (w 0x64363400b8016 0x1a5c2a4814909aa 0x1b3a008c6b70002 0xb64170835912b2) (w 0x50c1728229034e 0x1a1c00c86c7101e 0x1adc36480110356 0x1724320800b0d2e)) (q (w 0x5ec0f382950c02 0x2e00b86ab0002 0x4615283e70011 0x192437385490729) (w 0x4d408340198526 0xbe40a81068057 0x5c1cb82b10011 0xd614686c68063))) (q (q (w 0xd415283730011 0x152429a84c10056 0x1adc13e82950c82 0xae00c80010d2e) (w 0x131430a89d9007d 0x14d418c840f0d8e 0x152419f863f0066 0x79c2e4827d09a6)) (q (w 0x1adc36482950c82 0x66015801909f6 0x152c1c189ff01cd 0x1adc02e86a103f2) (w 0xa4c14a86570c82 0x6600c86d10016 0xae363835f0451 0x96436c80a50021)))))))) (q (q (q (q (q (q (q (w 0xac31b8213063e 0x1a82008c6bf0d9e 0x1a2c33b803105ba 0x4401585cd041e) (w 0x180436786bf0dce 0x7c00c800b02f6 0xeb41bc81868023 0x13cc4c1865c8057)) (q (w 0x8ac28986170306 0x132c017802b0012 0x7c00c800b0022 0x161c08285d88023) (w 0x1e40f38687030a 0x1d443cd80090c1e 0x7e433b83830d6e 0x17435f86a101de))) (q (q (w 0x2c00086970d6e 0x5c35580110da2 0x11c404286ce8017 0x18fc207882c8023) (w 0x19041c38105029a 0x1adc343827d052a 0x66005801f032e 0x1b241cb84970c89)) (q (w 0x203c02081ab0d42 0xb642e4861b08e2 0x5c36781e7052a 0xb940cb86870d6e) (w 0x8c200fc0010d2e 0x1b1c407840f01ae 0x1b240fb81710b6a 0x132c0bd81ab0c02)))) (q (q (q (w 0x1a1c35b8017003e 0x2c0008697032e 0x8943f540198032 0x1640d4827504f6) (w 0xb5c1d8809b00be 0x7e4149805b05a6 0x1a1c4ff831b0d6e 0x65c35086d90cee)) (q (w 0x1a5c35b805d0332 0x2c00080190da2 0x2e008880e8003 0x1a82008c26b0d41) (w 0x23c3504019841a 0xae0e286a0803f 0x1a82017c1b90d41 0x22c35040318e82))) (q (q (w 0xde11c8096806b 0x1a8201cc2510d41 0x82c350403b84ae 0x11613386a0807f) (w 0x1a82023c2690d41 0x1e34350404b906e 0x14e31e86a080a3 0x1c8202cc3d90d41)) (q (w 0x8e43d4405b8472 0x17e47786a080bb 0x1a82031c3bb0d41 0x1e3c35040658e4a) (w 0x1be31386a080d7 0x1952039c8db0d41 0x8e406840758472 0x1f622f86a080f3))))) (q (q (q (q (w 0x1a8203fc9870d41 0x1dec35040818b72 0x22e11c85688107 0x6a047c2390e31) (w 0x157c350401b8472 0x24e11c81d88123 0x1a8204bc5c10d41 0x11e4350409b88ba)) (q (w 0x27e30286a0813b 0x1a82050c1030d41 0x26435040a593a6 0x29e2df86a08133) (w 0x1a82058c2610d41 0x16ac35040b5872e 0x3060f086a08173 0x1b62062c0f70d41))) (q (q (w 0x235c35040c98472 0x34600186c6819b 0x1682030c01700c1 0xd6400740018002) (w 0x100c0338236801f 0x474476802c80cf 0x13c4f1402d8766 0x34e1d984b4809f)) (q (w 0x21206ac42b0a6d 0x3c11440e38c52 0x79c2e482e50286 0x12e2007c17b0c02) (w 0x3ac4c940e790ca 0x1804074408d811a 0xbc400040e982f6 0x426780a481df)))) (q (q (q (w 0x1fc1dc865081ef 0xe4039802f013e 0x54430681a5008a 0xbe07b80010032) (w 0xe636789ff06d1 0x2ca03fc5f90001 0xe4368402f805e 0x3e6190800081ef)) (q (w 0x207ec2110001 0x164400040198032 0x40e09d800081ff 0x2083c1390001) (w 0x4dc000410b825a 0x44e09980008223 0x208bc3050001 0x4bc000411b8252))) (q (q (w 0x4861928000823b 0x2091c1250001 0xc3400041258612 0x4ae18580008253) (w 0x2096c3110001 0xfc000412f82b2 0x4c61038000807f 0x2099c7890001)) (q (w 0x24940004135911e 0x1460288000826f 0x209cc5890001 0xab4000413b937a) (w 0x51615980008287 0x202cc0590001 0x1f0c00041478eca 0x18e03180008293)))))) (q (q (q (q (q (w 0x2032c0650001 0x604000414d82ba 0x56e39c800082b3 0x20aec3310001) (w 0x1bc00041618f2e 0x1ce039800080df 0x2057c0ef015d 0x1d4000416593de)) (q (w 0x59e32d800080eb 0x203ec07d0001 0x20400041698ffe 0x5ae2ad80008103) (w 0x20b6c8830001 0x22c000417182fe 0x5460a880008117 0x20b9c4570001))) (q (q (w 0x2fc00041778c66 0x5e63048000817f 0x20bec60d0001 0x284000409f813e) (w 0x29605280008143 0x204cc0990001 0x2c4000417f8a9e 0x6064cf80008163)) (q (w 0x20c3c7870001 0x30400040b7816e 0x31606280008183 0x20cac59b0001) (w 0x64c00041978342 0x10e02180008327 0x32000c11f0001 0x12c0d2400d81de)))) (q (q (q (w 0x3fc06a404b829a 0x6940228097030e 0xfe01f812f02f2 0x12e2022c1050321) (w 0x8e00f80a70046 0x25e26780a50165 0x604004801f0095 0x64059401f8272)) (q (w 0x25c050801f0097 0x7bc00c8382812f 0x5ac3d88174814b 0x29e059819300ae) (w 0x155c23988fb0acd 0x231c0e182fd05be 0x9cc05380d101c2 0x294094812d0626))) (q (q (w 0x16742e486490cae 0x1b3c35f81e70526 0xbc04b86ab0d2e 0x29640a8062812f) (w 0x11604b80450d55 0x27fc07381570045 0x121c31780570132 0xc06880e10526)) (q (w 0x25c08280a1008a 0xbc36786970d56 0x15c0d38064808b 0x1674383817509b2) (w 0x29426081e7053a 0x1b9c36781050166 0x82405180de814f 0x11435f80a701a2))))) (q (q (q (q (w 0x41434b86cf0d92 0x18a017c02f012e 0x11626780a500b2 0x202017c017005d) (w 0xbc26780b30222 0x114431808280b3 0x73a00cc4cf0032 0x14c07380230042)) (q (w 0x16400c876d0142 0x862011c02f0182 0x1afc1af80a9082a 0x1aac36786c90da2) (w 0x8c14a85fd0c82 0x30402c80190d8e 0xd40c94019805e 0x7a011c0b5013e))) (q (q (w 0x8c2668007007e 0x7e01780190222 0x1b1c14a85fd0451 0xd7c355802f0182) (w 0x7c01fc6cf0d7e 0x7e01780c10d8e 0x47400480350131 0x6401780b50046)) (q (w 0x133408b842c8047 0x39c010806b000a 0x27402980c10eda 0x6400f80230142) (w 0x304363803f005e 0x19200cc017005e 0xd22009c013002a 0x1b24355841501c2)))) (q (q (q (w 0x5440d240158d8e 0x640668181003f 0x3340ae40218096 0x5d402b80248047) (w 0x5ec1618585018e 0x41c0818008804b 0x48c08d8008805f 0x26c4d883fa806b)) (q (w 0x1f409d80bf02b6 0x24401780350046 0x8e02580210032 0x8201fc1070011) (w 0x76c27c402f805e 0xac1028031008b 0x11dc0a040318162 0x1b1c07a868d0a92))) (q (q (w 0xac01d801d0062 0x41400c8073005e 0x5c2017c04b0042 0xc602f8047012a) (w 0x11e0a880f90349 0x8402580230062 0x11bc07640318032 0x10c434b82c3018e)) (q (w 0x1444d8852306aa 0x2fc0ad81a300ca 0xd401881670276 0xbc052804b020a) (w 0xca011c0210046 0x9cc01286950a92 0x32c3638121024a 0x4fc009803b003a))))))) (q (q (q (q (q (q (w 0x6401780230056 0x2cc0258021020a 0xd34008813c8027 0x3340a8806f008e) (w 0x4c025818b0032 0x3340be801e8023 0x5c02580110032 0x4bc05c80088023)) (q (w 0x4408e81130032 0x3140cb80b28027 0x4400c80210026 0x4e18984328023) (w 0x133c016816d0256 0x1c21940198536 0x4ac189812100ea 0x66008829b0032))) (q (q (w 0x133c01481210025 0x4c0af812a8027 0x4e0f7801901ee 0x1b3c35585fb0379) (w 0x4e00981ef0022 0x4e009815f0259 0x295a00cc23f04bd 0x6f416b814f1412)) (q (w 0x3640d8829d0ec6 0x1d540d8824f04be 0xf2c1a7401d852a 0xbb430984f5086e) (w 0x147426285290a4e 0x18fc026853504b6 0x1d54149862f0a92 0x7400fc2950c82)))) (q (q (q (w 0x7bc1398697053e 0x4c07c81810256 0xb9a00ec4fb0022 0x10d41c0851b0a3a) (w 0x13bc31f875f059e 0x3e409582730a92 0xa4c32b86490c5e 0x7435682950c82)) (q (w 0x7bc0c0401d8026 0x4e009801d01ee 0x7614e87630485 0x414010c0cf0585) (w 0xb942f240238026 0x8e01186aa804b 0x1a3414986490049 0x175c0b140238046))) (q (q (w 0x960f3859d0586 0x22014c0f10d8d 0x11ac213814501fa 0xafc00f402b922e) (w 0x7e238828905be 0x31c0ba81050056 0x134c0f382770b3a 0x8c014801109f6)) (q (w 0x100419386c88053 0x5ec2f9823d0b06 0x72c139816c8057 0x103c01586bd0c7e) (w 0x177c236846b06b2 0x7c14a864102f6 0x37406c80c709f6 0x16740ba810504ee))))) (q (q (q (q (w 0x9dc07086c703ce 0x8c00884d30052 0x17ec008401f8d2e 0x33c13b401f803e) (w 0x1a0c0cd80b68053 0x44180810502a6 0x159c0108313093e 0xbb414986570cb2)) (q (w 0x7c01480710d86 0xb2a00fc6970022 0x2264260840f0a92 0x31c07086c7015a) (w 0x5ac3d8402184ee 0x210c056870b0a16 0x23e2014c025020a 0x54364837f022a))) (q (q (w 0x210c014802b866a 0x134c012810502de 0x1b4034805707ba 0x8c008801f0042) (w 0x9cc00c85068053 0x1c2cf80750736 0x79c2e480570022 0x145c0158297107a)) (q (w 0x1b403483dd09a6 0x940b786d1020a 0xa426880ad00ae 0x44011801f0042) (w 0x6600b86ab0d2e 0x7e003803f1085 0x245428581610969 0x2dc12f84af034e)))) (q (q (q (w 0x5fc03f812104e6 0x1aac001818b0216 0x1afc0a583508043 0x38401080238d0e) (w 0x17240bd85850d56 0x344149865703ce 0xd6a010c0110032 0x36c08c8473068a)) (q (w 0x1b241e38549024e 0x1aac07080150d7e 0x5ec2ef86010b0a 0x84012c00301a2) (w 0x8600884d30032 0x1fc1de813100f1 0xc011808b0216 0x5ec2c286ab01c2))) (q (q (w 0x34401082930cae 0x92010c0110032 0x4400c802109a6 0x161432b80228043) (w 0x344070817b0526 0x4c00886ab0216 0x3a2011c0190042 0x1aac070802308ee)) (q (w 0x5c010801901a2 0x7e4b3801e8043 0x1b441a3815511fd 0x52c2438057003e) (w 0x38434382930cae 0x6406880170d56 0x13c069401f8042 0x8e08580190006)))))) (q (q (q (q (q (w 0xd3400d83910f91 0x245402d84e1033e 0x8c2688079011e 0x48405b84af06d6) (w 0x7c085817f00fe 0x64001818b0022 0x1e0108017000e 0x1b4402484a50d9d)) (q (w 0xb414a861b002e 0x840088007099e 0x1a1c08682e8800f 0x6e06886c90f7a) (w 0x69c1a6804509d1 0x6dc145825f05b6 0x62c0b680b704e6 0x172409080170d56))) (q (q (w 0x1404364401f83ce 0x121c02b83fb0736 0x5ec2ef801f020a 0x34400b86ab01c2) (w 0x5c010801506b2 0x6400380030036 0x1b9c02480768037 0x10ec25183a50d9e)) (q (w 0xdf410e850106fe 0x5ec2ef80150d92 0x38424380690006 0x41406880170d56) (w 0x1c00d80170026 0x841ee80190022 0xdd403d40078d2e 0xdc27981888027)))) (q (q (q (w 0x3940c440158022 0x5cc00880370012 0x5cc0044019800e 0x203c013401b800e) (w 0x4740888012803f 0x6640ac401381d6 0x5c00d80070032 0x79427280aa8033)) (q (w 0x9bc1a983770816 0x4d40d280550966 0x2ec07c83cf02d2 0x6640c18149017a) (w 0xb42010c165026e 0x4ac07d8313105a 0x5cc0108015006e 0x6c00c801f02ca))) (q (q (w 0x560088007002e 0x5436380610021 0x18bc3e840158032 0x66400cc2130526) (w 0x514004803d030a 0x4400a86d1000e 0x60cc80008043 0x5436880110032)) (q (w 0x24c35f4019800e 0x8e0f385bb0092 0x64010808b003d 0x5600b8011002a) (w 0x7bc0ce80c90039 0x3ac0c4805702ee 0x1c00a8011000a 0x2243554005802e))))) (q (q (q (q (w 0x5600b86c7101e 0x1c0998005800a 0x860cc80f28033 0x1400980230021) (w 0x1c00c8021002e 0x440028111003e 0x4aa002c017000e 0x4e44c83430186)) (q (w 0x7435581bd04e1 0x4c267814303de 0x5640c485b100ae 0x5c008801b01ca) (w 0x4e00380050212 0x1b440bb81ef0071 0x44268805d002e 0x140848013002e))) (q (q (w 0x3241224019800e 0x15c0f385bb0092 0x43c00c80e50312 0x42400984d100ba) (w 0x1400b80070022 0x23409980068027 0x540038013000a 0x51c31d8338800b)) (q (w 0x40411a40078222 0x1afc0ef80108027 0x5634b80170d56 0x1a405785510281) (w 0x9dc161830700da 0x2c0088017019e 0x1a5c002801509a6 0x32005c0170d56)))) (q (q (q (w 0x440f386cf019e 0x1a4a006c00b000a 0xb943aa861b0082 0x3434c82950026) (w 0x5c355800b0022 0x8ac0fa80088017 0x102004c0050086 0x24006c6cf05ca)) (q (w 0x4414a87550c36 0x3c36340098016 0x1b3a00ac009101e 0x1b1c00a80138026) (w 0x213a004c0110012 0x1c2128313105a 0x19da003c6d10222 0x1b2435f800100ce))) (q (q (w 0x195c0058165000e 0x1b4414e85f10526 0x1eea000c0050022 0x63c0ca80870332) (w 0x10f423784470a82 0x4042836f01c6 0x1d5400680050016 0x4400482950c36)) (q (w 0x35c172818c8003 0x440786c7000a 0x3a000c0170d56 0x1aac0688003101e) (w 0x4400980170002 0x5c00086ab01a2 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h48 h55 h59 h61 h76 h95 h96 h97 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2546911 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1051,(R u56 Z2017 56),Z3722⟩,⟨Z335,(R Z1259 u17 17),Z2281,Z3945⟩,⟨(R u12 Z586 12),Z1478,Z2710,(R u12 Z586 12)⟩,⟨Z761,(R u34 Z1810 34),Z3333,Z761⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1087 18),Z2093,Z3792⟩,⟨Z378,(R u18 Z1290 18),(R u62 Z2335 62),(R (R Z4025 u48 48) u112 112)⟩,⟨Z647,(R u96 Z1527 96),(R (R (R Z2800 u114 114) u120 120) u126 126),Z647⟩,⟨(R u82 Z907 82),Z1867,Z3491,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1151 u55 55),(R u98 Z2151 98),Z3837⟩,⟨(R u65 Z450 65),Z1355,Z2488,Z4108⟩,⟨Z667,(R u128 (R u96 Z1647 96) 128),(R (R Z2961 u123 123) u125 125),Z667⟩,⟨Z960,Z1905,Z3572,Z960⟩⟩,⟨⟨Z307,(R u56 Z1201 56),(R Z2196 u59 59),Z3880⟩,⟨Z531,(R u12 Z1402 12),(R (R Z2641 u119 119) u123 123),Z531⟩,⟨Z721,Z1764,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z721⟩,⟨(R u82 Z1000 82),Z1969,Z3641,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1058,Z2044,Z3739⟩,⟨Z342,Z1265,(R Z2299 u61 61),Z3956⟩,⟨Z620,(R (R Z1495 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z620⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1827 98),Z3341,(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u82 Z1107 82),Z2106,Z3806⟩,⟨Z403,(R u18 Z1303 18),(R u62 Z2349 62),Z4040⟩,⟨Z652,(R u96 Z1538 96),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z652⟩,⟨Z922,Z1880,Z3521,Z922⟩⟩,⟨⟨Z249,Z1156,(R u98 Z2160 98),Z3858⟩,⟨(R u12 Z513 12),(R Z1367 u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4124 u48 48) u112 112)⟩,⟨Z671,(R u128 (R u96 Z1651 96) 128),(R u62 (R u60 Z2966 60) 62),Z671⟩,⟨(R Z964 u81 81),(R u34 Z1912 34),Z3579,(R Z964 u81 81)⟩⟩,⟨⟨Z314,Z1214,(R (R Z2217 u111 111) u123 123),Z3884⟩,⟨Z555,(R u60 (R u12 Z1414 12) 60),(R (R Z2645 u119 119) u123 123),Z555⟩,⟨Z725,Z1777,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z725⟩,⟨(R u82 Z1010 82),(R Z1979 u55 55),Z3661,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1069,Z2065,Z3765⟩,⟨Z346,Z1273,Z2309,Z3969⟩,⟨Z628,(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z628⟩,⟨(R u12 Z782 12),(R u98 Z1837 98),Z3436,(R u12 Z782 12)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1119 82),(R Z2115 u97 97),Z3827⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),(R (R Z2376 u112 112) u126 126),Z4053⟩,⟨Z657,(R u63 Z1568 63),Z2922,Z657⟩,⟨Z935,Z1887,Z3536,Z935⟩⟩,⟨⟨Z287,(R (R Z1177 u95 95) u119 119),Z2172,Z3862⟩,⟨(R u12 Z519 12),Z1381,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4136 u48 48) u112 112)⟩,⟨Z678,(R u98 Z1735 98),(R u62 (R u60 Z2978 60) 62),Z678⟩,⟨Z970,(R u98 Z1937 98),Z3594,Z970⟩⟩,⟨⟨Z320,(R Z1231 u120 120),Z2223,Z3901⟩,⟨(R Z559 u76 76),Z1447,(R u56 Z2653 56),(R Z559 u76 76)⟩,⟨Z745,Z1790,Z3317,Z745⟩,⟨Z1025,Z1997,Z3684,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1074 u81 81),Z2080,Z3786⟩,⟨Z353,(R Z1282 u81 81),(R (R Z2325 u111 111) u125 125),Z3975⟩,⟨Z633,(R u62 Z1509 62),(R u56 Z2757 56),Z633⟩,⟨(R u96 Z811 96),(R u98 Z1841 98),Z3464,(R u96 Z811 96)⟩⟩,⟨⟨(R u65 Z225 65),Z1129,(R u34 Z2125 34),Z3831⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),(R u63 Z2398 63),Z4059⟩,⟨Z663,(R u63 Z1573 63),(R (R Z2938 u59 59) u61 61),Z663⟩,⟨Z949,Z1898,Z3542,Z949⟩⟩,⟨⟨Z303,Z1182,Z2188,Z3874⟩,⟨Z524,(R (R Z1393 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z524⟩,⟨Z694,Z1746,(R u60 Z3091 60),Z694⟩,⟨(R u18 Z986 18),(R u98 Z1949 98),Z3620,(R u18 Z986 18)⟩⟩,⟨⟨Z331,Z1242,(R u60 (R u12 Z2239 12) 60),Z3912⟩,⟨(R Z563 u76 76),(R Z1469 u61 61),(R (R (R Z2699 u114 114) u120 120) u124 124),(R Z563 u76 76)⟩,⟨Z750,(R Z1795 u97 97),Z3325,Z750⟩,⟨Z1038,(R (R Z2009 u111 111) u119 119),Z3716,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1052,(R u56 Z2021 56),Z3733⟩,⟨Z336,(R Z1260 u17 17),Z2283,Z3949⟩,⟨(R u12 Z588 12),Z1481,(R (R Z2721 u55 55) u61 61),(R u12 Z588 12)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1811 34),Z3335,(R (R Z773 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1095 18),Z2096,Z3801⟩,⟨Z399,(R u18 Z1293 18),(R u62 Z2337 62),Z4034⟩,⟨Z648,(R u96 Z1528 96),(R (R (R Z2805 u114 114) u120 120) u126 126),Z648⟩,⟨(R u82 Z910 82),(R Z1874 u33 33),Z3495,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1153 u55 55),(R u98 Z2152 98),Z3839⟩,⟨(R u65 Z452 65),(R Z1363 u59 59),Z2499,Z4109⟩,⟨Z668,(R u128 (R u96 Z1648 96) 128),(R Z2962 u123 123),Z668⟩,⟨Z961,(R u34 Z1906 34),Z3574,Z961⟩⟩,⟨⟨Z308,(R u96 Z1210 96),Z2198,Z3881⟩,⟨Z550,(R u60 Z1403 60),(R (R Z2642 u119 119) u123 123),Z550⟩,⟨Z722,Z1766,(R u62 Z3195 62),Z722⟩,⟨(R u82 Z1007 82),Z1971,Z3642,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨Z88,Z1063,(R (R Z2058 u112 112) u120 120),Z3745⟩,⟨Z343,Z1267,(R Z2300 u61 61),Z3963⟩,⟨Z621,(R (R Z1496 u95 95) u125 125),Z2745,Z621⟩,⟨Z777,(R u98 Z1828 98),Z3378,Z777⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R u82 Z1109 82),Z2109,Z3808⟩,⟨Z405,(R u82 Z1316 82),(R Z2351 u48 48),(R (R Z4041 u48 48) u112 112)⟩,⟨Z653,(R u96 Z1540 96),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z653⟩,⟨Z924,Z1881,Z3524,Z924⟩⟩,⟨⟨(R Z269 u2 2),Z1158,(R u98 Z2161 98),Z3859⟩,⟨(R u12 Z516 12),Z1369,Z2525,Z4127⟩,⟨Z674,(R u128 (R u96 Z1652 96) 128),(R u60 Z2969 60),Z674⟩,⟨(R Z966 u81 81),(R u34 Z1916 34),Z3589,(R Z966 u81 81)⟩⟩,⟨⟨Z315,(R u96 Z1216 96),(R (R Z2219 u111 111) u123 123),Z3885⟩,⟨Z556,(R u96 Z1421 96),(R (R Z2646 u119 119) u123 123),Z556⟩,⟨Z726,Z1778,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z726⟩,⟨(R u82 Z1011 82),(R Z1982 u55 55),Z3665,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1070 u81 81),Z2067,Z3773⟩,⟨Z347,Z1274,Z2320,Z3970⟩,⟨Z630,Z1500,(R (R Z2752 u119 119) u125 125),Z630⟩,⟨(R u12 Z788 12),(R u98 Z1838 98),Z3439,(R u12 Z788 12)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1120 82),Z2117,Z3828⟩,⟨(R u1 Z426 1),(R u82 Z1325 82),(R (R Z2381 u112 112) u126 126),Z4054⟩,⟨Z658,(R u63 Z1569 63),(R (R Z2933 u59 59) u61 61),Z658⟩,⟨Z937,Z1892,Z3538,Z937⟩⟩,⟨⟨Z288,(R (R Z1179 u95 95) u119 119),Z2174,Z3866⟩,⟨(R u12 Z520 12),(R (R Z1389 u95 95) u123 123),Z2594,(R (R Z4138 u48 48) u112 112)⟩,⟨Z681,(R u98 Z1736 98),Z3001,Z681⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z3595,(R u18 Z972 18)⟩⟩,⟨⟨Z328,Z1235,(R u60 Z2226 60),Z3902⟩,⟨(R Z560 u76 76),Z1453,(R u60 Z2656 60),(R Z560 u76 76)⟩,⟨Z747,Z1791,Z3318,Z747⟩,⟨Z1027,(R (R Z2005 u111 111) u119 119),Z3686,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1075 u81 81),(R Z2086 u33 33),Z3787⟩,⟨Z357,(R Z1285 u81 81),(R (R Z2326 u111 111) u125 125),Z3976⟩,⟨Z634,(R u62 Z1510 62),(R u62 (R u56 Z2767 56) 62),Z634⟩,⟨(R u96 Z817 96),Z1852,Z3465,(R u96 Z817 96)⟩⟩,⟨⟨(R u65 Z231 65),Z1130,(R u34 Z2128 34),Z3832⟩,⟨(R u65 Z446 65),Z1337,(R u63 Z2399 63),Z4060⟩,⟨Z664,(R u96 Z1644 96),Z2958,Z664⟩,⟨Z950,(R Z1900 u97 97),Z3543,Z950⟩⟩,⟨⟨Z304,(R u56 Z1186 56),(R Z2191 u59 59),Z3875⟩,⟨Z525,Z1394,(R (R Z2619 u55 55) u59 59),Z525⟩,⟨Z713,Z1751,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z713⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),Z3632,(R u82 Z997 82)⟩⟩,⟨⟨Z332,Z1247,(R u60 (R u12 Z2243 12) 60),Z3913⟩,⟨(R u12 Z568 12),(R Z1470 u61 61),Z2700,(R u12 Z568 12)⟩,⟨Z751,(R Z1796 u97 97),Z3327,Z751⟩,⟨Z1039,(R (R Z2010 u111 111) u119 119),Z3718,Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1053,(R u56 Z2030 56),Z3735⟩,⟨Z340,Z1262,Z2285,Z3951⟩,⟨Z618,Z1490,(R (R Z2722 u55 55) u61 61),Z618⟩,⟨(R (R Z774 u95 95) u111 111),Z1824,Z3337,(R (R Z774 u95 95) u111 111)⟩⟩,⟨⟨Z139,Z1100,Z2102,Z3803⟩,⟨Z400,(R u18 Z1297 18),(R u62 Z2339 62),Z4038⟩,⟨Z650,(R u96 Z1529 96),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z650⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1875 u33 33),Z3496,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1154 u55 55),(R u98 Z2154 98),Z3841⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1364 u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4111⟩,⟨Z669,(R u96 Z1649 96),(R (R Z2964 u123 123) u125 125),Z669⟩,⟨Z962,(R u34 Z1910 34),Z3575,Z962⟩⟩,⟨⟨Z309,Z1211,Z2200,Z3882⟩,⟨Z551,(R u60 (R u12 Z1404 12) 60),(R Z2643 u119 119),Z551⟩,⟨Z723,(R Z1768 u33 33),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z723⟩,⟨(R u82 Z1008 82),Z1973,Z3651,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1064,(R (R Z2063 u112 112) u120 120),Z3756⟩,⟨Z344,Z1268,(R Z2302 u61 61),Z3964⟩,⟨Z622,(R (R Z1497 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z622⟩,⟨(R u12 Z778 12),(R u98 Z1829 98),Z3397,(R u12 Z778 12)⟩⟩,⟨⟨Z194,(R u82 Z1113 82),(R Z2112 u97 97),Z3809⟩,⟨Z406,(R u82 Z1319 82),Z2362,Z4044⟩,⟨Z654,(R Z1551 u126 126),Z2912,Z654⟩,⟨Z926,Z1882,Z3527,Z926⟩⟩,⟨⟨Z275,Z1161,Z2170,Z3860⟩,⟨(R u12 Z517 12),Z1370,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4128⟩,⟨Z675,(R u96 (R Z1653 u95 95) 96),(R u62 Z2971 62),Z675⟩,⟨(R Z967 u81 81),(R u98 Z1932 98),Z3591,(R Z967 u81 81)⟩⟩,⟨⟨Z317,(R u96 Z1222 96),(R (R Z2221 u111 111) u123 123),Z3886⟩,⟨Z557,(R u96 Z1425 96),Z2647,Z557⟩,⟨Z729,Z1780,(R u63 Z3246 63),Z729⟩,⟨(R u82 Z1012 82),(R Z1983 u55 55),Z3680,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1071 u81 81),Z2076,Z3774⟩,⟨Z348,Z1277,(R (R Z2323 u111 111) u125 125),Z3971⟩,⟨Z631,Z1506,Z2753,Z631⟩,⟨Z805,(R u98 Z1839 98),Z3456,Z805⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1121 82),(R u34 Z2119 34),Z3829⟩,⟨(R u65 Z434 65),(R u82 Z1328 82),(R u63 Z2394 63),Z4055⟩,⟨Z659,(R u63 Z1571 63),(R (R Z2934 u59 59) u61 61),Z659⟩,⟨(R Z940 u17 17),Z1893,Z3539,(R Z940 u17 17)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1180 u95 95) u119 119),Z2177,Z3868⟩,⟨(R u12 Z521 12),(R (R Z1390 u95 95) u123 123),Z2598,Z4153⟩,⟨Z687,(R u98 Z1739 98),(R (R (R Z3017 u114 114) u124 124) u126 126),Z687⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),Z3596,(R u18 Z981 18)⟩⟩,⟨⟨Z329,Z1236,(R u60 Z2231 60),Z3906⟩,⟨(R Z561 u76 76),Z1455,(R u60 (R u56 Z2664 56) 60),(R Z561 u76 76)⟩,⟨Z748,Z1792,Z3319,Z748⟩,⟨Z1032,(R Z2006 u111 111),Z3697,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1076,(R Z2089 u33 33),Z3789⟩,⟨Z362,(R Z1286 u81 81),(R (R Z2328 u111 111) u125 125),Z3978⟩,⟨Z645,(R u62 Z1519 62),(R u62 (R u56 Z2768 56) 62),Z645⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1854,Z3467,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z232 65),Z1132,(R u98 Z2145 98),Z3833⟩,⟨(R u65 Z447 65),Z1341,(R u63 Z2401 63),Z4104⟩,⟨Z665,(R u128 (R u96 Z1645 96) 128),(R (R Z2959 u123 123) u125 125),Z665⟩,⟨Z951,(R Z1901 u97 97),Z3553,Z951⟩⟩,⟨⟨Z305,(R u56 Z1189 56),(R Z2193 u59 59),Z3877⟩,⟨Z529,(R u12 Z1397 12),(R (R Z2620 u55 55) u59 59),Z529⟩,⟨Z718,Z1754,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z718⟩,⟨(R u82 Z998 82),Z1958,Z3635,(R u82 Z998 82)⟩⟩,⟨⟨Z333,Z1248,(R (R (R Z2275 u76 76) u112 112) u124 124),Z3940⟩,⟨(R u12 Z572 12),(R Z1471 u61 61),Z2706,(R u12 Z572 12)⟩,⟨Z752,Z1799,Z3328,Z752⟩,⟨(R Z1044 u17 17),Z2011,Z3719,(R Z1044 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1057,Z2041,Z3738⟩,⟨Z341,Z1264,(R Z2297 u61 61),(R (R Z3952 u48 48) u112 112)⟩,⟨Z619,(R Z1494 u95 95),(R (R Z2724 u55 55) u61 61),Z619⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1826 98),Z3339,(R (R Z775 u95 95) u111 111)⟩⟩,⟨⟨(R u12 Z146 12),(R u82 Z1103 82),Z2103,Z3805⟩,⟨Z401,(R u18 Z1299 18),(R u62 Z2348 62),Z4039⟩,⟨Z651,Z1532,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z651⟩,⟨Z917,(R Z1877 u33 33),Z3500,Z917⟩⟩,⟨⟨Z244,(R Z1155 u55 55),(R u98 Z2157 98),Z3854⟩,⟨Z512,(R Z1366 u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z4115 u48 48) u112 112)⟩,⟨Z670,(R u128 (R u96 Z1650 96) 128),Z2965,Z670⟩,⟨Z963,(R u34 Z1911 34),Z3577,Z963⟩⟩,⟨⟨Z310,(R u96 Z1213 96),Z2211,Z3883⟩,⟨Z554,(R u60 (R u12 Z1410 12) 60),(R Z2644 u123 123),Z554⟩,⟨Z724,(R Z1769 u33 33),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z724⟩,⟨(R u82 Z1009 82),Z1976,Z3658,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1065,Z2064,Z3763⟩,⟨Z345,Z1271,Z2307,Z3965⟩,⟨Z627,(R Z1498 u125 125),(R (R Z2748 u119 119) u125 125),Z627⟩,⟨Z779,(R u98 Z1836 98),Z3399,Z779⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1115 82),(R Z2114 u97 97),Z3826⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),Z2364,Z4045⟩,⟨Z656,(R u63 Z1566 63),Z2920,Z656⟩,⟨Z934,Z1886,Z3528,Z934⟩⟩,⟨⟨Z277,Z1167,Z2171,Z3861⟩,⟨(R u12 Z518 12),Z1375,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4135 u48 48) u112 112)⟩,⟨Z677,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u62 (R u60 Z2977 60) 62),Z677⟩,⟨(R Z969 u81 81),(R u98 Z1936 98),Z3593,(R Z969 u81 81)⟩⟩,⟨⟨Z318,(R u96 Z1225 96),(R (R Z2222 u111 111) u123 123),Z3897⟩,⟨Z558,(R (R Z1444 u76 76) u124 124),(R u60 (R u56 Z2652 56) 60),Z558⟩,⟨Z735,Z1789,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z735⟩,⟨Z1023,(R Z1984 u55 55),Z3683,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1072 u81 81),Z2077,Z3784⟩,⟨Z349,Z1280,(R Z2324 u111 111),(R (R Z3972 u48 48) u112 112)⟩,⟨Z632,(R u62 Z1507 62),(R u62 (R u56 Z2755 56) 62),Z632⟩,⟨(R u96 Z806 96),(R u98 Z1840 98),Z3462,(R u96 Z806 96)⟩⟩,⟨⟨(R u1 Z212 1),Z1126,(R u34 Z2122 34),Z3830⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),(R u63 Z2396 63),(R (R Z4056 u48 48) u112 112)⟩,⟨Z660,(R u63 Z1572 63),(R (R Z2935 u59 59) u61 61),Z660⟩,⟨Z948,Z1894,Z3540,Z948⟩⟩,⟨⟨Z300,(R (R Z1181 u95 95) u119 119),Z2183,Z3873⟩,⟨(R u12 Z522 12),(R (R Z1392 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),(R u12 Z522 12)⟩,⟨Z691,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u60 Z3087 60),Z691⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),Z3613,(R u18 Z985 18)⟩⟩,⟨⟨Z330,Z1239,(R u60 (R u12 Z2233 12) 60),(R (R Z3909 u48 48) u112 112)⟩,⟨(R Z562 u76 76),Z1464,(R u60 (R u56 Z2665 56) 60),(R Z562 u76 76)⟩,⟨Z749,(R Z1794 u97 97),Z3321,Z749⟩,⟨Z1037,(R (R Z2008 u111 111) u119 119),Z3706,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u18 Z1081 18),Z2091,Z3791⟩,⟨Z377,Z1288,Z2329,Z4017⟩,⟨Z646,(R u62 Z1520 62),Z2789,Z646⟩,⟨(R u82 Z906 82),Z1866,Z3488,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1141,(R u98 Z2148 98),Z3835⟩,⟨(R u65 Z449 65),Z1344,(R u63 Z2402 63),(R (R Z4105 u48 48) u112 112)⟩,⟨Z666,(R u96 Z1646 96),(R (R Z2960 u123 123) u125 125),Z666⟩,⟨Z952,(R Z1903 u97 97),Z3560,Z952⟩⟩,⟨⟨Z306,(R u56 Z1192 56),(R Z2195 u59 59),Z3879⟩,⟨Z530,(R u60 Z1398 60),Z2636,Z530⟩,⟨Z720,Z1763,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z720⟩,⟨(R u82 Z999 82),Z1962,Z3639,(R u82 Z999 82)⟩⟩,⟨⟨Z334,Z1251,Z2276,Z3944⟩,⟨(R u12 Z573 12),(R Z1473 u61 61),Z2707,(R u12 Z573 12)⟩,⟨Z755,(R u34 Z1801 34),Z3331,Z755⟩,⟨(R Z1046 u17 17),(R u56 Z2014 56),Z3721,(R Z1046 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
