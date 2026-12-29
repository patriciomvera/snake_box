import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155659) (lf 62126769446957) (lf 119311441764505) (lf 3539291)) (node (lf 30238650343447) (lf 12416639129) (lf 1892455) (lf 9664593936)) (node (lf 1288047087694594070) (lf 4899528713) (lf 133605898215603) (lf 15435874339)) (node (lf 3288670217) (lf 62127843434513) (lf 3522847) (lf 15704342595))) (node (node (lf 352267) (lf 92487031319405306755432466) (lf 120410684874907) (lf 3342697)) (node (lf 963870386419859607) (lf 35738222026797) (lf 1908841) (lf 126454038577176)) (node (lf 35736342732825) (lf 50033081278475) (lf 712759) (lf 128654538260526)) (node (lf 58827831894059) (lf 102158438002440724053245970) (lf 3522863) (lf 14362124374))) (node (node (lf 5301854219) (lf 7852171285) (lf 105180088500219139439820828) (lf 3309941)) (node (lf 50029859659795) (lf 1441187618913386528) (lf 129207851638955) (lf 15369207836)) (node (lf 319523) (lf 7315497035) (lf 1711436585662906428) (lf 133053121708086)) (node (lf 4094042157) (lf 14564368595) (lf 3506497) (lf 1876064))) (node (node (lf 7674638256168252833928) (lf 101717107859607) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 47834058006599) (lf 62129454063665) (lf 10604027934)) (node (lf 56628540203047) (lf 1695823) (lf 3522833) (lf 13825065024)) (node (lf 3288719403) (lf 12617969311018801217558) (lf 3342667) (lf 15435956326)))) (node (node (node (lf 1630345) (lf 97318524526737) (lf 14564368537) (lf 3408225)) (node (lf 47832447049751) (lf 1414163272303001642) (lf 7047274535) (lf 86871619387416)) (node (lf 10738720918) (lf 7047028745) (lf 133605831098546) (lf 1015843)) (node (lf 11879653543) (lf 101553310987325458780586000) (lf 3260709) (lf 117661569302606))) (node (node (lf 5033517067) (lf 133603213631667) (lf 120410617757850) (lf 3506539)) (node (lf 84628054144109948558278664) (lf 68723570860077) (lf 15638257865) (lf 10201563160)) (node (lf 53330676293661) (lf 99740291233316286277107722) (lf 2007225) (lf 102266795671606)) (node (lf 90068884478223274941366282) (lf 133605361377491) (lf 3359031) (lf 14362214486))) (node (node (lf 3288604689) (lf 16443154611) (lf 121510666338460) (lf 3252619)) (node (lf 50031738707987) (lf 680003) (lf 129207784521898) (lf 133051376877596)) (node (lf 368681) (lf 7315628109) (lf 3187075) (lf 113262180548666)) (node (lf 7315234829) (lf 14832836821) (lf 3195205) (lf 16241279072))) (node (node (lf 5570224147) (lf 101167352037526) (lf 128658297356515) (lf 95667175669776)) (node (lf 121506572230805) (lf 127007486189767) (lf 1657386792259289136) (lf 10604118046)) (node (lf 127005338443943) (lf 114363102478534) (lf 3211543) (lf 1876032)) (node (lf 96768768688294) (lf 118761685926086) (lf 3490127) (lf 133056611369066)))) (node (node (node (lf 108862792450184) (lf 97318323159184) (lf 51133398212635) (lf 3539297)) (node (lf 118208171548823) (lf 103916399583387) (lf 128108608643239) (lf 10201071640)) (node (lf 35736342749213) (lf 14564335817) (lf 16443662549) (lf 11677491246)) (node (lf 12416589993) (lf 114912791167120) (lf 3309863) (lf 15369617486))) (node (node (lf 95118293082253) (lf 1482805) (lf 68725987057755) (lf 3285391)) (node (lf 7969822190145161576596) (lf 68723839311901) (lf 59930565173323) (lf 102265050841116)) (node (lf 53330676293649) (lf 129207314800843) (lf 1908953) (lf 117659958689846)) (node (lf 129205167038635) (lf 1744981) (lf 3473723) (lf 14630559834))) (node (node (lf 114909770817673) (lf 3825655859) (lf 53332555735073) (lf 3187075)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 68726792478765) (lf 100066161770526)) (node (lf 1482921) (lf 13758980237) (lf 3293443) (lf 12483076154)) (node (lf 15906218155) (lf 16443416725) (lf 3342661) (lf 15705350250))) (node (node (lf 10182981059645284720658) (lf 35737953558569) (lf 827491) (lf 9664225296)) (node (lf 121506572181645) (lf 15503794375) (lf 7852679219) (lf 12214255651)) (node (lf 12282355879) (lf 13893189830) (lf 3391773) (lf 16241279040)) (node (lf 11745444006) (lf 1777753) (lf 3277139) (lf 16241361010)))) (node (node (node (lf 900812294652559497) (lf 32439284424723) (lf 1558296054712647706) (lf 3342691)) (node (lf 12282224791) (lf 103366643761306) (lf 127558852821158) (lf 119856968712216)) (node (lf 53328528793625) (lf 50033081294923) (lf 942167) (lf 11677728814)) (node (lf 1400875) (lf 63228026200147) (lf 3326251) (lf 133054732320846))) (node (node (lf 3154370577) (lf 3825639445) (lf 68725987057749) (lf 3482023)) (node (lf 32437673631771) (lf 103915929829532) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 88521223381137) (lf 128657491869899) (lf 134155989614776) (lf 15369420854)) (node (lf 128655344107691) (lf 7852466261) (lf 3375425) (lf 14630649946))) (node (node (lf 936836693155217544) (lf 3691405335) (lf 1585320401054597152) (lf 3416479)) (node (lf 119859250954395) (lf 1745101) (lf 130307900154029) (lf 113260301500446)) (node (lf 1876149) (lf 15906611405) (lf 3514795) (lf 12483166266)) (node (lf 15906349229) (lf 5973401671) (lf 3162443) (lf 16242221170))) (node (node (lf 116560313385109) (lf 101717107974297) (lf 1876195) (lf 9664462864)) (node (lf 8117414157133615890572) (lf 15503909063) (lf 7718199347) (lf 13825064995)) (node (lf 1384489) (lf 53331750412361) (lf 3408159) (lf 14630469699)) (node (lf 35737416622097) (lf 53332287332377) (lf 3359067) (lf 35737416622097))))) (node (node (node (node (lf 1161964990027153418) (lf 35737416572945) (lf 14564384969) (lf 3244381)) (node (lf 47830836387863) (lf 12416622745) (lf 7047274595) (lf 133050571571216)) (node (lf 88521357615255) (lf 5973352521) (lf 134156727894226) (lf 15704342563)) (node (lf 7046832169) (lf 62128917192781) (lf 3178789) (lf 917571))) (node (node (lf 614411) (lf 102816619602099) (lf 120960977617098) (lf 3359083)) (node (lf 1253401) (lf 35738222026781) (lf 62129454243913) (lf 128653061865496)) (node (lf 53328528777241) (lf 58829174300683) (lf 1684408939645157430) (lf 11677859886)) (node (lf 58827026554891) (lf 120410953392339) (lf 3162419) (lf 15369683030))) (node (node (lf 5301985311) (lf 12416622771) (lf 121510733455517) (lf 3342709)) (node (lf 32437673615371) (lf 1441187618644951072) (lf 129758144512202) (lf 126454307012636)) (node (lf 352291) (lf 6241787981) (lf 1711436585126035516) (lf 12214829110)) (node (lf 3288702989) (lf 14832804051) (lf 3522881) (lf 15435874400))) (node (node (lf 1543675923) (lf 101167352135846) (lf 106994141352965631956762658) (lf 83572547584016)) (node (lf 85837127663781805736280076) (lf 56630151028807) (lf 1657386792527921232) (lf 15369224222)) (node (lf 10847144912192706764834) (lf 5436465227) (lf 3178773) (lf 14362001472)) (node (lf 3288719399) (lf 119311441748167) (lf 3359055) (lf 133056342933606)))) (node (node (node (lf 1368215) (lf 97318524493969) (lf 14564270233) (lf 3473761)) (node (lf 10256777044238889312274) (lf 1414163272303001626) (lf 6913024071) (lf 95667712540696)) (node (lf 10671571094) (lf 14027399367) (lf 2007157) (lf 100067235512366)) (node (lf 12416524455) (lf 114912858316945) (lf 3309861) (lf 119860592590926))) (node (node (lf 1155085) (lf 102266796671155) (lf 1810525) (lf 3539307)) (node (lf 84628054252200188107210772) (lf 68723570860061) (lf 15638257833) (lf 86871887822876)) (node (lf 35736342700049) (lf 120410416455883) (lf 16443580633) (lf 12214337590)) (node (lf 90068884532266470469812234) (lf 119861130461395) (lf 3522871) (lf 133055269191766))) (node (node (lf 82209907429036952849055752) (lf 12685090997) (lf 121510666272924) (lf 3277175)) (node (lf 50031738707979) (lf 811075) (lf 1941613) (lf 10469998620)) (node (lf 434217) (lf 14027432139) (lf 3195139) (lf 117660227125306)) (node (lf 11879686315) (lf 16443449557) (lf 3227973) (lf 1015904))) (node (node (lf 3422773267) (lf 100617260679318) (lf 133056343867619) (lf 100065222246416)) (node (lf 121508719730843) (lf 13893181639) (lf 1990771) (lf 133051511095326)) (node (lf 12282306727) (lf 114363102478534) (lf 3424537) (lf 15435874368)) (node (lf 96768768688294) (lf 118761685926038) (lf 3539279) (lf 15704490090)))) (node (node (node (lf 40133852274697) (lf 1466419) (lf 50033349713947) (lf 3162467)) (node (lf 12282175639) (lf 102816351084699) (lf 128108608413863) (lf 10201096216)) (node (lf 53328528793629) (lf 15638077641) (lf 16443662517) (lf 113261375242286)) (node (lf 11879653513) (lf 114912656949392) (lf 3162411) (lf 126457662455886))) (node (node (lf 112710479126669) (lf 3825639475) (lf 53332555816989) (lf 3375473)) (node (lf 7969822186296669536392) (lf 103916399665309) (lf 59930564976683) (lf 10469507100)) (node (lf 88521357631641) (lf 119860593524939) (lf 1908921) (lf 119858981978166)) (node (lf 129205167055019) (lf 5973385299) (lf 3506491) (lf 15369715802))) (node (node (lf 114910844559497) (lf 3825655847) (lf 1585320401323098192) (lf 3219847)) (node (lf 120409073901723) (lf 1679561) (lf 68727060930637) (lf 102265185058846)) (node (lf 1876137) (lf 14832771277) (lf 3326211) (lf 15369453626)) (node (lf 12685025453) (lf 9003002018649834406036) (lf 3162439) (lf 917605))) (node (node (lf 10182981059645553156114) (lf 35737953558553) (lf 860261) (lf 113259361976336)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 64329148424243) (lf 12482723875)) (node (lf 127005875364007) (lf 1712209) (lf 3490077) (lf 1015872)) (node (lf 1450033) (lf 53332287348821) (lf 3342675) (lf 1450033)))) (node (node (node (lf 106507) (lf 63225878470707) (lf 1558296054712582170) (lf 3178857)) (node (lf 14429708439) (lf 102816283967642) (lf 1044962122311188646) (lf 10201333784)) (node (lf 35736342749201) (lf 58829174317131) (lf 942135) (lf 11677769774)) (node (lf 58827026571307) (lf 63228026216531) (lf 3359023) (lf 13825441870))) (node (node (lf 5301854225) (lf 7852204085) (lf 68725987057741) (lf 3506545)) (node (lf 50029859676187) (lf 35738221944865) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 88521290514584) (lf 1679437) (lf 68726792364093) (lf 126456051843126)) (node (lf 1417261) (lf 5973385237) (lf 3408193) (lf 133055537627226))) (node (node (lf 936845489248239752) (lf 11437233557518980268054) (lf 12986944727638820388896) (lf 3473789)) (node (lf 119859250970779) (lf 1876173) (lf 130307833233580) (lf 117658348077086)) (node (lf 125356406571176) (lf 14832738445) (lf 3547567) (lf 133053390143546)) (node (lf 15906218125) (lf 5973401623) (lf 3195211) (lf 1015909))) (node (node (lf 116560313417877) (lf 12416639157) (lf 1908965) (lf 15369109520)) (node (lf 1302559) (lf 1646665) (lf 134706483716307) (lf 14362001443)) (node (lf 3825541159) (lf 62127843434569) (lf 3440927) (lf 786499)) (node (lf 62126769446959) (lf 53332287234073) (lf 3391835) (lf 62126769446959))))) (node (node (node (node (lf 1237129) (lf 62126769446953) (lf 119311441666201) (lf 3318163)) (node (lf 47832447000599) (lf 1531963) (lf 57731273482279) (lf 9664692240)) (node (lf 87971601793174) (lf 7047094345) (lf 134156727894194) (lf 917539)) (node (lf 7046897705) (lf 62128917192777) (lf 3195173) (lf 16241279043))) (node (node (lf 2885902347) (lf 133602945179827) (lf 120960977617050) (lf 3391851)) (node (lf 48932092846103) (lf 68723839311931) (lf 62129454243881) (lf 10201464856)) (node (lf 35736342732817) (lf 99739700883462732043010058) (lf 2007273) (lf 133052584837166)) (node (lf 58827831861259) (lf 133605092925651) (lf 3309875) (lf 126458199326806))) (node (node (lf 1216014783430656010) (lf 12685058227) (lf 121510733389981) (lf 3162487)) (node (lf 50029859659787) (lf 581699) (lf 129758144512170) (lf 128653330300956)) (node (lf 417827) (lf 7315529805) (lf 14020088509751603462204) (lf 12482773050)) (node (lf 7315267629) (lf 16443416787) (lf 3547567) (lf 15704342624))) (node (node (lf 1812111379) (lf 101167352135830) (lf 106994141370980030466244642) (lf 85771570872336)) (node (lf 88521223397525) (lf 12027736550504451858498) (lf 1657386792527921200) (lf 126454441230366)) (node (lf 100617059377319) (lf 5302214727) (lf 3277077) (lf 14630469696)) (node (lf 1360113478899417126) (lf 119311441748119) (lf 3408207) (lf 15436054630)))) (node (node (node (lf 1630359) (lf 97318457409680) (lf 977398781112287384) (lf 3490145)) (node (lf 10671562903) (lf 1414163272302936090) (lf 6913024039) (lf 100065759117336)) (node (lf 1318945) (lf 14564270279) (lf 68727329415221) (lf 102266258800686)) (node (lf 11342766217) (lf 114912858284177) (lf 3326245) (lf 13825212494))) (node (node (lf 15944059559947) (lf 133053122248883) (lf 53332555817045) (lf 3244397)) (node (lf 84628054252200188107210760) (lf 68723839311925) (lf 1049465172316979368) (lf 95667980976156)) (node (lf 53328528744465) (lf 129206509478091) (lf 16443580601) (lf 12214362166)) (node (lf 102816082665643) (lf 133055538430163) (lf 3359035) (lf 14362312790))) (node (node (lf 114910844559501) (lf 9002857885867424759956) (lf 121510263619740) (lf 3342711)) (node (lf 102815008792731) (lf 630857) (lf 68727060930667) (lf 10603487262)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 3227907) (lf 119859250413626)) (node (lf 12684992683) (lf 16443482325) (lf 3260741) (lf 15435874405))) (node (node (lf 5570256915) (lf 1515577) (lf 133056612303075) (lf 102264245534736)) (node (lf 121506840682645) (lf 127008023060679) (lf 7852679267) (lf 10604216350)) (node (lf 127005875314855) (lf 13960339658) (lf 3522841) (lf 15704342592)) (node (lf 11812593834) (lf 118761685827734) (lf 3342673) (lf 16241279088)))) (node (node (node (lf 10268844169) (lf 32439284441139) (lf 1558296054712647754) (lf 3195235)) (node (lf 14429659287) (lf 103366643826858) (lf 127008828350631) (lf 113259898847256)) (node (lf 18144022437905) (lf 15638143177) (lf 1103514964915290292) (lf 117659421818926)) (node (lf 15637815465) (lf 1728595) (lf 3244331) (lf 128656685744206))) (node (node (lf 94568470151309) (lf 7852171315) (lf 68725718605909) (lf 3408241)) (node (lf 7969822190145161576584) (lf 103916399599773) (lf 58830516477995) (lf 10469531676)) (node (lf 88521357631633) (lf 128656686547147) (lf 1777849) (lf 12214599734)) (node (lf 102266259734699) (lf 7852433491) (lf 3522875) (lf 126458467762266))) (node (node (lf 114910844690577) (lf 3825655831) (lf 1585320401323098144) (lf 3375485)) (node (lf 102265185861787) (lf 1745097) (lf 68727060930605) (lf 10603724830)) (node (lf 1482925) (lf 15906513101) (lf 3350935) (lf 126456320278586)) (node (lf 15906250925) (lf 1761367) (lf 3211591) (lf 1876080))) (node (node (lf 99516339658901) (lf 35737953542169) (lf 893029) (lf 117657408552976)) (node (lf 8117414157133615939724) (lf 14430101703) (lf 7718330451) (lf 524323)) (node (lf 15503581351) (lf 53331750412365) (lf 3522845) (lf 13825065027)) (node (lf 35737416622125) (lf 53332287348809) (lf 3359063) (lf 35737416622125)))) (node (node (node (lf 5033271307) (lf 63225878437907) (lf 1558295504352788506) (lf 3211625)) (node (lf 118209782210711) (lf 1548349) (lf 127558852591782) (lf 10201374744)) (node (lf 53328528793617) (lf 58829979623499) (lf 843863) (lf 15369355310)) (node (lf 58827831877675) (lf 50033618214931) (lf 3408175) (lf 119861129461846))) (node (node (lf 5301985297) (lf 4094074901) (lf 53332555702301) (lf 3539313)) (node (lf 50031738724379) (lf 1441187618913452080) (lf 1630361895557480490) (lf 10469769244)) (node (lf 88521290481808) (lf 5436448843) (lf 1711436585663037532) (lf 128655075131446)) (node (lf 3288703019) (lf 7852499029) (lf 3440961) (lf 14630748250))) (node (node (lf 936845490254913676) (lf 101717107957927) (lf 1859683) (lf 3506557)) (node (lf 1286173) (lf 125358554317000) (lf 130307430383788) (lf 119857371365406)) (node (lf 1368103) (lf 15906480269) (lf 3383707) (lf 12483264570)) (node (lf 8707709976289488486540) (lf 5839151175) (lf 3244363) (lf 1876092))) (node (node (lf 1237015) (lf 101717107875993) (lf 1941733) (lf 126453501706256)) (node (lf 2214846491) (lf 5973286983) (lf 134706483716275) (lf 14630469667)) (node (lf 7046766631) (lf 62128917192783) (lf 3473695) (lf 1876035)) (node (lf 62125695688721) (lf 12691760790363645214744) (lf 3473755) (lf 62125695688721))))) (node (node (node (node (lf 1368201) (lf 62126769446929) (lf 14564384921) (lf 3375457)) (node (lf 47830836371475) (lf 33539064422427) (lf 7047274567) (lf 85772107743256)) (node (lf 10738720922) (lf 7047159881) (lf 134156727763122) (lf 16241279011)) (node (lf 7046766601) (lf 62128917192721) (lf 3227941) (lf 1015875))) (node (node (lf 5033385995) (lf 133603213615283) (lf 120960977551514) (lf 3457387)) (node (lf 84626873552489231146975240) (lf 68723570860085) (lf 13282128667113555558440) (lf 133051108442136)) (node (lf 53328528777233) (lf 99740291179273090748661770) (lf 2007257) (lf 11677958190)) (node (lf 90067113590792198824411146) (lf 133605361361107) (lf 3326259) (lf 128657222615126))) (node (node (lf 1187857) (lf 12148170901) (lf 121510666338508) (lf 3211639)) (node (lf 50031738740763) (lf 614467) (lf 129758144315562) (lf 10469900316)) (node (lf 811043) (lf 5436448781) (lf 3162371) (lf 12482797626)) (node (lf 7315365933) (lf 14295916693) (lf 3178821) (lf 917600))) (node (node (lf 3422740499) (lf 828762948696850582) (lf 133606435250403) (lf 86871082516496)) (node (lf 121506840682651) (lf 118211393167559) (lf 1657386792527724592) (lf 128653464518686)) (node (lf 11745435815) (lf 1504246261309063238) (lf 3326229) (lf 786496)) (node (lf 96768768688294) (lf 118211661586583) (lf 3457359) (lf 15704391786)))) (node (node (node (lf 1630375) (lf 97318457376912) (lf 1794139) (lf 3514795)) (node (lf 100615985504407) (lf 1414162721943142426) (lf 128108608643271) (lf 102264782405656)) (node (lf 18144022470681) (lf 15638012103) (lf 13724904574675183108148) (lf 11677466670)) (node (lf 15637749927) (lf 114912791199888) (lf 3162407) (lf 13825253454))) (node (node (lf 24740957921293) (lf 133053390684339) (lf 53332555817037) (lf 3342701)) (node (lf 84122774184073) (lf 68723839311917) (lf 1925227) (lf 100066027552796)) (node (lf 53330676293657) (lf 129207314784459) (lf 16443449529) (lf 113261912113206)) (node (lf 129204361732267) (lf 133055538446547) (lf 3391803) (lf 14630518874))) (node (node (lf 97317584773257) (lf 1499191) (lf 53332555800657) (lf 3449251)) (node (lf 120407194837147) (lf 696393) (lf 68726792478797) (lf 95668115193886)) (node (lf 1417385) (lf 15906480331) (lf 3260675) (lf 12483035194)) (node (lf 11611234445) (lf 14832803989) (lf 3293509) (lf 15436914790))) (node (node (lf 5570453523) (lf 35737953558581) (lf 1876069) (lf 9664200720)) (node (lf 121508719763613) (lf 14430052551) (lf 7852679251) (lf 11677319203)) (node (lf 15503532199) (lf 13960339654) (lf 3375389) (lf 917568)) (node (lf 11812593830) (lf 118211594469526) (lf 3162451) (lf 1015920)))) (node (node (node (lf 13490135177) (lf 63225878454323) (lf 12765561280206010400794) (lf 3309923)) (node (lf 118209782161559) (lf 103366643826842) (lf 127558852821190) (lf 117657945423896)) (node (lf 35736342749209) (lf 1663051) (lf 942183) (lf 119858445107246)) (node (lf 15637881001) (lf 50033618231379) (lf 3309867) (lf 13825343566))) (node (node (lf 112161729937549) (lf 4094107701) (lf 68725718605853) (lf 3457393)) (node (lf 1269787) (lf 103916332548268) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 88521357598865) (lf 128657491853515) (lf 15638143161) (lf 12214640694)) (node (lf 128654538801323) (lf 5704933397) (lf 3350935) (lf 128657491050586))) (node (node (lf 792721505079361672) (lf 3691405351) (lf 1585320401323032608) (lf 3391869)) (node (lf 119857371906203) (lf 1876169) (lf 110016824868412175078228012) (lf 10603749406)) (node (lf 1876141) (lf 14027432077) (lf 3482023) (lf 128655343566906)) (node (lf 12684992653) (lf 5973401683) (lf 3260743) (lf 16241279077))) (node (node (lf 117108525703317) (lf 35737953443865) (lf 958565) (lf 119856431841296)) (node (lf 8117414155484147122316) (lf 15503843527) (lf 7718330419) (lf 548899)) (node (lf 15503646887) (lf 62127843434573) (lf 3359007) (lf 14362001475)) (node (lf 35737416622121) (lf 53332287348761) (lf 3211609) (lf 35737416622121)))) (node (node (node (lf 221195) (lf 92487031301390908245950482) (lf 121510733373595) (lf 3309929)) (node (lf 14429905047) (lf 35738222026805) (lf 127008761233574) (lf 15369175064)) (node (lf 53330676293663) (lf 58829979639883) (lf 843831) (lf 126455514972206)) (node (lf 32438747488267) (lf 63228026183699) (lf 3457327) (lf 14362083414))) (node (node (lf 3154370571) (lf 7852236853) (lf 68725987057693) (lf 3277173)) (node (lf 32437673615379) (lf 1441187618913452064) (lf 130307900334251) (lf 10469810204)) (node (lf 88521156264080) (lf 6241755211) (lf 1711436585663037500) (lf 12214730806)) (node (lf 4094009387) (lf 7852433429) (lf 3473729) (lf 827488))) (node (node (lf 936845490254913672) (lf 101717107957911) (lf 63229100089443) (lf 3539325)) (node (lf 51131384569877) (lf 1630279) (lf 62129722499121) (lf 10603986974)) (node (lf 30239724216359) (lf 8707854109071898132620) (lf 3244303) (lf 548928)) (node (lf 1433647) (lf 5839151127) (lf 3293515) (lf 128658296356966))) (node (node (lf 17044108140563) (lf 12416639145) (lf 2007269) (lf 128652524994576)) (node (lf 2080595991) (lf 7047028807) (lf 134706483585203) (lf 786467)) (node (lf 3825606697) (lf 53331750412305) (lf 3490079) (lf 15435874371)) (node (lf 35737416605713) (lf 14564384981) (lf 3490139) (lf 35737416605713))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135a3f9c3a907d1 0x81c38747f588ea 0x7ec33747f783fa 0xd9a3fbc7f70cd2) (w 0xc4416e47f986fa 0x1ff61b9836c8ff7 0x15da3ffc0390cf9 0x20062dc85778cc2)) (q (w 0x19842dc48038202 0x201e0638100900b 0x170a404c38b06d9 0x31c3a745c38ab6) (w 0x203623384969017 0x166a202c40505b9 0x47c22c480f8cc2 0x204e2bb86069023))) (q (q (w 0x19f22d6c6610b59 0x162a40ac7e1070e 0x205e0a685cf0c0a 0x147c39f481985a2) (w 0x1ffe3ff86e49037 0x108a2cdc8050b35 0x9b4132481d8662 0x208617a8370903f)) (q (w 0x1fea411c3a90845 0x209e1b788258696 0x18ca414c34b06dd 0xe3416e482b8cc2) (w 0x156c2c0438d8716 0x172c324862c8b03 0x7c226bc2d109ae 0x5840f2482d8366)))) (q (q (q (w 0x20c60cc8298905f 0x130a419c17104d1 0xdba41ac42309f6 0x8a414a483786e6) (w 0x20ee0fd82c29073 0x20f63dc84330d8d 0x99241fc2a30d8d 0x234084484180fa)) (q (w 0x211604a83ec9087 0x19e2413c82706e1 0x1272423c11f0236 0x19442d1484982ea) (w 0x168e0a6821f0b06 0x140a425c09d0215 0x21361d283eb0796 0x8aa427c2a50579))) (q (q (w 0x16b42dc48518486 0xa9415f828910a7 0xcc43624855823e 0x172a42bc6bb0d6e) (w 0x110416886030c92 0x180e0b984988883 0x216632b86590c11 0x41242dc0910211)) (q (w 0x183c306485d8122 0x115c430c5c110bf 0x179e31c85e690c7 0x115a2f4c60f0bd1) (w 0x19642dd48659026 0x19842fc48678cae 0x16ca435c60710d3 0x19642d7486d8ab2))))) (q (q (q (q (w 0x17fa438c57910df 0x21a432a486d90da 0xb442aa85d090e7 0xbcc1b448758b1a) (w 0x1016200840486d3 0x16a22cfc5570b3d 0x84c14545a98cc2 0x17d633085f490ef)) (q (w 0x21e63b185210e55 0x21ee36885210db5 0x1d0a2d0c55b0b41 0x5cc135487d8a42) (w 0x22062fa860690ff 0x15fa441c6590cad 0x1e8c0ad457f8ab2 0x221e2e382d0910b))) (q (q (w 0x1632444c7dd02b5 0x205a2aac14d0aaa 0x141211cc2d10472 0x205e23c858d88fe) (w 0x131a445c8610581 0x14643b8488d8366 0x148439a488f8ec6 0x183422b879f1123)) (q (w 0x21e416085c10ab2 0x224e04e81088ab3 0x7ba44ac4670989 0x19842f1489782e6) (w 0x17ea44dc6071133 0xbcc1b7489d8cb2 0x2286173836e913f 0x7c2451c1730939)))) (q (q (q (w 0xa8c36548a582e6 0xa8c36148a7854a 0xa8c3ad48a98eaa 0xac439348ab8d92) (w 0x91c03d48ad8d5a 0x1af405d87ae915f 0x147428b87aa9163 0xc441a583929167)) (q (w 0x18da45ac36f06e2 0x10dc3d748b78aae 0xe4a45cc6bd0f96 0x188a45dc2d505b2) (w 0xbdc1b748bd8cc2 0x13944158622917f 0xbd41b748c18972 0x24409981049187))) (q (q (w 0x231e4028622918b 0xafa464c2f50021 0x92c14b48cb90ce 0x6b40f648cd8486) (w 0x23460698106919f 0xafc469c8530515 0x235e328854691ab 0x23660a680030b06)) (q (w 0xa46dc19b0346 0x12ea2a3c5490a8e 0x220c31a45498c46 0x15262ae85488c47) (w 0x79246ec00d06dd 0x6e246fc5b10b3e 0x19642ce41b98396 0x214c15f45af8b5e)))))) (q (q (q (q (q (w 0x214e429828c91c3 0x16d2471c0d30849 0x11e4235455b8ab6 0x16d62d6865488d7) (w 0x14fc0cc84cb0989 0x239e198837091cb 0x16fa415c82b0bc5 0x6640f845578aae)) (q (w 0x23ae00781ee91d3 0x2322476c1b303d9 0x18da0c9c1890326 0x18e431345578aae) (w 0x232625e85b10c6f 0x23be0e681d303d9 0xa2a0c4c18903d9 0x68425d421b8436))) (q (q (w 0x189632c862491e3 0x17be2e386510bdd 0x171c2ecc6510bb1 0x1a02479c2d1064a) (w 0x7ec47ac72303f2 0x1fdc47a48f783be 0x23e6266854291eb 0x10a247dc2e707d9)) (q (w 0x133427348fd8752 0x2406179837091ff 0xfba481c2ab0d65 0x241e0058905801e) (w 0xfb2484c3c905b9 0x554108490b801e 0x243e17a83ee921b 0x832488c3c305b9)))) (q (q (q (w 0x150a106c20f029e 0x171a107c55d0caa 0x1576168800311ae 0x86610a821911b1) (w 0xa6a46bc22904d5 0x9cc34549138452 0x11e423449158e16 0x222e445845488d3)) (q (w 0x112622482d90895 0x18ea225c38708b1 0xea41f549178c1e 0x211620288449233) (w 0x109448dc3cd0a05 0xc341f5491d874e 0xd6c02d491f87de 0xd34212492186a6))) (q (q (w 0x20c08049238852 0x249e1148508924b 0x1572494c6590af1 0x127218cc3190642) (w 0xa32495c3130616 0x2e4492892d90e2 0x24c619a8422925f 0x17e2499c2b1057d)) (q (w 0x12da107c415041e 0xa943a14935899a 0x24a42fd49378e56 0x31c20d88070bf7) (w 0xe741cb855c9253 0x189c31c85fc9273 0xc7c25e8627882a 0x24ee40984588c73))))) (q (q (q (q (w 0xcca49ec0b90201 0xfba49fc2dd0746 0x10c420d494185e6 0x6260c481f09287) (w 0x11524a2c31706d9 0x4224a3c41910d6 0x245c3064949826e 0x252e1958808922f)) (q (w 0xff24a6c2290a09 0x19642dd82bf04ea 0x53415685430cae 0x1814329858b0bee) (w 0x253e16885cf0b92 0x2546251838509c5 0xb0a4a9c0cd020d 0x1c3c10284e5030a))) (q (q (w 0x21d24aac6330b72 0x255422a814d0772 0x181c38d86ef0e22 0x1b3a43ac3850706) (w 0x2556086811f12a6 0x195439388750a79 0x151411d82be90eb 0x151632a85b9055a)) (q (w 0x4d44abc0cf020d 0x115c2a2887492b3 0x1516303870f0e4e 0x1c5a43ac0911291) (w 0x226c1b3495b8752 0x24ec080489b88b2 0x25761be84e29277 0x11524afc1190d15)))) (q (q (q (w 0x9f413449618c12 0x1744168427d82d6 0x258e00784988ba3 0x119c4b2c5110a05) (w 0x25a628f870a92cf 0x147438f496b8e3e 0x25be28e871492db 0x4024b8c5b50a85)) (q (w 0x170c49948139026 0x43408349738c22 0x16aa4bbc6cf12eb 0x27c1f545ab8b8a) (w 0x25e628f870b07fe 0x25ee1f4800d07d5 0x14e24bcc9790e3d 0x25ba4bec68b0502))) (q (q (w 0x11524bcc71f12f2 0xaac145497392e6 0x26064b6871492ff 0x260e271891708a5) (w 0x25e24c2c2950e19 0x174334496792ce 0x126024810d03e6 0x4644c3c0c71275)) (q (w 0x1f404e868b0d9e 0xfa41f783f1080e 0x3413449898e1a 0x26244c6c00f1317) (w 0x25bc389837d04fe 0x894114815b06da 0x1c7c391871d12d6 0x1fdc0c680609313))))))) (q (q (q (q (q (q (w 0x144c0ad827f04c6 0x115c273810d03e6 0x25a41b6871306fa 0x195c32c86090c6a) (w 0x2624283850b0a7a 0x13641aa834f0996 0x10c438f872306ba 0x1c744b382dd0e4e)) (q (w 0x6361be84e680c3 0x992030c0610e31 0x2626131835d8016 0xd3c03084230e2d) (w 0x1c744b382dd06b2 0x263e4b1849680c3 0x1424124815b0956 0x136403084670a06))) (q (q (w 0x18638e896705ba 0x1c3c15289710511 0x8a4264870d0332 0x18426582130a02) (w 0x25c6435845692cf 0x2646063811f0832 0x27422b811f0d9d 0x195c32c83ab0c12)) (q (w 0x142c294853d04ca 0x264e3878431081e 0x261614e82a51309 0xfc409784a112f9) (w 0x18d4229845709c6 0x150c32b86590c12 0x264c28284bf130a 0x1c4c1be89670e1e)))) (q (q (q (w 0x1c9c218896b06da 0x18426582d906aa 0xe944b744bf8e46 0x1c7425f865785ba) (w 0xdb225fc71f00c2 0x12fc38c496786aa 0x12fc1a78656897f 0x12fe38f80610e3a)) (q (w 0x25ba32bc0890201 0x18425f87170752 0x19442e344bf8e3e 0x125a2e3c2d10c26) (w 0xdf44c184a105f2 0x1c9c1b484310e26 0xb7438b834f06aa 0x132c38e83a50752))) (q (q (w 0x184e25f846700c2 0x13224b5c3c50755 0x25f610781d1062e 0x1c3416c82a509ba) (w 0x25ac28282290756 0x1c7420784310e1e 0x148438583950996 0x3413549938e2a)) (q (w 0x6d40bb8229093e 0xb741a784d90992 0x1c9a4cac467074e 0x1c2c4ca87171326) (w 0x1c7430987150a42 0x1c8c25f846700c2 0x60c1dc894e8c27 0x139c29e83070402))))) (q (q (q (q (w 0x183c31d865d09c6 0x1a2a4a7c4570c1a 0x47c09786cf10b6 0x1c3c4a78993821a) (w 0xd541b4871306fa 0xe9416e833b069e 0x1c6c37787110e2a 0x12fc03084cb0e3a)) (q (w 0xa944be43558862 0x894255870d02b6 0x1c3c28285390452 0x1c2c345828112d6) (w 0xd541ea852107ee 0x132c38e840f0862 0x12fc2338061072a 0x1484385435587e2))) (q (q (w 0xea44ca8715129f 0x18625f80610e3a 0x1c8c30983550e4d 0x18638c80610e2e) (w 0x12ac1aac16d0931 0x144c1128504897f 0x172e2e582d08c27 0x127a4bec4a1131d)) (q (w 0xdcc4a2499585ee 0xa24152870e932f 0x266e19688209333 0x1c3a4afc95f0d9d) (w 0x25a24cec6690262 0x14bc133499f813e 0xc5c26349a18a0e 0x178c4cc87f90332)))) (q (q (q (w 0x181c30786610b66 0xdf421884530c1a 0x1c344d082130e4e 0x27c1f782df11ae) (w 0x18428f870b120e 0x25ec1f887130e3e 0x1c8c38e82dd1336 0x9b4499870e8bc7)) (q (w 0x1c2c483809f04d2 0x1a2c091871f0a3e 0x183c2e0897b080e 0xdf41f884530c1a) (w 0x1c9c1b6871312f6 0x10ac22283530d5a 0x178c38b832f0846 0x178e391871d05ba))) (q (q (w 0x1c62306c32d06d9 0x14bc13245e38bc6 0x266600a80588cc3 0x12b22f1c5e31301) (w 0x142c2a04981831e 0x144c11285069337 0x268e285853c9343 0xb424d2c0c70835)) (q (w 0xcbc21145cf8b9e 0x26a622e8502934f 0x17fa2f7c5ef05a1 0x25e42f145ff8c1e) (w 0x17e640285f88bc7 0x130a1e9c07707a5 0x23c08448058666 0x26ae0ae826292f3)))))) (q (q (q (q (q (w 0xfa24d6c0b70215 0x14944c749af85e6 0x178e2f184670a06 0x14524d8c2730585) (w 0x11ec256451588fe 0x137623e84dc895b 0x6a226dc47d09b5 0xb1417241a98286)) (q (w 0xca6163832885cb 0xc92193c2c7064d 0x50c0d54325858e 0x129e23984a68357) (w 0x882287c4770a1d 0x51410f4221828a 0xe8616483a0843f 0x58a0d3c143034d))) (q (q (w 0x51c23141638282 0x11860a3846088c7 0x9f20a3c14708c9 0x5142d1427d8126) (w 0x168e0a188da88cb 0x24e218cc2c70631 0x154400148db8592 0x154e2a980028aa3)) (q (w 0xa2a5c54b0005 0x153c001454d8a9a 0x153e2c1814c8007 0x5322c1c5850299) (w 0x16240a645858b0e 0x5362c5814c8b0f 0xb422c4c5c905a1 0x192c29142d18b9a)))) (q (q (q (w 0x172632385228b17 0x148a2e6c64d0a45 0x19642b845238c8a 0x15ae327856a8ae3) (w 0x15822b9c60f0ae5 0x17142b645618b8a 0x15d62e285748adb 0x163a2e2c6510ba5)) (q (w 0x19442c9458f8ca2 0x148e32885228b27 0x176a2e9c6530c29 0x194c2a545db8ca6) (w 0x160e32985828a97 0x15322c4c6530b11 0x19242c2454d8c92 0x172e32485ca8b0b))) (q (q (w 0xa2ebc6310bad 0x18c42c340038c62 0xb4631882d08b0f 0x15422efc6050bbd) (w 0x18142e745518c0a 0x159e2db85668b9f 0x169a2ccc5b70b31 0x16dc2a945a78b6e)) (q (w 0x118e16584628aa7 0x51a230c2cb08c1 0x11c423141478596 0x1186238846088c7) (w 0x11b20a3c471028d 0x43c497446d88f2 0x16de0bb822a88e3 0x25fa302c89d0bc9))))) (q (q (q (q (w 0x97c428460f817a 0xa2c2da853e8c2b 0xa5c0e681b68c63 0xa1c25d46458536) (w 0x191e2ab84e6850f 0x9a2324c5510b49 0x2dc083464b82ba 0x193e1e1891a8c9b)) (q (w 0x194628283c50a11 0x1552329c1991309 0x22b41604659855e 0x21cc20d48518fee) (w 0xaac21b80bd0a86 0x24be170855c9237 0x24e615285570581 0x24d24bfc3951351))) (q (q (w 0xd341b649858c6e 0x138c22e897c9353 0x22643128633126a 0x14224d9c4cd0bca) (w 0x5dc13449b588ba 0x118c2a98618936f 0x26ee14e85429373 0x422323c6470581)) (q (w 0x7cc16049bd8136 0xe5428349bf80ba 0x84c1ca89b49383 0x270e2488262936b) (w 0xc9240fc213103d 0x1c324e2c4b90052 0xafc35682a501a2 0xbe41f749c79266)))) (q (q (q (w 0x272e30284149393 0x83e266831f041d 0xd9a4e6c5fb0831 0x1b3a415c4e31056) (w 0x74426e49cf8202 0x274e26184c913a3 0x187a420c2131081 0xcc421349d58b9e)) (q (w 0x276604c810893af 0x20624edc0d3084d 0x14fa40cc4d509a6 0x133427149dd9106) (w 0x278605b842693bf 0x274a4f1c3170845 0xe541f549d38662 0xb0c2ab84e893cb))) (q (q (w 0x2ec21b841893cf 0x27ae38e815a93d3 0xe824f6c1291115 0xc7c20a45ef8bde) (w 0x217c22949ef872a 0x27ce04883ea93e3 0x10524fac3950829 0x119c1ca84c3062e)) (q (w 0x175417249f78bc6 0xafa4fcc58906ce 0x220c29e49fb825e 0xb7c1ca83e893fb) (w 0x10624ffc7f9082a 0x280e05b8a01872a 0x2012502c2ed092d 0x9e41324a0785a6)))))))) (q (q (q (q (q (q (q (w 0xb96172836684f3 0x103c2338a0713ed 0x28264c9870e940f 0x12dc00f806d1371) (w 0x21a445e841b082a 0x26e618f84530c0e 0x17541d082cf05c9 0x1b4001854b0be2)) (q (w 0x21a420d8415003e 0x282e22986071132 0xd9a506c4670985 0x178a19fc343067e) (w 0xd0e38e82dd074e 0x8e1b380230651 0x257e04d809512bd 0x25ea507c09f1391))) (q (q (w 0x15543104a118752 0xd0e19783429427 0x150450ac85908a9 0x28664308454942f) (w 0xbb4406831507d1 0xb4c26e4a1b8bc6 0x2834264806103a2 0xbc424f4a1d88ce)) (q (w 0x28862338177143f 0x27b2511c0d1052d 0xd3440249ed8546 0xfba512c467141a) (w 0xbe41f64a2780fa 0x219643281009453 0x109428380b710ed 0x494428870e9457)))) (q (q (q (w 0x214633486ad0e1e 0x138a516c4cd0e41 0x1f44f24a2f89a6 0x28c618b842693cb) (w 0x1062519c22904c5 0x273408049e593ca 0x28d62aa8642939b 0xb7251bc26d057d)) (q (w 0x274251cc4450886 0x274626184c906b2 0x6a251dc5190e49 0x28a251ec5850b2a) (w 0x14c424e4a3f8136 0xbe451481771483 0x1b3c28d870b013a 0x291604d83ec9487))) (q (q (w 0x290c523c5170e3d 0x290e51d87150e4a 0x292601185d9110d 0x41a4eac9d5094d) (w 0x21642a14a4b826a 0x293621f82ab08ae 0x1c8a527ca4b0d59 0x90c1174a5186fa)) (q (w 0x5dc529c26b04d2 0x28e43564a558132 0x129c0d382fb149a 0x12e431085950646) (w 0x13b42aa8585126a 0x150c0c181c10a1a 0x133427184e70a7a 0x22f4377871b0e3a))))) (q (q (q (q (w 0x220c30588b70c0e 0xbee21584570c12 0xb72191c3c11049 0x125a412c40307fe) (w 0x12a45024a578952 0x1c2c04f8a28940b 0x1c54392851b14b3 0x12740bb891494b7)) (q (w 0x109c2e183e3138e 0x204419786110846 0xfc42988825080e 0x47c28c871514b6) (w 0x1c74391870f06fa 0x1c5c52187190e4a 0xfcc22949158e4e 0x102416e4a5b8872))) (q (q (w 0x2454523440b8816 0xd4c3fd49158e4a 0x47c38747fb8792 0x146c52c871494bb) (w 0x26fa52fc7250a32 0x1c3c09d8851115a 0xd6c222868b0232 0x1c542e18825080e)) (q (w 0x1fec22985190c22 0x1c9438e8a5f07e2 0x1c8c1be842b01f6 0x24543928a470e32) (w 0xafa428c7171486 0x60c4ea4915854a 0x26fe27184e7060e 0x226a4eac2a50581)))) (q (q (q (w 0xfc416f83e313c6 0x138c250849713c7 0x182c28c88b70e2a 0x29741be83f108b2) (w 0x1c9452f8723099a 0x291c393872108da 0x290c38c87170e4a 0xbec3914a5f90a2)) (q (w 0x1c942408a5114ba 0x1c9452387270e42 0x1c6438b885114be 0x1fdc4ea42fb9486) (w 0x164c0d348518e1e 0x128424b4a438a9e 0xfac501810a94bf 0x27940804a03813a))) (q (q (w 0x146c52c871e93cb 0x1c9451d87150a2e 0x280e4348a029477 0x24d249cc93909d1) (w 0x8dc0394a59917a 0x2ec07e80ad0152 0x3f603e809d0d9e 0x273e03e809d139d)) (q (w 0x3f2530c49104d1 0x15042b288870602 0xe7c001854707de 0x7c1ca84ef0732) (w 0xd9c4a1841505be 0x15b444c88691106 0x114c30886070c12 0x10c437787110e36)))))) (q (q (q (q (q (w 0x146c38585190e2a 0x1652001c3f10e4a 0x13540d480fd8a9a 0x13e4209853d051e) (w 0x1bbc38884ef073e 0x222a180c321063e 0x1c3c3fb8399854a 0x2740828977026a)) (q (w 0x2f406386ad0d9e 0x1c2c1808419016e 0x1c9428c87150a36 0x181c43486110ab6) (w 0x10c422986091106 0xc0651d83f105f6 0x9a41f784950985 0x104c29e89cf0996))) (q (q (w 0x146438a839509de 0xe7e18b851b0e16 0x9940b6822313d5 0x104e0d8809f04d2) (w 0x131c14c84cb1375 0xe7c20c80b70826 0x1c3c180812f0e1a 0x18442c085350e46)) (q (w 0x1824441860710d2 0x1c8418b83f108a6 0x1c2c5288003063e 0x101c34584310a36) (w 0x146438a88250676 0xbec51d871d0e4a 0xbee29b8a608007 0x291c38c80030e4d)))) (q (q (q (w 0x119c4c740038e4a 0xe7e33085048603 0x181c18b88690829 0xdf428084530986) (w 0x10c429a872304ca 0x18428f870b07e2 0x100c2f183e5072a 0xc0438f851d0e2a)) (q (w 0x178c4ad80030a62 0x1c7c28e87150806 0x104e00185310602 0x1824274804908ad) (w 0x22741a8834b116e 0x27dc1be88050bfa 0x12a43918a1d00c2 0x10c4207836108ce))) (q (q (w 0xfa2024c4a10e4e 0x99227cc5e3061e 0x1c342b2c229013e 0x280c36789e5018e) (w 0x1844303858110d2 0x1c3c1be899308ae 0x104c00185330e46 0x147c38587270862)) (q (w 0x25bc00180490e3e 0x12600180490e3e 0xa52330c8cb0a81 0x1c34465c2290362) (w 0x19844b7c29d054a 0x1c3c4f5868b025e 0x1986136827f0502 0x27c14e8a3704c9))))) (q (q (q (q (w 0x31c3868229052e 0x280c36789e5016e 0x281a4bbc8690006 0x1c7c40682ed00c2) (w 0x21a44bb870b0a3e 0x184430385c30b02 0xc1b0899308ae 0x1474180871e92ef)) (q (w 0xdf44bb89bb8e2a 0x10c402487230e1e 0x12639384130006 0x287227cc3a909f1) (w 0x147438f84a90686 0x1c7a1a1c4f90e2a 0xea450d83eb133e 0x1c5c1a189bb09f3))) (q (q (w 0x1c6439384130092 0x13344c140498006 0x2944505434386fa 0xc27586ef0e22) (w 0x120c52c86068827 0x25de1be834308a6 0x1c8a4c1c12f0731 0xc7c1ea841312ee)) (q (w 0x104e21883f10e42 0x10c41be84cd1371 0x104c38a851d0e46 0x13ac37787110e4e) (w 0x12439087190006 0xf7420a441387e2 0x181c44c88690ff2 0x27fa1eec37d08a6)))) (q (q (q (w 0x181c4bbc89910d2 0x1c3c1be899308ae 0x10c4390831f0e46 0x272c3fc49938e4e) (w 0x1c8c1ee83d907ae 0x1c9c21889930e2a 0x1c642098721063e 0xb3c25343dd8092)) (q (w 0x187424082cf8a1e 0x161c2c184690c7e 0x142c11f81c10a06 0x139c29e85430306) (w 0x182c30488b71106 0xdf4266834308a6 0x204080441389d6 0x1c6c20987228b07))) (q (q (w 0xea41f887210dde 0x1c8a30ec7270006 0x288a1a1c4a10686 0xa94456870d0452) (w 0x12e432985429327 0x181c30488bd1106 0x133420984530a02 0x1c8c387845d06fa)) (q (w 0x1c6c3938343131e 0xfc400187210dde 0x187438a851d0e3e 0x1c6402483dd0e2e) (w 0x278c513893a8687 0x294421280b707e2 0x1a2c06786cf0232 0x18761d48407084a))))))) (q (q (q (q (q (q (w 0xb842e3c5c708c5 0xb86266882b126a 0x1034329c093136d 0x20ae42f8628881b) (w 0x24c416982d90819 0x267e0978458881b 0x1034280817704c5 0xd842988535131e)) (q (w 0x147438f85210e16 0x10fc356861d0e2a 0xf7438b83430856 0x1c9c00187190092) (w 0x10361a982dc8687 0xa94211842b0a85 0x8a449a870d062e 0x1c3c281850708ba))) (q (q (w 0x18cc45e80030a4a 0xdf427186351106 0x18762508723099a 0x1a2c38783f7133d) (w 0x270c282499f8502 0xa2c21589e09373 0x8a438682a50a86 0x149438789b90426)) (q (w 0xcec1708317133e 0x296c30e83a705ba 0x156c45e885f1106 0x18f4319863b0c6a) (w 0x1c8c1be84cd09c6 0x1c6c38e84a10952 0x1c7c00184eb0e22 0x1876114829685c3)))) (q (q (q (w 0x271c14e82a50e1a 0x184409785c3057e 0xa044cf868b0e1e 0x12724cfc00304da) (w 0x1fe416f89b982ee 0x1c8421183171366 0xc6c4df49b386fa 0xf6444c88b70ff2)) (q (w 0x104c32a865b07e6 0x1c6c4d9842b0a7a 0x148438586ef0e22 0xdf438a851d0e3e) (w 0xc6e2858721099a 0x14e418d84fb131d 0xb8438f837d133e 0x1c5428e85210e16))) (q (q (w 0x1c8439380031422 0xf7438b83430e46 0x277a001c7190092 0x89c283404986fa) (w 0xc402b42e18a26 0xd0e1d585028637 0x28121eec2291311 0xbcc413441388ce)) (q (w 0x2f452786ce933f 0xdb24d9c0b7018e 0x146438a49bb8662 0x270e1798496937f) (w 0x464367895f0211 0xffc4cf495f821a 0x146428b87150e3e 0x1c9400187130e3a))))) (q (q (q (q (w 0x272e0e881b4938f 0x1c8a4f0c31706e1 0x14e24f1c4a113be 0x271c51d49e584da) (w 0x27fe48b84e6938f 0x992501ca39084d 0x8142aa4a058426 0x1844fb4a078402)) (q (w 0x8cc23240618826 0xea420185e293ef 0x9ec33044f989f2 0x1c34114809f04ca) (w 0x19863938541054a 0xa9414589cf1409 0xf7438688511366 0x1c3c2ad85810b86))) (q (q (w 0xafc4b789ea90a3 0x2144136827b04fe 0x1c7c28f870f0e16 0x1c9c27c871700c2) (w 0x21a430885c3138e 0x1844ad496f8c0e 0x28244b740619436 0x178a4adc7230e32)) (q (w 0x1c5c20a83951442 0x1c2c50e83170662 0x178e28e85210e3e 0xc389895b0e2a) (w 0x256e3038869138e 0xdcc00188c30e25 0x25be38c895b08a6 0x1c5428e88bf0e3d)))) (q (q (q (w 0x256c229837312de 0x256e00187130e32 0x25be49a897f0829 0x15543108643059d) (w 0x138c27381830382 0xdcc44f42cf847e 0x1bbc38d8481059e 0x150c30588b709d6)) (q (w 0x133430488830a7a 0x31c42586ce8c43 0x1c5c3868947016e 0x1c2c1ca83a90452) (w 0x11a428f85030a0a 0x14f428586210e3e 0x1c8426686091106 0x25be4a2896e92ff))) (q (q (w 0x25bc38b89930e1d 0x1484167870b06e6 0x1c6c4bf87150a3a 0x13ac00187130dde) (w 0x22dc30388bd10d2 0xa7429e850b0c16 0x133430488830a86 0x1c324b7c7270e42)) (q (w 0x1c3c15288ad12aa 0x133430488830a86 0x1c36390896f0e4e 0x19062e786410a1d) (w 0x25c456c2f507d9 0x257c3458955880e 0x1c4c44f871f12d2 0x23c4a4495f8006)))))) (q (q (q (q (q (w 0x47c09786cf0d16 0x1c544a7868b8e1e 0xdcc1c3866912be 0x256c386845508a6) (w 0x1c3639189c70e32 0x28724a7c34d1211 0x128424e495b8662 0x1884030872092bf)) (q (w 0x1902030c60710d2 0x14f4167823f0706 0x178c39084cd0a86 0x1c4c37787110e36) (w 0x1c9c39184eb0006 0x182c45b860710d2 0xfd41f986091106 0x120439180610e2a))) (q (q (w 0x18600187130e4e 0x227c1b98a0908ad 0x14840bb870a859f 0x178e23382f7093e) (w 0x115c310c68b1339 0x251431389348d17 0xe0c2e7861708c6 0x1c4438d868b06e6)) (q (w 0xabc2a1462789d6 0x18dc45e865b0a8a 0x24d22a2c70f0e4e 0x17642318545138a) (w 0xe0c2e788870c2e 0x1c2c313862108ae 0x1c4438d852107ae 0xfcc1fa848109d6)))) (q (q (q (w 0xc38982cf0e2a 0x178c3908727099a 0x18416787150e46 0x143a030c0030e26) (w 0xabc10282cf946a 0x9b415f82c3055a 0x1c3c33083b910a2 0x1c9c27586ef0e36)) (q (w 0x182444186110b86 0x1c2c310851d0e2a 0xb3a2a2c71f0a3e 0x8fc1dc84a50382) (w 0x150c29e84e309ce 0x1c6c2a28721099a 0x1c7c39384eb0dde 0x1824441860b116e))) (q (q (w 0x9b411f82be8a8b 0x1c6c1dc88510c82 0x1c2c2e184eb0e22 0x1c7c28e87150a3e) (w 0x198451645d98e1e 0xe0c38785d90a7a 0x1c9c31085450606 0x1c2c30488830c22)) (q (w 0x1c7c28e87150a3e 0x8fc1dc86408a8b 0x140c26689a2847f 0x13e41d4872108d2) (w 0x147438a85450e2e 0x18438f87270e46 0x220c38c89c70e1a 0xdcc46144f98c12))))) (q (q (q (q (w 0x25922a2c62108ae 0x8fc29e45d9874a 0x151438a423f8a86 0x1c7c28f851d0e16) (w 0xc389806109f2 0x18638689c70e32 0xd0a27cc32d1011 0x2344a445459336)) (q (w 0x18861a689108bc7 0x189e271891708b1 0x270c250889f06e6 0xc9619284b68cc3) (w 0x1c5c345c3311041 0x1c4c38c80610862 0x198438f46ef8006 0x1c842368517099a))) (q (q (w 0x1c6400187130dde 0x127a330c7230e4a 0xbcc377c3ed0016 0x1a2c23685170e3e) (w 0x10c438b866107e2 0x1c4c38c80610e4e 0xdc2330c7250006 0x19844df470d85ee)) (q (w 0x20dc49d46618e4a 0x1b3c17a890f00fa 0xfc421280b7019e 0x1ab42158a110752) (w 0x19840018713087e 0x18439384310e2e 0x256c4b6471b8e32 0x1c5c33080030e26)))) (q (q (q (w 0x1c6403087270862 0x2652404c71b0e2a 0xbac4dc482182ee 0xcac1d382dd0952) (w 0xbae38e8427084a 0x18a442f883708b1 0x24d238ec0030e26 0x117417b871d13c2)) (q (w 0x148438f870b1042 0x1c4c38c87270a3a 0x1c8c38d87150006 0x127238ec8090e42) (w 0x278a391c17705ee 0x40424e857d116e 0x1c8436782f702ee 0xbac23380b7019e))) (q (q (w 0xf6c38f870b1042 0xc389851d0a42 0x1c6c38a871d089e 0x10fc38b86ad0cc2) (w 0x10ac38c87270862 0xf041d6400380c2 0x113e1748a5685d7 0x112c330c91709d1)) (q (w 0x2974367471b870e 0x1b3c08e866912b2 0x1ab4001810d12ae 0x1c9c2188717087e) (w 0xa32001c71900c2 0x84c131406190da 0xe1c4ff844a8cd3 0x10fc0938a168d5b))))))))) (q (q (q (q (q (q (q (q (w 0x1c6633084588d9f 0xda38ec1990971 0x2f420c435186a2 0x7bc0ba84688e3f) (w 0x26c08547218366 0x202621f87428e4f 0x217c1c3885188ae 0x1cfc33587350b82)) (q (w 0x1cc2436c2c1026e 0xbdc17a873b0a3a 0x7bc385489f86de 0x1cfa488c1f303f6) (w 0x10c43a1494586fa 0xe624b4c88b12b7 0x24dc4b443998862 0x25b64a2872e92d3))) (q (q (w 0x70c1a383bb0471 0x70e07180e102fe 0x132c26684c70e79 0xeee0fe873e8473) (w 0x222a4b7c43f12e5 0x1cf24b9c2b1087e 0x7ec39f497f8366 0x1cac158843f1116)) (q (w 0xa6a4c9c1350d5e 0x2754395499b8366 0x106439980d30e52 0x4fa4cec0b7072a) (w 0x21a44ce83eb080e 0x115c30886070b86 0x4240868735087e 0x26763a186af008e)))) (q (q (q (w 0x1ccc1d485170e81 0xfc439a843f128e 0x5d41ca83ed0e76 0x1c2c0f78907001e) (w 0x1d0c4ce81f30776 0x42408680b70d5e 0x268e103873e933b 0x26ce218886313a9)) (q (w 0x1ca44d189b98e86 0x33439a872b0e66 0x424086899d019e 0x26fe00581ee933b) (w 0xeee0f983bb0e16 0x1aba4e2c4670991 0x1ccc445843f12ae 0xfdc4b489370e86))) (q (q (w 0x1cc40818735025e 0x24de046868d0136 0x10cc44582b10e85 0x1cd4090873107ee) (w 0x33406986af0e66 0x1a3404d89370e52 0xdc43974937811a 0x24de49b872a92d3)) (q (w 0x25a618b831f12d1 0xdbc1b8838b066d 0x271e21987348717 0x1cac488c9110e7d) (w 0x150a4f0c00b139f 0x278449b49e38556 0xa340cc81ec926f 0x156c39f81fb0e16))))) (q (q (q (q (w 0x1ca415181f3016e 0x42439581350d5e 0x150a4f0c66b126e 0x1cfc3a184df087e) (w 0x1abc39482a30e6a 0x24dc084872b026a 0x21444f0865f0cd6 0x4d4357810d0e6a)) (q (w 0x184433589370212 0x209a4f0c0d313c2 0x243c17a83ed0782 0x7ec476870a93d7) (w 0xe2e0f9838b0e7e 0x1cac1c5800f1221 0x1cf44b4841a8717 0x7b430381b310d2))) (q (q (w 0x7ec1be870b10a2 0xe2c397800f0e7e 0x1cac08680b701b2 0x4d435789c703e6) (w 0x1cd44f08733139e 0xe2e33589370212 0xdf420c886b10a1 0xfac39f872f072a)) (q (w 0xfc41fb873113d6 0x4dc34680b70e72 0x1abc4e3810d0e6a 0x19ac49b8109026a) (w 0x13344bf82389223 0x264c2a182398e16 0xc5c39f87430562 0x182443488830836)))) (q (q (q (w 0x36448884550c0e 0x1abc05b840f138e 0x19ac39a872b026a 0x244649b8109021a) (w 0x21441b9889f12d9 0xa8c16085c110be 0x244439980d30e52 0x1cac1c581350d5e)) (q (w 0x424086866b0e6a 0xe1c39f438b926e 0xe2a44fc45710a3 0x134c46d4911933a) (w 0x150c20c80e3003a 0x21a444182b11286 0x184430386090aea 0x7639b86f1113e))) (q (q (w 0x26cc35780cd0e51 0x1d0c39f8207003a 0x2144488873107ea 0x76081838b016e) (w 0x7fc101823508c9 0xa944c185410516 0x251c1ce839b0e86 0x33409987290d1a)) (q (w 0x156c1c580b70e6e 0x115430488830c22 0x158c03841ff803a 0xe5c36782410a8e) (w 0xb40708947073a 0x1154308857501c6 0x4fc05187430562 0x1cb439881ff0d5e)))))) (q (q (q (q (q (w 0xe2c02380b70de2 0xdfc4ce401d803a 0x1ce400e89eb0e5e 0x764ad81030716) (w 0x4fc15189a310d9 0x34c06787290d5e 0xe2c023801d0e66 0x1abc4f68728803b)) (q (w 0x4241dd895701a6 0xbc0a6402d8716 0x2a413a827700e6 0x4c2b1804b015a) (w 0xc8418c85510a8e 0xc5c1b8872f06fe 0x251c20d839d072e 0x15b4434802d0e66))) (q (q (w 0x115430886070ac2 0x2dc39b86f10e5a 0x341c583bb00fa 0x1a3404d873107ee) (w 0x4e00e8109011a 0x2024357402d92b6 0x4c016873312ae 0x4e39a872b003a)) (q (w 0x1a3200ec12b0e55 0x434084801d011a 0x1cea009c38b0026 0x128424e801d8a3a) (w 0x81c006800b09d2 0x182c45b83870e56 0xfdc083810d0896 0x26c398808d0d1a)))) (q (q (q (w 0xb639f80130216 0x341b9836f12d9 0x1562017c0130216 0x273c395843f0562) (w 0x19ac09a86af0016 0x41c086802f005a 0x1d0c009810b0136 0x155c47f40138e6a)) (q (w 0x1cba017c2c1005b 0x30c2a940478086 0x8ec2a04071817e 0x2752051c2ad057e) (w 0x7c2054c2a510a6 0x4ae0ba849f0982 0x31606080c50aa1 0x7fe22b886b082d))) (q (q (w 0x80e14f8275057d 0x90614c82450535 0x140a151c45d14bd 0x1cba18cc3cb0782) (w 0xf041d543218076 0xe5e00986d08717 0x7c21cdc06f08c9 0xcda0dcc1ef0372)) (q (w 0x21ac20a439d8696 0xcca1e5c4550777 0x56a2acc4c5069e 0x2402c45638e72) (w 0x89c28985048aeb 0xba617482dc8d9f 0x2026134853507d9 0x214613984070d35))))) (q (q (q (q (w 0xfb2429c3e3104d 0xbac1f6486d8016 0x109c1e1840c913f 0xdc41b6830b0852) (w 0x140c124822a8617 0xa04132440d8a12 0xe761ce836e91b7 0xc8c1f6491186e2)) (q (w 0xea4284432386de 0x140c1248508926f 0x8ac28449578752 0x23e24abc3a912ae) (w 0xb44ea46238c46 0x7cc0f6402d840e 0x6e24b4c2c312b7 0x5cc134497f82e2))) (q (q (w 0x264e04d89ea9307 0x1cd24cec12f0d31 0xf041f6485190a2 0xa224e3c2f5121e) (w 0x272c26145af8b5e 0xbcc24f49cb8992 0xbb617682dc939f 0x116e47f891708b5)) (q (w 0x1f3a4f0c5930a9d 0x270e23c847b1386 0x25024d8c1fb1361 0xc8e17989010646) (w 0x7921e0c3c110a5 0xbcc24e459b8b36 0x27b601e867890a7 0x137200cc0510031)))) (q (q (q (w 0x7e44ea405183b2 0x188e31188fe83f3 0x42a4ffc38711fd 0x2641344a058132) (w 0x7c4149826a9413 0x13141a784c89417 0x1e5c01e8680869f 0xf402186669437)) (q (w 0x1b6401c8672943b 0xe042744a1d943a 0x189e1be86269443 0x1af2511c0430dbd) (w 0x4743374a2d8562 0x1b7251ac7670daa 0x43434c81190212 0x1bb40668104946f))) (q (q (w 0x10cc35486cb0232 0x11640868a370862 0x1ada51bc37d08a6 0x28ee3a486d90172) (w 0x1e72523c43f08a9 0x1d82527c7330a42 0x10841994a5183f6 0x295e149834f0992)) (q (w 0xd3c26280510531 0xc44189853880a3 0x1d8402186d48623 0x140c52b80508627) (w 0x3f40d34a578a0a 0x29663ec815a81fb 0xa6a52ec75302b5 0xa440f64a5f81a6))))))) (q (q (q (q (q (q (w 0x29860b881f08523 0x56a531c6e302b5 0x299e3b48a65835a 0x9aa534c76902b5) (w 0xa62535c1710126 0xbdc0084a6d91de 0x29c6233849e94df 0xa52539c4670931)) (q (w 0x62c0f44a758496 0x6bc0dc4a778322 0x6b45364a7983e2 0x29d61218a7494db) (w 0xdfe1bf83870f2d 0x29ee21884330d95 0x140a53ec17103dd 0x118a53fc3eb0a5e))) (q (q (w 0xd9a540c5550c32 0x3c44f4a83863e 0x248c19a489f920e 0x5c413543358852) (w 0x2a1621889468853 0x1ef2543c03d0cd5 0x29ee53d86bb087e 0x2a2633b803d0f15)) (q (w 0x1ab2545c0d30e4d 0x59c0f74a8d899a 0x2a460ba81f0951f 0x2702549c00b1059) (w 0x29ec45c49c18a16 0x2a5622e84b89173 0x7ba54bc4cd0dcd 0x59c0f34a9982ea)))) (q (q (q (w 0x74453141678416 0xe3c16983909537 0xe461be8456871f 0x109254ec31f0835) (w 0x52c10f4a9f81a2 0x15442c885a502c6 0x794144828d00d6 0xaf42dc880f0b5a)) (q (w 0x7c14645918342 0x16442dc8aa18b5a 0x2a8215ec1a1057a 0x68425c45918342) (w 0x2a8e21886dc9543 0xeaa552c4ab0931 0x2a6a553c2dd065e 0x263c1a78a0d0956))) (q (q (w 0xbe417882dd154e 0x144c28884670dc6 0x298c25589629537 0x9a4115496388ce) (w 0x263c249852d001a 0xb741a789630362 0x142428985110dc6 0x1484368449388ce)) (q (w 0x2a6c17884928a5b 0x1414112852c85e3 0x14cc134449388ce 0x263c282822b0a5b) (w 0x6c452b496388ce 0x12ac2498a6312c6 0x1b6c007800d131e 0xbdc23382f105f2))))) (q (q (q (q (w 0x1b3c0ba81b485e3 0x63c0e88a630927 0xbc44068467093e 0x127c0aa849292c7) (w 0x25aa249c2f108ce 0x14ac16e832f10da 0x16dc28286510952 0x6c44b18a0d0dc6)) (q (w 0x127c0c7849314c6 0x14ae178880d08ce 0x14222dbc5b7093d 0x298c0d885b70a56) (w 0x119c24f818f0926 0x21ea249c2f1101a 0x203425482dd0bb2 0x119c249834f05e2))) (q (q (w 0x8a42db452b8dc6 0x12a416e86510a56 0x203437184dd02aa 0x124c1a784c505e2) (w 0xfdc3c442f188ce 0xfdc35144938d2a 0xfdc3e4452b8f8a 0x8bc13145b78d4e)) (q (w 0x25ae0cc81e692c7 0x1b9452bc2f10dd5 0x6540c781ee9537 0x160e0878582831f) (w 0x2a9e21584251171 0x129c30d858f02c5 0x4c436f461b82fa 0x131a423c8470cce)))) (q (q (q (w 0xc843354aa98332 0xf961f2838a8643 0x28d24c0c47b1301 0x27c2144847908e) (w 0x28d609a81088853 0x19022f7c2c90bdd 0x50c07e464188ee 0x25ce094897281fb)) (q (w 0x11240cc4751031 0x294a022c54d0abe 0xcc4185454d82e2 0x157e18f891a8617) (w 0x2aae304888311f1 0x1d92556c4cd0971 0x48c3594aaf819e 0x2ace04781049563))) (q (q (w 0x129a55ac1b50989 0x5c45044a139426 0x19e41c0878c956f 0x2aee11282629573) (w 0x2af6262834f09b9 0x12f255fc31f0839 0x25c1324ac1863e 0x2b1623c815a9587)) (q (w 0x1452563c22302b5 0x6fc5214515878a 0xf1c1e2824c9487 0x2b261d48502878b) (w 0x2b1a555caab0721 0x2b2e14d8299056a 0x992566cac71311 0x2b3e005816b158e)))))) (q (q (q (q (q (w 0x1742568c91711fd 0x6b40f84ad3940e 0xfbc186890895ab 0xbe424e490987d6) (w 0x251a56cc46915af 0x7542624adb825e 0x88c1314add957a 0x2b860b281ee95bf)) (q (w 0x2b1a571c17304c5 0x2b96132826902da 0x270620c89c10a81 0x1b44573c51f0dc9) (w 0x1bac17886e695d3 0x2bb604e898295d7 0x2bbe13d827f1589 0xb72578c4cd0d45))) (q (q (w 0x1a7c0ad48a19142 0x1e463c8815a8d3f 0x2bce3c6831f0f5d 0x2bd6341803d0f31) (w 0x1a5a57bc51f0fc5 0x1aaa57cc0890102 0x1d2a57dc0bd018e 0x2bf634786d30106)) (q (w 0x2be434680830e61 0x45408c867895f3 0x2bfe3e0815a822b 0x12ea580c7cf02b5) (w 0x24242124b03862e 0x1fca484c3a91246 0x284218ac30f062a 0x109447e8315129e)))) (q (q (q (w 0x6cc0c443158752 0x2c1e294894c960b 0x7924f6c9ed0f19 0x241c4164b098332) (w 0x288c3c64b0b8752 0x2c3e0fd82c0961b 0xafa046c08d0215 0x7b2588c273022e)) (q (w 0x135429f4add95ba 0x141430c850b0aaa 0x6a2589c45d028e 0x6a6144828b004a) (w 0x2c56244817d094d 0x190a58bc5fb13d1 0x8d410f850f0b4e 0x146c29087aa843f))) (q (q (w 0x23dc3fb876e8b4f 0x2a862668aa08fef 0x106a58cc2290a0d 0xdb43c44b1b80c2) (w 0xa2424688de963b 0x84c114874b054a 0x12c426187a691bf 0x12c618b845d0996)) (q (w 0x139c1b9837d1639 0x5740f2880f0c66 0x237c282852904c6 0x7ec3d6879f08ba) (w 0x12c418b87630f52 0x12d426487a68963 0x12d618b845d0332 0x18363c4860d13a5))))) (q (q (q (q (w 0x12c446fc51f0e61 0xdf430644b1896a 0x1e2225ac7a906e6 0x1b6a306c4c30662) (w 0x10e42e7497992f2 0x2c86198879c963f 0x2b7232cc2ad0cb1 0xa943a58b238366)) (q (w 0x47c4bc8696964b 0x210c36d4979821a 0x2c9e34b810d023e 0x9f45664b29825e) (w 0x9f63d184c50362 0x6aa517c383145d 0x23ac1b741ab8042 0x2b360cc8b0291d7))) (q (q (w 0x190a581c1ed06da 0x2c0c3c44643940e 0x1b6c4a986b89657 0x2cb6086811f0252) (w 0x13942ab8b2f8586 0xdcc47587889663 0x1d2a475c4e312ba 0x2caa597c84f165e)) (q (w 0xec42a24b2b86e6 0xe143ce85cf0862 0x185c2748a2f096a 0x145c3d581470906) (w 0x11743d08777054a 0x1ea43d687630f3e 0x22dc2dd88830f4e 0x6ac0f243b18b7e)))) (q (q (q (w 0x139c24284d50357 0x249c398448589d2 0x10c420a851f072a 0x166424284b50f3a) (w 0x13ac25881470c32 0x1d2c59187151166 0x203c43488b70762 0x1e7c22e85b90b7e)) (q (w 0xec63d387a90f5a 0x1eb4242cb2913a9 0x12d64a18b208963 0x147c45983dd0e61) (w 0x2cbc13684b10e96 0x1eb43b1879f0762 0x1e74011860c8763 0x14fc21884cb09be))) (q (q (w 0x6a411a85410963 0x18642ef8599140e 0x120c2458a2f0c2e 0x145c44188b7028e) (w 0x16ec2df85ad1132 0x1e7c37d87a10b72 0x2c8c3a58b250402 0x1ea41d881fb0e2a)) (q (w 0x1eb422e87a70ec6 0x28bc25880a289bf 0x16b445b85e70caa 0x8cc11d81a90b62) (w 0x18642ef8599140e 0x120c24581470c2e 0x1d2c26f82bf0a2e 0x1c545928b231652)))))))) (q (q (q (q (q (q (q (w 0x1e9c1d881fb0402 0x1e7c22e86fb0f42 0x51e3d487ad0ec6 0xa944ea845111f1) (w 0x18cc47f86550b72 0x82410588848763 0x4bc4bc44519606 0x27541ee874a8963)) (q (w 0x170c597826d0962 0x120c39884e50c7a 0x13343b1879f0a3e 0x117c3d587a90f5a) (w 0x8ec32044b1828e 0x14fc15f843b0872 0x174226fc4cd11f2 0x138a2a2c43b0872))) (q (q (w 0x22f445b80491656 0x177e26685b90b7e 0x10e411d86430a1d 0x217c44184570a7e) (w 0x1836271863b0c6a 0x1e2432a88bd1605 0xdcc1c2837d09be 0x1e843bb82bf0c1a)) (q (w 0x177c59484cd0df6 0x137e0f981fb0e2a 0x1d2c306cb0707b9 0x120c39884df054a) (w 0x117c3d584b10a3e 0x1d8c3cf845d028e 0x2af20a3c7a90f5a 0xa2422fc1bb0332)))) (q (q (q (w 0x10ec58f44b18352 0x22140d784c489bf 0x14fc0bc84cb0c87 0x85428585131626) (w 0x13dc3d585c90a0a 0x1e843d484b10426 0x174c3d3845d0df6 0x51c23086190b32)) (q (w 0x16ec44185b90b5a 0x239414442158e2a 0x16b422e84f709da 0x12c62dd88830b72) (w 0x8ac0cc81551579 0x239628282130512 0x132c0ae8b090989 0x142c292853f0932))) (q (q (w 0x1eac2e4824f11ca 0x16b444182150962 0x11742dc85bb101e 0x11842e987a70f4a) (w 0x792258c74b028e 0x12c424245af8b5e 0x12163cf874b054a 0x6c40ae8aa51109)) (q (w 0x132c26a84c50356 0x16643d387a508ba 0xa140a384610c32 0xe1426f44b18f52) (w 0x24c134497989ce 0x1cc43298696957b 0xabc2aa827104ee 0x2cbc13682c1055a))))) (q (q (q (q (w 0x2c0e59686fb0f42 0x6ac13d82231355 0x1cc429f84d50962 0x18642cc851b09da) (w 0x1ea4142814708c2 0x11743d38b230e2a 0x12c44bc85429357 0x1c544d587ab0d9e)) (q (w 0x1e843bb87a91646 0x118430b87a708ba 0x14cc56f4979828e 0x2cc424c87310962) (w 0x5ec0be815d02be 0xabc38a85550356 0x25e43d48b23055a 0x16fc4078883116e))) (q (q (w 0xa1458185b90b76 0x1bec3d0879f090a 0x16643d387a508ba 0x57e0a384610c32) (w 0x1ea459181fb0e29 0x8540fd87a882fb 0x258a10ac15f054a 0x1cc42e4817309d6)) (q (w 0x2ca415f826d04de 0x7ec50387150462 0x1bec3d0879f0f52 0xa9410a84858f4a) (w 0x174c0af817d0e96 0x11743d384610c32 0x5d44ca415f828e 0xe140c28a1282fb)))) (q (q (q (w 0x1e8459788ff09ca 0x115a10ac4cd0df6 0x792230c3911656 0xe142e344b182c6) (w 0x23fc21d843909da 0x220c45b88f90a7e 0x258e16085bb0b7e 0x51c3d087771652)) (q (w 0x171a4bcc15f099a 0x10ec21c84ed060e 0x138447c853f08b2 0x17042ef888310be) (w 0x51c3d087770b76 0x2a02270c1f3099a 0x116211dc4ed0476 0x171e1c284e3060e))) (q (q (w 0x171c2a285890909 0x217c230843b0872 0x196c32e88bd116e 0xafc11d853f0caa) (w 0x7cc100820509c2 0x1ddc3cf8b2912f2 0x13340a386fb0f42 0x1d2c152815f0f52)) (q (w 0x1ac2a985cc890b 0xa2414684f704ae 0x203c2d6859103ca 0x1bec3bb879f0762) (w 0x6840fd82a5028e 0x1d2c242871502be 0x1b3c2d344858f52 0x19d430184510e62)))))) (q (q (q (q (q (w 0xdf41c384a10f12 0x22dc47f84e506e6 0x11742dc85bf117a 0x1e7c26681470f4a) (w 0x9c44a6873088a3 0x142c276823b0f56 0x51c22e86fb0f42 0x109c56682988477)) (q (w 0x10ac218879d01a2 0x22f4441823b0a7a 0x2cbc10a86330c6a 0xabc35c845109db) (w 0x25e414e82ad0562 0x1ea426681470f3e 0x23aa228c48502be 0x171c26f861f094e))) (q (q (w 0x22f445b885f08c2 0x14fc32a865b0cba 0x1ddc27082bf0476 0x7cc0af84cd0f42) (w 0x1e7c59682050402 0x1ea40a3848508a2 0x2b1c29982628477 0x1cc425f860302e6)) (q (w 0x6b430c84630a36 0x8ec15681ed140e 0x1e8c3d0845103e6 0x51c3d2845d0df6) (w 0x258a11dc4850f52 0xbdc24b4451899a 0x13941be84a10f12 0x11742df88b711fe)))) (q (q (q (w 0x13b426681470f4a 0xab415882af0d72 0x1e7c5968451053a 0x13340a387a10eee) (w 0x1c540fd848502be 0x51e3d687a90476 0x6aa0afc98b093d 0x1d8a11dc1e508be)) (q (w 0x14cc0af4147828e 0x22120afc60302e6 0x14a4289826302ca 0x6bc14482130a0a) (w 0x1e944598add0332 0xb042dc85ad02be 0x1eb45918b250e96 0x12e20afc79f1652))) (q (q (w 0x139431988bd11d2 0x114630181730942 0x10ec21c837d11e5 0x2544014845f8862) (w 0x24d425c88f911fe 0x16fc45e8883116e 0xa944ea83b10b76 0x18344594461899a)) (q (w 0x11443d284610e96 0x2ca40af87a7099a 0x1e843bb879f0f5a 0x190a0afc763028e) (w 0x14fc24c84cb02d2 0x239428585250a26 0x220c28f85a70f4a 0xb042dc85bb0b5a))))) (q (q (q (q (w 0x1cc45918b250e96 0x11463cf8b290f5a 0x23e447f85c708bd 0x22dc42f802908bf) (w 0x170449a84b91106 0x275445e85bb0b7e 0x1e843bb82a50762 0x1eb4266879f028e)) (q (w 0x22dc42f845e88c3 0x16ec2df85c11106 0x126222fc4cd0582 0x9c459884a102ea) (w 0xa422f82ad1486 0x1e843bb89350972 0x2ca40ef81470df6 0x284a242c74b099a))) (q (q (w 0x1394138826f055e 0x18cc59782c10b8e 0x18a445e85c310be 0x1e8424084850c56) (w 0x12162668b290df6 0x1184242851f0f49 0x1eb459484510f4e 0x1d8c0af87310f3e)) (q (w 0x31c590878882bf 0x2dc50286db0086 0x1b42f744518152 0x10542a083b509de) (w 0xcc43ce84311286 0x1e841c2837d0f12 0x220c2dc8869062e 0x12643d244858b76)))) (q (q (q (w 0x13860ae84a10912 0x7c03683b30ab9 0x11543ce8943082a 0x12143c4853b0662) (w 0x1384274838506fa 0x21a445b885f03ca 0x16e42df85c1101e 0x134c37d87a10eee)) (q (w 0x130c18b84c50332 0x28cc459401f8996 0x203c0f284b102ba 0xfe440c44ed849e) (w 0x13b4303845507f6 0x1a5c13b854f0b1e 0x9b4156853b04fa 0x1d2c00f8b2f0582))) (q (q (w 0x1314261819908a2 0x1e843bb84cb09aa 0x1e7c59487150df6 0xed4277864084fb) (w 0x10c420a82ad0a7a 0x13243ce8317090a 0x7943c481991376 0x13841b9838306fa)) (q (w 0x217c27284e70b8e 0x203c4348883116e 0x16e42dd85bf0b82 0x250c3ce44518eee) (w 0x14418b80b701a2 0x13b2277c79f0992 0x7940bd854f0b1e 0x203c43484ef0332))))))) (q (q (q (q (q (w 0x13b613686fb0f42 0x173c29e83b908a9 0x6141c1814d09be 0x19542e384e509ce) (w 0x1ae427686070c66 0xab415882af0e96 0x114459782c113aa 0x1ddc3cf8b2904fa)) (q (w 0x1d8c38a86fb0f42 0x2cb43a5427d82be 0x95c5978289003e 0x13140cc81e504a6) (w 0x16b4407879f0996 0x2cb4472874a803f 0x139431e85c30582 0x7c4c784a10a4a))) (q (q (w 0x169c3cf87150b5a 0x7e398851f0f4a 0x2cbc1608273164d 0x1e7c398801f0b72) (w 0x12ac0d88884803f 0x21a4228c98f09de 0x167444e845089db 0x94c2a785930476)) (q (w 0x13b42dc8b2f04e2 0x147c2d387a50d9e 0xac4157874b0d72 0x1e7c00f82ad054a) (w 0x1e9c38a86fb0f42 0x3444eb401f8e62 0x1e9c13e801e8477 0x1e2200fc15f0ec6)))) (q (q (q (w 0x5dc18f849f05ee 0x344459879d0f4a 0xac414c88390d72 0xa40cc845f053a) (w 0x1e843bb89350972 0x11843a584cd028e 0x20e213ec79f1652 0x284c0f288b30332)) (q (w 0xa7415682af09c2 0xb0427285c7030a 0x168442f8633165e 0x18ac31488bd0b86) (w 0x2ca4230874b04fa 0x133437d87a10f3e 0x7c0af87150ec6 0xc7c386878884fb))) (q (q (w 0xa6435c80d10f3a 0x2cb422f829d0562 0xa43a5819908a3 0x24d455084b9062e) (w 0x13340a387a10eee 0x85415782c089c3 0x2cbc3a5826f165a 0x22f42e186330762)) (q (w 0x1e943cf84e10c56 0x7c13e87310a3e 0x7e0af87150ec6 0x57e2a7858f0961) (w 0xdb200fc01f0f59 0x9f61b988a50982 0x1ae2258c1731059 0x10c421f879d0476))))) (q (q (q (w 0x1f4053423b8856 0x6140c3826b00e6 0xff41098217043a 0x159c2fb81a9094e) (w 0x15142c485970c3e 0xc1c21f843909be 0x116422b84d309aa 0x15ac152893909ce)) (q (w 0x217c2df88b70b7a 0x1e22039c9d50b82 0x1d2a053c37d04fa 0x2ca40538073105a) (w 0x22cc23581730f3e 0x16b43d087770f56 0x2bba039c7150f4e 0x20d42638539035e))) (q (q (w 0x10e452487890662 0x132c26983f10856 0x1e7425084a3090e 0x24e4273845908ae) (w 0x1e943d087771366 0x170442f85bf116e 0x119c3cf8b2913aa 0x121458e40a78f4e)) (w 0x61e1b9838306fa 0x2ca415289d5014e 0x53c7a70f3e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(9,12215115830),(12,7711639835105849180297),(14,126456051720246),(15,1017931171113910320),(17,827043686533867342118183862342),(22,309519165923712737481087778833),(23,309519165923712737481155018784),(34,23576488659887274332389386),(35,927841582420713503),(36,111225787599529900205940815),(40,1058470169796755610),(48,1562782060006162458),(56,15089733922307694649371),(57,4605433314548938416335765200791857926855065646),(70,10671571097),(81,114859759342597481028821024),(83,30511556528836169613427263062173730423374214553648),(84,37781330205425513064038426),(98,14942272563556993196059),(126,19949416053143706691321866),(138,79167052046361),(149,1058472919649796271),(163,14362107990),(166,14905419600110310195234),(175,411078048925814595148352666896638757109794),(177,1324114369164148775),(179,96218677321873),(190,127008761307311),(195,6511235379272793879177448464719932),(196,11745444009),(198,13577312604388260962352),(199,15637799081),(201,968387731217784982),(211,10994520702001000833034),(213,747805852612901954708832616486),(220,128655344132262),(225,212523165492200682788326650029407069528578917757329434),(252,96718677547955175890878481),(255,240188176272891670371462545434),(257,11806208973589042167833),(262,11879694480),(263,309519165923766794971811274812),(266,33618106069145009582322096114794204290354862489644),(268,2028404386284037923462673126932490),(269,11585073225236054728730),(271,4317051569788667977746),(272,11289920815357093109778),(284,500184299868538469886584078382),(285,581896503633272400235494875222),(287,63140865383266934065693321275441217602),(288,102816485294234),(316,824258249557745814),(323,109411771653769707727052827),(328,851283145722814619),(337,127006881423459),(350,1271288134118283426971757827006145081196797986),(359,289712427268365146958739079202),(360,14794739153262386675778),(368,133604757168309),(370,827042477460455760500823244872),(372,8523422699330979070151),(373,133055538471123),(374,8523422700980582056135),(376,1094503917570736158),(381,8597223194671707512982),(384,133606435258599),(389,1058471271456170138),(392,134154445988024),(393,113260301385775),(394,8966167083895043580058),(396,133605831155925),(397,6494033124652764766344),(400,927841588460568607),(401,1040456872678252694),(402,7343049349592778218679346689310730),(403,12175328513094859710474),(404,12175328519691929477130),(410,1053962723422486682),(415,1504253408134668358),(417,9003105606939157643476),(423,129207784546474),(424,111611974123661),(426,1044962122311065769),(430,101167352135847),(436,1040449725382910154),(447,113256207884305),(453,119861331804371),(454,1026937277300465809),(455,14027440272),(456,12987016787981905813536),(459,12214255646),(460,309514329630174497402702397472),(461,282280555164959807612756787240),(462,1053962173465321670),(463,8966135552647921811606),(464,12470512451469814947858),(472,1020100375472462402827751743536),(477,1589821252104241226),(480,1026940026482221263),(482,7859263338288086687922),(485,29319845736440270149992480),(489,73752592536779443454320793),(494,133603213639863),(498,119861331779735),(514,1026940026482163865),(517,125358889861273),(518,1094498968359354550),(521,1094503917571203273),(532,118209782366383),(544,2028478672963555933725056765018140),(548,14832844956),(549,12987016787981636993041),(551,127008761307337),(552,11601395974348995787862403775376756076072212444705891094495242),(557,2535581007247682056356713288040480),(559,1393950400318465135298120220238428231199621130),(560,529872492916537448010896244768),(561,194621209362531),(562,282280554095039643588122443794),(564,15705358563),(565,16242229475),(566,16242262243),(568,26296350451642499535708185),(578,436961609539799465611248144405375297880124),(585,7896134288640320413774),(595,1621353597059530792),(598,128108541313192),(600,1058472918575931567),(602,57493877713855375860888194889378512922),(607,127008761110697),(619,2515288693821595292415957181939756),(621,15906717868),(622,15906472108),(623,122408351372412926619615298),(636,129206509478033),(647,1675403390463148084),(650,134706416476340),(657,1751962934055714870),(661,1053925882802675799),(662,128105386918038),(674,123315045737123898500644930),(675,1751936541212688394),(676,1860046026913169450),(677,1769950939722170378),(678,1089973376687399062),(679,14315123789751604543522),(680,1823994135250616330),(681,1842008533760098314),(682,15089887040847405711394),(683,3023169),(684,8670987648019868508330),(685,3547451),(686,247613398103517356855681761290),(687,37782916841612276182507549),(688,3547409),(689,819754099772031030),(690,1094492919501881527),(693,3449113),(694,3547417),(696,3416349),(697,3514653),(698,936858134638633100),(699,3383583),(703,3514655),(704,3547423),(705,10551785325185745502233),(706,14647165183078376472610),(707,14794739135668052885538),(708,14499591248083033849922),(709,1801502529956790326),(710,133606032556210),(711,3186983),(712,15237492523033526919179),(713,3186987),(716,3350827),(717,1445681871819456550),(719,3481903),(720,3547439),(721,264949393987766175309473579026),(723,16242098231),(724,3383607),(725,3547447),(726,3383611),(727,18136064235226508149735462),(730,3121467),(731,1089954680358510679),(737,3547457),(738,3187015),(739,111234162421339913628229664),(740,1765473732937826358),(741,14647165200672710262850),(742,1837531326975754294),(744,15052993570294320398402),(745,3219811),(747,3285319),(748,133605831139541),(749,3219787),(753,10671562897),(755,3481935),(756,3514703),(759,282280555275775397087943393298),(762,3383639),(764,2842945),(765,2842911),(767,3514715),(769,1044962122311065775),(770,2842959),(775,11585118278274758623261),(777,133605830877365),(778,102266997989527),(781,472934040799199271),(782,1094478076094898330),(784,1026942225236975816),(785,37783101309053563100954672),(786,3416427),(787,34156139369260888915304480),(792,37783211994004011390222362),(795,3481963),(796,32342381650910976496230442),(800,35365286459720864111280180),(802,1053945129088696474),(803,34156139261156903793066016),(804,1382641371768307722),(805,101167351906343),(806,10738720795),(807,133605831188693),(808,133605831123122),(809,127005942538393),(811,10551929453568162258970),(812,123617277192009961460531234),(816,1589832797848731696),(820,101167352037427),(837,129207314866383),(847,810742502202212376),(854,34156139337730741036646417),(871,133605830910133),(887,1040455773233799366),(908,34155991763778153507848224),(909,34155991763778151360233489),(910,1630397080600928354),(911,12765561280206010277917),(912,1022419931562893483),(913,127558852665527),(915,14429708442),(968,927840490828922958),(1017,1094495120471548102),(1018,13429788191944845393964),(1019,95667175694383),(1020,12322934001327489499206),(1021,125359158403281),(1022,13893189713),(1023,1035914785378320431),(1024,2629919),(1025,1445673074652561430),(1026,8707921672962785788108),(1027,10551947470165694996502),(1028,968382783818088598),(1029,837722313356206107),(1030,1094503917638443206),(1031,3383599),(1032,12986944725439260139551),(1033,1589788262728417302),(1034,1035907085978312785),(1035,16309330098),(1037,12214730855),(1038,1058466873409683663),(1039,100615380738099),(1040,127008761307319),(1041,1094495670428688586),(1042,125358889951436),(1043,1026940026280861894),(1044,113813212455110),(1045,2974049),(1046,129205167055014),(1047,11142297321521979711530),(1048,103366643630123),(1049,101167352111254),(1051,13893156945),(1052,1094478076094898346),(1053,11806425149669892284448),(1054,981870488190722141),(1055,702623118883528763),(1056,101167351095319),(1057,10738720921),(1058,1026938926232289433),(1059,10604380193),(1060,127558852591791),(1061,118209782210714),(1062,1094498968695120022),(1063,11806479192865622130736),(1064,8006855301971831169081),(1065,1044962121573064870),(1066,309514328670813196232205615135),(1067,7490080713748104462364),(1068,3121505),(1069,118208238706841),(1070,968361891486449817),(1071,3514721),(1072,2892097),(1073,1445708812874547232),(1074,29319845686869884500394006),(1075,3121473),(1076,3383643),(1077,2892123),(1078,118761685827751),(1079,3416379),(1080,2580767),(1081,3121499),(1082,118208171548817),(1083,1414228693312036890),(1084,14362787904),(1085,117659959279646),(1086,12214829143),(1087,1040432131183337622),(1088,2892119),(1089,3416445),(1091,14315123807345938333762),(1092,98967590600828),(1093,29319845722916825407553568),(1094,1062978718233223343),(1095,16242098240),(1096,12214599767),(1097,118209782218911),(1098,1094504467595583658),(1099,127005875372207),(1100,3383631),(1101,29319698112943136233275424),(1102,3416411),(1103,1089990971020861590),(1104,8412683688093633077452),(1105,1044962120432017583),(1106,127005875364010),(1107,85766269542459),(1108,8486340029205837258813),(1109,8929061886975671803965),(1110,118761685901462),(1111,116560246309013),(1112,981870487116439579),(1113,16242098279),(1114,119310904770704),(1115,3481969),(1116,14631010397),(1117,14295900304),(1118,3383659),(1119,15503851727),(1120,34156139382775536758947882),(1121,14430109903),(1122,968361341596418201),(1123,2974017),(1124,1418692713071067178),(1125,8966176069101918019757),(1126,102816753819802),(1127,102816149790893),(1128,120409073909919),(1129,1445688469694595098),(1130,19647258443769736931311642),(1131,1094477526070509718),(1132,247607957051759260403119570954),(1133,100617260572822),(1134,13960339607),(1135,117659958829142),(1136,1418669620776599584),(1137,990912328639144095),(1139,129207314800838),(1140,11745411115),(1142,129205167063215),(1143,12685009069),(1144,13355929156954310008879),(1146,95667175825457),(1147,79169199677487),(1148,14020088508102268911676),(1149,972895730905194646),(1150,1094495120404332698),(1151,13577366650333239574576),(1152,127008023109834),(1153,702630265642000443),(1154,118211594215574),(1155,14430126247),(1156,8966144560948835467414),(1157,118761685573782),(1158,99517681959056),(1159,118211594543254),(1160,128657491878086),(1161,1094477526070542490),(1162,11806479192865622130720),(1163,3023201),(1164,1094495120471548054),(1165,4612172457219889520669),(1166,1094498968963555482),(1167,118211594494102),(1168,995408229403074696),(1169,120410617782426),(1170,10551929440923711389721),(1171,1094498968359362743),(1172,27808651491856696322809878),(1173,127007620407462),(1174,1292566082363932698),(1175,16617114724944771795730637837180223498),(1176,8634067138824709456076),(1177,11806479192865420607517),(1178,13356005721448725102666),(1179,1094498968963571890),(1180,309519165813032273038830600224),(1181,29319698112917294823981078),(1182,10551803340134145040406),(1183,68916704768358342830153928),(1184,1040449725517127830),(1185,12765709902292852490266),(1186,819708463931842614),(1187,29319845736440270149648410),(1188,87421443293329),(1189,120410416455825),(1190,1099011914909311159),(1191,1026942225639629000),(1193,102815075917981),(1194,118211393020057),(1195,8966135553749580988598),(1196,120407194837137),(1197,11745443889),(1198,13577312604388730871887),(1199,127006881923177),(1200,1873550777474809888),(1202,133605831123154),(1203,130306021105866),(1204,11806704430571753766944),(1205,96768768655403),(1206,927841585306673206),(1207,37782510927659966457446429),(1208,1562802403186180128),(1209,4612122915974116933661),(1210,10671570977),(1211,8377170021389043374715695199281226),(1213,14497276114),(1214,15503999081),(1215,128655344197807),(1216,128108541313191),(1217,1040432681274695830),(1218,15680295474736128606282),(1219,240187873930747283524966146070),(1220,12349530290),(1222,13356171447),(1223,15571149026),(1224,240188176272891670370858786847),(1225,125358755668127),(1227,13892198475),(1228,936836693692129420),(1229,1058448728716075162),(1230,8043465016613079097377),(1231,8523422702080295076047),(1232,133604757135541),(1233,819690869933613073),(1234,12765561280205473407007),(1235,1058466873409683661),(1236,121509995208909),(1238,10671538203),(1239,1040450275608510671),(1240,96718234826095207838384153),(1241,309514329630138468605683433504),(1242,133597307232307),(1243,127005942538390),(1244,3691638735738239548982752413351968),(1245,129207314809039),(1246,14429716639),(1247,11812593815),(1248,7708172377343631389729685710012442),(1249,125908511481958),(1250,1094503917571096746),(1251,118211795869846),(1252,127008023134358),(1253,1058470170803519662),(1254,27808651527870649867649046),(1255,1040455773166624934),(1256,129207784677578),(1257,1058470171944542412),(1258,11806479192865622065184),(1260,12282232991),(1261,990912328102273183),(1262,1878069771875745852),(1263,13577366650333239771216),(1264,11031603344631304355874),(1265,14020088505352482938909),(1266,134155989614649),(1267,34155991687204313848217632),(1268,12765709898993713274909),(1269,125358755668118),(1270,113259362123823),(1271,12766097217358431739983),(1272,1932097572630626384),(1273,972895731106177177),(1274,1558361475721683018),(1275,282280554205729115229634494482),(1276,454634191891773956306766173656031850725442),(1277,11806353092076122865689),(1278,1878069771875745884),(1279,111225787599529899735777297),(1280,1558361475721682970),(1281,8412701696994047139994),(1282,12282224794),(1283,123616834470152191827386402),(1284,101167352037535),(1285,6899906538517589876886),(1286,1094504467595583690),(1287,127008023134391),(1288,133605361385687),(1289,259998239548003133278107533346),(1290,1715924790516842528),(1291,37783211944482009621430304),(1292,1445708812874612768),(1293,113259362254895),(1294,113260302041135),(1295,127008761258150),(1296,13577312602188029493265),(1297,86867861692463),(1298,73450951463264434129682638),(1299,118211594469399),(1300,127008090284182),(1301,777500098112323837167787278395),(1302,702630267789516861),(1303,13577366650333038387277),(1304,120960977158219),(1305,1094477526137757862),(1306,87421711728785),(1307,7139947978865406967813683114868815),(1308,1026942225773822109),(1309,7600896314770914394139),(1310,2150183021712667094620374800023562),(1311,127008090284191),(1312,127008157253798),(1314,118761685827743),(1315,12987070831177165439005),(1316,454634856505781752285016908601761049657410),(1317,87421711761553),(1318,37782916796570231252451357),(1319,119861130215514),(1320,927803650880184367),(1321,1089973376687325334),(1322,1089998115900416159),(1323,1058472916629209118),(1324,1089970077414260850),(1325,12987070831177098764368),(1326,837768498281513018),(1327,986391134678106271),(1328,12282355882),(1329,810742502202261534),(1330,8412557569709665771688),(1331,6899893027719043416128),(1332,98967590600768),(1333,100617260753049),(1334,102816082665626),(1335,1040445324517359752),(1336,1094503917571063974),(1337,1094503917638443174),(1338,102816753819818),(1339,101716571013289),(1340,102266326851750),(1341,119857237205085),(1342,12282364079),(1343,8966135551550222180502),(1345,12322906976431257542726),(1346,37782510941183411468107802),(1347,819734302320672815),(1348,981897978128842799),(1349,120410953179295),(1350,309519165923789311318398599185),(1351,11812593833),(1352,15503581354),(1353,129205167054999),(1354,1630427866926506026),(1355,8633787863964255625246),(1356,15503589551),(1357,1058432781501906974),(1358,12765628834750780792858),(1359,990912328639144093),(1361,8043492053604476100638),(1362,127008760996006),(1363,115459191160925),(1364,129758144315435),(1365,309519165923789313519502458912),(1366,13356005721448725102634),(1367,716158662817300544),(1368,702614872478982169),(1369,824246703410593945),(1370,8707921672960638042284),(1371,101167352111263),(1372,927820695659610193),(1373,1094475876803190950),(1374,101167352037529),(1375,12765628834200420999194),(1376,13355924648408021327914),(1377,968375087236792473),(1378,124806650757288),(1379,8412557571359201657000),(1380,1099011914909573335),(1381,68915671624569631903293594),(1383,8412557571909225906343),(1384,13023964328121953026096),(1385,18777373889419200718953653516160606242),(1386,102816082665638),(1387,127558852731046),(1388,1053969871388991654),(1389,240188176272918693068134367257),(1392,100617126535337),(1393,1040432681274720431),(1394,69823878640316744065187990),(1395,126454440845342),(1396,126456052301854),(1397,1040418382992457758),(1398,8523364137141049614495),(1399,124806986391724),(1400,8633760842366491402264),(1401,981897975645864011),(1402,1089984369185931311),(1403,133056342933559),(1404,963870386016215063),(1405,711654509138894875),(1406,7896044219949998620695),(1407,98967590600800),(1408,1035926881885814886),(1409,67963272227569975117583155594365771824),(1410,129205167055017),(1411,1094498966815842487),(1413,8966176086146227331247),(1414,113260301647919),(1415,11806425149670160719904),(1416,11806208974138932191257),(1418,197919140020263),(1419,10588994098295986184221),(1420,1099011913835569335),(1421,27808651491857247890653210),(1425,129207784399023),(1428,963823652343128097),(1430,7896048690010092216353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e411d8a490f11 0x128c24384d30862 0x1ddc27484e708ae 0x61c0d4c7a70f42) (w 0x16fc2e088b710be 0x6cc41c829d0582 0x1e7c59480a70e96 0x226403984670f4a)) (q (w 0x1e92039c7150f4e 0x29e28f85a708ce 0xca419882e50f11 0x17140cc819f098e) (w 0x172c44381e50bba 0x134c18384390c36 0x116422b879d0996 0x1ddc4d9893909ce))) (q (q (w 0x1e9c44c880f0f42 0x170442f85bf116e 0x61c3cf8b2913aa 0x1cc403982a513aa) (w 0x29c3cf8b291166 0x165c0d5419f8f4e 0x135418384df0c36 0x13a4273845908ae)) (q (w 0x16fc2e088b710be 0x1e2417e8022842f 0x10c421d823b0a8a 0x1e843bb845908ae) (w 0x6aa11dc5e10f4e 0x153c2ca858f02c6 0x22dc27481850b0a 0xab4157823b0c16)))) (q (q (q (w 0x85c58182c10586 0x203c37d87a10eee 0x1d2c3cf8b291132 0x85e0c3879e82c7) (w 0x130414c80b70969 0xa741b6823b862e 0xdcc434821704fb 0x85e3cf837d0f12)) (q (w 0x1e2410b827d0581 0x1d2c0b1837306fa 0x11ac3cf8b29033e 0x1cc403988691166) (w 0x131a0b1c7a7014e 0x29240cc87890662 0x132c269843903ca 0x1e7424484a3090e))) (q (q (w 0x26cc49c84e708ae 0x226440787a10eee 0x217c2df88b70f4e 0x27540c389d50b82) (w 0x1e943988073054a 0x58c233879f1652 0x6a2039c7a7014e 0x16fc2e088b710be)) (q (w 0xb0c13683dc830f 0x121414e823a833f 0xe0c1be878906da 0x1d2c0cf818706e6) (w 0x1e943cf8b2900e6 0x21a444c816308ce 0x1eb43d380a70e62 0x1e7a039c01f0ec6))))) (q (q (q (q (w 0x58e3a584611652 0x66401484510f3d 0x24d426683170972 0x11a40a387a10eee) (w 0x1cc0b187ad095e 0xa600f8763117a 0x1ce273853b08ad 0x1e2445f819f08d5)) (q (w 0x1d2c039837306fa 0x1cc459489d50582 0x1e9c053879f0f5a 0x181c2dc801f0ec6) (w 0x852039c0290c66 0x2cb416082ad055e 0x1e7c3d683b10e96 0x11a424086330b72))) (q (q (w 0x7c0148073095e 0xd2426b401f8ec6 0x1ce0f98a988053 0x1d8c00f81fb0e2a) (w 0x147c53e8730814f 0x1c540f980a70f4a 0x7e3b1801f03f6 0x130a053c43108ad)) (q (w 0x51e19889d312ce 0x6e20b1c9dd0b75 0x9b4334418782ea 0x4e402f419f82e6) (w 0x7e00f87a880bf 0x2a92061c0c30a8d 0x19441d541a982d2 0x6644ad42158a12)))) (q (q (q (w 0x150c259841a842f 0x220c44e89c08477 0x29e1c380a684fb 0xefc03183030ab9) (w 0x115c2a083470036 0x38c070810108aa 0x15cc2bf885f0caa 0x10fc14585b30b5a)) (q (w 0x219200dc2ab0172 0x2b4a031c0c70862 0x10cc38f43298706 0xafc128828a868f) (w 0x79412b82888763 0x16ba12bc80f0b5a 0x16e4427825104a6 0x30a12bc2a504ae))) (q (q (w 0xff62a780c3817e 0x129a01fc03f0aa1 0x71c27384e5060a 0x2be436d44338382) (w 0x10c4063827c88a3 0x2692230c0c710ee 0xb442c54485863e 0x72c0ea84c685a3)) (q (w 0x164422f84ba896b 0x16e445e81a1099a 0x117e15281fb0582 0xa2202fc01500bd) (w 0x1ac4fb44d58342 0xa2a26bc28d0512 0x15dc2d688071082 0x138606382c10b72)))))) (q (q (q (q (q (w 0x98a1aac19706a9 0xe6a122c2450496 0xc7c478439b8466 0x13be324822089db) (w 0x13de15982b50ac5 0xae2292c209119d 0x14ee14b829b039a 0x1e322a8c3830c81)) (q (w 0x7bc001455d8076 0x7cc0ae81e30acf 0x51403584ee83c7 0x11541ef881280d7) (w 0xf6c4e644ef928e 0x1502277c4ef07ae 0x136426345738862 0x163e10481ec89b3))) (q (q (w 0x13622c8c2b10d6d 0xdf434044d98362 0x12721bfc37f0ce6 0x148400e45958956) (w 0x11e02386d0803b 0x21434445978a42 0x1baa042c3d515f2 0x82c57045af8086)) (q (w 0x17160b78a1e8b7b 0x6322e7c0430dd1 0x245c1c8418d83f6 0x25722f0c18d0bbf) (w 0xc4a2fbc391122e 0x19841c8460d83f6 0xc7c4a1461b86fa 0x1a1421886768c87)))) (q (q (q (w 0x194655186ec8c93 0x19a636382b10fdd 0x19d61c888611075 0x1ada277c0c709dd) (w 0x10c36946fb807a 0x10c3a4470d8e92 0x1c7e28c86c88e2b 0x9a237dc6fb0cc9)) (q (w 0xa32398c15d04da 0x17042d982c103c2 0x20660b68a328f43 0x29ba41ac2ad00d5) (w 0x210600a809302ee 0x19a2442c37300b1 0x1ca2472c2bf1076 0x10c427748eb818e))) (q (q (w 0x9e013832689df 0xec2045c5690115 0x15e42bb886f0b72 0x4a40988664864f) (w 0x15a60bb84688763 0x23c625080490dd1 0x23ce28f851b1535 0x254615a82b314c5)) (q (w 0x258e3ca84cd0f2d 0x1a124b3c8610721 0x148435c4979807a 0x21f643e87ac9317) (w 0x7600e88df0f49 0x22cc3d285190fc5 0x1c7e38f86b88f4b 0x237e20480770161))))) (q (q (q (q (w 0x14f24cac1130d65 0x72c0ad49ab90e6 0x1bac28d86d09383 0x146c28b873a939b) (w 0x275c57b874093af 0x27de02186e693bb 0x1f9a521c5cf0f2d 0x1bb2531c7590342)) (q (w 0x1f7a478c6e711e2 0x23cc3684a6f8a2e 0x2a6e23e8ab49503 0x1dba550c65511f1) (w 0x1a42551c6a5025e 0x1a22552c11f0232 0x1a82566c11f025e 0x1a1a569c68d0a3e))) (q (q (w 0x1aaa56ec1190226 0x2b7656e86890246 0x56a56fc7d502b5 0x19ec0ad4ae18f66) (w 0x27140e88a0c8cf7 0x1adc21f879a95ef 0x1fbc21f86c69607 0x1aa41fb87ac9613)) (q (w 0x47409686889627 0x199c08c8662823b 0x14743da411d823a 0x14743f2412d8f3a) (w 0xfdc350479d8f5a 0xe2e1c589a0963b 0x1b1a58fc9630f35 0x150a590c6a50246)))) (q (q (q (w 0x1d82592c79b12c6 0x2dc4924b278086 0x3d41e780789653 0xdcc45f407981e6) (w 0x241648282689657 0x2cb63ae81a10fd5 0x1fb4597c5170fc1 0x1e4c28b87989663)) (q (w 0x2cd617983ec9667 0x126238dc1fd0e35 0x56a59bc16d032a 0x146436d4b398d82) (w 0x1f7c28e87a69677 0x1a941fb87a8967b 0x19941c386c6967f 0x2d0e47c87b89683))) (q (q (w 0x2d163f0851d0f51 0x2d1e361851d0d71 0x1d2e34783f70e95 0x1ae2526c4cd1499) (w 0x28225a4c68707ee 0x146400f4a0982ee 0x1fde0ef87f69697 0x21218ac47b0629)) (q (w 0x11cc5094085849e 0xa623a80289427 0x10ca00dc1130035 0x51410c41498292) (w 0x8662338502828b 0x227a219c12912dd 0x56a44fc09d01a6 0xf43ca41d183a2))))))) (q (q (q (q (q (q (w 0x72c0db496f8cfe 0x2d3e2ad828a969b 0x24f25a8c4cd0f89 0x43c35e40838106) (w 0x2d4e01d867c821f 0xa2a5aac1990519 0x19e25abc2ab0172 0x2b3436a455d8aba)) (q (w 0x18340f24b59954a 0x1d14097868e8c1b 0x166e2cd82c096b7 0x1b525aec5571075) (w 0x47c3554995932a 0x1b624cac9950252 0x1b925afc761023e 0x8425b0c76b023e))) (q (q (w 0x6260f68189096a 0x2aca25ac6051505 0x145c3b846058266 0x10fc3594b638ed6) (w 0x4d44494b658ee6 0x1b9c54e86d896cf 0x2dae327844696d3 0xec435981270cdd)) (q (w 0x1b8c08f8768824f 0x21bc15284608763 0xafc40f828a8dc7 0x299240fc5c10b66) (w 0x2db60f781f10322 0x243a5b7c09f13d5 0x2a6a5b8c9c7075a 0x99a54dc47902ae)))) (q (q (q (w 0x273c280849d0a6e 0x14de0fd84e484cf 0x1b6435b8b570e91 0x25ae0f9896a96e7) (w 0x11422a4c1990a91 0x13344fe4085810a 0x27f6103862288a3 0x2912176c2ed0fe5)) (q (w 0xa943114b7585ea 0x2de605b828a96ef 0x1d0c39f89390e51 0x12d625a8a9c96f7) (w 0x1fac3cd8a9d0f79 0x2d0e5a187b696fb 0x220c44e8b7d0832 0x17c40bf858696ff))) (q (q (w 0x275405181bd08ee 0xafc2a083b50742 0x1dcc266855e8be3 0x1acc3b2876d0ec2) (w 0x1bc2f8455f8ede 0x2e0e06384189703 0x1cac5c2c51f0ed5 0x1a6c08a86de970f)) (q (w 0x2d7c3c64115823a 0x1f1408f876c823b 0x2e2608f876496bf 0x1a5225ac0c70969) (w 0x29c139867310ea 0x19742e1885f057e 0x1cbc1528b250cbe 0x1e343cb878b0ec2))))) (q (q (q (q (w 0x1d8409886729717 0x2ae44fe4b8d8f1a 0x1f1c3e28679054a 0x4c43b249fd8ece) (w 0x4c433f4b8f8cee 0x95403384649723 0xa2c0bf82010466 0x156c4ea82bf100e)) (q (w 0x2c9432f85c30b02 0x1e2c3b080c7054a 0x2e4e36c878f0f2e 0xa944d2887311f1) (w 0x1ebc3e28af30dbe 0x1b725cac7670f8e 0x2d7c3734b899712 0x2e5e386800296bf))) (q (q (w 0x2c6a5ccc8691539 0xc7c58dc0bd0556 0x2e76086885a9737 0x2e7e569812f170d) (w 0x1a8a4cec99d0ec9 0x1a525d0c76d025e 0x11545c6812f0bc6 0xa94592865d10be)) (q (w 0x116a5c6c79b0ec2 0x116e1cc876f06fa 0x1f4c1da84d1059d 0x15cc2a1817f0e0a) (w 0xa94051891511f2 0x23e42668286876b 0x105422d83b50ede 0x18442e18a9d063e)))) (q (q (q (w 0x220c30388bd10d2 0x2d0a1dac4550c12 0x197222dc765054a 0x116c1be89f193e2) (w 0x4745c94ba38f72 0x1a42f84b938f36 0x201c5c182a5051a 0x1b9c381876d018e)) (q (w 0x156c4348883076a 0x181c30485c30b02 0x23e22f8c4550c22 0x47c374837d13e2) (w 0x21ac22949f1854a 0x1b541be89a5174b 0x2d7c18f89f10ede 0x1ba22f8cba30be2))) (q (q (w 0x2a72242c7b9090a 0x22f4434831f050e 0x4c42f1866c850f 0x200a4f8c74516b6) (w 0x9f25afcb110102 0xb542234ba790ee 0x4cc42d4ba985a6 0x12f44da841490b7)) (q (w 0x16b418f81a109aa 0x1f124dac8bd10d2 0x178c3514b919722 0x1f925c8cb91025e) (w 0x156c26b4bab8a3e 0x2daa5d6c5c3122a 0x2896512846706b2 0xf342ad88770a0d)))))) (q (q (q (q (q (w 0x150c223865f0786 0xf3621584cb06b2 0x16e42dd85ad174d 0x31c0308b8290ef) (w 0x2e9e28f873296d7 0x2ebe3b082a51649 0xfa444c82df1505 0x83c47c83950caa)) (q (w 0x39c0844bb186fa 0xe425d9c09d1096 0x26d432a4bb58c12 0xc1c5094bb791f2) (w 0x17bc1fd86949773 0xe541d9831d13e6 0xa2c20c841b00de 0xc763c784eb07aa))) (q (q (w 0x2dc42589751715 0x19542ad8869063a 0x1e545d78b8d0cbe 0xde4320431d8f1a) (w 0xc7c1da81ff0772 0x4344218aa283ff 0x1e0c283839503fe 0x8d4267850b0f8e)) (q (w 0x150c2a088f90426 0x21a42ad86550516 0x7fe2758a9d0c02 0x2dfc1468b810515) (w 0xe4430886090ab6 0x2e444bac39110b2 0x7fc38187e70f8a 0x17ba0ffc4eb10ee)))) (q (q (q (w 0x105422b837986f2 0x16e42e0886910be 0x28c0bf82ce8bdf 0xee42f7891513aa) (w 0x133c268831f076a 0xde2267c5430a82 0x105422b83b306ea 0x195432e886910be)) (q (w 0xde618f83b5099e 0xde4086885d1545 0xf543e387050fa6 0x27422e840c8767) (w 0xe5445e83eb126a 0xecc47c820f0caa 0xece14284eb063e 0x133e1038a4b0cfd))) (q (q (w 0x26cc0978b9d0d45 0x1f9c3e2837d099e 0x7fc05b80c90766 0x2ec43b341ff87aa) (w 0xc740ff876f0eda 0x1240c18bb883ff 0x181c31988ff08a6 0x1d9c266828706fa)) (q (w 0x1bd43b0876f0eda 0x60e15282a70552 0xa2a143c48103fe 0x201c1bc855b00ce) (w 0x1b8c08f86010af2 0x1f4c3748485018e 0x2ec43b784eb0e0a 0x21dc4ba42a987aa))))) (q (q (q (q (w 0x1db437380c7023e 0xc7627587030fce 0x12dc02482df0545 0x226445e88b71506) (w 0x13341be86550cb6 0xc72024c31f11f2 0x2e545c982a38552 0x11245128183050e)) (q (w 0x13ac21583d50902 0x1e4c28f872e850f 0x1f7c28f873c8553 0xece1528b8686f3) (w 0x121626689ab1539 0x4d44d982070cf9 0x18420c44cf821a 0xdf42678107016e))) (q (q (w 0x6643e187e10ed6 0x7fc00984c70a3e 0xd341ac83950856 0xaa44bd83c3088e) (w 0xecc14384491766 0x18622482871766 0x4e405880f100b9 0x29433983730d2a)) (q (w 0x115c13681f300fa 0x27544038455014e 0x21dc2bc8609122a 0x47415280c70dc6) (w 0x1e343cb87610db2 0xa8c5ca405d8856 0xa0456140b187aa 0x18441028bac81e3)))) (q (q (q (w 0x8041be83911366 0xdf40788b591366 0x1ba437086df11e6 0x6642808b6b1502) (w 0xd641a684c70986 0x25ec1ca83c3088e 0x174275842b0162 0x2a72058c44900c2)) (q (w 0x2daa0ffc8f910e6 0x25ec1ca86211552 0x31c1e681ff063a 0x1da43b786d50ece) (w 0x2ea421583d50162 0x2c6224806100ba 0x111c171833b0c81 0x193c25a84850772))) (q (q (w 0x10ac234876d0be2 0xdf43b5875f09d6 0x1b5406387670ede 0x3c455283908547) (w 0x274443485010c0e 0x25ec1ca86211706 0x1d9c28f872b0546 0x1da43b786d50ed6)) (q (w 0x17405882a5054e 0xa1c2248ba900c2 0x118202ec42b07aa 0x2a5c374406190de) (w 0xa1e40d87e08163 0x2e22151c51f0cd5 0x197442f8391147e 0x10ac3d78a2508b6)))))))) (q (q (q (q (q (q (q (w 0xa9e02e87b90f16 0x8141008aa909ad 0x220c4ea891508b6 0x182428f85c30ab6) (w 0x1ee43d884570c22 0x2672171c765054a 0xb8c0868b8f1332 0x111c1a9835906b6)) (q (w 0x10ac4bd83c30c42 0xa9c3da87b309d6 0x1e2c3d7837d1752 0x269202ec05d0f72) (w 0x1bb2153c11f12e2 0x1fac18f82a7147e 0x10ac3e58a2506fa 0x1fbc3b987bd0f36))) (q (q (w 0x147c3a142a780ba 0x1bb2171c7e51766 0xdf41ca82e31322 0x10ac22487cb12f6) (w 0x1fbc3b9879b0f7a 0x2dda02ec2a700ba 0x17c45ca42a783f6 0x2ebc0978a1485c7)) (q (w 0xc763c687610d2a 0x1f1219dcb510f8d 0x2a8a1d9c7c7176e 0x13ac1da89b51542) (w 0x7ec09789b28773 0x1f9c351837d0eda 0x60c1d9c3b30772 0xf365d187ae8773)))) (q (q (q (w 0x1f140ff81350c99 0x2a8a230c7c713fa 0x27ea267c3b50092 0x18442e1876d04e6) (w 0x1f9c351837d08a6 0x2bb40098461099e 0x60c1dc80030a6a 0x101c18e82e3079a)) (q (w 0x10ac1ea8481144a 0x17422483f109d6 0x47437189608307 0x224c5cf43b98db2) (w 0x1d9c1528460899f 0x133e08684ce88c3 0xde4268c535156d 0xecc00184cf076a))) (q (q (w 0xfc4275842b054a 0x133c1da43b3880e 0x13ac23083b30eda 0x101c0c1831d0892) (w 0xf34215805d07e2 0x101c1f8842b063a 0xee43b0431d80ba 0xc74171878d0f16)) (q (w 0xfc4275842b07aa 0x2744d642e380ba 0x147c4ea873510ee 0xc7615287c303f6) (w 0x14d428f8ab70025 0xecc18e80028767 0x224c39a431d8f86 0x1f1c18e810d0a3e))))) (q (q (q (q (w 0xc7621587670f86 0x2aa4144825109ad 0x24542a1817f038a 0x11dc2e1855b1106) (w 0x222c50b86110c12 0x133c1d9c2a508aa 0xed620383f10856 0x1dac28f8bb30e55)) (q (w 0x1124275831d076a 0xd641a6818305c6 0xc7602e83c9088e 0x134400181fb0f71) (w 0xa9428f888b0e66 0x1d943da87af025e 0xfc4215831d0d32 0xc7602e84070306))) (q (q (w 0x1f1c0fd8a7d0005 0x21dc39a89d503e6 0xa94063811716be 0x1ebc3b386df0d36) (w 0xeca1dac4070856 0x10ac1f8834d06b2 0x1cac29a89048767 0x2e0c28f807d072a)) (q (w 0x1d9436a876b100e 0x181c2c088690766 0xed45ac84550c22 0x60c20382e3063a) (w 0x111c1f884eb0856 0x13b20c1c05d0792 0xdf43dc42e3899a 0xc7c49a431d8f16)))) (q (q (q (w 0xed65d387b48767 0x9cc05583b70741 0x154c3a1807d0be6 0x1fe416f884b07de) (w 0x105437683950fde 0x2dc06580c70192 0xf543f58b7d063e 0x1e6c3c3870909d6)) (q (w 0x2264308856d0f7a 0x4bc22a860710d2 0x10ac1f884070d52 0x16f453c88888193) (w 0xc1ca81711342 0xec0218b830d0a 0x11243de8bb30dda 0x4bc22a860710d2))) (q (q (w 0xa143cd851f0e86 0xfc421584070d52 0x1dcc0648a250fca 0x1760c1805d0f96) (w 0x2112064c8e10519 0x11ec4c740cb85de 0x2e843e2418388f2 0x1e2c1a386b685df)) (q (w 0x1af408886de876f 0xa088c9950ece 0xdf437443b9912e 0x2d3c30843cd8db2) (w 0x147c39a44618426 0x134657d828a899f 0x1dba276c85f103d 0xdf455145ef907e)))))) (q (q (q (q (q (w 0xaa44f785028be3 0x1e6a310c46906f2 0x242c46b45918b22 0x196e5d587428c9b) (w 0x2c3a339c0430551 0x89c532467f90ce 0x1c0e4df8a288dc7 0x1b8e14c86e3052d)) (q (w 0x1f860bb809f11ad 0x1d3c08f89f10da5 0x133c3e147eb8e8a 0x47c28f872a899f) (w 0x206e2678b6115d2 0x23121cfc3e5073d 0xaec47f483f819a 0x22f442f86330722))) (q (q (w 0x18ca15dc37d0c52 0x69c47f80251732 0x118c30c8599140e 0xab415d89350976) (w 0x124266837d055e 0x1d143ac874f063e 0x1d243ab87510eba 0x69e0ef84810de6)) (q (w 0x14cc255824d1589 0xbe442480e9035a 0x13ec2808297052a 0x5d42558ad881d3) (w 0x3a415982b502b6 0x13ac0d3897b08f2 0xbe442440e98856 0x3a42ccc531034f)))) (q (q (q (w 0x1e544b184b881d3 0x5a42ca46198f36 0xbe40ba849e8b2b 0x112402e80e910bb) (w 0xdf415d862281d3 0x1d3c00183b303f6 0x1d5c3ae87450eb2 0x28644d848738e92)) (q (w 0x1e5c3978695025e 0x20ea43bc78d0ec2 0x1f1c42883b3118e 0x21463e587c50ece) (w 0x39e07380591439 0x1bb437383b30dd1 0x181c45e80431127 0x1e4086885108aa))) (q (q (w 0x14001887701ce 0xbe43f083ef0136 0x101c41287fb06b6 0x11e4170897b07e2) (w 0x1124074845d10e6 0xa5a428c42b00ba 0x28fc514800501ce 0xbbc22a40e78006)) (q (w 0xcec3e542ef8f8a 0xcec5ac84548677 0x181c177831f096e 0x10642fe88690c6e) (w 0x21dc14b80b7019a 0xc07383f1080e 0x111c1a9835b0fc2 0x21441ca83c30a02))))) (q (q (q (q (w 0x1124074845d10e6 0x2da2073c42b00ba 0x26c08242ef8086 0x197c2e18b0f023a) (w 0x1d843cb8713164a 0x1dcc58787ee820b 0xbe40b7849c823b 0xacc15a8ac50956)) (q (w 0x10ac22e887301ce 0x39e074844900ba 0x18cc5ad840712ed 0xdf426688ff0bc2) (w 0x1d3c001831f03f6 0x1d5c3ae87450eb2 0x19fc47c47138e92 0x1bbe17c86ee8cff))) (q (q (w 0x2d6422a886b05dd 0x21dc05b80cd1446 0x10c47842ef87e2 0x183224dc15d0936) (w 0x22dc2e7849b1062 0x1154308860b0b42 0x1e408687271446 0x1f84001887705de)) (q (w 0x1b3c1ad842b05f2 0x1db2177c40707e2 0x4742e78b0f11f2 0x184430485c31106) (w 0x41c5118b5908aa 0x41420383f10006 0x8a41cf8926820b 0x3ac0778104820f)))) (q (q (q (w 0x1c4c37782ef053a 0x3a4073864f088e 0x39e224805d0856 0x3344ae8b890bbd) (w 0x165424e86e30942 0x3a63d982f902ea 0x22f40f4845d0e39 0x19540f981690352)) (q (w 0xad45a1862315c2 0x1334074829d0566 0x3a63dc837d0f6e 0x17845c4883f1339) (w 0x13343d780e90e2e 0x1d343b287b70f72 0x10ac073878b0f7a 0x1c9a073c44900ba))) (q (q (w 0x147c39440e9819a 0x1fe424583b281d7 0xe443038899117a 0x3ac5d986d3023e) (w 0x1d5c18f842b0e8a 0x1d3c3ae87590e92 0x152414c40ef8eaa 0x121429e80b70caa)) (q (w 0x28da082c4cd063e 0xf9443484cf0c0e 0xfc423485030c42 0xe441608766823b) (w 0x59c07e8847037a 0x1b40cc802502b6 0x217c10784bb0592 0xa7415a85c3117a))))))) (q (q (q (q (q (q (w 0x41432f86550cba 0x47428584850a7a 0x77c18f8287099a 0x1b3c20383790cb6) (w 0x121c5b0410588d2 0x181c54184e308ae 0x13341be88b70bce 0x105414385fd10d2)) (q (w 0x133c1bc811d863e 0x4144bd865b072a 0x111c15482db01d2 0x17407784690c9e) (w 0x416215844901ce 0x147c26685e10ed5 0x196c1438379173e 0x18220b3c83f0026))) (q (q (w 0xfc422a828708a2 0xe54281897b0a16 0x206c32d89f7023a 0xc23484cf02ce) (w 0x3bc21582a9020a 0x416073805d0892 0x193208ec2290851 0x3bc0828107013e)) (q (w 0x39c234805d0892 0x1ed408e8ba681df 0x39c02e80ef0e9a 0x2e9c5d98b88820b) (w 0x10ac3b287af0bc2 0x1ef426687b50f16 0x1edc3dc81050e2e 0x39e22480e701de)))) (q (q (q (w 0x3be1ac834d1119 0x4161e183c912f5 0x174075c0eb0ea9 0x2a02083c0e7144a) (w 0x9cc33a411d8086 0x4741544167825e 0x41c077800301d2 0x289408284470892)) (q (w 0x10a400140ef81ce 0x2ecc280870d020f 0x27c419411d92f6 0x79424487188353) (w 0x14d40d4800303f6 0x18442d0811d07e2 0x1fac3ac839106fa 0x1d243aa87450e9e))) (q (q (w 0x3bc224805d0856 0xd6426381990986 0x28940828447069a 0x2bbc2b2405d81ce) (w 0xd34261805d09b2 0x39c082844706b2 0x4a43e3405d81de 0x47c36840e78d8e)) (q (w 0x62c5b640ef8e6a 0x9b410988d4820b 0x4760b9898304d6 0x1c920d4c1ed0005) (w 0x21436841ed8086 0x10dc58d408595f2 0xa660218002841f 0xbbe36182ab0ea9))))) (q (q (q (q (w 0x1d5437284710d85 0xe4001434d8d42 0x139c0e38a12873f 0xcac1b443c989d2) (w 0x11b443689ce86d3 0x1f641958331104a 0x7ac00143e585e6 0x279c0f981fb03d7)) (q (w 0x11b426084a10fda 0x127408b827306e6 0x2734353836f093e 0x26c04a800b0ee2) (w 0x169c17983e516e2 0x169c480824f13ba 0x15021f2c24f13ba 0x95446a44518562))) (q (q (w 0x28a44ee447184b2 0x25412785a7080e 0xfec2e844858b4e 0x196419f848b87f2) (w 0x181c58884590722 0x56a19fc37d0b72 0x1d6c03585250462 0x16a4080825b028a)) (q (w 0x7bc0b4833f0aee 0x7cc100820503c6 0x10c00189dd0fb2 0x204139803b0d06) (w 0x1fc43b88b590082 0x121435387c90fda 0x1e643eb87850e0e 0x51612789cd07ca)))) (q (q (q (w 0x22343ad80710915 0x23fc26583410fd2 0x1c1c3c287d709ce 0x40422c863d062e) (w 0x17042e1857710be 0x96a118c2c30b72 0x2c4448a8101106a 0x17ac2e185810b56)) (q (w 0xd9411881e3028a 0xc139837d0102 0x1dc45ac80410086 0x1a9c3e487ed0fe2) (w 0xf943cc8785090a 0x96a0a2c24f139a 0x40415681e300d6 0x16ac58889150586))) (q (q (w 0x9cc04085c30b02 0xfec21d89f880d7 0x184422c839107f2 0x1040a2806b0bd6) (w 0x1fc43b88b5906fa 0x1f5c4e687c90fda 0x148428f824f0f0a 0x121435383e50f32)) (q (w 0x33c51882e480d7 0x162436487bb0baa 0x10ac21f843b0862 0x11641c883f907f6) (w 0x147c3c287d70c22 0x1ac24286a70a42 0x5161f2879906fa 0x81c0668a4b0d05)))))) (q (q (q (q (q (w 0x24cc161875b0d92 0x12143538273122a 0x170c0f1c77100d6 0x25643dd4145828a) (w 0x8c621f84310d92 0x5163e481450fe1 0x17ac2e181e30fe1 0x4bc3e44145828a)) (q (w 0x121435381450ee2 0x78e4308458828b 0xee20a2c1450fd9 0xcfe1608b0f03e6) (w 0xd9644b81cb1149 0x260a1f2c1fb0ee1 0xe4242c0030126 0x5143a082810d06))) (q (q (w 0x10c242449b8f4a 0x1e940a287410f32 0x5144208740890b 0xf542db849b0f4a) (w 0xf5437584850dd6 0x5143a085b70502 0x115c1a484e6890b 0xd261c186070c66)) (q (w 0x1fc224dc09f1159 0x19643f844d99272 0x20ec58785d104ee 0x1e143eb85b90692) (w 0x138e3e487710e0e 0x9941f582490a29 0x27c3d242498a72 0x20cc0a28741112e)))) (q (q (q (w 0x1d0228ac1450e82 0x1d0404c81451066 0xdcc4c34549828a 0x239c1b5875b0f76) (w 0x72c23684c1158e 0xbdc5308595093e 0x1e94242817304c6 0x1d043ec809f0f56)) (q (w 0x1bac08f8515028a 0x1f43e487710a92 0x1d6c1be84d88acb 0x72c2508ac70fda) (w 0x3453088a30b2a 0x27c3d2817304c6 0x7cc0a287410fb2 0x1524375811f0a2a))) (q (q (w 0x15943cc87c90ee2 0x13660a287411066 0x9fc13d8a7914b1 0x14560a2874109b2) (w 0x14522a4c07f0aa5 0x14560a2874102e2 0x9fc13d8a59035a 0x159626c81450e82)) (q (w 0x169e053858f0d05 0x1e622d5c0d11595 0xe441b987e91376 0xac421f845711f2) (w 0x169c3dd85ab0d92 0x16ec2e0888310be 0x1fc42b2851512d2 0x2964353812f0fda))))) (q (q (q (q (w 0x9b413d827f0502 0x1dc43e487d909b2 0x1a9a26cc1450e82 0x47c09786eb011e) (w 0x1dc43e481450e82 0x7b626c81ec8a2b 0x5143a080990dd5 0xfc03683e08acb)) (q (w 0x71c1e4814d05fe 0x8dc38c84e7030a 0x10c45f879880db 0xbfe26c87250aca) (w 0xb020bdc17b03c9 0x17d445b82c300da 0x1844303860b0b86 0xbfc1b984591276))) (q (q (w 0x1e9424287ed07ca 0x1e143eb87ab1166 0x1c943b887c90e0e 0x3ec28a807d09b2) (w 0x27c3a0406d8aca 0xb42036c06d028a 0x7b437542d187f2 0x6844ea87f483db)) (q (w 0x1d6c31682cd05ff 0x2b942c28a1302be 0x9b411b8185038e 0x170c2d082c30582) (w 0x112c38d86ad0c22 0x1d0438387d70fb2 0x1b43b887c9028a 0x136439287ed07ca)))) (q (q (q (w 0xa044db45158902 0x1b40a287410b6e 0x159459a87aa8acb 0x1b428a856587e2) (w 0x774015804a8a2b 0x57c1e481990612 0xb0411b8185053a 0x16842b088b70586)) (q (w 0x184430584cb0b86 0xe1c225871b0d5a 0x1f5c28a85650376 0x1b43e481450e0e) (w 0x120439287ed07ca 0x13643b8820d0d06 0xae26c872515ea 0xa140d584cd0fe1))) (q (q (w 0x192c26c872507ca 0x164c31782ff0eb6 0xf242a78555059a 0x8dc0c281c702be) (w 0xb0c16084e704da 0x182c2e185a1116e 0x1f5c38c84590c22 0x1f240a287410e0e)) (q (w 0x1fb41f2806d0ee2 0x284a025c4d90e4a 0x2cac3cc4185830a 0x1fb4240804b06fa) (w 0x5ec0af404b8f92 0x17841a082e482f7 0xb44271843d1132 0x1b2435383fb07f2))))))))) (q (q (q (q (q (q (q (q (w 0x175c0848135026e 0x1e143eb83d50b16 0xac240806d0ee2 0x136439283e503da) (w 0x1fb43e4837d0096 0x25242db41c7828a 0x7b40e387ab03bb 0x71e025802b00da)) (q (w 0x2cd43d581dd0909 0x12c1f881c70f32 0x402015c06d0056 0x12e03f80ab00ca) (w 0x1e943ec806d13d5 0x260413440658056 0x71e1f68249061e 0xa20eec4070502))) (q (q (w 0x1bac25983f90462 0x10c0c6845915ea 0x22dc42f81e50ff2 0x12240dd880f1132) (w 0x16e42df85c10946 0x20ec33a89e714b2 0x71c136827b04fe 0x1dc43c283ed05be)) (q (w 0xdf43f1872507ca 0x1fb43e480650f32 0xac3d281dd0d4e 0x5143a084d900da) (w 0x1e642d787248053 0x22aa0e3c4d900ca 0x4241348135113e 0xb0457a826d1096)))) (q (q (q (w 0x116430885c30586 0xdf40e3802907e2 0xac3d280650f32 0x5143a087ed07ca) (w 0x136439287710f92 0x178c341402980da 0x4bc09886eb0d4e 0x1f243b88029023e)) (q (w 0xae1be81e28053 0x2c3a032c273057d 0x20dc22b406d8562 0x71e2188414828b) (w 0x1d9a0eec10d13b1 0x5cc24f41e38862 0xf7444f826883db 0x17ec20e420d8136))) (q (q (w 0x1a6c4588b5e8463 0x2d7a124c7670e6a 0x6cc4b442cd822e 0xb9610384e685a3) (w 0x163a17fc43704f9 0x45c49241af835e 0xc3e1ef81008613 0x11521a0c0bb0b05)) (q (w 0x221443243c98862 0x9b433a43e580fa 0x1e9c290873c87f3 0xb0c12981e4887b) (w 0xe42129c5c30b42 0xcac174444b8862 0xba61c6836d06de 0x1162242c38708ad))))) (q (q (q (q (w 0x81c4ff44b386fa 0x138e0db829489b3 0x26446b4515844e 0xcc420d87648aab) (w 0x132c554441b862e 0x158615589e3051a 0x15843a2800f11ad 0x1844304855b1106)) (q (w 0x264084810d08ae 0x2dc1b6837106e6 0x3c0ee81448ac3 0x106c43486070aaa) (w 0x281405b86b30ac2 0x3643b9876716ca 0x2d9450285610662 0x5163b986b30ece))) (q (q (w 0xbdc2aac51d0ed5 0x181c434841b06e2 0x1d9c34883f708aa 0x1d8c086813303c6) (w 0x1d9404c89eb0212 0x28143b480b7019e 0x17420a2c773028a 0x8b20f1c3f307ea)) (q (w 0xfdc22c441b8752 0x70411e88d88ac3 0xb0c02580ab0302 0xc344a7404b815a) (w 0x992056c36d06de 0x1f545638adf0496 0x2cc20c0c8ef02ca 0x6b40c0883902e6)))) (q (q (q (w 0x2b7c13d88328303 0x9a40c0c1650302 0x29dc0e98ade8383 0x2db20f4c24b03d2) (w 0x1f540e082230302 0xafa0c0c18104d6 0x9fc56f404b8096 0x200c15f41c184f6)) (q (w 0x6b40f482948447 0x604130825f0382 0x14643d441c187ba 0x7043f68181013e) (w 0x1aec4d286b08303 0x31c3ac41c18d56 0x2a943b341e98f72 0x7960fd81e4847b))) (q (q (w 0x2d5a12fcb170681 0x145c014426190e2 0x2c3c2ab818c861b 0x159600b80b28aaf) (w 0x1eba2c2c42112f5 0x7ec2b3458b88ae 0x45c11e458f83e6 0x8f65ac869b0dbe)) (q (w 0xa22c9c1fb11fd 0x16be00f85a78a32 0x1d8a2dbc09f0452 0x2cfc3e345cf8a32) (w 0x1dbc33482c08bab 0x177e52887968baf 0x1d9a2fac6510dbd 0xec43e045fb945a)))))) (q (q (q (q (q (w 0xdfc55c87c68763 0x115c0fd8ad08c1b 0x188e18687c28c43 0x1ea2316c35706d5) (w 0x21c4268462f8cea 0x1af436f87af0106 0x20e3a7869b0f3e 0x15dc05d830f13d1)) (q (w 0xbc4058430f90d2 0x16ec4418543061e 0xbc621b85a70b72 0xbc2268c0d70c39) (w 0xc3c36a86e50562 0x1ba2178c51d0b72 0x192e1ea887b067e 0x161c382833f0de1))) (q (q (w 0xefc23b850f0c7e 0x114405185430392 0x15bc32a80e301c2 0x148432580bb061e) (w 0xb040bf84370a32 0xb3a23bc9330562 0x28c2a181c9077e 0x195407180e108a2)) (q (w 0x1f3405d830f0ade 0x5fc23b87010dca 0x146415889330582 0x1d1205dc4370a3a) (w 0x66418b894d041e 0x38644a8a0d08ce 0x1db4071c4cd0edd 0x1504265850b01c2)))) (q (q (q (w 0x1d12070c4370a86 0x38414e82ab09a2 0x1b543b5830f0caa 0x37417880bb0e56) (w 0x103c28e85a70a42 0xf0c06d80f68177 0x119c10c8343078e 0x38620783aa81bb)) (q (w 0x17fc08083df0839 0x84c14785b30afe 0x37428880e10a12 0x73c0e68745018e) (w 0x184c0ad80e18362 0x119c0cc8317097e 0x38c3b68895141a 0x103c2d383d50996))) (q (q (w 0x148439580bb0d66 0x14743b586d50ed2 0x1b540cc80e081c7 0xf540ad8af7062e) (w 0x119c30984bf0ed2 0x1dac20785210e56 0x1d82070c5a70a3a 0x12a422786030532)) (q (w 0x232c06e851105ba 0x13141a781db03b2 0x12fc309815b01c2 0x103c2d383d508ce) (w 0x1b543b485210e56 0x1d9a070c51d0ed6 0xad441c40f789de 0x9fc13d815b14ce))))) (q (q (q (q (w 0x7263b481731466 0x20e40cc8a950429 0x7662d3822907aa 0x29a20edc27f1031) (w 0x1a42107c4e30566 0x18ac14085811652 0xad430e81d907ba 0x8a40e481db041e)) (q (w 0x3843b680f70e8a 0x1cac36a876b01c6 0x14742d385210d66 0x1ba2070c0bb081e) (w 0x170c2c0883b0202 0xc5c1b8879681c7 0x66425e8aad1582 0x235c006845d1072))) (q (q (w 0x8a41ea821502ee 0x20ea07bc5a7081e 0x3dc3f386e71006 0x235c03e80e30c56) (w 0xc1ee817704da 0x187441c80b7035a 0x38e2d382b51196 0x103c07180d70a75)) (q (w 0x169c114815501c2 0x232c234821481c7 0x8a41ea8b47056a 0x2ec20780e30b4e) (w 0x141f2873481c7 0x3cc07c80b70856 0x1605081390da2 0x1cbc02182090005)))) (q (q (q (w 0x2bc02b8059071a 0xc409c800500ee 0x1605086d102ae 0x219405b86e3073d) (w 0x1cd403bc431070e 0xad40ab814f0e7e 0x1433586d100fa 0x14841ea82b50b4e)) (q (w 0x53c03b873e800b 0x1774013407782ae 0x172c20a8419099a 0xe141f983d7047e) (w 0x115c22a83910706 0x146430086110cbe 0x10c429087370e5a 0xe344d48446804f))) (q (q (w 0x1a3409c88df01ea 0x9b411b814d04ee 0x20ec587803f0e5e 0x30437180030086) (w 0x170c2c08101016e 0x19ac018873f004e 0x53c2d3840f00ee 0x1cb436881bb02ae)) (q (w 0x1415a87370de2 0x1cd407080bb0d5e 0x251a002c52101c6 0x141ed83df01fe) (w 0x38c36887350862 0xc140c240058a42 0xec17b872e8063 0x16540f7820b0cd6))))))) (q (q (q (q (q (q (w 0x14841ea801d02d2 0x314043810080ef 0xabc0af814d0b46 0x16842c082c1055a) (w 0x9c39a40878b86 0x169c539873d010e 0x1cdc378872d0a3a 0x74290873f03f6)) (q (w 0x1dc001816f07aa 0xf5400e81790956 0x1b3c2338514804f 0xb0c4638aac80ef) (w 0xf140f9826d0e7e 0xa541d581990e42 0x1174233873d00ee 0x13dc11386cf05c2))) (q (q (w 0x1abc00e80270ac6 0x103c29083d50da2 0x8a410a40278b4e 0x169c57783dc80ef) (w 0x62c466815a810f 0x9c04380768143 0x103c2d383d5000a 0x14e2002c0e10176)) (q (w 0x124456285130716 0x1272013caef02da 0x9a42558087801a 0x2bbc3a98abb02b6) (w 0x98c39440af804e 0xc5c49a40e38a42 0x1d243198371117a 0x13340fd804309ca)))) (q (q (q (w 0x3d41b2800281eb 0x1ca429c84a1091e 0x119c3ab845d0a42 0x1d542d384fd0eb2) (w 0x14c404340f58a3a 0x3d4134851d0eaa 0x1b4c290872901c6 0x12c01084b8810f)) (q (w 0x170c2c0856d117a 0x1d2c22a86110c0e 0x1d443a386f30862 0x9b4266874f0d1e) (w 0x2bc043828115fa 0x1d5c20785210e52 0x1b4c22e85a708ce 0x384002851d0eaa))) (q (q (w 0x12e002875907aa 0x10c41b783730c41 0x119c3ab80030e9e 0x1c3428e87550b4e) (w 0x5cc24a87590006 0x148439480e10096 0x12e002851d0eaa 0x1ca4043c1770931)) (q (w 0x2be28e87550a42 0x1d5429083650e51 0x184c52e40e38a3a 0x1ca425f85a701c6) (w 0x38e28e87550a42 0x14f41f983f50aa1 0x1d3c21883c908ae 0x217c441833f055a))))) (q (q (q (q (w 0x18f431d86350b86 0x1484394851909ca 0x7ec3a3851d0eaa 0x144406e40f58eb2) (w 0xcb40e781cd05ba 0x13343ab8af7098a 0xa06ec7530996 0x1d6406e80f501c6)) (q (w 0x297425484a107aa 0x14743aa80af0956 0x103c29087290c26 0x5cc53c40dd8b4e) (w 0x297406e8b9701c7 0x12c30980af0956 0x1439487550d62 0x2ec28e85a70a42))) (q (q (w 0x13bc3e1400581c2 0x1f9428e86e50a3a 0xdc2025c51d025a 0x98449e40af9052) (w 0x376007836e8177 0x9a2070c4f30ae5 0x276442340f58b6e 0x3446b40f7821a)) (q (w 0x14cc24e40f9801e 0xf742348b06829f 0x35c15a8aee82bf 0x85426088390536) (w 0xdc40a7815f11ce 0x8a4005809f0132 0x162a0b4c0f907ba 0x1704434885f082e)))) (q (q (q (w 0x43447283950b72 0x14a408481451632 0x2b1415a80d71172 0x20e414d8a75016e) (w 0x5ac1ee826d0982 0x239c18b81710006 0x2c1c07c822904d6 0x3741b8815f06e6)) (q (w 0x8a40b4826b02ee 0x11a20a2c0f907ba 0x1e420a7cb07029e 0x187446681cd04fe) (w 0x15dc18480b71226 0x20b4001883b0b72 0x1e2436c8117029e 0x24c04f80990d2a))) (q (q (w 0xf7413680f911ae 0x1ada0a7c7610f2e 0x124c21988cb056a 0x1e343c8886d0f36) (w 0x3e413d85350502 0x5ac3b083dd04da 0x14120afc145029e 0x5dc0af84690a52)) (q (w 0x8a41ee8145029e 0xb044ad8002828b 0x2b142c6414f961e 0x244c0e680a102bf) (w 0x1874125818b0452 0x286114826504d6 0x5a6140840b0ac9 0x28120bcc38d06dd)))))) (q (q (q (q (q (w 0x3d413141c981a6 0x7660b5827f01eb 0x56a0e8c47d03a1 0x146c035415f82be) (w 0x76e21b8b9a80d7 0x28f2065c2d30195 0x99c4a0420f8286 0x32e16b80ca8497)) (q (w 0x92a0b4c09302d1 0x10c4024424b85e6 0x9862038a108093 0x1ea133c85f0965) (w 0xea44e4407b81ca 0xbcc4cf886c81cb 0x2ec372428f939e 0x1b6a167c6c30fca))) (q (q (w 0x147435c87ad0176 0xdf452642cf859e 0x1b9428e86da85af 0x1474025875485e3) (w 0xc3e30a85068613 0x1d3a196c3f71135 0x43c34d434396b6 0x1494001410f95ba)) (q (w 0x1a144d9867686cb 0x1b521c5c66d0cde 0x1b7436986ed1366 0xefe0638abe873f) (w 0xa151c2a30cf9 0xd921e1ca1d15aa 0xf0e1e183658086 0xe2a1e2c2551229)))) (q (q (q (w 0xb321e3c67906fe 0x81c33343df854a 0xe7e1cf86d50dd2 0x1d9a1f2c4310f35) (w 0xac43ae43f387be 0x1e2a20bc8a70d62 0x4d44ec43e587ca 0x13941be8b1e8867)) (q (w 0x744264443789d2 0x7ec00141d18986 0x11542f88452888f 0x1d9c0928678889f) (w 0x1d82092c1270d7a 0x2b2093c76f06fa 0xdf43ac40ad8ff6 0x5c03d80b488a3))) (q (q (w 0x5e0b480930502 0x150c05181c50a9d 0x1ee16082bf02fe 0x28440b4c32f1049) (w 0xa2c109893708d2 0x1f3c4118425016e 0x209450841c58752 0x84c14580b71246)) (q (w 0x10ac2a0850b0a0e 0x21bc3e783a9038a 0x6f410741c59106 0x6f61458289004a) (w 0x62328001041d 0x20e20e1c3030385 0x5418d41b7836e 0x150c2da828c841f))))) (q (q (q (q (w 0xc6e18687b48607 0x119634c82730ec9 0x46e395811b0cd5 0xb9223bc8eb0e65) (w 0xa0432942e58702 0x75c0e788388703 0x75e47e805c839f 0xcf619e8345096d)) (q (w 0xd161d2840107d5 0xd0e161884f0685 0x1a42200c1a104ad 0x1246343869b0252) (w 0x1b42249c2811579 0x14c424b411b8236 0xe0400c8010892b 0x5dc04c89d9117e))) (q (q (w 0x2bc1c9401985ee 0x1c8c25482f7117e 0x116224bc51d0ed6 0x8f425e83f71056) (w 0xdcc18b81a10ece 0xdc43a281b90006 0x11741b08145117e 0x1db44208691093e)) (q (w 0x125c17b817714e2 0x1c8c25484ab0032 0x1d8c447851d0ed6 0x4344ec823c8033) (w 0x35451c881c892f 0xc2e16a830b074e 0x23fa24cc0c70839 0x14e225bc76f0fee)))) (q (q (q (w 0x5414080b307a2 0xac436143d18126 0x5142d744c18fca 0x65c56344c386c2) (w 0x65e23d826904d6 0x2bc1c6840b07a1 0xb5425643d181ba 0x2d40598139115e)) (q (w 0x22241cc8ae0895b 0x2b1416d83f713a6 0x56c57f869f14ba 0x6e453c801f0032) (w 0x5c40f781f30986 0x222c04144c9892e 0xd32268c8b9082e 0xd3600f84170a3a))) (q (q (w 0x1e41a8862d006d 0x239c15b80db069a 0x1c8c55b898d027a 0x13240ca81910b7a) (w 0x130c0dc8a790032 0x5c40f781f10332 0x15402680f2806f 0x5440f7821111ba)) (q (w 0x98c1238269048a 0x36c53c817104f6 0x5c40dc898d11ce 0x130c01b827b156e) (w 0x1d2c05d8688809b 0x20c5898b4907ee 0x64026841709a2 0x125c0f781f3003e)))))))) (q (q (q (q (q (q (w 0x84c134807d156e 0x9ec4c688e704c6 0x5c426181b9006e 0x1d3a01bc1710926) (w 0x1132026c01f0096 0x2cc05a83cf01da 0x1e614080930816 0x1f543ee82a70fa1)) (q (w 0x11f43a981b5098a 0x10ac03c847902ae 0x1c00184c30032 0x3741b9800f015e) (w 0x1f3a03cc0370926 0xf42041c01f0a3a 0x5dc1408093095a 0x2ee003800f02d6))) (q (q (w 0x1341cf80390715 0x181418884ff084a 0xe4c47a88af002e 0x91c11780bb1176) (w 0x1e406e83731312 0x102c05a810d0166 0x130c00181770106 0xdc00780af0032)) (q (w 0xa040498493000e 0x1d5422f87e4802f 0x14743bf87cd0f86 0x13600f8b45167a) (w 0x1ba410183fd1249 0x1e0c3e987050eb2 0x7dc0fa80798d4a 0x7c00c883b0586)))) (q (q (q (w 0x5c01b80030986 0x7d40fd80788107 0x2ce595871880f3 0x1d5439184a10eb2) (w 0x1d2c13b80790a3a 0x7c00c868f0e9e 0x5c01b80030986 0x128405940798106)) (q (w 0xc00c81fb0e46 0x3ec0254083806e 0xc2c1c687fe8167 0x1f3c059804d1376) (w 0x14742d380190106 0xfdc01b800301f6 0x14b2041c4c3003e 0x2322059c1770132))) (q (q (w 0xa9426a8a63062e 0x1fbc109800306e2 0x1c8c29982630372 0x1f9c3ac882108ba) (w 0x2ee17b817714e2 0x1f6c3848b2d02f5 0x1e458789d5053e 0x18f42e185a10b02)) (q (w 0x2ec0fd89e709d2 0x22fc00c81bb06e6 0x125c112815b0006 0x194c13181b9013e) (w 0x29c4059852d0a66 0x12041278361028a 0x128425582f702ee 0x11b203cc72308f6))))) (q (q (q (q (w 0x208417b807911ce 0x28a41258b708167 0x169a05dc177013e 0x2cc05d801f00f2) (w 0x2454400880680f3 0x2ee184801e8167 0x126c00f80171639 0x7e206dc07907e2)) (q (w 0x116430887e50b86 0x205433e875501b6 0x7243ff40dd80f2 0x243c4e38145075a) (w 0xd8406e84c3013e 0xbd445a40dd80f2 0x37428e801f0936 0x3b629a849a81bb))) (q (q (w 0x1341e489bb0259 0x217c22c83730fca 0x20ec28e85c101b6 0x1e42618b45003e) (w 0x36206dc0ed04da 0x2814219898d11ce 0x1a843aa80830dca 0x5c5a2801f0a3a)) (q (w 0x130a041c07916de 0x20e04180ed96de 0x130c1ee82eb07dd 0x2a6c4c689d30b6e) (w 0xb6c23d85391312 0x20e041847908fe 0x1d4c1868ac90985 0x1f741b8845f066e)))) (q (q (q (w 0x1f3c3ea87d1131a 0x11fc16d846f0efa 0x37406d808308d2 0x132079c07903be) (w 0x20c07980ed16de 0x1e40ef80dd01b6 0x44029836e809b 0x126c04f82f5116a)) (q (w 0xde0b881ef006e 0xc02687c116dd 0x14743cf4083806e 0xc02687c30106) (w 0x62026c079006e 0x66026876916de 0x6424b8955002d 0x660fd8718802f))) (q (q (w 0x233a026c09f121d 0xb0c20b800303e6 0x1ae203cc2bf11ca 0x16dc085820d0a32) (w 0x1ada041c2290d92 0xc38f80430646 0x1aac2db86c11306 0x1b0a041c2290106)) (q (w 0xd741148083061a 0x424088408381ea 0x5c400140db821a 0x16e406d8b0f01bb) (w 0x9a4109828b0b5a 0x1acc20b86c704ca 0x36e05b80830d62 0x20c06d809901a9)))))) (q (q (q (q (q (w 0x4bc559849081b7 0x2812076c10d0222 0x128453940f381b6 0x84c49c871f059e) (w 0x98c0f9807d013e 0x5c453e81b904d2 0x1adc1be80430006 0x3b407986ab002e)) (q (w 0x1af404186b101b6 0x20e35986cb0d8e 0x36e09584870d85 0x10c16f89390006) (w 0x109c18b88570ff2 0x26cc22b86bb0856 0x16e444c86c70d7a 0x1b2c4ea85c110be))) (q (q (w 0x3ec14280d50d66 0x22e40e040ed895e 0x1adc1b689bb062e 0x1af4076837306fa) (w 0x21a407d82850d8e 0x1acc36589d50b72 0x1ac1d4801e81db 0x23e453d8aa70a42)) (q (w 0x1af406a80ed0d8a 0xa1404186af0d8e 0x16ec44180fb054a 0x1ae35986cb13aa) (w 0xc54c851f0d85 0x1ac076c1f303f6 0x1acc04186af0d8e 0x1abc07686c680d7)))) (q (q (q (w 0x36a076c6b30106 0x215c3fc8a2105be 0x226436386bd014e 0x217c2df88b70b72) (w 0x1acc36589d50b82 0x291206dc3170d8a 0x1fe41f88b4905be 0x3ce36386bd0966)) (q (w 0x215c4c98b490731 0x19942f180f30d6e 0x1af4360831701b6 0x170442f85b91132) (w 0x36e35986cb13aa 0x4ae36089931315 0x29ec28d8a110d91 0x12cc1c883f11692))) (q (q (w 0x170442f812b0d6e 0x622095c6cb13aa 0x178c05b80a90332 0x1b1406d812b011a) (w 0x1acc36586c70d7a 0x3c1b786b68153 0x23fc0dc837306fa 0x1b1c35e80a9095e)) (q (w 0x27542df88b7050a 0x1252054c6b30d96 0xbe404d8a2908ce 0x1b1400f86c90d86) (w 0x117c290851b0a3e 0x1aac07680a90006 0x1af435a86bf00d6 0x1abc35986cb0d8e))))) (w 0x6b8106 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,1425454),(2,5829734127279257632800),(9,12215115830),(11,1695927),(12,279805884528870633537433624608),(13,2535548817783202240660741470543901),(14,15436791990),(15,1753174),(17,827043686533867342118183862342),(19,601708682934581270278743359655),(20,1982578),(21,11843318655411645177888),(22,309519165923712737481087778833),(23,309519165923712737481155018784),(24,31738066265497961972989986),(27,13893034159),(31,14942159963120948469778),(34,23576488659887274332389386),(35,927841589400092719),(36,571966081251154743316013768764),(37,69521278372114502424944672),(38,118211594543287),(40,1058470169796755610),(46,1094496220117393614),(47,936845490053652625),(48,1032515439619671655611281924127),(49,309514329630138465305336471574),(50,11806208974138932199449),(53,828748097302822940),(54,96718677764131256539545629),(56,15089733922307694649371),(57,15503581233),(59,8966135553199758074039),(60,11806695415675917631520),(61,64475265903537215234865257122017591328),(65,101167351955484),(66,963870386419859479),(67,127558852821175),(69,14462634693044667080722),(70,10671571097),(80,1094477526070411414),(81,114859759342597481028821024),(83,106390084321065885076029457),(86,125359158403279),(87,13893214406),(88,1053929182612791326),(89,309512515282083774287235506198),(93,8486484176285388226592),(97,14351864159359312584731),(98,14942272563556993196059),(100,19647258443769736394440730),(101,14430052505),(110,12282290222),(112,940872213031940002235445379123),(113,1040433780786323629),(114,1094501717742641302),(115,85769423691809),(116,118210050646173),(117,126456320933946),(119,819741997962543137),(120,118209782366361),(121,7140235172492188021676151178264604),(122,102816686727334),(123,12282101793),(124,133604018970807),(126,19949416053143706691321866),(130,8412557572458780418217),(131,118209782366254),(135,711654513232322591),(136,10604478497),(138,86871620321313),(141,819742003264143393),(142,4685689757393953241241532473016346),(146,10470162465),(147,113256207884352),(162,133603213631566),(163,129207784661199),(164,13578424996245335941165),(166,14905419600110310195234),(167,11806681881237535555616),(175,1094473677444317352),(177,1445724207648178236),(179,279803768724178326555627741209),(180,8670996655769617359051),(188,1026937277166174353),(189,411078048925822023393198867443441444667426),(190,127008761307311),(192,102816619552880),(193,1892581),(194,31738066224965565326655522),(195,128658364121263),(198,111225344855148633803726895),(199,15637799081),(201,968387731217784982),(203,8597025012095827361942),(207,1040432130981044275),(211,127558852731055),(212,11812552750),(213,747805852612901954708832616486),(215,129204361732241),(219,73450877464594764998754476),(220,128655344132262),(222,52174349017582079009859655311515041832),(225,25942769225122153660669548427196984680334556897306),(226,8458366513103154531687713296842811),(227,12765709902292852555850),(228,120409074098335),(231,1094477526070567053),(232,1058470170803470504),(235,8966113033551817031834),(236,12550856873),(237,37782879876059936313393181),(238,12282224673),(241,123314123386405015691821122),(242,11142342363015744405542),(244,981886980864598043),(245,96768433111086),(246,1040455772025577647),(255,309519165923766794971609792538),(262,7932942225992777457819),(263,6494033124652764831889),(266,1094498968896454834),(267,11744452651),(268,1099011915513651410),(269,11585073225236054728730),(271,4317051569788667977746),(272,11289920815357093109778),(273,19647258430245742634549270),(280,1292583126337929242),(284,500184299868538469886584078382),(285,7708172341677700124820318760296474),(286,10604445729),(287,63140865383266934065693321275441217602),(288,102816485294234),(292,539796869009287016404792639519),(297,130868618297737561342558240),(299,37781330205429361757511722),(303,37782289539703984942719001),(304,133605361377433),(307,15827815375332908326944),(316,824258249557745814),(318,1032515441575152628765896966170),(323,15436529776),(327,8523422707028097401039),(328,851283145722814619),(332,11677589535),(337,126456052187152),(340,126457663111246),(349,7362824205291480153206371719323709),(350,1271288134118283426971757827006145081196797986),(358,2398346975798534291481),(360,96722736381154319414001696),(363,309519165923789306371334471709),(368,133604757168309),(369,896306371543924372040243961903),(370,13577312604387052888081),(372,8523422703179605336209),(373,133055538471123),(374,601708682971479263127449272524),(375,8486340029207381065789),(376,126458199785502),(381,8597223194671707512982),(383,1032515441575152628214060523546),(384,133606435258599),(385,37782916774041237999403034),(391,9003105598140916899991),(393,113260301385775),(394,1094502817254269082),(396,133605831155925),(397,133056343785562),(398,981897974974726225),(400,927841588460568607),(401,1040456872678252694),(402,7343049349592778218679346689310730),(403,86742825904327642453377050),(404,153824247165813226898073070772647151149090),(406,240186664709775268365698596889),(410,1053962723422486682),(413,15704367200),(414,1630361895557537869),(415,96722588789153246367678496),(416,10551947467966604615705),(417,96720928442581621129281584),(418,1094492921246458006),(419,12765583798204147130397),(420,15200626076826045120544),(423,129207784546474),(426,1040455771153162409),(434,842268247805517855),(436,8523382168583667310797),(444,128658296979562),(447,113259362132049),(448,15503646873),(454,1026937277300465809),(455,14027440272),(456,12987016787981905813536),(459,12214255646),(461,282280555164973319511150526504),(462,1053962173465321670),(464,12470512451469814947858),(472,15369224225),(473,109412398870107956041179215),(474,126458468417626),(475,856720401243413320762238025787),(476,127005875372078),(477,1589821252104241226),(479,104576031409769848825667615),(480,1026940026482221263),(481,62266579571650975473721375),(482,96718677547955176427749399),(483,65894058065304357106352144),(484,12987070831177367224352),(485,29319845736440270149992480),(486,927828391167139870),(489,73752592536779443454320793),(494,133603213639863),(495,37781330205429360616488985),(498,981897974974750798),(505,37782473903561930608689177),(508,458071970269077539887304269856),(512,37782879758955350617096239),(514,1026940026482163865),(518,1094498968359354550),(521,1094503917571203273),(523,102265050898493),(525,8080642294215360282803),(532,118209782366383),(537,100615985537169),(539,111229809408576032768532528),(542,128657223237738),(544,2028478672963555933725056765018140),(547,95665095450673),(548,14832844956),(549,106390084321065885076414496),(551,12987192428367373336655),(552,837722862441324602),(557,114856586921469712085499963),(559,20771479611373918284407259527203119136),(560,1589869078779486234),(561,194621209362531),(562,981868287690743863),(564,15705358563),(565,16242229475),(566,16242262243),(568,19647258443769185967489047),(571,8043618185727237677083),(578,12987016787981905428497),(581,123314123386405014953541657),(584,85772107784216),(586,127008761389254),(588,12765556771658043711519),(595,1621353597059530792),(600,1058472918575931567),(601,12987016787981637378080),(602,264946977058590268120166260767),(603,111226488629847895086465071),(607,127008761110697),(608,1035913683047817277),(609,117661637238967),(615,15436529760),(619,52174511276858908223245567086349860904),(620,111225787599529899735916561),(621,15906717868),(622,15906472108),(623,122408351372412926619615298),(624,3732416480631746550397719739105311),(630,874040981626041832441477595162),(631,37782510941182860168790047),(636,129206509478033),(657,1751962934055714870),(658,102816082665617),(661,1053925882802675799),(662,128105386918038),(667,13577312604388730609711),(669,842272098311438490),(674,123315045737123898500644930),(675,1751936541212688394),(676,123615100178952994213257226),(677,1769950939722170378),(678,1089973376687399062),(679,14315123789751604543522),(681,1842008533760098314),(682,15435751488),(683,279807093454649707523289243680),(684,8670987648019868508330),(685,3547451),(686,113259362123807),(687,8634058124475004092475),(688,12986944724889504055321),(691,11812519982),(692,128658095661223),(693,3449113),(696,3416349),(697,14020088509750865256508),(698,936858134638633100),(699,3383583),(704,3547423),(705,10551785325185745502233),(706,986407080080007323),(708,14499591248083033849922),(711,91267048939569),(712,927827290380312637),(713,111225787599529898595065903),(714,127006881996969),(715,927841589400363055),(716,127008157393071),(717,19647258394225192691089440),(719,3481903),(720,3547439),(721,264949393987766175309473579026),(724,3383607),(725,68916852234211894783967389),(726,3383611),(731,102816619585687),(734,100617059377297),(737,3547457),(738,127008761258153),(739,111234162421339913628229664),(740,1765473732937826358),(741,14647165200672710262850),(742,1837531326975754294),(743,14362239040),(744,15052993570294320398402),(745,3219811),(746,117657945636953),(747,1441237650182111264),(748,133605831139541),(749,3219787),(751,113254932553775),(752,279807093454708262015361998880),(753,10671562897),(755,3481935),(756,3514703),(759,85769423659067),(762,119857371389982),(763,34156139369260889183739936),(764,2842945),(765,85770296361021),(767,3514715),(769,1044962122311065775),(770,824246153520562329),(774,13825605713),(775,11585118278274758623261),(777,133605830877365),(780,13356496664934795034666),(781,34155991763780352463994912),(782,1094478076094898330),(785,16242229344),(786,3416427),(787,34156139369260888915304480),(791,4340675843357545881435299715080224),(792,37783211994004011390222362),(795,3481963),(796,32342381650910976496230442),(800,35365286459720864111280180),(801,104576695564622343550132250),(802,1053945129088696474),(803,34156139261156903793066016),(804,981863890114289680),(807,133605831188693),(808,981871586695684126),(811,10551929453568162258970),(812,123617277192009961460531234),(813,15436529788),(816,1589832797848731696),(820,85769423691837),(825,1035941176207073311),(826,279803768724178326555694850080),(829,810742502202146832),(831,309519165923766780676683456544),(837,129207314866383),(871,133605830910133),(881,73450656103665879947215002),(893,927827294809350172),(897,1040450275608232111),(902,927843788423381039),(906,927843781712404511),(912,1022419931562893483),(915,14429708442),(920,100615380738087),(974,15436791932),(976,129357461045743320324898842),(978,16242229462),(1008,1094501717473976503),(1017,1094495120471548102),(1019,9664077871),(1020,12322934001327489499206),(1021,125359158403281),(1022,13893189713),(1026,8707921672962785788108),(1027,10551947470165694996502),(1028,968382783818088598),(1029,837722313356206107),(1030,1094503917638443206),(1031,3383599),(1032,12986944725439260139551),(1033,1589788262728417302),(1035,16309330098),(1039,1059731987518848873676346228762),(1041,1094495670428688586),(1042,125358889951436),(1043,1026940026280861894),(1045,2974049),(1046,129205167055014),(1047,11142297321521979711530),(1052,1094478076094898346),(1053,11806425149669892284448),(1054,981870488190722141),(1055,968376734893449369),(1057,10738720921),(1058,1026938926232289433),(1059,10604380193),(1060,127558852591791),(1061,118209782210714),(1062,1094498968695120022),(1065,1044962121573064870),(1066,309514328670813196232205615135),(1068,3121505),(1069,118208171581593),(1070,127008761372847),(1071,3514721),(1073,1445708812874547232),(1074,29319845686869884500394006),(1075,3121473),(1076,3383643),(1078,118761685827751),(1079,3416379),(1082,118208171548817),(1084,14362787904),(1085,117659959279646),(1086,14362787964),(1087,1040432131183337622),(1088,2892119),(1089,3416445),(1091,14315123807345938333762),(1092,98967590600828),(1093,29319845722916825407553568),(1095,16242098240),(1096,12214599767),(1097,109416420462973059682918430),(1098,1094504467595583658),(1099,127005875372207),(1100,3383631),(1101,29319698112943136233275424),(1102,3416411),(1104,8412683688093633077452),(1106,127005875364010),(1107,85766269542459),(1108,8486340029205837258813),(1115,3481969),(1116,14631010397),(1118,3383659),(1119,15503851727),(1120,34156139382775536758947882),(1121,14430109903),(1125,8966176069101918019757),(1126,102816753819802),(1128,120409073909919),(1129,1445688469694595098),(1131,1094477526070509718),(1133,100617260572822),(1134,13960339607),(1137,990912328639144095),(1138,11806618804453869215776),(1139,129207314800838),(1140,11745411115),(1142,129205167063215),(1147,79169199677487),(1148,14020088508102268911676),(1149,972895730905194646),(1150,1094495120404332698),(1151,13577366650333239574576),(1152,127008023109834),(1153,702630265642000443),(1154,968389380955103382),(1155,14430126247),(1156,8966144560948835467414),(1158,99517681959056),(1159,118211594543254),(1160,128657491878086),(1161,1094477526070542490),(1162,11806479192865622130720),(1163,3023201),(1164,1094495120471548054),(1165,4612172457219889520669),(1166,1094498968963555482),(1167,118211594494102),(1168,995408229403074696),(1169,120410617782426),(1171,1094498968359362743),(1172,27808651491856696322809878),(1173,127007620407462),(1174,1292566082363932698),(1175,16617114724944771795730637837180223498),(1176,8634067138824709456076),(1178,13356005721448725102666),(1180,309519165813032273038830600224),(1181,29319698112917294823981078),(1183,68916704768358342830153928),(1185,12765709902292852490266),(1186,819708463931842614),(1187,29319845736440270149648410),(1189,120410416455825),(1190,1099011914909311159),(1191,1026942225639629000),(1192,6973711525362110013470),(1193,102815075917981),(1195,8966135553749580988598),(1199,127006881923177),(1201,1053955570891857998),(1202,133605831123154),(1203,11843318655411913613344),(1205,96218407903275),(1206,927841585306673206),(1207,1053955572166901807),(1208,1562802403186180128),(1209,4612122915974116933661),(1212,79173159346223),(1213,14497276114),(1214,15503999081),(1215,128655344197807),(1217,1040432681274695830),(1218,15680295474736128606282),(1221,117658213605404),(1225,125358755668127),(1227,13892198475),(1228,936836693692129420),(1229,1058448728716075162),(1231,8523422702080295076047),(1232,133604757135541),(1233,819690869933613073),(1235,1058466873409683661),(1239,1040450275608510671),(1240,96718234826095207838384153),(1241,309514329630138468605683433504),(1244,3691638735738239548982752413351968),(1246,14429716639),(1247,11812593815),(1248,1026919682966642856),(1249,125908511481958),(1250,1094503917571096746),(1253,1058470170803519662),(1255,1040455773166624934),(1256,129207784677578),(1258,11806479192865622065184),(1259,15436529779),(1260,12282232991),(1261,990912328102273183),(1263,13577366650333239771216),(1264,11031603344631304355874),(1266,134155989614649),(1269,125358755668118),(1270,113259362123823),(1273,972895731106177177),(1274,1558361475721683018),(1277,11806353092076122865689),(1280,1558361475721682970),(1281,8412701696994047139994),(1282,12282224794),(1283,123616834470152191827386402),(1284,127005942538399),(1285,6899906538517589876886),(1287,127008023134391),(1288,133605361385687),(1291,37783211944482009621430304),(1293,113259362254895),(1295,127008761258150),(1297,86867861692463),(1299,118211594469399),(1300,127008090284182),(1301,777500098112323837167787278395),(1303,13577366650333038387277),(1306,87421711728785),(1308,1026942225773822109),(1309,7600896314770914394139),(1311,127008090284191),(1312,127008157253798),(1313,113260301778991),(1315,12987070831177165439005),(1316,454634856505781752285016908601761049657410),(1318,309519165923789306921090285597),(1319,119861130215514),(1321,1089973376687325334),(1322,1089998115900416159),(1323,1058472916629209118),(1325,12987070831177098764368),(1326,837768498281513018),(1327,986391134678106271),(1329,1053944574902657067),(1332,98967590600768),(1333,100617260753049),(1334,102816082665626),(1335,128658296430698),(1336,1094503917571063974),(1337,1094503917638443174),(1338,102816753819818),(1340,102266326851750),(1341,119857237205085),(1343,8966135551550222180502),(1344,129204831371294),(1346,37782510941183411468107802),(1347,819734302320672815),(1348,981897978128842799),(1349,120410953179295),(1350,309519165923789311318398599185),(1351,11812593833),(1352,15503581354),(1353,129205167054999),(1356,15503589551),(1357,129207985717422),(1358,12765628834750780792858),(1359,990912328639144093),(1361,83570400698401),(1363,115459191160925),(1365,309519165923789313519502458912),(1367,716158662817300544),(1368,702614872478982169),(1370,8707921672960638042284),(1371,101167352111263),(1376,13355924648408021327914),(1378,124806650757288),(1379,8412557571359201657000),(1380,1099011914909573335),(1382,711652310518341665),(1383,8412557571909225906343),(1385,126456052252696),(1387,127558852731046),(1388,1053969871388991654),(1389,240188176272918693068134367257),(1393,1040432681274720431),(1395,126454440845342),(1396,126456052301854),(1397,1040418382992457758),(1400,8633760842366491402264),(1401,981897975645864011),(1407,98967590600800),(1408,1035926881885814886),(1409,927827291655610446),(1410,129205167055017),(1412,85769423954013),(1413,8966176086146227331247),(1414,113260301647919),(1415,11806425149670160719904),(1417,963853891463290969),(1418,197919140020263),(1423,128656685768782),(1424,702645112270495777),(1425,129207784399023),(1426,14020579451587936239676),(1427,113253993013279),(1429,15503843409),(1430,1053944575707963435),(1431,15435980912),(1433,133056343687246),(1434,1040450275608486038),(1435,1040455771018895529),(1436,810742502202245148),(1437,117658348314654),(1440,702640713217220636),(1442,15436791920),(1443,126458199769116),(1444,7895909108658951888924),(1445,1753203),(1446,128654740144299),(1449,1035907085978165279),(1450,1414224295265525786),(1451,11585118260681968443421),(1454,13614206068893428342816),(1456,1035914782559707169),(1457,16242229312),(1459,968374535870193809),(1465,777488611213829415970521333810),(1466,118761685901471),(1468,1414215499172503602),(1469,460568704576237018929451892768),(1471,1032512722968162813316231036954),(1473,12765561280206010277919),(1474,15435563063),(1475,15436529728),(1483,927843789497942074),(1487,1035927980054683681),(1490,1562802403186245712),(1498,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4bc09285e30921 0x1af403580a98222 0x241c520406b8d66 0x36e17c83a90fe6) (w 0xbe44838a4112f5 0x2034280864481db 0x4ae29884951092 0x244426685f70d6d)) (q (w 0x127453884a10d8a 0x44406b812b10da 0xbe436586c70d7a 0x4b607680db1172) (w 0x4ac34380b715b5 0x4b451f83f1080e 0x1aec45c80ed072a 0x1b2436182f901b6))) (q (q (w 0x148428d851f003e 0x36e35786b30d7a 0xdcc1be88c30d6d 0x36c35840ed8d8e) (w 0x2a9a035c08300d6 0x6a2041ca7b0752 0x1ada095c1f303f6 0x217c1c884570ffa)) (q (w 0x1af403c812d8b82 0x1ac13686b30d8e 0x4f42928124827b 0x4160828b38827b) (w 0x36a0b5c06b0d82 0x6d6035818984f6 0x2ce435b896700f1 0x1b1c35e827f002e)))) (q (q (q (w 0x6ee035826d0d66 0x1b040da813d0209 0x6ec06d413d80d6 0x1acc35e80a90377) (w 0x1b0c4298b488383 0x794417845502ba 0x170435b880f10be 0x4bc4d881670b72)) (q (w 0xa0c0cc86af0d0e 0x7ec0e08a7504f6 0x1b1c35e813d0006 0x4f603585330d66) (w 0x1b1c35e812d057d 0x1acc20b806b04da 0x1acc35e80a9027a 0x1af405486b2825b))) (q (q (w 0x1abc04d898a827b 0x7a0e0c9d90212 0x86c29086c91046 0x21b45a341f58d5e) (w 0x7d41358177001e 0xa2c10981c10206 0x1ac44fd85b90b5a 0x178c4ed8687082e)) (q (w 0x1ac29a826d0d66 0x1af453d8427016e 0x1ada081c12d0856 0x9fc00b815b06ca) (w 0x1aac03586c104f6 0x29ec213810301aa 0x36c096842b0d7a 0x29ec213810301aa))))) (q (q (q (q (w 0x356096842b0d7a 0x66426384cb0c8d 0x2dc20b86b1051a 0x4b42158a7b084e) (w 0x1b142dc85ad1682 0xb0c2df88b709b2 0x4f4035826d040e 0x35433286cb0d66)) (q (w 0x1ada081c6c70d7a 0xec06d81c1802e 0x199408189db0d56 0x4b42158a7b01aa) (w 0x130c06d40d58d7a 0x149408241038d6e 0x10c00181b5020b 0x25ec081803b0cca))) (q (q (w 0x14d436080d70842 0x4b606a86ab00d6 0x40c00b841b12f5 0x233429d85350d6e) (w 0xa081c12d00d6 0xec3328043020a 0x233435586c10206 0x6ea081c06b025a)) (q (w 0x4b446681031172 0x16dc06d410380d6 0x34c29d80d30216 0x16e443489430d76) (w 0x35418b86cb0d7a 0x1e40b58002820b 0x9b4359810511ca 0x1ac0c4810300d6)))) (q (q (q (w 0x2334536816a8207 0x1ac09e8103016e 0x5c07986b6820b 0x226442f80db0502) (w 0xc41d85b90b82 0x9b435986c7020a 0x4f406a831700d6 0x5c1e186b681b7)) (q (w 0x14ec13f825d1672 0x4f408180b7119a 0x36e06d86ab00d6 0x20e076808308ad) (w 0x217c290801f045a 0x233429d86bd0b82 0x1ac09e8103016e 0x2ce206dc0db0d5e))) (q (q (w 0x1e40f98003151e 0x233406d82c311ca 0x1acc09e8103016e 0x1b2203cc06b04da) (w 0x86c20f84211456 0x1ac29480b701b2 0x1ac4359841701aa 0x20c00f40db80f2)) (q (w 0x170442f86bd0a42 0x1acc03c8417057e 0x1b2406d806b04da 0xafc2dc85ad0a36) (w 0x9b43598079082e 0x1af405486af00d6 0x27c40440838d66 0xb7c5a4886d0153)))))) (q (q (q (q (q (w 0x14d436387f90966 0x226409780d5062e 0x27ec2e0885f0b72 0x1af404182810d0e) (w 0x1e420b806b04da 0x1ae04181c10d66 0x245203cc1511219 0x282c085408391a6)) (q (w 0xac41d40d582e2 0x13c41de821e8057 0x1cfc26688f90a7e 0x16b4441828b00ce) (w 0x19e15285b90b76 0x19e03389a313a9 0x16e4146821713a9 0x4042bc857710de))) (q (q (w 0xa9401c800300ce 0xc9c238810080cf 0x862033c2a500ce 0xa9419340db8a4e) (w 0x96412a808281db 0x20e15280ed100e 0x1b94569840713e5 0x7c28f81130246)) (q (w 0x1822079c24f0a42 0x4161778103838a 0x44e1ff83a512f5 0x114a032c2a500c9) (w 0x208c2158445020a 0xfc4412832f0fca 0x147c3c9837d0f9e 0xea42068469050e)))) (q (q (q (w 0x7c28d8029050a 0x7c508824f0a42 0x1f0c28d80290a42 0x40c52341058a3e) (w 0x28e436182ef01e6 0x209419587e51046 0x41450883f10806 0x7c1d487cf050a)) (q (w 0x1f0c28d80290a42 0x1943b540f38a3e 0x19f2032c6110b86 0x2d845cf81310bc6) (w 0x147c12787c30ed6 0x81412881bc8207 0xafc0518b0f11f2 0x1f3414382a51366))) (q (q (w 0x3cc1da84310a3e 0x156c441876b049e 0xe4430886090b86 0x1f0c1be84310206) (w 0x1e4c1da82870fca 0x40e12780f30a3e 0x101c28f8b9f0f85 0x4161278521003e)) (q (w 0x3b42dd83c5100d 0x1b945b080c700c2 0x3cc1da851b0052 0x1f943b582a5049e) (w 0x40c3e18b750a3e 0x40e28f8521003e 0x41422a806515a5 0x10c408183f1080e))))) (q (q (q (q (w 0xed4290801f0f86 0x147c3f2824f01e6 0x684560861880cb 0x181c45e8a8912de) (w 0xa2c05e868681e7 0xafc128846504e6 0x229c30885c30ab6 0x40e45c855f08aa)) (q (w 0x148400f840707e2 0x19428d802908ce 0x4b623c899e820b 0x7a09ec09b01c9) (w 0x11620b5c5210136 0xc51a860d01e6 0x41422e83f10b32 0x119c1ff812d02d6))) (q (q (w 0x146c0148065027a 0xa079c521003e 0x81c34241058372 0x5ae48a82c30fde) (w 0x1aa4351802d0cc5 0x5ae0b582730d4a 0x36e06d83e30929 0x148400f885d00c9)) (q (w 0x4d44de418981e6 0x101c1f88103036b 0xa3a081c521003e 0x36c08141bb9386) (w 0x255c28f83ff0376 0xa414280f300ca 0x93c290801f0a36 0x1dcc25b876c8207)))) (q (q (q (w 0x170c45b80db02d6 0x183422c86110c16 0x62400181bb0206 0x146c014851f01e6) (w 0xffc20383f100ca 0x1d9a079c521003e 0xb8c31585c31362 0xc0dd878d0f96)) (q (w 0x1a6c3e383ff0a3e 0x255c3d787c5080e 0x146c014828500ca 0x93c290801f01e6) (w 0x19e401687668207 0x2174081416b8c1a 0x40e290801f00ca 0xffc096816b0f8d))) (q (q (w 0x1943e581030f8a 0x6d40798521003e 0x1f2c266891b0d7a 0xffc0968af30f8e) (w 0x40c09e87af0f8a 0x3cc28d802900ca 0x36a079c521003e 0x148400f80f308ce)) (q (w 0x36e032851b0052 0x192079c30f0a71 0x148400f80db147e 0x40e330845681b7) (w 0x932096c5c300d9 0x21fa03ac0750506 0x1524245413d8486 0x10a4538888e82d7))))))) (q (q (q (q (q (q (w 0x6260b9887f001a 0x270453481d51129 0x29cc1128897032a 0x6260c481730ed2) (w 0x12c40b9809f14a5 0x1c3c0c4888f0312 0x6e60b981b88313 0x26fa0ddc70f0312)) (q (w 0x6b45638197166e 0x180c0b987690376 0x65e387818908da 0x1da413d89c103dd) (w 0x65c571835502e6 0x2294387818908da 0xfc454641978e1e 0x1d9c07b85390ee6))) (q (q (w 0x1dbc57184fd0cde 0x84459b81950322 0x72c0cb81890eda 0x5cc0f781f3114a) (w 0x9ec57140f78e1e 0x8241058a69044a 0x225c07b81970e1e 0x2f435940f78e1e)) (q (w 0x6565498002817b 0x221a0cbca710051 0x10520ddc42d085e 0x6f62f2889d07ae) (w 0x1a5a0e0c10d1379 0x148434641c5937a 0x1a3429081c48397 0x1a6c0868acd13b2)))) (q (q (q (w 0x7561c688a0838b 0x1114221882505d9 0x7de0e2869083eb 0xa2030c0610051) (w 0x164459241f98a12 0x31c152828a8407 0x8661598ac4842f 0xa210dc3a90051)) (q (w 0x89c014421f844a 0x89e2898028844b 0xa2116c5030051 0x119c014422f8a0e) (w 0x916275846c8487 0xeb2123c4fb0051 0xe94014424b89d6 0x9761d38028849b))) (q (q (w 0xa2141c4eb075d 0x144401442298452 0xade4268028854f 0x11aa167c8fd0051) (w 0x249c01442e389d6 0xc2648e802885df 0xa2185c8d70051 0x2034014430d9342)) (q (w 0xc463278028861f 0xa2193c5d90051 0x1fcc014434d8826 0xd562758a5486a3) (w 0xa21aeca2b0051 0xc64014436587ba 0xdb64ab80288633 0xa21b7c4eb14a5))))) (q (q (q (q (w 0x29fc014438b8d9e 0xc0618080288727 0xa21ccca110051 0x2534014439f9592) (w 0xe9e41c8028874b 0xa2170c2e10051 0x2c2c01443a9881a 0xebe4658028875b)) (q (w 0xa21e1c9190051 0x24240144315862a 0xf463098028879f 0xa210ac2150051) (w 0x2714014427d84fa 0xf7627587a487af 0x2d8a1f1c4eb1665 0x17401443fd89d6))) (q (q (w 0xffe3f0802880bb 0xa2205c8230051 0xbb4014440d8dc6 0x104e489802885db) (w 0xa220dca730051 0x13ac311441f8c3a 0x5160a28028885b 0xa2013c0270051)) (q (w 0x57c01442ff85fe 0x286050802882bf 0xa2175c4eb05d5 0x205c014426184c2) (w 0x3e607c802888a7 0xa2232c9650051 0x6dc01441d783ae 0xc6e275831a836f)))) (q (q (q (w 0xa20e7c1cf0051 0x13ac2a640e581ca 0x3ce079802888cf 0xa21a2c3450051) (w 0x1dc01441138226 0xa60fa802880ef 0x3520fac9470769 0xe2c0af40d58136)) (q (w 0x4417c846913ae 0xb72027c211009e 0x32c1af89d7056e 0xd40d38ad90672) (w 0x63c0c9838f027e 0x136c02781530416 0x7bc41681ad0526 0x112404d810903e2))) (q (q (w 0x1c9c06980d501d2 0x147c0fa87c2806b 0xfc41ca8013021a 0x5d4007886d120e) (w 0x2dc07488b9006a 0x26c084872701a6 0x86c19a403581aa 0x32e1f88538809f)) (q (w 0x2d5206ac12100d5 0x76c35940e98ab6 0x1d52090c76d0ec2 0xc4272413f8a2e) (w 0xe14194403189ce 0x64e09781c482bf 0x226a0e2ca6915fe 0x1b439541db86fa)))))) (q (q (q (q (q (w 0x1cc4b941f58006 0x1abc1f889d70e86 0x1cfa039c72b0e6a 0x291c30885c303ea) (w 0x1a3439a81230e86 0x1cc35783f1080e 0x4641cb40739696 0x1cac2f180ee8233)) (q (w 0x3bc009811a81df 0x46e109822e81df 0x3bc34681190e69 0x4660cc812a81df) (w 0x1d92091c2431645 0x2ac43b340bd817a 0x291a06ac1f701aa 0x2dc36887431026))) (q (q (w 0x2a7c21288e30d5e 0x86c1f7807d01de 0xdb41a8873507e2 0x248c41283988257) (w 0x1620fac7390436 0x243c00483210276 0x3bc080807d07de 0x181c06985770da2)) (q (w 0xe6413083f108aa 0x344226835306b6 0x86c07781f5016e 0x1cd4188842b06da) (w 0x1cd44a2889a8277 0xe6417a83f10e5e 0x102c095831705be 0x11a2095c0ef0276)))) (q (q (q (w 0x1ce41f782f902d2 0xe64205812b0436 0x102c39c81688277 0x12cc39f41698732) (w 0x5a423488bf0e5e 0x1cd4303893b06e6 0x26c36881010aee 0xe641f8813b00fa)) (q (w 0x109405b812b01de 0x142c08d413b8436 0x1ca41558a170516 0x11a208dc74301de) (w 0x11c17c870b105a 0x1b444838865144e 0x75c05b811b01a6 0x86c51c894f0d5e))) (q (q (w 0x156c1be842b0256 0x4ec39a84b30c22 0x3bc1f8872f0e72 0x2b208dc73f0806) (w 0xe6408d813b0e72 0x46e28e801e815b 0x7a095c26d1229 0x4ee39c8519104a)) (q (w 0x1c2c02a89bd008d 0x257c00c405586c2 0x4d402b872b000e 0xdf41b080ef008e) (w 0xbe41ab870b00aa 0x275c09d8073071e 0x1cd41b08519003e 0x127202ac3f10e7e))))) (q (q (q (q (w 0x15e2ba8059000e 0x14c402b8135008d 0x15454383610066 0x275c385813b00e6) (w 0xb6439c899e80ab 0x146400f89d70276 0x15c02a872e80af 0x1542cc89d680ab)) (q (w 0x63c0ad40559696 0x105c481877280af 0x1ce1528aaf00b3 0x21e23c847b010d) (w 0x54c0ab85171601 0x146c39c860302b2 0x114a09ac47b08f2 0x119a09dc1590456))) (q (q (w 0x21d433d4169813e 0x29a409883b1038a 0x1f040ab815902a6 0x1e8c1cf88048263) (w 0x180c580851d006e 0x56454d81350276 0x55c23f815308f2 0xde23e847b05b6)) (q (w 0x245422a826d0195 0x197c32e85c310be 0x1ecc218813111f2 0x2c0428e87a3073e) (w 0x1f0423d847f08f2 0x29a444482a50faa 0x1d4c0ab815902a6 0x32e09a80370fa2)))) (q (q (q (w 0x4d406586030275 0x1ce2065c47b08f2 0x100408683b113b2 0x32c00181fb08be) (w 0x1d4c44480370fa2 0x54c534877d08de 0x1f543e0815702b2 0x145c04387ce806f)) (q (w 0xdc23f8479074a 0x10c426685e0806f 0x147c0c187ce810f 0x115a01bc0370e72) (w 0x31c11840cb8776 0x97416e4131900e 0x237405782451256 0x4d601b849f11ce))) (q (q (w 0x16602c84170e89 0x2c09a80170039 0x65c00e413b801a 0xb6419b800b02a7) (w 0xa0c1d5800d06e2 0x115a09dc0170276 0x32a0abc6790c92 0x23741b88373062e)) (q (w 0xf9c0bc4159801a 0x5e601b813b049a 0x5620c1c0950275 0xed432d81598862) (w 0x5e408a8395099e 0x4ec1f3800b032e 0x1d0a08ac0170306 0x5660ac81798a36)))))))) (q (q (q (q (q (q (q (w 0x5640c1c51b0e69 0x71628d873282b3 0x5c08a839502b2 0x56428d80ee82b3) (w 0xf9c4738115002e 0x273c4eb41158276 0x5c10d82450016 0x24420acc1150276)) (q (w 0x19407541d787ce 0x56408a81d683eb 0x148400941158276 0x56628d80128277) (w 0x1dbc3a28a4d0ee5 0x75e35987670eda 0x7de22c888107c1 0x7a108c0990229))) (q (q (w 0x26c08a42318a42 0x23fc48b80a68527 0x7409a839c814f 0xa4c006800b0422) (w 0xcc41418152826b 0xa4c005800d026a 0x4ec00f41358422 0x84408a83e70277)) (q (w 0x29a08ac13506e2 0xa8c32d80a7870e 0x133c1438379076a 0x54e08a83e8826b) (w 0x1ccc39480630e85 0x84636880ef0e6a 0x25ea125c24b00b9 0x92a141c037104a)))) (q (q (q (w 0xb72125c2d9088a 0xdc2024293806e 0xade01b88448557 0x209a16dc037127d) (w 0xdc0ad42dd806e 0xc4601b882482b7 0x28e2194c0370ff5 0xdc4f54331806e)) (q (w 0xcde01b8992866b 0xf02191c0370645 0xdc4a74357806e 0xdc601b8ac686b7) (w 0xf3a1c7c037159d 0xdc50143b1806e 0xf0601b840c8777 0x16aa176c03705d9))) (q (q (w 0xdc4e043cf806e 0xe3601b838c87c3 0xba2147c037051d 0xdc01442e9806e) (w 0x75601b81d48053 0x3d201bc03700ad 0x15e0aa827b071e 0xe3e4d781151669)) (q (w 0xe3a1f3c0430dad 0x14843bb43e98622 0xb241638498880b 0xb2416381c6881b) (w 0x105e28f877e838f 0x1d7c36b811f0ef5 0xc2222c10d137a 0xb04161819b055a))))) (q (q (q (q (w 0x22f42e182530c66 0xb1c49a84cd0c56 0x1e0c0fd86f70596 0x1d7c22287870a3e) (w 0x65a018c5210eee 0x6c40ad82f902de 0xd341938293069e 0x90c29087770716)) (q (w 0xc428d84170f02 0x90c0a340318e22 0x1d1c200878682df 0x1e0c38881fb0062) (w 0xa4c0cc834e84a7 0x90c3c3832704ae 0x7ec1298781069a 0x93c0fa851b0ebe))) (q (q (w 0xc43a387110f06 0x2bc1884031880a 0xa3a057c38f05e6 0x94e121838f0632) (w 0x125212bc2f505b9 0x94c3c0428f8486 0x18dc3fc89350eea 0x1e1c0e385fd0bce)) (q (w 0x1e0c16582c7058a 0x1dfc29087770a36 0x48c1b642dd8a3e 0x252c18843198486) (w 0x13643ba8671071e 0x22f42f486330ff2 0xc643c089350c52 0xb743bc87870ebe)))) (q (q (q (w 0x93c16582c7058a 0x14843bb851b0f06 0x1dec018851f0efe 0xb7600b87748063) (w 0x1e1a18cc0310e5a 0x179431282cb126a 0xb14163877b0ff2 0x100612e8464869b)) (q (w 0xcbc0bb8a1f0526 0x90c25f83d103a2 0x1dfc18c834d0f02 0xc439687770a3a) (w 0x86c507434d8f06 0x1a4c09781da880b 0xb141cc826107e2 0xd343bd875f058e))) (q (q (w 0x1343ba44178f06 0x1cb41a6821b082e 0x34c050404d8062 0xb2416380ca869b) (w 0x71c2188ba48197 0xdf40c9832c838f 0x1d7c16382c50ef6 0x107a196c6930f06)) (q (w 0x32a20bc29d016e 0x1e1c1be81930862 0x1d7c07881450ef6 0x8a43c1804d0ef2) (w 0x71a065c0310e5a 0x1fe41be8431037a 0xb140a2877b0f0e 0x1e0c0268779058e)))))) (q (q (q (q (q (w 0x32c3bb80310e5a 0x179c3fc877a8197 0xb1c162840d0bfa 0x32c3a3804d0ef2) (w 0xcb2078c7830632 0x1ad442587770c0a 0x227420e8347016e 0xb143bd87f90bca)) (q (w 0x32c3a382c9058e 0x1e0c18c804d0ef2 0xc439680f10dae 0x3c17583ec809b) (w 0x33c066836f120e 0xc4396809d009a 0x32e018872d1096 0x13406585190eed))) (q (q (w 0x3c628c804c8197 0xb140ed83f1147d 0x1ddc3ba8783058e 0x4a428b877f01e2) (w 0x1dec3af80cb0d6a 0x145c3bf8323009a 0x3c43bb809d009a 0x1dfa065c0310e5a)) (q (w 0x10920c9c04d0a2e 0xf9a0dec32f05b6 0xc439682dd0196 0x12f44b584e8838f) (w 0x179444c86250c66 0x1e0c3ba87f906fa 0xb1428c877705e6 0x5cc3bd82cb058e)))) (q (q (q (w 0x91430184a103da 0xc4396804d095e 0x76e0c981c70e22 0xe3c429809f05f5) (w 0x1e0a0f6c173139e 0x1ddc0f687750ff2 0xb1c16285eb0a32 0xc4396877b009a)) (q (w 0x7b60c981c70e22 0x260c13682d106dd 0x32c36b811f009a 0x1c440b9877b0ebe) (w 0xc43968193038e 0x7b42e181db0f02 0x3c404f8776809b 0xc6018872d009a))) (q (q (w 0x15c026c1d902b5 0x3c601885488197 0x63c01b82b30781 0x63e10c83c0806f) (w 0x12bc0d081210ee5 0xad4026412186c2 0x79a026c3a70566 0x9040ad41938412)) (q (w 0x71e0d98b0514da 0x25ea0edca430005 0x4020f3c22f0a4e 0xbe414741ed925a) (w 0x33400242099452 0x1cfc20f86690fde 0xa743d485190a42 0x31408042198eb2))))) (q (q (q (q (w 0xc4497428f8062 0x2c17c8196858b 0xe7448042c78412 0x2dc08b81008593) (w 0xc29280370ede 0x1a04363849d1486 0x1cfc17c803b0682 0x1e5c37486a507fe)) (q (w 0x10c44fa897a806f 0xbe424e87c70a62 0x1fbc01b8579113a 0x2c1648797063e) (w 0x1ee403e80950136 0xde16387e705f2 0x10c41e584071545 0x1ee418f87ef07e2))) (q (q (w 0x28a416387e70f8e 0xbe401b83ef072a 0x45c1918796822f 0x45e1438037806e) (w 0x2a2165c407071d 0x1cfc054c2f902ee 0x1fba168c51b165e 0x86c3e387b9150a)) (q (w 0xfbc05b83f1072a 0x3e404f80a107da 0xb4616882c7050e 0xb0415f817f09ad) (w 0x1cfa0bfc5c30ab6 0x2c8422a42db8a42 0x218c48a42dd907a 0x175416e42fb8862)))) (q (q (q (w 0x7a41ef42dd8f8e 0xc42d141e98eb2 0xc8e01885528633 0x221a196c0310b95) (w 0xc42e843418062 0xe760188588868f 0x152a1e5c0310a8d 0xc411f43df8062)) (q (w 0xf9e0188640847f 0x11021ffc0311491 0xc4062440d8062 0x1c60188070818b) (w 0xaf207ec03101f9 0xc426f42bd8062 0x107e0188544883b 0x6a220c03108bd))) (q (q (w 0xc401f401b8062 0x30e01880c2807f 0x1120f1c03103c5 0xc40af40458062) (w 0x70e01881c282bf 0x5aa0ddc0310375 0x73401340318062 0x9b414b829b01ea)) (q (w 0x86413e82bf016e 0x1cfc11480770ede 0xa143d48b450a42 0x18442e18431081e) (w 0x9e3f783c90c12 0x11a20b5c40f006d 0x15ca0b5c16b05a2 0xe542858419082e))))))) (q (q (q (q (q (q (w 0x45c21882ef074a 0x181c434840f02d6 0x1fbc1e486091106 0xa640a24027804e) (w 0x86c491828282d7 0x2ac06f8454839b 0x15ec2bb856b0c0e 0x9cc04082cd0b06)) (q (w 0x27c13540ab823e 0x98435240df8452 0x2dc06886c70156 0xfc43e3876f039a) (w 0x241c06f873f0732 0x2a2c37440ab8436 0x3e414340ab8156 0xd840a2828681bf))) (q (q (w 0x47c41f86e8839b 0x1f1c3b780e71546 0xfb401b80de81cf 0xfc401340378156) (w 0x1f1c05587b9006e 0x2bc0e6402781ce 0x2ae0558116806f 0x2ac0c0809d03b5)) (q (w 0x7d2013c027006e 0x3ec0874037849e 0x1ce14280728157 0x922025c04b003d) (w 0xb433540ab8156 0x1cf439587290e86 0x1214335402d8e7e 0x7206fc73f0e6a)))) (q (q (q (w 0x1092073c9d706da 0x47c3b9410f8436 0x61c32d41178f96 0x29e40ad418792fe) (w 0x5c410f826904fe 0xb1c32d809f0852 0x23b40b54187830e 0x1f2c45c8456839b)) (q (w 0x1c4bc805b06e6 0x1e6c476830b0006 0x8a452f80170132 0x7343764007809a) (w 0xafc2e0885f000e 0x6c41d7829d03a6 0xc2a003c1cf0ee6 0x2dc111807d02e2))) (q (q (w 0x6b414a8413053a 0x9b413d827f1112 0x5ac3b9822906ca 0x1dc29783ec80b7) (w 0xc2c2b480f9074a 0x9fc13d8889000e 0x1bb404c834d04da 0x1f2a003c36500b6)) (q (w 0x28404786a9025e 0x1c08b86ed0ee6 0x1b2c09487ca80b7 0x45c376805b019a) (w 0xa2a003c773000e 0xea2012c289004a 0x47c369405b8486 0x84c13e41178e8a))))) (q (q (q (q (w 0x4a626685f6823f 0x4be04a84071451 0x12cc11b83070309 0x16e430382c10586) (w 0x145c44b86e482d7 0x4f44c141858006 0x1d940638744827b 0x22e1ef808a839b)) (q (w 0xfba0e7cb0d0005 0x1f0a0fac3ed05d6 0x45c3a7421996c2 0x9260e08846822f) (w 0x70412480150479 0x7c40c883e0802b 0xa04077419183de 0x2d410c823d0a3e))) (q (q (w 0x25400a810d1452 0x8f420381c1047a 0x247c14940158382 0x2d61738292812b) (w 0x7061f6835707dd 0xa0d6c1ad0005 0xa8416041ef8b2a 0x71e0e3800283e3)) (q (w 0x63e0c782b50781 0x12091c1230005 0x62124c0fb09de 0x4f40c8427d8942) (w 0x1eba09ec1731306 0x29c33542819016 0x1cf416b873e8507 0xa2639787290d5e)))) (q (q (q (w 0xa14bc5210641 0x1f409e429b823a 0x1d3c3218756856b 0x47603e811c85a3) (w 0x21bc059819f042d 0xa9408e88070af2 0x82400f411d818e 0x1e82044c07d0112)) (q (w 0x54118419f90be 0x24ea175c0ef05af 0x27c09e42b5856a 0xd5e1c7801e869b) (w 0x10c1d2c13d0005 0xdf40b584e88753 0x281c0f185cc82d7 0xcfc150829f02d6))) (q (q (w 0x15dc21788b70b72 0x201c432893b0afa 0xdf4063824f0902 0xdd421d8456853f) (w 0x6f60de83ba8543 0x16e40f8863302d5 0x7c612e805a82d7 0x1c121bac0ed0201)) (q (w 0x153a0a0c14103ca 0xebe06380c30f62 0x220c10b80e11705 0x16e42dd85ad10d2) (w 0x58c15f40e1854a 0x9a410f819082c7 0x5c604f81710852 0x87c13c42bf8006)))))) (q (q (q (q (q (w 0xe8419185f284f3 0xeee1f883988743 0x81400043df8966 0x275458782330402) (w 0x15dc43785b9042e 0x2cc40381ed0af2 0xec2000c0c7054a 0xd1405a43e1813e)) (q (w 0x23ec14940b58382 0x1842dd41c18556 0x87c0b2815a868b 0x24a220bc26504d2) (w 0x10a62188063132e 0xcfa217c11d0531 0x1e6c1f282a501c2 0x1f2a070c7970e92))) (q (q (w 0x1d3c3c687af085e 0x111610282c2885f 0x1e2a224c34d0531 0x11245a540e181c2) (w 0x38621780e10893 0x1ca2226c51b12d9 0x21a450044538a36 0x1f402a860707d6)) (q (w 0x18c28d801f08ae 0x71406384ef0862 0x60c226845302f2 0x11443a440e181c2) (w 0x1fbc08e81da82f3 0xd1419f418381f6 0x60c1be879b054a 0x180a0e2c31d02f2)))) (q (q (q (w 0x90c30d80030942 0x28c3ab8a070e1a 0x170c45e88830766 0x1844303860908c6) (w 0x17242e684570ba6 0x1d243ac8431000a 0x3ec3a886f30eba 0x6ea0edc24f0902)) (q (w 0x219435487db07f6 0x1f404b80631276 0x120429183a9018e 0x26ca04bc3d5049e) (w 0xa6208ec11d088e 0xa7c00f83db056a 0x1e6c3ed8709012e 0x76c0c180c7023a))) (q (q (w 0xc1c4ef8022812f 0x8e2ed839d05fa 0xf6c1a080c30201 0x10e401185c907ea) (w 0x217c40884570542 0x17042bb8899116e 0xa9419f85b90b7e 0x1ec43c587bd0f72)) (q (w 0x71404b874d0dfa 0x384240824f085e 0x250c2fc89148047 0x3b4403836304aa) (w 0x25e063837d0fde 0x95459288671229 0x31c07688070112 0x25c1f2879b054a))))) (q (q (q (q (w 0x25e4b6831d02f2 0x1ea061c2710889 0xf2c30f814d0292 0x1ee06080a3018a) (w 0x1ec168808910c9 0x22dc44180410186 0x182c30485c310d2 0x10c422b86110c0e)) (q (w 0x1d743a487590e52 0x1ee24087510de6 0x7fc00f82090e79 0x1f415284ef0862) (w 0x8443a1872f0e7e 0x18a051c0c701f6 0xa076c2fb04aa 0x21f40768043030e))) (q (q (w 0x28c076879b01da 0x116a03dc09700f6 0xeba051c45710b2 0xd1a076c91504de) (w 0x16fc45b85c700e2 0x170c076411d81da 0x10e41ba811d0c22 0x81410080a30876)) (q (w 0xb1c3db84cd0c8e 0xa943dc87b10dfa 0x46442a40a38e9a 0x1334323825504b2) (w 0x1ccc05180890f6e 0x293c3a682a50f72 0x38404b807b0f7a 0x20c39a407b8046)))) (q (q (q (w 0x1d3c3d782810f96 0x13b2011c02300f6 0x145c3f2407b80fa 0xe4403d80628107) (w 0xa942188b2f06fa 0xf8c09f80c70106 0x18e011831b0046 0x1c5400181710175)) (q (w 0xd144ea407b81f6 0x1e5c0fd879b054a 0x20e0b880030086 0x20c00f84ef0f39) (w 0x1ee031802300f6 0x20e0d785bd02b5 0x1d3407d81710095 0x1ec3c580430006))) (q (q (w 0x105a025c02300c6 0x6bc2de8aff04f6 0x403e8a230006 0x1f1c28b87cb0aba) (w 0x1d3c12780fb095e 0x1e343df80230f86 0xe6a000c04b0f5e 0x21bc2708217040a)) (q (w 0x4c42bc826d033a 0x93c40380b303da 0x1a41d04063854a 0x207c02085ff077e) (w 0x7fc21a806300fa 0x1efc37f87cb054a 0x2bcc3d7878d07aa 0x1f1421687c70236))))))))) (q (q (q (q (q (q (q (q (w 0x1d3c3e182810002 0x275a000c0230096 0x2ed2025c0010046 0x196c152843100c2) (w 0xed407582a9050e 0x133c00080230096 0x2b5a000c0230002 0x5a4001402382ee)) (q (w 0x2d2c07d870d0097 0xc0718a5c80c7 0x90c25f871507a2 0x3ec0318b970372) (w 0x1ee4e8842680c7 0x2dca044c0430095 0x10ac198854109e2 0x2dc0de8a3a812f))) (q (q (w 0x107c1c280188147 0x22c01885410006 0x13c410e813d0646 0x404145802100fa) (w 0x28bc04b80a3051a 0x93c07d84a10952 0x15dc1ea86f90f1e 0x16ec44185b90b5a)) (q (w 0xa9419f85bf116e 0x663cb80230f36 0x10dc21c850d02bd 0x1284592853f13be) (w 0x16fc3018883116e 0x133419f80030b76 0x1e543cd82a50882 0x1e5c3c78019048a)))) (q (q (q (w 0x42248b4b0df2 0x100c176401980c6 0x14b2010c2d305aa 0x5dc20d8197001a) (w 0x6414c81b9001b 0x118c01283248063 0xf9c30b85dd046a 0x10ec21c841d065a)) (q (w 0x217c592853f0b8e 0x16b445e8883116e 0x16e42dd85bf0b82 0x1e6c1528963067e) (w 0xc43ca878f0f2e 0x12040318019001a 0xf7200cc001081e 0x641f180190112))) (q (q (w 0xc61dd893a804b 0xc403e83931209 0xf8405b808308d2 0x86c186803b0cda) (w 0x1d540bc851d003e 0x18e01281708063 0x87c20b800b04c5 0x20e04181af04f6)) (q (w 0x84c28580b70c61 0x2260fc822d084a 0x1c416281e303ed 0x1c602080bf01fe) (w 0x281c43782330515 0x40411181e30af2 0x99c40f408b9276 0x1c4045807d07b6))))) (q (q (q (q (w 0x10e421d8089072a 0x133455586470856 0xa9404184690fbe 0x1c0401d867d0f3a) (w 0x2d1428e837d0f9a 0x640188063003e 0xc614c8001004a 0x79a01dc0b707c1)) (q (w 0x16e42d6828b0426 0xec0b88003161e 0x86c3cb879b054a 0xc43c9811b0e92) (w 0x660008019004a 0x6407d834d039d 0x9600c842d1696 0xf9c206823516ad))) (q (q (w 0xc61de837b06ee 0x7cc44b85930005 0x23e429f803111fe 0x16fc2d68883116e) (w 0xa9419f85b90b76 0x1f143e387cb0676 0x1efc3a7840f001a 0x5c40e740318f1a)) (q (w 0xc43e1811b01f6 0x660008019004a 0x9614984a9034d 0x131c30880b901d1) (w 0x92c1ac83910d5e 0x7b2018c72f0856 0x28a403e800b11d2 0xcbc0188427016e)))) (q (q (q (w 0xa944bd83a3004a 0x1ca402a873f0e86 0x10c001885d048a 0x146c00c80010e5e) (w 0xb8c073400b9696 0x2e00c80010016 0x248c04080b71275 0xfc420383110d1e)) (q (w 0x2b410d81790732 0x248c05b82cc804b 0x101c18886a50063 0x86c3f782a50732) (w 0x170c1e2893a8077 0x12cc4918611016e 0x61c1cc83f10622 0xec1be80430006))) (q (q (w 0x156c5bc403b8436 0xbb432f82511246 0x142c153853f02c6 0xf0c1a8848f01e6) (w 0x1a52031c2a50436 0x18c20383110062 0xec3cd82a512c6 0x2b41b68243004a)) (q (w 0x2c00c80010436 0x22c02f8084804b 0x108c49880b70696 0x1bc439b80fb084a) (w 0x4ac29c403183e6 0x189c30884a10b86 0x1c404583db0966 0x10ec0188395048e)))))) (q (q (q (q (q (w 0x2aac323842b0872 0x90c21e8289099a 0xa9419086f10e6e 0x7c394873f0e86) (w 0x2dea018c72f12da 0x5d420d84a10b1e 0x25f4313403b8e7e 0xe54038808b07b6)) (q (w 0x10ac21c843b0112 0x10f42668aab0c8e 0xa9437887370076 0xc394873f0e86) (w 0x1cbc4b6801f008e 0x4640bf403b81f6 0x12cc32386110402 0xc421e83f1099a))) (q (q (w 0x25b439b803b0486 0x1cbc39f8743054a 0x9400f85210e52 0x9600580190002) (w 0xc72018c0ad0039 0x2d2a01dc4590792 0x1c602a805f871e 0x72041c0151695)) (q (w 0x54c0e04085802a 0x22e14982e70556 0xda419583530815 0x28e0fe80a6812f) (w 0xa053c2670c51 0x6cc00140b382ca 0x2ee0ba80028173 0xa05fc1730005)))) (q (q (q (w 0x1c8400140c78416 0x38e0ef89ca81c3 0xa074ca6b0005 0x2adc00140ed905a) (w 0x3ee547800281e7 0x2ad208cc3ad0005 0xf04001411d83be 0x4c642e80028257)) (q (w 0xa09eca990005 0x69c001413f8e06 0x54e4cd80028293 0x2d320afc1810005) (w 0x2a44001416383be 0x5a6148800282cb 0xa0b8c1df036d 0x5f400141739646))) (q (q (w 0xd601a800282eb 0xa0bcc18f0005 0x644001417d8326 0x5fe00a801e8007) (w 0x6061f883f706ad 0x115a0c1c9711539 0xbd415b41878386 0x6460998842831f)) (q (w 0x56a0c9c55907ad 0x2c369418b8316 0x45c0cbc7450e9e 0x1dcc2148764822f) (w 0x90c0ba419d8ece 0x1d14012874e82eb 0x146c1638230834f 0x137408e41af806e))))) (q (q (q (q (w 0x8ac1d5815505b2 0x51c0ba805b042a 0x12a4180405b8486 0x7c4071832f0526) (w 0x50c0a040e38486 0x7c05781a6823b 0x51e12780eb0a42 0x1d3435880cf021d)) (q (w 0x2aac024842b087e 0x18f42e183428093 0x1a3c10382e504e6 0x1640da81910cda) (w 0x1b4c05787490092 0x1d1428d874f028e 0x1d5c3ac875d099a 0x3ac290801f035e))) (q (q (w 0x672024c2d7049e 0xb2c04b86910102 0x20449d40eb87d2 0xfc420380b70d22) (w 0x51e0148399021e 0x1d940e684310305 0x1d8409381d7028e 0x36c43c86d501d6)) (q (w 0x12428d824f006e 0x1d9c3b981af0eda 0x102412e83d281d7 0x51e17482a70886) (w 0x93c075801510f1 0x60e057802481d7 0x60c075419d8dda 0x60e290801f006e)))) (q (q (q (w 0xfa417980970591 0x7c01b851b035e 0x29c49a41a78a42 0x1174031831707e2) (w 0x10ac2fa836d0816 0x2c40d386d91556 0x674152818315d6 0xdc075851b035e)) (q (w 0x148400f804901b6 0x25c0f440a7849e 0x9416583e90d4a 0x7c05387ef0dd2) (w 0x146c01b80db0a42 0xfca01bc0eb0092 0xfa434d80970502 0x1f2c024851b0596))) (q (q (w 0x248c05b83f2812f 0x18c20383110d36 0x25c000836d0436 0x7c06d80650dbe) (w 0xdc19d87cb1122 0x6bc024851b049e 0x4c01bc2d701d6 0x18e00b89d68093)) (q (w 0x29427c80b50d19 0x182448a83c901be 0x10c4030807d0b76 0x7405687330852) (w 0xa94368873500c6 0xdc39587290e86 0x85c0378b8280c7 0x6942ad8869008a))))))) (q (q (q (q (q (q (w 0x23e4181865f0caa 0x1ccc23b843100ce 0x11a439e80e7099a 0x1cfc378836100c6) (w 0x1d0c15286d10e6a 0x5c01b872b0e52 0x1c2022c0170092 0x18e00b8045006e)) (q (w 0xd7418b89850b61 0x6c35783310846 0x1004117845d0426 0x1bc416a82a704ba) (w 0xe1c016401b8e6e 0xb601b873f0cd6 0x924399801b05d1 0xa9401680af003e))) (q (q (w 0x1cfc394872b0e86 0x18c0ba873d0e6a 0xdc1cb8037008a 0x2fc0ba81048037) (w 0x6e03180450036 0xdc00d801701dd 0x11600a83dc8037 0x16ec05680610e65)) (q (w 0x1d0c15289d5003a 0x1b44077872913ae 0xdc395873f03f6 0x94c02d40618036) (w 0x16e01b806100e2 0x1cf422080370e85 0x1cdc394872b00b6 0x6c01b873f01de)))) (q (q (q (w 0x1b9200dc0370e6a 0x5c00d405b8a2e 0x122424688c08037 0x1152030c1fb03ca) (w 0x217c4418063847e 0x18ec31a83850706 0x1062032c4e50206 0x15dc434828f00d2)) (q (w 0x18a01fc0c5007e 0x18e30386550692 0x1294251814d007e 0x19e15782ad00ca) (w 0x1b9c034c4410dd9 0x1b8436a86e90dbe 0x147410c406f8da6 0x12400d407182fe))) (q (q (w 0x774077401b802e 0x2c39a4097806e 0x6c01b872b0da2 0x2c0c483fc8017) (w 0x640258b3a814b 0x296052800b0036 0x1cd400080250061 0x6c01b872b0da2)) (q (w 0x147415f801e8003 0x29400081890ed6 0x295c15f82f0804b 0x294000801b0032) (w 0x6c1898025804a 0x8e2508022814b 0x145c59d89390dca 0x1b7c1be81fb0dda))))) (q (q (q (q (w 0x29400c86d90dd2 0x6c01281170016 0x1b7442f83de814f 0xbc44ea89b30b82) (w 0x295c1be81fb0dda 0x1b4c36c86e90dbe 0x29c00080a50032 0xff2012c01b004a)) (q (w 0x6c005831301ee 0x191c0f98184814b 0x65c37680b1054a 0x1ba436f86d906fa) (w 0x6c01280a50032 0x1b7c37380690016 0x29400c86e10dd2 0x6c012800b032e))) (q (q (w 0x3741c982688017 0x12d2034c21b013e 0x1d942188129090e 0x1dcc28e801f00d2) (w 0x49c07b876b08d2 0x1dbc3b087670eda 0x6c01280190e8a 0x11a2034c00b0002)) (q (w 0x22405b809f0536 0x226152821b021e 0x7cc04483b905e1 0x2aac323842b0bea) (w 0xdf437680b1054a 0x1b6437486df0dce 0x9403486d30daa 0x1a600580010036)))) (q (q (q (w 0x400d80190625 0x1a403780690016 0x6d41444001804a 0x6c01b8743005a) (w 0x124000400b8002 0x965a5804b0033 0x75c01e84330cdd 0x41aa876a805b)) (q (w 0x67a024c5170032 0xfc406784b31152 0x212c1f681f5016e 0xf8c3aa836f001e) (w 0x3e28b809d0036 0xe441ca83b70e91 0xfc4434885f07d6 0x2c3c44585b90b82))) (q (q (w 0x7ec00d88b900b2 0x1241aa800e8097 0x2d2c0008019004a 0x640008355165e) (w 0x145c1aa87c2801f 0x3c00080370e6a 0xe13d8002801f 0x64012c0f301ba)) (q (w 0x26e439940198002 0x1ca44b680ad03f6 0x12600d80370e56 0x1cc13584610965) (w 0x1dcc48383f1016e 0x103c10d83c30762 0x6c3b08745013a 0x16408f860e80d3)))))) (q (q (q (q (q (w 0x19bc21986b3017a 0x1844304855b007a 0x1d943b984310722 0x43a2876100d2) (w 0x3c00c80490036 0x164215888a80d3 0xfc40678469134e 0xec44828393012a)) (q (w 0x44c04e821b0786 0x1e2c4d9879a80df 0xf1c01e801b0e92 0x1bc0258b670c1a) (w 0x12404e806903f6 0x6c00c800f0002 0x1242aa801e8093 0x6c28e879280d3))) (q (q (w 0xfd41ec83fe80e7 0x134c42f84b314b6 0x275444c85570b82 0x11044d9816b054a) (w 0x1e743aa87010f9a 0x7ec039837d0a3a 0x64024801f00d2 0x48420287648093)) (q (w 0x1db401e866f0866 0x1d84395809d0412 0x1a600d80370e8a 0x3c02482c70015) (w 0x1e54220879a8017 0x6c3a4878f00e7 0x2d9c01e83c68113 0x101410480890096)))) (q (q (q (w 0x1a40fd800b013a 0x12400d80190002 0x34016400b801e 0x12400c800f0002) (w 0x49c01b872b0ec2 0x38c399402d8036 0x1d0c22089b30e7a 0xdc394873712da)) (q (w 0x7ec024800f0036 0x1ca025c019005a 0x6c3a4878f001a 0x64016800f0092) (w 0x181434740698096 0x1642b0874d019e 0x17842ab885f0862 0x1d5c2c984cd0c76))) (q (q (w 0x1ce1be875d001a 0x22642d0811d02d5 0xc3a044c1fb0bd6 0xd9c16f83d904fa) (w 0x12fc1e881d1062e 0x1aa204fc37d0486 0x1641c0855715e2 0x27c1fb810b019e)) (q (w 0x120400080730112 0x7c016804b00d2 0x3c00c80490016 0x275459681e480b3) (w 0x9a42e185a102ba 0xac259826d0c22 0x27c0fd8059014b 0x120400080730112))))) (q (q (q (q (w 0x7c016804b00d2 0x3c00c80490016 0x14ac34e844080b3 0x2053c3f71626) (w 0xf1a056c04b0132 0x29c01e8109026e 0x1cc044809f03f6 0x12c03484810002)) (q (w 0x124005801f005a 0x16400780190036 0x27c05680a5015a 0x12c03480730112) (w 0x2c00f802d03f6 0x400c80490902 0xafc5a2400b801e 0x2c00780370e7e))) (q (q (w 0xb404c83a4805b 0xdc005873f0002 0x2449089a6805b 0xfbc04a81f311ee) (w 0xb43b7821b00de 0x2c39f8001013a 0x260078113006e 0x6c30687f71365)) (q (w 0xb400587590ede 0x2d9c06c884a8093 0x43f787b90092 0x12600580370e7e) (w 0x2448284690725 0x3c04e80490436 0x401b800b0e7e 0x286a004c00b168a)))) (q (q (q (w 0x126005802d0036 0x9b405b85ef0191 0x298c504810b0866 0x1d643b7800f001a) (w 0x401b800b0e7e 0x2640248009005a 0x401b800b0e7e 0x2408d87c28013)) (q (w 0xdc0048735057e 0x86c06c400b801e 0xa2c109826b120e 0x19e45b3884b016e) (w 0x27542dc85ad007a 0x1e343a787cb054a 0xdc39a80010036 0x1f1c00581fb001e))) (q (q (w 0x7c04e80090ece 0x1cd400087c30a3a 0x1f2a005c0370012 0x1cc42cd401b854a) (w 0x1f140d0801b057a 0x120439a86ff001a 0x2c01b874f001e 0x1d9c3e3801903f6)) (q (w 0x2439a80990012 0x1b72000c0370002 0x1c400040099126 0x2c1c0823c8017) (w 0x25c01b800101de 0x2e14280018002 0x3e00082e302e5 0x7200cc1c70001)))))))) (q (q (q (q (q (q (w 0x3e000800f0232 0x104c0b481d30195 0x3c0b982e3074e 0x2007c0010172) (w 0xacc000401b844a 0xde0d88000805b 0x2024c0b90001 0x34c000404b81a2)) (q (w 0x1a6066800080b3 0x882037c2950001 0x8a400040718016 0x2260d6800080e7) (w 0x204ac2ef0001 0xd9400040978616 0x2960708000813f 0x2028c0510001))) (q (q (w 0x2c07e40a78716 0x2d60768000815b 0x205cc3710001 0xe9c00040bd8472) (w 0x32600581aa818b 0x2066c2e10001 0x4ac00040cf92a2 0x34e4a9800081a3)) (q (w 0x206cc4130001 0xf3c00040db82a6 0x386106800081bf 0x2071c8d10001) (w 0x2c00240e782be 0x2e0a28000800b 0x2075c1d90001 0x3d400040ed8392)))) (q (q (q (w 0x286050800081df 0x207ac0f90001 0x5cc00040f782e2 0x1de03b800081f3) (w 0x207ec1950001 0xd400041058482 0x15e02b8000806b 0x2084c1230001)) (q (w 0x5e400040cb8196 0x13602680008227 0x2003c0070001 0x31c07d4001804e) (w 0xe7c2938398804f 0x275c0078469018f 0x2cc07740fb803a 0x22406540b384fe))) (q (q (w 0xf7208cc0fb022f 0x2d4a08dc0fb020e 0xf8c37280dd02fa 0x2cc08d80b90a2e) (w 0x2e607d8119002e 0xae40e980dd03d5 0x37c05c80c507a2 0x3c23480b30232)) (q (w 0x6fc056400f81f6 0x3f419a801c815b 0x45412b897a8173 0x11a400e8327066a) (w 0x6205cc9d70172 0x2d200cc101016e 0x3fc20c8395120e 0x181c2c088690032))))) (q (q (q (q (w 0xdf421884570c22 0x74154865b076a 0x6600780b9050e 0x250c25d80c10159) (w 0x181c43488bd0082 0xc7c21884571556 0x196c1da837d099a 0x6414382a906f2)) (q (w 0x21400780b915d2 0x10600b8019899e 0xecc43484f50829 0x2aac1c882bb0c0e) (w 0x1f943b5831f0862 0x145c1f18a6f0f6a 0x3e4020800f01ce 0x114216801905c6))) (q (q (w 0xbfc0a787648083 0xe4430886090b86 0x1ac05b829d1172 0x36c062804d000e) (w 0x39c039800b0092 0x22e45bf8bb4808b 0x31402680b7053a 0x2541ca811701b2)) (q (w 0xd84007804508d2 0x6402080e70016 0xbfc2dd814e808b 0x1c03580b7053a) (w 0x12406d80c5009a 0x1da042c0e700e6 0x1d9c0428469020e 0x1cc00780450f5e)))) (q (q (q (w 0x8f2007c0190082 0x104039800f01d2 0xd400e400f8032 0xd41ee4019801e) (w 0x56c0e981a88083 0x45c13d8041018a 0x3c00c80b301e6 0x660f9813c801f)) (q (w 0x1cd2020c1f30149 0x1cf43a1872f1556 0x4c45a540458e7e 0x5940248245001e) (w 0x145274049801e 0xa5c43d400590fa 0xbdc01382f9003e 0x3c044815b03de))) (q (q (w 0x9c0b2800e804f 0x16002801e804f 0x454008805300f1 0x2ec17b8567117e) (w 0x1e6c12f86948023 0x22e4055861b0f16 0x1b7431c86d880a7 0x22e4022805315d6)) (q (w 0x524097804f0942 0x34414e81090002 0x25b4017404580d6 0x21f443c873f0e6a) (w 0x11400f8521087a 0x104068829d0212 0x41408981990022 0x29c22e800f02a2)))))) (q (q (q (q (q (w 0x12401380cd072a 0x4040048618805f 0x18f43198581117a 0xd7c03e837309d2) (w 0x14c41498a290066 0x93402e84a10952 0x7cc19c80010292 0x4fa004c00f027a)) (q (w 0x524004853100f2 0x12c0378199000a 0x55426d801b005a 0x4405b80a708ba) (w 0x9c0668109005e 0x191a004c049001e 0x1cfc39a896d017a 0x21f443c85210562))) (q (q (w 0x86c2108019003e 0x44004806b01ae 0x12401380cd005e 0xb403a4009801e) (w 0x89c0048111047a 0x2602480270036 0x2405f800301dd 0xd409d4003801e)) (q (w 0xe00180250006 0x278406440098626 0x30c0f28b0f037e 0x50437a400f83f6) (w 0x17c02340118286 0x275c001851b00aa 0x7ec15886468033 0x9602180028037)))) (q (q (q (w 0x9e13f816d01dd 0xb65a580a90031 0xd3c18885850665 0x32c0e8803700a2) (w 0xb417180eb00ae 0xb601683dd0032 0x1e3431e8023086d 0x5dc07740238bbe)) (q (w 0x8c2e1883b04da 0x1e22011c0030ec2 0x6402180230a32 0xf8a011c02d0006) (w 0x290c00180230086 0x6640bd40238006 0x170c2d080df1076 0x17d415682af0d56))) (q (q (w 0x17842ab801b0c7a 0x9c37684cd0b26 0x1b3412786df079a 0xb437386d90dc2) (w 0x1ba400c86d503f6 0x16c24080030046 0x14dc3e9401b8046 0x62011c47308ea)) (q (w 0xa00cc01b002e 0x20c00c401b964e 0x9e17c81f48033 0xb621f82b10cfd) (w 0x62017c1590031 0x1e2201ac02f140a 0x9c2e7879f0c5e 0x2640018a0904da))))) (q (q (w 0x382013c5190032 0x2cbc3b587c307f2 0x145c01383e307ba 0xd402c80691172) (w 0x6600c8003005e 0x146c00f8055071d 0x5c4eb80190a32 0x2a00bc0830032)) (q (w 0x7a00cc017004a 0xb1c00180278b2e 0x19cc574402f802e 0xaa2017c003005e) (w 0x5c0064035804a 0x1b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429339760),(1,46),(2,981902378726047776),(3,12281938034),(4,13825720384),(5,12281856078),(6,15772475575),(7,3568530311641635819797157393001582385713922080),(8,20267261987),(9,12215115830),(10,1761313),(11,115),(12,1499167),(13,13824950303),(14,15436791990),(15,1753174),(16,1040451924875878514),(17,202316918038575),(18,647199),(19,963883582170054703),(20,8523391177982414659698),(21,279803768576604373966018437152),(22,309519165923789298673947770909),(23,129206442180766),(24,1035948323033202742),(26,126457663111199),(27,15772000427),(29,106393515834313753963986976),(31,1022660879583570851240069038111),(35,927841589400092719),(37,14698127515),(38,100616723734642),(39,8634062633025789968498),(40,129207784259738),(44,14698143899),(48,747749939867752461023859564586),(49,560806112185615229008011314614460590981152),(50,20771499908641220517549033045258272800),(51,6277800637919820623248410449593434586194389634050510060519455),(52,10671595675),(53,1277980),(54,96718677764131256539545629),(56,1378164161628233746),(57,12282388594),(59,1017933376915955826),(61,1058470171944501402),(67,2535581007247682051848164851703840),(69,968390482010407065),(70,10671571097),(75,100616455241842),(79,12349530226),(80,100615649935474),(81,309519165923789312967598931985),(83,15168086130),(87,15503909071),(88,1053929182612791326),(99,124259512541298),(103,851272699154243614),(105,10738720925),(106,10470228001),(113,14698152095),(114,1040451924875460722),(117,1499305),(118,14698340511),(120,15089589791725851959306),(122,13356163186),(123,8633923003842873409583),(129,34155991763780352531103776),(135,990912328974418034),(136,10604478497),(146,10470162465),(147,113256207884352),(150,130870832168244530724995101),(151,15503909017),(154,70730646931614497103020064),(157,14362787999),(163,69823546688980564420206706),(166,14905419600110310195234),(171,12987489691780497276944),(173,12081004712),(177,128654740119599),(179,279803768724178326555627741209),(183,1058472920723611762),(192,1040445319886348313),(195,32156202863227121072993496880998664564072807374874),(197,101716906573991),(198,111225344855148633803726895),(199,118211393192089),(200,10671595673),(201,71032915316054894205812850),(218,118208171581585),(229,100065759387672),(234,968390482010407057),(257,114856586867443558987186241),(263,6494033124652764831889),(269,120410953375858),(280,1753143),(285,7708172341677700124820318760296474),(286,10604445729),(287,7707625168855826912316079257256008),(289,129208120270962),(294,118211795902578),(304,120410952900722),(316,824258247879999602),(321,30242857880608927872891971993631850528),(327,122414291183437625738649622),(329,14228750536),(337,126456052187152),(339,16443416690),(340,126457663111246),(355,129208120172658),(357,127008023109785),(359,986406529451376754),(365,12214730839),(366,12987489730268505505904),(373,1490977),(383,1032495794575179479080858001434),(384,129208187412594),(388,1017933926604423282),(392,14564384972),(394,1049459124130234482),(396,32342455257719094366240786),(403,124259244089458),(404,14832836817),(411,14430101663),(414,1630361895557537869),(419,1837523629186318408),(429,121510599155912),(444,128658296979562),(447,113259362132049),(454,116562259992721),(456,12987016787981905813536),(472,986406526230118514),(473,109412398870107956041179215),(474,126458468417626),(477,120410952581209),(498,981897974974750798),(517,990912328974811250),(542,128657223237738),(549,106390084321065885076414496),(551,12987192428367373336655),(564,15705358563),(595,1621353597059530792),(608,1035913683047817277),(615,15436529760),(636,129206509478033),(667,13577312604388730609711),(682,15435751488),(683,279807093454649707523289243680),(688,12986944724889504055321),(696,3416349),(699,3383583),(712,927827290380312637),(713,111225787599529898595065903),(719,3481903),(720,3547439),(724,3383607),(737,3547457),(738,127008761258153),(739,111234162421339913628229664),(742,1837531326975754294),(747,1441237650182111264),(751,113254932553775),(752,279807093454708262015361998880),(753,10671562897),(762,119857371389982),(765,85770296361021),(774,13825605713),(786,3416427),(808,981871586695684126),(811,10551929453568162258970),(812,123617277192009961460531234),(813,15436529788),(820,85769423691837),(826,279803768724178326555694850080),(831,309519165923766780676683456544),(837,129207314866383),(893,927827294809350172),(974,15436791932),(1019,9664077871),(1031,3383599),(1032,12986944725439260139551),(1045,2974049),(1053,11806425149669892284448),(1057,10738720921),(1059,10604380193),(1069,118208171581593),(1071,3514721),(1073,1445708812874547232),(1076,3383643),(1078,118761685827751),(1084,14362787904),(1085,117659959279646),(1086,14362787964),(1089,3416445),(1096,12214599767),(1115,3481969),(1116,14631010397),(1118,3383659),(1133,100617260572822),(1138,11806618804453869215776),(1151,13577366650333239574576),(1163,3023201),(1169,120410617782426),(1178,13356005721448725102666),(1213,14497276114),(1228,936836693692129420),(1240,96718234826095207838384153),(1246,14429716639),(1266,134155989614649),(1270,113259362123823),(1293,113259362254895),(1315,12987070831177165439005),(1319,119861130215514),(1323,1058472916629209118),(1341,119857237205085),(1344,129204831371294),(1385,126456052252696),(1395,126454440845342),(1396,126456052301854),(1409,927827291655610446),(1412,85769423954013),(1418,197919140020263),(1423,128656685768782),(1427,113253993013279),(1429,15503843409),(1454,13614206068893428342816),(1474,15435563063),(1475,15436529728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2c1fb802b0dd1 0x17d2020c003002e 0x433a802b0776 0x2c00180410db6) (w 0x10636f8689002e 0x64020826d013d 0x5c00cc23d0012 0x8fc01d402f805e)) (q (w 0x2dc1c1804f07ca 0x217c08088ff0b8e 0x17042bb8883116e 0x26c42dc85bb0b7e) (w 0xc00085df163e 0x1e3c004823d002e 0xbc3ca879b0f1a 0x9439786950102))) (q (q (w 0x632013c003004e 0xc058800116ba 0x8f401786ed002e 0x1b4413986df0db2) (w 0x21ec01386890012 0x2600b8019004e 0x2e1400cc017058d 0xbe02c804e804f)) (q (w 0x22dc25d81e111fd 0x112c303860b117a 0x13340178765063e 0x5c00081270ee6) (w 0x1db400a80030ec2 0x1d9c3958009004e 0x43406980d4804f 0x9e01388788077)))) (q (q (q (w 0x99407a853510d9 0x1cc004809d012e 0x1552020c017004e 0x113a006c027001a) (w 0x117421883b31056 0x1c07680770eca 0x5c3b7800d0eda 0xfdc01387610012)) (q (w 0x1a443b380410ec6 0x16404d83b0801b 0x1060858008804f 0x59c308812d0d5d) (w 0x133c569865b0722 0x26c02080691172 0x400a800d0006 0x5c00480270032))) (q (q (w 0x56a020c0190552 0xcbc01b82930b8a 0x1ec02880a70612 0x74022c0170486) (w 0x126004804100b2 0xdc0ad84ab0601 0x90c0c98243014e 0x5c0208049003a)) (q (w 0xa9c4f286748083 0x248c149842b06b6 0xb3c010810f062a 0x5c00180590436) (w 0xf40ab4021802a 0x170453d885f036a 0xdf400a883b0cea 0x133432c85568093))))) (q (q (q (q (w 0x1cdc39e87430b9a 0xc13982770de2 0x5c000801507aa 0x1a8c0438698809f) (w 0x84024804f0d52 0x5c00080150006 0x16408740218902 0x17ec33f842b1172)) (q (w 0x1f2c01e8679036a 0x5400180210f8a 0x3402080170002 0x2c0c10140218012) (w 0x22dc47f837f036a 0x26c42dd85bf1106 0x1a54397879b0f2a 0x10400480210f1a))) (q (q (w 0x5c00081fb002a 0x2b4a00ac003001a 0x133c154804904e6 0x400a8013005e) (w 0x104001800d0012 0x23fc3a14015802e 0x182c13988b70e7a 0x7ec1fb85610056)) (q (w 0x1cba010c1cb06fa 0xb6c44880210a42 0x2400a801f0076 0x560208003001a) (w 0x8600a80ed0011 0x1af43d785fb05fd 0x22e42dd86750057 0x2dc034826d0586)))) (q (q (q (w 0x4050826503f6 0x2c0398003013a 0xaa017c017000e 0x170442f82dd0722) (w 0x9b445c88e50b76 0x28413280b700d2 0x1c00580730006 0x54010802f002e)) (q (w 0x2404c8009001a 0x1e004803b002a 0x1c1b0800b170d 0x2bc0034009802e) (w 0x164c48b8810801b 0x1cf43a181811656 0x8c4346873f0e6a 0x5c0b783610016))) (q (q (w 0x3443c887b0006 0x5c00383610016 0xd84005800d000a 0x102a006c017000e) (w 0xbd4195836b0652 0x5c10d897b0622 0x1c1b0800b003a 0x2200ac00d002e)) (q (w 0x9344bd4009801a 0x8627c831103aa 0xc28f80390cfa 0x84335402b802e) (w 0xd8400580030072 0x34003802b002e 0x1c1b0800b1502 0x52c0384021802e)))))) (q (q (q (q (q (w 0xc1458a84a704b6 0x14dc06085a50c3e 0x22dc080828f11fe 0x16e42df85770b52) (w 0x147c13989b10e02 0xc0fd80170102 0x104433f402b899a 0x12940a68935055a)) (q (w 0x18429b819b0906 0x22f445b8101051e 0x16e42df8577101e 0x128c031402f899a) (w 0x5342188065007e 0x9dc13a82af0e6a 0x5c01782c30582 0x1bc4266800303f6))) (q (q (w 0x10e411d402f8e6e 0xe407f82ad0712 0xcf418c85ed068e 0x128c24184a501e2) (w 0x18447f85370346 0x21a445e8883116e 0x16e42dd85bf101e 0x1fc26681fb0586)) (q (w 0x12e424185368077 0x167440786250c66 0x9dc13a831900c2 0x1cec017807f0076) (w 0x133401586f10e6e 0xde432d8ad3076a 0x5c00383610016 0x40108ae90006)))) (q (q (q (w 0xd840058009003a 0x540068017000e 0x2bc1184009847a 0xd8400580090026) (w 0x72006c017000e 0x1c1b0800b066e 0x1e00b800d0012 0x291a004c01704c2)) (q (w 0x175c5848669030e 0x943cd400d8fde 0x2394011800d00da 0x1f2a006c003164e) (w 0x343b387c700da 0x167c2dc86070022 0x15f42bb8571116e 0x1ac00186570af2))) (q (q (w 0x11405b804b008e 0x7c001801714ae 0x2400e400d8012 0x218c0364009801a) (w 0x5bc00e400d887e 0x2600480170d16 0x1cc003809311b5 0x260048015802e)) (q (w 0x12010c03515d1 0x63a004c0090032 0x1c01c82a309f2 0x240108003003a) (w 0xbac004c0151502 0x8e04980068043 0x25c13282790315 0x1cc02680370046))))) (q (q (q (q (w 0x4440108007002e 0xb2c43c40098012 0x43a00dc0070036 0x8602580170052) (w 0x1e6a00dc01b170d 0x1e542c88b030cfe 0x5c1658001004a 0x8e1188003000e)) (q (w 0x10c00f82cb0f19 0x1c00180231122 0x8c01082308047 0x7400b80c68047) (w 0x2400d802308d2 0xe40a3866a8037 0x1cbc00380170006 0xc01686af0086))) (q (q (w 0x1cac39e873f0e86 0x8c00b80308047 0x6e004801b0e6a 0x14011c12f000d) (w 0x4e44cc40258036 0x22c1c68033000e 0x147c01682a90d86 0x133c09a865b0086)) (q (w 0x419381fb06f2 0x2e1c0018017000e 0x6c012800508d2 0xb2c39740258012) (w 0x10c426685e1000a 0x1cac003873f0e86 0xc004873d0e66 0x1334033867e800b)))) (q (q (q (w 0x1cfc0fd87430862 0x1ccc39b86f1002e 0x1439e873b0006 0x6c012872b0e6a) (w 0x19442f040058012 0x1aac16580210db2 0x1bb4058802d10f6 0x1b5400180070dd2)) (q (w 0x2400286e70dbe 0x5400286d115ce 0x83a00ac2eb000b 0x1c00180f702c6) (w 0x5200dc017009a 0x33c00d402181d6 0x5400580210086 0x140868111108e))) (q (q (w 0x1600480170006 0x1c00b809101c9 0x1400c813a8013 0x21f401686ae8017) (w 0x4cc00ac521087a 0x7c003889101c6 0x7c43c82db0006 0x26002800b0012)) (q (w 0x1d9405185e30cdd 0x1d9c3b6876f0ee6 0x6600280070006 0x1a00dc9bd0009) (w 0xa0c52740218bc6 0x84290843d10fa 0x7ec00d801f1122 0x2c00280090032))))))) (q (q (q (w 0x54448401b8006 0x640018023003e 0x2c003801b0266 0x8c2004c009000a) (w 0x5c004873f0002 0x1c02c808c8003 0x408688428013 0x492000c007000a)) (q (w 0x84002400b81a6 0x660008b86802b 0x8dc0098161001d 0x239416080110982) (w 0x184423985c30b42 0x216c00184570206 0x22e42678007000a 0x14003885b004e))) (q (q (w 0x543fb8017095e 0x3e00c80030002 0x3400381910df5 0x3c3ce89ed0006) (w 0x183400c8003000a 0x5450d8001002a 0xcdc002400d8006 0x36000801d001a)) (q (w 0x1fdc00680010269 0x140048003002a 0x43400a800a8003 0x236a000c0050002) (w 0x140008073011e 0x7002e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h59 h67 h69 h95 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1197,Z2253,Z3741⟩,⟨Z518,(R u124 Z1430 124),Z2594,(R Z3914 u120 120)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1803 34),Z2958,Z4005⟩,⟨(R u18 Z982 18),Z2021,Z3467,Z4093⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1260,Z2320,Z3800⟩,⟨(R Z561 u73 73),Z1502,Z2647,Z3934⟩,⟨Z789,Z1867,(R u63 (R u59 Z3037 59) 63),Z4029⟩,⟨Z1038,Z2088,Z3543,Z4116⟩⟩,⟨⟨(R u7 Z315 7),(R u18 Z1308 18),Z2351,Z3848⟩,⟨Z631,(R (R Z1630 u31 31) u64 64),Z2745,Z3954⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1911 34),(R (R Z3200 u61 61) u64 64),Z4047⟩,⟨(R u18 Z1087 18),(R u98 Z2145 98),Z3618,(R Z4134 u112 112)⟩⟩,⟨⟨Z405,Z1375,Z2511,Z3881⟩,⟨Z694,Z1751,Z2878,Z3973⟩,⟨Z935,Z1958,Z3399,(R Z4067 u96 96)⟩,⟨(R u7 Z1132 7),(R Z2192 u47 47),Z3670,(R Z4154 u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1211,(R u124 Z2265 124),Z3759⟩,⟨Z531,(R (R Z1469 u31 31) u61 61),(R u59 Z2603 59),Z3919⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u34 Z1815 34),(R (R Z2964 u123 123) u125 125),(R Z4015 u126 126)⟩,⟨(R u82 Z997 82),Z2033,Z3493,Z4103⟩⟩,⟨⟨(R u1 Z213 1),Z1274,(R (R Z2328 u111 111) u125 125),Z3808⟩,⟨Z587,Z1509,(R u124 Z2681 124),(R Z3939 u126 126)⟩,⟨Z793,Z1877,(R u128 (R u124 Z3110 124) 128),Z4034⟩,⟨Z1046,Z2102,Z3572,(R Z4120 u120 120)⟩⟩,⟨⟨(R u7 Z361 7),(R u82 Z1323 82),(R (R Z2378 u112 112) u126 126),Z3854⟩,⟨Z637,(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125),Z3958⟩,⟨(R u18 Z890 18),(R u34 Z1922 34),Z3318,Z4053⟩,⟨(R u18 Z1095 18),(R u98 Z2154 98),Z3633,(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),(R (R Z2537 u81 81) u97 97),Z3900⟩,⟨Z704,Z1778,(R (R Z2884 u55 55) u64 64),(R Z3977 u120 120)⟩,⟨Z950,(R (R Z2005 u111 111) u119 119),Z3424,(R Z4072 u96 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3686,Z4159⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u71 71),(R (R Z1234 u96 96) u120 120),Z2285,Z3764⟩,⟨Z545,Z1481,Z2624,(R Z3925 u96 96)⟩,⟨Z780,(R u98 Z1836 98),(R u124 Z2994 124),Z4020⟩,⟨(R u82 Z1007 82),(R (R Z2062 u112 112) u120 120),Z3505,Z4107⟩⟩,⟨⟨Z287,Z1288,Z2332,Z3823⟩,⟨Z614,Z1516,Z2706,Z3945⟩,⟨Z797,Z1892,(R u128 (R u124 Z3114 124) 128),Z4039⟩,⟨Z1058,Z2117,Z3594,Z4125⟩⟩,⟨⟨Z397,(R u59 Z1345 59),Z2450,Z3866⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),Z2762,Z3964⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),Z3325,Z4057⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3641,Z4144⟩⟩,⟨⟨(R Z483 u2 2),Z1399,(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨Z715,(R u67 Z1782 67),(R u59 Z2916 59),Z3983⟩,⟨(R u67 Z960 67),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3452,(R Z4076 u96 96)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2223,Z3703,(R Z4166 u126 126)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z1247,(R (R Z2299 u47 47) u61 61),Z3774⟩,⟨(R u67 Z555 67),(R (R Z1497 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3930⟩,⟨Z784,Z1854,(R u63 (R u59 Z3030 59) 63),(R Z4025 u112 112)⟩,⟨Z1023,Z2070,Z3525,Z4111⟩⟩,⟨⟨(R u7 Z308 7),(R u18 Z1302 18),Z2341,Z3830⟩,⟨Z621,(R (R Z1552 u96 96) u126 126),(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨Z814,(R (R Z1904 u69 69) u97 97),(R u124 (R Z3121 u123 123) 124),Z4043⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2131 34),Z3614,(R Z4129 u120 120)⟩⟩,⟨⟨(R Z401 u71 71),(R u59 Z1357 59),(R (R Z2460 u47 47) u64 64),Z3875⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1739 98),Z2789,Z3969⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z3337,(R Z4061 u120 120)⟩,⟨(R u82 Z1120 82),(R u59 Z2178 59),Z3661,Z4148⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1423,(R u98 (R u82 Z2577 82) 98),(R Z3909 u112 112)⟩,⟨Z723,(R u67 Z1792 67),(R u59 Z2928 59),Z3993⟩,⟨Z970,Z2016,Z3462,Z4083⟩,⟨Z1190,Z2236,Z3733,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1199,(R u124 Z2257 124),Z3745⟩,⟨Z519,(R u124 Z1436 124),(R u59 Z2596 59),Z3915⟩,⟨Z751,(R u34 Z1810 34),(R (R Z2959 u123 123) u125 125),Z4007⟩,⟨(R u18 Z983 18),Z2025,Z3488,(R Z4095 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1262,(R (R Z2323 u111 111) u125 125),Z3801⟩,⟨Z565,Z1503,Z2653,Z3935⟩,⟨Z790,Z1868,(R (R u59 Z3042 59) u60 60),(R Z4030 u120 120)⟩,⟨Z1039,Z2091,Z3553,Z4117⟩⟩,⟨⟨(R u7 Z320 7),(R u82 Z1316 82),Z2362,Z3849⟩,⟨Z632,(R (R Z1631 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),(R (R Z3201 u61 61) u64 64),(R Z4049 u126 126)⟩,⟨(R u18 Z1088 18),(R u98 Z2148 98),Z3619,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1389 u95 95) u123 123),Z2512,Z3895⟩,⟨Z695,Z1752,(R (R Z2880 u55 55) u64 64),Z3974⟩,⟨(R Z941 u3 3),(R u7 Z1962 7),Z3412,(R Z4068 u96 96)⟩,⟨(R u7 Z1135 7),Z2198,Z3680,Z4155⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1214,(R u124 Z2269 124),Z3761⟩,⟨(R Z536 u3 3),(R (R Z1470 u31 31) u61 61),(R u59 Z2608 59),Z3922⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1826 98),Z2965,Z4017⟩,⟨(R u82 Z998 82),Z2041,Z3495,Z4104⟩⟩,⟨⟨Z247,(R (R Z1282 u73 73) u81 81),Z2329,Z3809⟩,⟨Z588,Z1510,(R u124 Z2682 124),Z3940⟩,⟨Z794,Z1880,(R u124 Z3111 124),(R Z4035 u96 96)⟩,⟨Z1048,(R (R Z2112 u73 73) u97 97),Z3579,Z4121⟩⟩,⟨⟨Z379,(R u82 Z1325 82),(R (R Z2379 u112 112) u126 126),Z3855⟩,⟨Z638,(R u34 (R u1 Z1669 1) 34),Z2753,(R Z3960 u126 126)⟩,⟨(R u18 Z891 18),(R u98 Z1932 98),Z3319,Z4054⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3635,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),Z3901⟩,⟨Z707,(R u67 Z1779 67),Z2912,Z3978⟩,⟨(R u67 Z951 67),(R (R Z2006 u71 71) u111 111),Z3434,(R Z4073 u96 96)⟩,⟨(R (R Z1178 u71 71) u119 119),(R (R Z2219 u111 111) u123 123),Z3688,(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨Z159,Z1235,Z2294,Z3765⟩,⟨(R u67 Z546 67),Z1490,Z2630,Z3926⟩,⟨Z781,(R u98 Z1837 98),(R u124 Z2995 124),Z4022⟩,⟨(R u82 Z1008 82),(R (R Z2063 u112 112) u120 120),Z3517,Z4108⟩⟩,⟨⟨Z288,(R u18 Z1290 18),Z2333,Z3826⟩,⟨Z615,Z1532,Z2710,(R Z3946 u96 96)⟩,⟨Z804,(R (R Z1900 u69 69) u97 97),(R u128 (R u124 Z3115 124) 128),Z4040⟩,⟨Z1064,(R u34 Z2119 34),Z3595,Z4126⟩⟩,⟨⟨Z398,(R u59 Z1350 59),(R (R Z2456 u47 47) u64 64),Z3868⟩,⟨Z660,(R u98 Z1735 98),Z2767,Z3965⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),Z3327,Z4058⟩,⟨(R u82 Z1113 82),Z2166,Z3642,(R Z4145 u120 120)⟩⟩,⟨⟨(R Z484 u2 2),Z1400,(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨Z718,Z1789,Z2922,Z3985⟩,⟨Z961,Z2011,Z3456,(R (R Z4078 u96 96) u126 126)⟩,⟨Z1182,Z2224,Z3706,Z1182⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z1248,(R (R Z2300 u47 47) u61 61),Z3793⟩,⟨(R u67 Z556 67),(R (R Z1499 u95 95) u125 125),(R Z2644 u123 123),(R Z3931 u112 112)⟩,⟨Z785,Z1855,(R u63 (R u59 Z3031 59) 63),Z4026⟩,⟨Z1027,Z2076,Z3536,(R Z4113 u126 126)⟩⟩,⟨⟨(R u7 Z309 7),(R u18 Z1303 18),Z2343,Z3831⟩,⟨Z622,Z1620,(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨(R (R Z826 u96 96) u112 112),Z1905,Z3197,Z4044⟩,⟨Z1076,(R u34 Z2132 34),Z3615,Z4130⟩⟩,⟨⟨(R Z402 u71 71),(R Z1362 u31 31),(R Z2461 u64 64),Z3877⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z1740 98),(R (R Z2801 u120 120) u126 126),Z3970⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1949 98),Z3339,Z4062⟩,⟨(R u82 Z1121 82),(R u59 Z2180 59),Z3663,(R Z4151 u126 126)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u124 Z1424 124),(R u98 (R u82 Z2583 82) 98),Z3911⟩,⟨Z724,Z1799,Z2946,Z3995⟩,⟨(R u18 Z972 18),Z2017,Z3463,(R Z4085 u112 112)⟩,⟨Z1191,Z2241,Z3735,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1200,Z2258,Z3756⟩,⟨Z522,Z1447,Z2598,(R Z3917 u126 126)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1811 34),(R (R Z2960 u123 123) u125 125),(R Z4009 u120 120)⟩,⟨(R u18 Z985 18),Z2028,Z3489,Z4097⟩⟩,⟨⟨(R u1 Z211 1),Z1265,(R (R Z2325 u111 111) u125 125),Z3803⟩,⟨Z575,Z1504,Z2654,(R Z3936 u120 120)⟩,⟨Z791,Z1874,(R u128 (R u124 Z3108 124) 128),Z4031⟩,⟨Z1043,Z2093,Z3560,Z4118⟩⟩,⟨⟨(R u7 (R Z323 u3 3) 7),(R u82 Z1319 82),Z2364,Z3850⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),(R Z3203 u64 64),(R Z4050 u96 96)⟩,⟨(R u18 Z1089 18),(R u98 Z2151 98),Z3620,(R Z4136 u112 112)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1390 u95 95) u123 123),Z2513,Z3896⟩,⟨Z698,(R Z1770 u3 3),(R (R Z2881 u55 55) u64 64),Z3975⟩,⟨Z948,(R u7 Z1971 7),Z3417,(R Z4069 u96 96)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2200,Z3682,(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1232 u96 96) u120 120),(R Z2271 u112 112),Z3762⟩,⟨(R u67 Z543 67),(R (R Z1471 u31 31) u61 61),(R u59 Z2609 59),Z3923⟩,⟨Z777,(R u98 Z1827 98),Z2972,Z4018⟩,⟨(R u82 Z999 82),Z2044,Z3496,(R Z4105 u112 112)⟩⟩,⟨⟨Z249,(R (R Z1285 u73 73) u81 81),Z2330,Z3813⟩,⟨Z590,Z1513,(R Z2696 u120 120),Z3943⟩,⟨Z795,Z1881,(R u124 Z3112 124),Z4036⟩,⟨Z1051,(R (R Z2115 u73 73) u97 97),Z3589,(R Z4123 u126 126)⟩⟩,⟨⟨Z395,Z1337,(R (R Z2381 u112 112) u126 126),Z3857⟩,⟨Z647,(R u34 Z1719 34),Z2755,Z3961⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),Z3321,Z4055⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3637,Z4141⟩⟩,⟨⟨(R u1 Z424 1),Z1394,(R (R Z2539 u81 81) u97 97),Z3902⟩,⟨Z710,Z1780,(R u59 Z2914 59),(R Z3980 u126 126)⟩,⟨Z952,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3439,(R Z4074 u96 96)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3696,(R Z4162 u120 120)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1236,(R (R Z2297 u47 47) u61 61),Z3767⟩,⟨(R u67 Z547 67),(R (R Z1495 u95 95) u125 125),Z2636,Z3928⟩,⟨Z782,(R u98 Z1839 98),(R Z3016 u126 126),Z4023⟩,⟨(R u82 Z1009 82),Z2064,Z3521,Z4109⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u18 Z1297 18),Z2335,Z3827⟩,⟨Z616,Z1534,Z2719,Z3947⟩,⟨Z805,(R (R Z1901 u69 69) u97 97),(R u128 (R u124 Z3116 124) 128),(R Z4041 u112 112)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z2125 34),Z3596,Z4127⟩⟩,⟨⟨Z399,(R u59 Z1351 59),(R (R Z2458 u47 47) u64 64),Z3873⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 Z1736 98),Z2768,(R Z3966 u96 96)⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z3328,Z4059⟩,⟨(R u82 Z1115 82),Z2170,Z3644,(R Z4146 u120 120)⟩⟩,⟨⟨Z497,Z1406,(R u34 (R u18 Z2560 18) 34),Z3907⟩,⟨Z721,(R u67 Z1790 67),(R u59 Z2926 59),(R Z3987 u96 96)⟩,⟨(R u67 Z962 67),Z2013,Z3458,Z4079⟩,⟨Z1184,Z2228,Z3716,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z1254,(R (R Z2302 u47 47) u61 61),Z3794⟩,⟨Z557,Z1500,(R (R Z2645 u119 119) u123 123),Z3932⟩,⟨Z786,Z1860,(R u63 (R u59 Z3035 59) 63),Z4027⟩,⟨Z1032,Z2077,Z3538,Z4114⟩⟩,⟨⟨(R u7 Z310 7),(R u18 Z1305 18),Z2344,Z3832⟩,⟨Z628,(R (R Z1628 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),(R Z3952 u112 112)⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1906 34),(R (R Z3198 u61 61) u64 64),Z4045⟩,⟨(R u18 Z1077 18),(R u34 Z2134 34),Z3616,(R Z4132 u126 126)⟩⟩,⟨⟨(R Z403 u71 71),Z1369,Z2488,Z3878⟩,⟨Z671,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2805 u120 120) u126 126),Z3971⟩,⟨Z917,(R u98 Z1950 98),Z3341,(R Z4064 u126 126)⟩,⟨Z1126,(R u59 Z2184 59),Z3665,(R Z4152 u126 126)⟩⟩,⟨⟨Z512,Z1428,(R u98 (R u82 Z2586 82) 98),Z3912⟩,⟨(R u7 Z726 7),(R u34 Z1801 34),Z2947,Z3997⟩,⟨(R u18 Z974 18),Z2019,Z3464,Z4088⟩,⟨Z1192,(R Z2247 u60 60),Z3738,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1202,(R u124 Z2259 124),Z3758⟩,⟨Z525,Z1455,(R u59 Z2602 59),Z3918⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),Z4011⟩,⟨(R u18 Z986 18),Z2031,Z3491,(R Z4101 u126 126)⟩⟩,⟨⟨(R u1 Z212 1),Z1268,(R (R Z2326 u111 111) u125 125),Z3806⟩,⟨Z586,Z1507,(R Z2671 u60 60),Z3937⟩,⟨Z792,Z1875,(R u128 (R u124 Z3109 124) 128),(R Z4033 u126 126)⟩,⟨Z1044,Z2096,Z3561,Z4119⟩⟩,⟨⟨Z353,(R u82 Z1322 82),(R (R Z2376 u112 112) u126 126),Z3852⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125),(R Z3957 u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1918 34),Z3317,Z4051⟩,⟨(R u18 Z1094 18),(R u98 Z2152 98),Z3632,(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1391 u123 123),Z2525,Z3897⟩,⟨Z701,Z1777,(R (R Z2883 u55 55) u64 64),Z3976⟩,⟨(R u67 Z949 67),(R (R Z1979 u47 47) u55 55),Z3420,(R (R Z4070 u96 96) u112 112)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2211,Z3684,(R Z4158 u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1233 u96 96) u120 120),Z2276,Z3763⟩,⟨Z544,(R (R Z1473 u31 31) u61 61),Z2623,Z3924⟩,⟨Z778,(R u98 Z1828 98),(R Z2989 u60 60),(R Z4019 u96 96)⟩,⟨(R u82 Z1000 82),(R (R Z2061 u112 112) u120 120),Z3498,Z4106⟩⟩,⟨⟨Z261,(R (R Z1286 u73 73) u81 81),Z2331,Z3817⟩,⟨Z593,Z1515,Z2700,Z3944⟩,⟨Z796,Z1886,(R u124 Z3113 124),Z4038⟩,⟨Z1053,(R (R Z2116 u73 73) u97 97),Z3591,(R Z4124 u112 112)⟩⟩,⟨⟨Z396,Z1341,Z2446,Z3861⟩,⟨Z648,(R u34 Z1720 34),Z2761,Z3963⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z3323,(R Z4056 u112 112)⟩,⟨(R u82 Z1108 82),(R u98 Z2161 98),Z3639,Z4142⟩⟩,⟨⟨(R u1 Z426 1),Z1395,Z2541,(R Z3903 u96 96)⟩,⟨Z713,(R u67 Z1781 67),(R u59 Z2915 59),Z3981⟩,⟨(R u67 Z953 67),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3451,(R (R Z4075 u96 96) u120 120)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3697,(R (R Z4164 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z1242,(R Z2298 u47 47),Z3773⟩,⟨Z548,(R (R Z1496 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3929⟩,⟨Z783,Z1852,(R u63 (R u59 Z3029 59) 63),Z4024⟩,⟨(R u82 Z1011 82),Z2065,Z3524,(R Z4110 u120 120)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1299 18),Z2339,Z3829⟩,⟨Z618,(R (R Z1548 u96 96) u126 126),(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨Z808,(R (R Z1903 u69 69) u97 97),(R u124 Z3117 124),Z4042⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2126 34),Z3613,Z4128⟩⟩,⟨⟨(R Z400 u71 71),(R u59 Z1356 59),(R (R Z2459 u47 47) u64 64),Z3874⟩,⟨(R (R Z666 u69 69) u73 73),(R u98 Z1737 98),Z2778,Z3967⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),Z3335,Z4060⟩,⟨(R u82 Z1119 82),(R u59 Z2173 59),Z3647,Z4147⟩⟩,⟨⟨Z498,Z1411,(R u34 (R u18 Z2561 18) 34),Z3908⟩,⟨Z722,(R u67 Z1791 67),(R u59 Z2927 59),Z3989⟩,⟨(R u67 Z963 67),Z2014,Z3460,Z4081⟩,⟨Z1187,Z2230,Z3726,Z1187⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z1259,Z2311,Z3799⟩,⟨(R u67 Z558 67),Z1501,(R (R Z2646 u119 119) u123 123),Z3933⟩,⟨Z787,Z1866,(R u63 (R u59 Z3036 59) 63),Z4028⟩,⟨Z1037,Z2083,Z3540,(R Z4115 u112 112)⟩⟩,⟨⟨(R u7 Z314 7),(R u18 Z1306 18),Z2345,Z3847⟩,⟨Z630,(R (R Z1629 u31 31) u64 64),Z2733,Z3953⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1910 34),(R (R Z3199 u61 61) u64 64),(R Z4046 u120 120)⟩,⟨(R u18 Z1081 18),(R u34 Z2137 34),Z3617,(R Z4133 u112 112)⟩⟩,⟨⟨(R Z404 u71 71),Z1370,Z2499,Z3879⟩,⟨Z690,Z1746,Z2875,(R Z3972 u112 112)⟩,⟨Z922,Z1955,Z3385,(R Z4065 u96 96)⟩,⟨Z1129,(R u59 Z2186 59),Z3668,Z4153⟩⟩,⟨⟨Z513,(R u124 Z1429 124),(R u98 (R u82 Z2587 82) 98),Z3913⟩,⟨(R u7 Z735 7),(R u34 Z1802 34),Z2948,(R Z3999 u112 112)⟩,⟨(R u18 Z981 18),Z2020,Z3465,Z4091⟩,⟨Z1196,(R u124 Z2252 124),Z3739,Z1196⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
