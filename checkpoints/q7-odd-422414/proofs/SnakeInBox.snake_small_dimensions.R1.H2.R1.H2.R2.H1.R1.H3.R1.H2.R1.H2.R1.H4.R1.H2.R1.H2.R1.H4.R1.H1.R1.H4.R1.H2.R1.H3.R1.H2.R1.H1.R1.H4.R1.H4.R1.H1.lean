import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2537569 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 126457663258823) (lf 3162451) (lf 17314234374)) (node (lf 50029859676187) (lf 133605092925651) (lf 1523770) (lf 50029859676187)) (node (lf 1400875) (lf 121510263619740) (lf 1400875) (lf 1400875)) (node (lf 12148170901) (lf 16443449529) (lf 12148170901) (lf 12148170901))) (node (node (lf 909820593553129612) (lf 120410416455883) (lf 3359083) (lf 909820593553129612)) (node (lf 10478164998020038606868) (lf 14832836821) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7315267629) (lf 127558852821190) (lf 7315267629) (lf 7315267629)) (node (lf 100617260679318) (lf 3383707) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 11745353871) (lf 15906480331) (lf 3506557) (lf 11745353871)) (node (lf 87421510402190) (lf 1777753) (lf 87421510402190) (lf 87421510402190)) (node (lf 96218744414351) (lf 1941613) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366643826858) (lf 3326245) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 1237015) (lf 113813011087502) (lf 126454307012636) (lf 1237015)) (node (lf 127005875364007) (lf 120960977617050) (lf 127005875364007) (lf 127005875364007)) (node (lf 1466419) (lf 2007157) (lf 1466419) (lf 1466419)) (node (lf 4094107697) (lf 3522875) (lf 4094107697) (lf 4094107697)))) (node (node (node (lf 13422952585) (lf 14027399367) (lf 3391835) (lf 13422952585)) (node (lf 50031738740763) (lf 133055269994707) (lf 119861129461846) (lf 50031738740763)) (node (lf 102816082665643) (lf 23623073872) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443220149) (lf 134155989614776) (lf 16443220149) (lf 16443220149))) (node (node (lf 95118293082253) (lf 15772262603) (lf 3285391) (lf 95118293082253)) (node (lf 121508719730829) (lf 5973401683) (lf 121508719730829) (lf 121508719730829)) (node (lf 12684992683) (lf 127008761233574) (lf 12684992683) (lf 12684992683)) (node (lf 466997) (lf 3490077) (lf 466997) (lf 466997))) (node (node (lf 927837191354318991) (lf 14832738445) (lf 86871082516496) (lf 927837191354318991)) (node (lf 10805805200) (lf 729173) (lf 10805805200) (lf 10805805200)) (node (lf 96218677297294) (lf 15906717868) (lf 96218677297294) (lf 96218677297294)) (node (lf 1548349) (lf 3326251) (lf 1548349) (lf 1548349))) (node (node (lf 5838725143) (lf 5436465169) (lf 117658348077086) (lf 5838725143)) (node (lf 1384489) (lf 6241869901) (lf 1384489) (lf 1384489)) (node (lf 133603213615283) (lf 16443662517) (lf 133603213615283) (lf 133603213615283)) (node (lf 21475295280) (lf 3473729) (lf 21475295280) (lf 21475295280)))) (node (node (node (lf 1400973) (lf 14564335817) (lf 3318163) (lf 1400973)) (node (lf 102815008792731) (lf 7852433491) (lf 133055269191766) (lf 102815008792731)) (node (lf 15772000427) (lf 133606435250403) (lf 15772000427) (lf 15772000427)) (node (lf 3825655831) (lf 3162371) (lf 3825655831) (lf 3825655831))) (node (node (lf 43433863553039) (lf 15772377291) (lf 3162487) (lf 43433863553039)) (node (lf 1302559) (lf 12617969311018801217558) (lf 1302559) (lf 1302559)) (node (lf 12684992653) (lf 128108541313192) (lf 12684992653) (lf 12684992653)) (node (lf 101717040857256) (lf 3473695) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 7674638247921714299016) (lf 1504246261309063238) (lf 126453501706256) (lf 7674638247921714299016)) (node (lf 1482921) (lf 1794139) (lf 1482921) (lf 1482921)) (node (lf 3288719377) (lf 134706483716307) (lf 3288719377) (lf 3288719377)) (node (lf 4094124061) (lf 3506479) (lf 4094124061) (lf 4094124061))) (node (node (lf 47832447049751) (lf 114912791199888) (lf 113261912113206) (lf 47832447049751)) (node (lf 12416524455) (lf 761941) (lf 12416524455) (lf 12416524455)) (node (lf 1482805) (lf 942135) (lf 1482805) (lf 1482805)) (node (lf 1745101) (lf 3178821) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1663119) (lf 15638012041) (lf 3514795) (lf 1663119)) (node (lf 12550660251) (lf 14564368595) (lf 1884262) (lf 12550660251)) (node (lf 15772115115) (lf 1892455) (lf 15772115115) (lf 15772115115)) (node (lf 100617327796375) (lf 3350935) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 11745239183) (lf 5436448781) (lf 3219847) (lf 11745239183)) (node (lf 720663361889681550) (lf 118761685926086) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1360113478899417102) (lf 129758144512202) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1414163272302936090) (lf 3195173) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 3422740499) (lf 114363102478534) (lf 102265050841116) (lf 3422740499)) (node (lf 10847144912192706764806) (lf 1558296054712582170) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 97318457409704) (lf 134156727894226) (lf 97318457409704) (lf 97318457409704)) (node (lf 103916399665309) (lf 3309875) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 14362787991) (lf 63228026200147) (lf 128655075131446) (lf 14362787991)) (node (lf 11879653513) (lf 121510733389981) (lf 11879653513) (lf 11879653513)) (node (lf 3825639445) (lf 1684408939645157430) (lf 3825639445) (lf 3825639445)) (node (lf 127007486189767) (lf 3408207) (lf 127007486189767) (lf 127007486189767))))) (node (node (node (node (lf 2617368583) (lf 126458200129735) (lf 3359063) (lf 2617368583)) (node (lf 50029725442067) (lf 133605361361107) (lf 119860592590926) (lf 50029725442067)) (node (lf 58827026571307) (lf 6241853521) (lf 58827026571307) (lf 58827026571307)) (node (lf 16443154611) (lf 1908953) (lf 16443154611) (lf 16443154611))) (node (node (lf 10537279629) (lf 129206509478091) (lf 3457387) (lf 10537279629)) (node (lf 10478164998020038606860) (lf 16443449557) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7315365933) (lf 127558852821158) (lf 7315365933) (lf 7315365933)) (node (lf 1515577) (lf 3293467) (lf 1515577) (lf 1515577))) (node (node (lf 13892837519) (lf 14832771277) (lf 3539325) (lf 13892837519)) (node (lf 88521357631633) (lf 5973401685) (lf 88521357631633) (lf 88521357631633)) (node (lf 96768768688294) (lf 7315742797) (lf 96768768688294) (lf 96768768688294)) (node (lf 103366643826842) (lf 3162407) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 2080563219) (lf 1712209) (lf 1277980) (lf 2080563219)) (node (lf 100067236446375) (lf 120960977551514) (lf 100067236446375) (lf 100067236446375)) (node (lf 11289920813158069854226) (lf 7852679221) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 175925887434800) (lf 3350935) (lf 175925887434800) (lf 175925887434800)))) (node (node (node (lf 13423149193) (lf 14564270279) (lf 3473755) (lf 13423149193)) (node (lf 50031738707987) (lf 133055538430163) (lf 126458199326806) (lf 50031738707987)) (node (lf 11745468587) (lf 23623041104) (lf 11745468587) (lf 11745468587)) (node (lf 1499191) (lf 208914994790492) (lf 1499191) (lf 1499191))) (node (node (lf 1171471) (lf 129207314800843) (lf 3482023) (lf 1171471)) (node (lf 8117414157133615939724) (lf 5973401671) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906218155) (lf 15638257865) (lf 15906218155) (lf 15906218155)) (node (lf 466985) (lf 3522845) (lf 466985) (lf 466985))) (node (node (lf 114910844690577) (lf 8707854109071898132620) (lf 102264245534736) (lf 114910844690577)) (node (lf 434217) (lf 729161) (lf 434217) (lf 434217)) (node (lf 1450033) (lf 15906472108) (lf 1450033) (lf 1450033)) (node (lf 4094124085) (lf 3359023) (lf 4094124085) (lf 4094124085))) (node (node (lf 5838921751) (lf 114912858316945) (lf 126454441230366) (lf 5838921751)) (node (lf 3825541159) (lf 761947) (lf 3825541159) (lf 3825541159)) (node (lf 133603213631667) (lf 134706416484532) (lf 133603213631667) (lf 133603213631667)) (node (lf 178126521466952) (lf 3506497) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 1663117) (lf 15638077641) (lf 3375457) (lf 1663117)) (node (lf 12550643867) (lf 7852466261) (lf 126458467762266) (lf 12550643867)) (node (lf 12550791339) (lf 15705358563) (lf 12550791339) (lf 12550791339)) (node (lf 3691405351) (lf 3195139) (lf 3691405351) (lf 3691405351))) (node (node (lf 43433863536647) (lf 1053962173398221003) (lf 3252619) (lf 43433863536647)) (node (lf 157232243359766) (lf 119311441748119) (lf 157232243359766) (lf 157232243359766)) (node (lf 15906349229) (lf 1925227) (lf 15906349229) (lf 15906349229)) (node (lf 1531963) (lf 3490079) (lf 1531963) (lf 1531963))) (node (node (lf 7674638256168252850316) (lf 1504246261309063182) (lf 128652524994576) (lf 7674638256168252850316)) (node (lf 1482925) (lf 1558296054712647754) (lf 1482925) (lf 1482925)) (node (lf 11215841098488869093392) (lf 134706483716275) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 499765) (lf 3522863) (lf 499765) (lf 499765))) (node (node (lf 118209782210711) (lf 114912791167120) (lf 117659958689846) (lf 118209782210711)) (node (lf 11342766217) (lf 761933) (lf 11342766217) (lf 11342766217)) (node (lf 3825639475) (lf 843863) (lf 3825639475) (lf 3825639475)) (node (lf 14228750536) (lf 3293509) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 1400987) (lf 1663051) (lf 3539297) (lf 1400987)) (node (lf 14698143899) (lf 14832804051) (lf 133056342933606) (lf 14698143899)) (node (lf 1053944579064430763) (lf 128108608643271) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 101167352135846) (lf 3482023) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13892722831) (lf 7315496973) (lf 3375485) (lf 13892722831)) (node (lf 87971601793174) (lf 118761685926038) (lf 87971601793174) (lf 87971601793174)) (node (lf 1360113478899384334) (lf 129758144512170) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 103916399648939) (lf 3227941) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 3422773267) (lf 936862535504150670) (lf 113260167282716) (lf 3422773267)) (node (lf 100617059377319) (lf 1558295504352788506) (lf 100617059377319) (lf 100617059377319)) (node (lf 97318457409680) (lf 134156727894194) (lf 97318457409680) (lf 97318457409680)) (node (lf 103916399599773) (lf 3359035) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 5973155863) (lf 63228026183699) (lf 1490998) (lf 5973155863)) (node (lf 15637815465) (lf 121510666338508) (lf 15637815465) (lf 15637815465)) (node (lf 7852204085) (lf 2007273) (lf 7852204085) (lf 7852204085)) (node (lf 127008023060679) (lf 3457359) (lf 127008023060679) (lf 127008023060679))))) (node (node (node (node (lf 2617434119) (lf 1646665) (lf 3539287) (lf 2617434119)) (node (lf 50031738724379) (lf 133605361377491) (lf 128656685744206) (lf 50031738724379)) (node (lf 58827831894059) (lf 193520221225040) (lf 58827831894059) (lf 58827831894059)) (node (lf 12685090997) (lf 1908921) (lf 12685090997) (lf 12685090997))) (node (node (lf 11611021453) (lf 13893214411) (lf 3244397) (lf 11611021453)) (node (lf 121508719730843) (lf 16443482325) (lf 121508719730843) (lf 121508719730843)) (node (lf 7315234829) (lf 1044962122311188646) (lf 7315234829) (lf 7315234829)) (node (lf 3825655861) (lf 3375389) (lf 3825655861) (lf 3825655861))) (node (node (lf 13892968591) (lf 15906513101) (lf 3383707) (lf 13892968591)) (node (lf 10805821596) (lf 5973401673) (lf 10805821596) (lf 10805821596)) (node (lf 96768768688270) (lf 7315742765) (lf 96768768688270) (lf 96768768688270)) (node (lf 103366643761306) (lf 3211559) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 2080563207) (lf 5436465229) (lf 100066161770526) (lf 2080563207)) (node (lf 126455515512999) (lf 120410617757850) (lf 126455515512999) (lf 126455515512999)) (node (lf 102816619602099) (lf 1675403390463148084) (lf 102816619602099) (lf 102816619602099)) (node (lf 21475328056) (lf 3375425) (lf 21475328056) (lf 21475328056)))) (node (node (node (lf 1171597) (lf 15638012103) (lf 3490139) (lf 1171597)) (node (lf 10404369013426366930962) (lf 133055538446547) (lf 128657222615126) (lf 10404369013426366930962)) (node (lf 129204361732267) (lf 1859683) (lf 129204361732267) (lf 129204361732267)) (node (lf 3825655859) (lf 208914994659388) (lf 3825655859) (lf 3825655859))) (node (node (lf 25840603766799) (lf 14698537163) (lf 3309941) (lf 25840603766799)) (node (lf 8117414155484147122316) (lf 5973401623) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685025453) (lf 15638257833) (lf 12685025453) (lf 12685025453)) (node (lf 12416639157) (lf 3359007) (lf 12416639157) (lf 12416639157))) (node (node (lf 6493974569610265067656) (lf 1695823) (lf 113259361976336) (lf 6493974569610265067656)) (node (lf 160532187676712) (lf 14564384981) (lf 160532187676712) (lf 160532187676712)) (node (lf 3288719405) (lf 1990771) (lf 3288719405) (lf 3288719405)) (node (lf 4094124061) (lf 3408175) (lf 4094124061) (lf 4094124061))) (node (node (lf 47830836371475) (lf 114912858284177) (lf 1294366) (lf 47830836371475)) (node (lf 3825606697) (lf 6241869853) (lf 3825606697) (lf 3825606697)) (node (lf 102266796671155) (lf 942183) (lf 102266796671155) (lf 102266796671155)) (node (lf 1679561) (lf 3522881) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1269903) (lf 14027399305) (lf 3408225) (lf 1269903)) (node (lf 14698127515) (lf 5973385237) (lf 1785946) (lf 14698127515)) (node (lf 129205167055019) (lf 16242229475) (lf 129205167055019) (lf 129205167055019)) (node (lf 101717107957911) (lf 3293443) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 43433863667727) (lf 1679437) (lf 3277175) (lf 43433863667727)) (node (lf 157232243359758) (lf 119311441649815) (lf 157232243359758) (lf 157232243359758)) (node (lf 1433647) (lf 59930564976683) (lf 1433647) (lf 1433647)) (node (lf 1414163272303001642) (lf 3522847) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 7674638256168252833928) (lf 1504246261309030414) (lf 1179664) (lf 7674638256168252833928)) (node (lf 12081004712) (lf 12765561280206010400794) (lf 12081004712) (lf 12081004712)) (node (lf 97318524526737) (lf 134706483585203) (lf 97318524526737) (lf 97318524526737)) (node (lf 499757) (lf 3211569) (lf 499757) (lf 499757))) (node (node (lf 12215107735) (lf 114912656949392) (lf 119858981978166) (lf 12215107735)) (node (lf 15637749927) (lf 761885) (lf 15637749927) (lf 15637749927)) (node (lf 7852171315) (lf 843831) (lf 7852171315) (lf 7852171315)) (node (lf 1630279) (lf 3342661) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1663131) (lf 50033081294923) (lf 3309923) (lf 1663131)) (node (lf 120409073901723) (lf 16443416787) (lf 1917034) (lf 120409073901723)) (node (lf 4094009387) (lf 128108608643239) (lf 4094009387) (lf 4094009387)) (node (lf 101167352135830) (lf 3514795) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 96217938927759) (lf 14027432139) (lf 3391869) (lf 96217938927759)) (node (lf 87971601793166) (lf 118761685827734) (lf 87971601793166) (lf 87971601793166)) (node (lf 1360112928808026126) (lf 129758144315562) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 103916399648923) (lf 3260709) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 1946329107) (lf 114363102478478) (lf 117658213859356) (lf 1946329107)) (node (lf 127005338443943) (lf 120960977617098) (lf 127005338443943) (lf 127005338443943)) (node (lf 97318457376912) (lf 134156727763122) (lf 97318457376912) (lf 97318457376912)) (node (lf 103916332548268) (lf 3391803) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 1269787) (lf 12470512451469814947858) (lf 119859250413626) (lf 1269787)) (node (lf 15637749897) (lf 121510666338460) (lf 15637749897) (lf 15637749897)) (node (lf 12416622771) (lf 2007257) (lf 12416622771) (lf 12416622771)) (node (lf 127008023109831) (lf 3490127) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 4764917767) (lf 5973352521) (lf 3359067) (lf 4764917767)) (node (lf 50029859659795) (lf 119861130461395) (lf 1687630) (lf 50029859659795)) (node (lf 1342104577880981547) (lf 23623073880) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12416622741) (lf 15638143161) (lf 12416622741) (lf 12416622741))) (node (node (lf 13758603405) (lf 14698520779) (lf 3309933) (lf 13758603405)) (node (lf 121508719763613) (lf 1761367) (lf 121508719763613) (lf 121508719763613)) (node (lf 11879686315) (lf 127558852591782) (lf 11879686315) (lf 11879686315)) (node (lf 466999) (lf 3391773) (lf 466999) (lf 466999))) (node (node (lf 113811198828687) (lf 15906611405) (lf 85771570872336) (lf 113811198828687)) (node (lf 10805821584) (lf 729175) (lf 10805821584) (lf 10805821584)) (node (lf 96768768655502) (lf 1639370194860736556) (lf 96768768655502) (lf 96768768655502)) (node (lf 102816283967642) (lf 3309863) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 3691241495) (lf 5436465225) (lf 113260301500446) (lf 3691241495)) (node (lf 126456052383911) (lf 1810525) (lf 126456052383911) (lf 126456052383911)) (node (lf 133602945179827) (lf 16443662549) (lf 133602945179827) (lf 133602945179827)) (node (lf 21475328048) (lf 3408193) (lf 21475328048) (lf 21475328048)))) (node (node (node (lf 1269901) (lf 13490512009) (lf 3539291) (lf 1269901)) (node (lf 10671595675) (lf 5973385299) (lf 1753174) (lf 10671595675)) (node (lf 12550774955) (lf 194621209362531) (lf 12550774955) (lf 12550774955)) (node (lf 3825655847) (lf 208914457788476) (lf 3825655847) (lf 3825655847))) (node (node (lf 43432789811215) (lf 15772278987) (lf 3342709) (lf 43432789811215)) (node (lf 8117414157133615890572) (lf 5839151127) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15906250925) (lf 15638012073) (lf 15906250925) (lf 15906250925)) (node (lf 12416639145) (lf 3408159) (lf 12416639145) (lf 12416639145))) (node (node (lf 7674566190327676371080) (lf 44535523139599) (lf 119856431841296) (lf 7674566190327676371080)) (node (lf 1417385) (lf 14564384969) (lf 1417385) (lf 1417385)) (node (lf 3288719401) (lf 64329148424243) (lf 3288719401) (lf 3288719401)) (node (lf 499771) (lf 3457327) (lf 499771) (lf 499771))) (node (node (lf 47830836371463) (lf 114912791199944) (lf 1425454) (lf 47830836371463)) (node (lf 11879653543) (lf 6241869853) (lf 11879653543) (lf 11879653543)) (node (lf 133053390684339) (lf 942167) (lf 133053390684339) (lf 133053390684339)) (node (lf 1745097) (lf 3547567) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1400975) (lf 15638143177) (lf 3490145) (lf 1400975)) (node (lf 120409073885339) (lf 7852433429) (lf 128658296356966) (lf 120409073885339)) (node (lf 15772016811) (lf 16242262243) (lf 15772016811) (lf 15772016811)) (node (lf 101717107859607) (lf 3326211) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 10671497359) (lf 7315529805) (lf 3187075) (lf 10671497359)) (node (lf 157232243326990) (lf 118211661586583) (lf 157232243326990) (lf 157232243326990)) (node (lf 1360113478899417126) (lf 1630361895557480490) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 1414163272303001626) (lf 3178789) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 1812127763) (lf 1504245711217672206) (lf 86871887822876) (lf 1812127763)) (node (lf 1368103) (lf 1558296054712647706) (lf 1368103) (lf 1368103)) (node (lf 97318524493969) (lf 133605898215603) (lf 97318524493969) (lf 97318524493969)) (node (lf 499741) (lf 3162419) (lf 499741) (lf 499741))) (node (node (lf 14362591383) (lf 1728595) (lf 126456051843126) (lf 14362591383)) (node (lf 12416589993) (lf 121510733455517) (lf 12416589993) (lf 12416589993)) (node (lf 4094107701) (lf 712759) (lf 4094107701) (lf 4094107701)) (node (lf 118211393167559) (lf 3359055) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 1663147) (lf 58829979639883) (lf 3342691) (lf 1663147)) (node (lf 14698373275) (lf 14295916693) (lf 1982578) (lf 14698373275)) (node (lf 3288702989) (lf 127008828350631) (lf 3288702989) (lf 3288702989)) (node (lf 101167352037526) (lf 3547567) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 113810124972175) (lf 14832738507) (lf 3416479) (lf 113810124972175)) (node (lf 87971601760398) (lf 118211594469526) (lf 87971601760398) (lf 87971601760398)) (node (lf 97318524510375) (lf 129207784521898) (lf 97318524510375) (lf 97318524510375)) (node (lf 102816351084699) (lf 3309861) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 14228553877) (lf 114363102445710) (lf 119857237147676) (lf 14228553877)) (node (lf 127005875314855) (lf 990912328639266970) (lf 127005875314855) (lf 127005875314855)) (node (lf 97318323159184) (lf 133605831098546) (lf 97318323159184) (lf 97318323159184)) (node (lf 103915929829532) (lf 3506491) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 32437673631771) (lf 120410953392339) (lf 126456320278586) (lf 32437673631771)) (node (lf 8560118009301034123400) (lf 121510666272924) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12685058227) (lf 2007225) (lf 12685058227) (lf 12685058227)) (node (lf 117661570236615) (lf 3539279) (lf 117661570236615) (lf 117661570236615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ca250c2850571 0x82412e44a38422 0x11141d644a584c2 0x2cc254c3e5094f) (w 0x12b622283e48957 0x2ca257c4a903cd 0x9ac12e44b18112 0xfb61cf83ec8967)) (q (w 0xecc0f4839d07d5 0x12d618883208767 0x104a25bc4450795 0x11141ed44b9894e) (w 0x12ee078819c87b7 0x6721e5c4ad0795 0x8f425144bd8346 0x7ca260c25f097f))) (q (q (w 0x80a135c26b04da 0xed2136c261094a 0xbb423143b5873e 0x10ac1d844c3892a) (w 0x73423144c5879e 0x132604480b4898f 0xf5a260c4c104c1 0x3340b183b7086e)) (q (w 0x132e03980c087af 0x2d2266c1cf03c5 0x19c05b44cf898a 0x134e0be816c89a3) (w 0x4ea26ac3db07c9 0xec426bc39b079e 0xa6425f44d9816e 0x136e0708322897f)))) (q (q (q (w 0x13760f384a9016d 0x137e21e843f0829 0x10ea270c0470179 0x106420b43a18742) (w 0xc24272c3eb09c7 0xfea274c1e709cf 0x10641fe43fb8856 0xe841d643d187a2)) (q (w 0xeb625c83088743 0xff621e843f07cd 0x105e1ce84170611 0x104c275c445080d) (w 0xe761ce83de89db 0xebc277c43f07b9 0xe761ce840c89e3 0xfd2279c4150611))) (q (q (w 0x13d61e081eb0732 0x79a27bc1fd04b1 0xe6c1e744e589ca 0xf3e26b83e88737) (w 0x100a1f4c161036d 0xddc2344403888a 0xe7c1e944d788ca 0x13e6085814487a7)) (q (w 0x10f227dc0e10341 0x11c0a2443d887e 0x3341cc83c089fb 0x7ac0bc83f50733) (w 0xf0600a814882f3 0x70227fc0410179 0x71a280c1c30036 0x12dc2094503802e))))) (q (q (q (q (w 0x141e02080c08a0b 0xcea284c0470181 0xf3c0f3450b8622 0xfde22283f6879f) (w 0x10fc204450d8826 0x14460fb825e8a1f 0x962289c3fb0761 0xc9a28ac25f0032)) (q (w 0x3840a4451781c2 0x80c28dc01f0a33 0x80e022825f04ba 0x5121d9c3b3016d) (w 0xdb4248451d8226 0x4cc19e449186e6 0x9141a5451f8252 0x7bc0f882748a43))) (q (q (w 0x108622284208a47 0x70a222c3fd03c9 0x792292c17d030a 0x13540db452787ca) (w 0x10dc1c8452983ca 0x33400083b70723 0x79a296c1030a57 0xf32297c1390796)) (q (w 0xc021eec3dd087e 0x13540dc45318536 0xe7e1cf83e089ab 0xcfa1f0c3db0875) (w 0xcfa299c01b003a 0x51229ac0170032 0x51229bc129025a 0x6c0a4453981de)))) (q (q (q (w 0xfc421b84008a77 0x14f60a884548803 0x82c100453f88de 0xb922a0c2bf0576) (w 0x12ec0724543850a 0x15160fe82608977 0x57a2a3c2a103e5 0x12fc15e454981a6)) (q (w 0x574067815a897f 0x576023826082b7 0x6822a5c0f101c9 0xe441f8454d8976) (w 0x2f21c8c1eb0002 0x5ac0d043f1806e 0x15460b581c68a9f 0x7fa27ac4f50199))) (q (q (w 0x139418345538416 0xbf40f882fe8aab 0xbfe14282ba85fb 0xb822abc2a506b1) (w 0xd7a2acc2e5047e 0x10fc1d7455b82d6 0x87610e83908abb 0xe461098209064d)) (q (w 0xb722afc4f10371 0x7922b0c2e1003a 0x2740e1456383ae 0x159e107800a8acb) (w 0x12c4204c55d0811 0x102a2aec08905b2 0xcdc16984230856 0x12e41854423843e)))))) (q (q (q (q (q (w 0x1fc059442b816a 0x15ae00580548ad3 0xb622b6c1fd057d 0x14e40a4456f85d6) (w 0x7400a825c8a73 0xb5c27683068ae3 0x15d60b5835a8ae7 0x7aa2bbc1190aa1)) (q (w 0xd9c1ac43f587ea 0x15ee0d883888af3 0xe3a2bec0430181 0x10c130457f87fa) (w 0x12e625c80b28b03 0x66a2c1c2010571 0x37c191458581ca 0x59c1ad4587865a))) (q (q (w 0x6240e1458986d2 0x162e10d833c8313 0xd721c0c3810339 0xb622c6c36902ce) (w 0xfcc0f5458f8112 0x94c286830887e7 0x1646134802f0a1b 0x10320f5c40103d5)) (q (w 0x27c17244018832 0x101e2568406881b 0x7c19c44ad83ca 0xae22cac33b0b27) (w 0xf841c6459783fa 0x142c188859287c3 0x1666079800a8b27 0x21cac3950001)))) (q (q (q (w 0xe4c0004397872e 0xe4e1db80cc8003 0x3321dbc3b90199 0xef406643b98776) (w 0x3361df80cc8777 0xde21dec43506f1 0x10fc1d343798862 0xea620c83a8874f)) (q (w 0xf0a1d5c3ef0755 0x10dc1bc43bf886e 0x621c800086f3 0xee21dbc439076d) (w 0x10a41dd43b98866 0xe8e20883a28777 0xfca1cac4110729 0xf8c1e443c38822))) (q (q (w 0xe5e1f183968793 0x7921f1c19509a5 0x102405a43ef839a 0x104614d855687e7) (w 0x10661ad829d06bd 0xb6a214c5130169 0x1b41cb44318812 0xe62036c0b700de)) (q (w 0xe841c7406f83aa 0xe8613b835c83ab 0x10a4129443382c2 0x10d60b084bc8853) (w 0xb5a10ec27b0439 0x12a40f2427b8812 0x109a21bc0b30813 0x48e09183470786))))) (q (q (q (q (w 0xb8a213c07d0165 0xb5a21cc21b00fa 0x9f221fc08105de 0xa2c15c41eb83d6) (w 0xd1e212834684fb 0xc82212c27705ad 0xc4419c44bd83f6 0x155e04a82e289a7)) (q (w 0x166e1c684df060d 0xb8a2cec0950a85 0xc8a2cfc09f0462 0x15522d0c329041a) (w 0xeb405945a3839a 0x169604981c4875b 0x66a2d3c16b0a01 0x9ec05945a982d6))) (q (q (w 0x10be1cc842e84f7 0x16ae17c82f703e5 0x74418484df071d 0x5f40b744df85ea) (w 0xaf22d6c1a1033e 0x7ca2d7c1fb059e 0x12f22d8c2cf059a 0x90c25144bd8656)) (q (w 0x73c0f244a38542 0x16d60e781e68b67 0x87220bc263082d 0x73c2aa421d84f2) (w 0xe061c0835a84f3 0x12b2222c4450719 0x90c0f944ad839e 0x16e602f80ac8b6f)))) (q (q (q (w 0xd722ddc16b0385 0x16122dec36902d2 0xffc12a458582d6 0xfc06180bc8b7f) (w 0x170e0fe83208b83 0x54e0a983b707a9 0x7f427b801904bd 0xf560d18388876f)) (q (w 0x9f22e2c5ab05c5 0x9722e3c1ef03ee 0x1c405b45c9802e 0x5ce0b983d680e3) (w 0xd921ebc21b04b9 0x151a216c3c3085a 0x10bc1b245cb847e 0x10be117825c86cb))) (q (q (w 0xa042bc45cd8076 0x5ac25d854e8af3 0x88e11184b28977 0xa2a259c17f02d9) (w 0xe740dc45cf8532 0x174604282d6873b 0x71213cc2eb04f1 0xa540bc45d38226)) (q (w 0x284076811f0472 0xaac185411f8146 0xffc20d817984aa 0x75c17a85548473) (w 0xaae08a81c6852b 0x175617584e70b69 0x16d22ebc311067d 0x4640e3457f8afe))))))) (q (q (q (q (q (q (w 0x176e0e981e48bb3 0x74c0f2817b0719 0x5340a783928bbb 0x73c26a85b48bbf) (w 0x21e04383948bc3 0xb5618484ed05a9 0x7922d1c2ed0b45 0x3320e5c1cb0352)) (q (w 0x71a2f1c14d029e 0x15ca2f2c1c502fe 0xa641ac45e785da 0x4540e242a38546) (w 0xa8e18882a28bd3 0xb4a2f5c299050d 0x159a276c30709da 0x159e027805301f2))) (q (q (w 0x5a60b4836906b5 0x79a2f6c1f903e5 0x5fc0ef45ef8392 0x16da2f9c12d0be3) (w 0x16de17282e30536 0xd7c1ac818302d9 0x12fe25f825e8beb 0xd7a2fbc28506bd)) (q (w 0x60e14283590306 0xd7a295c11d0a55 0x60e142818302da 0x5722fcc0e1033d) (w 0x3c400f80e703fa 0x39e0238147028a 0xc8419480f501c5 0x576123834a81eb)))) (q (q (q (w 0xca2190c3dd0369 0x8242db43dd83fa 0x7ca104c26104ba 0x7f407a45fb83f6) (w 0x3c40b7819c8bfb 0x3962d680e501a2 0x15b22ffc24304e9 0x12fe0fe8545097e)) (q (w 0xd2a1e5c3cb026d 0x7ec15e46018266 0xa2414d82e28c07 0x98c1eb4289881a) (w 0x20c02e80a087af 0xcec120833e80bb 0xc401a84488107 0x119c016844c8483))) (q (q (w 0xdd424c42418482 0x11ca224c47b081b 0x11da226c37306ea 0x1136226848b06ee) (w 0x1204236807f08c5 0x181e17a83068c0b 0x11d623a83770911 0x182624783730931)) (q (w 0x20c19d86010389 0x84410983888c03 0x183604e81c68c17 0x714307c0150289) (w 0x16862d081fe8c23 0x702309c3110645 0x3c40a14615830a 0xa6c143461781ee))))) (q (q (q (q (w 0x42429b81c48c33 0x18560be86148c37 0x30230ec269090d 0xfdc129461f8a76) (w 0x94610f82508c43 0x712311c21f04a5 0x5c0e24625813a 0xe82313c099017a)) (q (w 0x1d415d43a186c2 0x155e11885568c53 0x9c613881ed04e5 0x3c430b8017028d) (w 0x87c16c427381ee 0x18b604b82e08c57 0xf6406c80cb02c5 0xc02d8395078e))) (q (q (w 0x4dc09c81b50372 0x78c1f284b707b6 0x82c25a4003820a 0xcb419140cb842e) (w 0xcc6109833082c7 0xf1e15c820d0b05 0x50a1ecc0410995 0x5bc0cd44b5802e)) (q (w 0x12d625a81468c5f 0x1472318c0990995 0x40419e46338082 0x18de01a84708c6b) (w 0x17aa239c06908e5 0xb3c2e346398566 0x18ee10082bc8b8f 0x183a31ec01f04d9)))) (q (q (q (w 0x20c1a5463f8036 0x168419446418676 0x190e117826c8b43 0x191618b835705c9) (w 0x2a323c21f066d 0x59406a42198432 0x192e14e836a8c93 0x1922326c065072d)) (q (w 0x193e0e381c503b6 0x151a328c16b0381 0x82e15d82bf0416 0xdae0b5816506d5) (w 0x7040e380150a6d 0x1904097833a8a8f 0x1956070819a8ca7 0xe8616b83a10719))) (q (q (w 0x35232bc0730bf1 0x15d232cc1ad035e 0x7c2a141898312 0xdb4249465b8036) (w 0x197e03f845e8cbb 0x11fa330c0b50992 0xdb424b466386da 0x197e044865e892f)) (q (w 0x11da332c21f0ab9 0x115a23bc36d06e2 0x116222bc0850112 0x19c23946678102) (w 0x11e4311847088e7 0x4e41e882528c47 0x156410582e087a3 0x85c250420b850a)))))) (q (q (q (q (q (w 0x8b41e3420d841a 0x172c20884a10636 0x15642a1820d03e6 0x95a106c28505c2) (w 0xdfc2ba4217806a 0xf1e0d381e486ff 0x172e0a8802d0765 0x14c02780f902b1)) (q (w 0x3e61ce82d8809f 0xf0a334c2e70155 0x74c037466b85e2 0x194c099861080df) (w 0x45608a833b0c82 0xbc617982f107e9 0x4da308c2f30cd5 0xd3431743218642))) (q (q (w 0x19ae07084b48c5f 0x151a234c47308d1 0x45c0a245478226 0x1472337c5350cdb) (w 0xe427c46718072 0x19ce022814489f3 0xcda1f8c08f07e1 0xf6c21081b90872)) (q (w 0x19d6116825c8873 0xd1a0b1c0dd02c5 0x106414343478772 0x143c1d0435f86be) (w 0xbac1d643a1887a 0xbb42e843b98112 0x7940c681b68833 0x12942ff825c8cef)))) (q (q (q (w 0x4dc0c981b48bff 0xc820c9c4b707b6 0xf94266818d031e 0xe320c9c1cf0326) (w 0x131409c432185d6 0xbac04483a08cf3 0x19f618885a08cf7 0xcfc29a801b0411)) (q (w 0x2241f4867a8cff 0x163e10f858e8cf7 0x1a06093812f0679 0x6e40da805b02e5) (w 0x5ce018813880b7 0x1a0e0ec81db01a9 0xe3a342c1130b49 0x6942f183c3046e))) (q (q (w 0x2dc262813c834b 0x1a1e0a3846e898b 0x15cc18382af0971 0xaa4156827a8973) (w 0x11429c427b8972 0x116e0eb845a8973 0xc9a30ec61d08a9 0xa941b54689865a)) (q (w 0x1a361bb847a8d17 0x1192347c1550289 0xd405b46378c6e 0x51a349c0690d23) (w 0x14ba34ac15701b6 0xcf234bc1510062 0x75c23146998462 0x118c04084948d37))))) (q (q (q (q (w 0x1a7e17383088d3b 0x67a13dc08904f5 0x4ec0f480d70346 0xe3411b81228d43) (w 0x1a6c0f241238716 0x9ee175827a8d47 0x129c27783e50ced 0x3c41914677875e)) (q (w 0xb6410e82d68d4b 0x122c1b7849a843b 0x49c06a448b8922 0x126e03f80b48923) (w 0x1a9e24081050939 0x118a07fc0d701fd 0xdcc24946a985ea 0xc422744898912))) (q (q (w 0x17ac2c644838906 0x1ab61b7849e8d57 0x112a357c5210679 0x2cc016844f0112) (w 0x25416f46b1816e 0x1ad6025824a8d67 0x127c24cc36d0931 0x104c13486208d6f)) (q (w 0x1ae60fe82bc8c43 0x130235dc119067d 0xad42a944c183fa 0x15a4258845e8d7b) (w 0x133e26781388d7f 0x1172360c2c7091d 0x2fa22ec46106e6 0x82a230c03700e6)))) (q (q (q (w 0x85400546c38136 0x2fa10ac04d00a6 0x1b1603980bb002a 0x13e210cc0fd0431) (w 0x30c1f844f982aa 0x6260b2818887e3 0x179a095c12b01a9 0x4cc32045e7810a)) (q (w 0x190e02286428c83 0x1742363c2eb060d 0xf6c27581b70866 0x174614085828867) (w 0x6da364c28505b9 0x1872365c1d100fe 0x10ba366c263085e 0x19b2217c22f0d5e))) (q (q (w 0x4bc290466d8072 0x1140a2833d04ba 0x1712097c117045e 0xf2c0f34521812a) (w 0x6060c080ac8797 0xa2c0f782990c75 0x172600f85c88533 0x19ba14cc2990a81)) (q (w 0x9b2329c1170ca6 0xbea337c01d002a 0x73c33d46af8822 0x10d40db46cf89de) (w 0xf7e1f583df03ca 0x71a21ac09b0af9 0x27c144457d8226 0x5ac04c85028513)))))))) (q (q (q (q (q (q (q (w 0x8b414445038c62 0x1ae03584688513 0x1282234c2830ac1 0x146423745fb8bf6) (w 0x8ce11f82328c63 0xf4610f810507a1 0x18ea368c08905ad 0x4140c9463b80e6)) (q (w 0x1b4e20083de8327 0x74407c46d580c2 0x74610f80f9810a 0x3b4148834506c9) (w 0x17742d98321071e 0x87c1698279039e 0x104c275841b07da 0xa461838415087a))) (q (q (w 0x163e24a858f08d9 0x1b5e1e380670955 0xbea1f4c3e90741 0xc2236cc1ed03de) (w 0x9a613480310c42 0x164c18882470d5d 0xf9c1ed83e88b27 0xe7436843e987ca)) (q (w 0x99c216439d8112 0x87c14882d50526 0xd0c1b0835d04ee 0xe3c1c6816102ea) (w 0x13ac1cf843b036e 0x12741a6862b081e 0xb5613381ea82eb 0x13ac27182d30612)))) (q (q (q (w 0xd92216c3e507d6 0x16cc2da85dd01da 0x87c1488293085a 0xe3c1c68343068a) (w 0xa3c13282d48527 0x13ac27182d30612 0xa44149843b0882 0xd34153828f843e)) (q (w 0x121c0ba808b093a 0x1640db408b839e 0xebc258828f073e 0x163c04486cf081e) (w 0x1274153834d08da 0xb9c2c9808a80b3 0x1b6431d84488117 0x1ec18341758116))) (q (q (w 0xebc20a85b30962 0x73c04486cf07d2 0x11b203dc2e708ce 0x8fc19e8101073a) (w 0x9dc14d82fb048e 0x22c17380590b06 0x73c0ba807b0db2 0x1ee277867a80b3)) (q (w 0xd4237408b875e 0x16602c849482eb 0xd3417382910939 0x125402c84870582) (w 0x6d40c6805a851f 0xe3c07681210c6a 0xfb41cf843d0b66 0xc1c2aa841b082a))))) (q (q (q (q (w 0xd3416082e7039e 0xbec123823f051e 0x127202cc0590542 0x21421941b58b1e) (w 0xa460d3847a851f 0x13fa149c6390701 0x29c34242d58122 0x55c33842d585aa)) (q (w 0xd0e236859108aa 0xd0c1c0c21f0939 0x16f434281db01aa 0x15f216ac2d505ce) (w 0xd5c3428343814a 0xfa416a848687d3 0x37434442d58902 0x76c0b180d481bb))) (q (q (w 0x120416a81690d0a 0x115216ac2fd00b2 0x12dc09c83e98062 0xfc429e81e907ca) (w 0xd4c1c481a30c52 0x1694080846f0a02 0xae418d84870b4e 0x16417e82d50902)) (q (w 0x1084323849c885b 0x71408083070826 0x10ce160830d0126 0x121a220c38104ad) (w 0x120421682e70866 0x70a216c05905fa 0x120421683570126 0x78a216c05905fa)))) (q (q (q (w 0x68c22083ff07da 0xd4c15c838903ea 0xfc40e3853d06ae 0x11bc05e802b002e) (w 0x14f4120852e8867 0x90c0808017009e 0xa6c1ab82fb038e 0x11bc02c84810c52)) (q (w 0x1204243832d0866 0x37c0cd443380b2 0x10cc2c7c16b0cb2 0x78a219c0590902) (w 0xfdc09d8623031e 0x106c20983ed07a6 0xfc429e861d060a 0x166a0f1c0bd0056))) (q (q (w 0x1102182c35d06c2 0x8415f802b03ea 0x72418281bb00ea 0x6ee183841307ee) (w 0x6ec13b838109d9 0xb0424381c903c6 0x2940e482330866 0x163c23780a70152)) (q (w 0x10b40ed81d901aa 0xb9c02c82fd0902 0x68c07f40a985aa 0xfb41e981e9026e) (w 0xcb430e83090836 0x24080810f01aa 0x30c0e2815b0a7a 0x2623780910c4e)))))) (q (q (q (q (q (w 0x18a41aa86a50711 0x43c06a80ff865a 0x5a404981c3038a 0xb9c24081690012) (w 0x13a209bc4810b4e 0x11bc1f8853d0c3a 0x1a5c027845482b7 0x71a027c101002e)) (q (w 0x5a406a804f01fe 0x76c0e4815b08de 0x3fc2c380d481ff 0x29405381db02d2) (w 0x9241218487026e 0x1a4207fc2e70902 0xed423d846d00ce 0x121c033c3070836))) (q (q (w 0x242d382c108de 0xe32004c2e702d2 0x4ec1e68137887a 0xcb41b0832501ae) (w 0xfc406a83590a7a 0x2ec01582b50c72 0x19c2378169017a 0x19e24382c108de)) (q (w 0x19c0b582930ab5 0x72405281db014e 0xbec24080ff0012 0x1b6416a80a90822) (w 0x125417e805905ce 0x169a033c4490013 0x121a052c16b0686 0x72405381c7009e)))) (q (q (q (w 0x16142d380cf0126 0x294237816b06fe 0xbf424080670626 0xbec124824300b2) (w 0x2600483130822 0x13e14d82a10b05 0xcf408c80590901 0x13c17d8247047e)) (q (w 0x2600485930db2 0x14a2027c1c909b9 0x17e40d081a302c2 0x1ac232405981c2) (w 0x12c4333406788e6 0x88427b406b8166 0x2a60eb838c814b 0x2ee16482cb07e9))) (q (q (w 0xc2207fc03504a9 0x9ba0adc26505d2 0x18c1cb41bb847a 0x8ce33c80b683c7) (w 0x3ac295423f805a 0x4ec09c8057000a 0xed41e980b7016a 0x141cb413982ee)) (q (w 0x1a4405a813b00ae 0x1601a84a7096e 0xfb40f4813903cd 0xfb41e986a08273) (w 0x92604c85d882ef 0xb8a12ac2450679 0x143c1694293813a 0xad607083288537))))) (q (q (q (q (w 0x51216ac04b04e9 0x4c402a42e98be6 0x11431e4055825a 0x1f416b43058236) (w 0x17240228020864b 0x19d21a1c22d0ae2 0x1ac23e43558086 0xa3c293406b8d7e)) (q (w 0x436086868e8703 0x1642157c2af0165 0xddc23c4397843e 0x34c0ac43cd891a) (w 0x129c05a415981a2 0x97c11085ec885b 0xb62219c26b04ba 0xfc12f42d985da))) (q (q (w 0x11961b7848e807f 0xf4c09d80d70721 0x4f209dc3090836 0xddc24744738d4e) (w 0xb0c16283f488f3 0xb1e163830a858b 0x1ada16cc08505b1 0x6140ce448d8ca2)) (q (w 0x13a606d864901aa 0x129c05a802b0a6d 0x6740d1856307ca 0x1f40de809908da) (w 0x149e27481db08c6 0x149c294c5510d6d 0x13a607084e90252 0x13a407085bb0d6d)))) (q (q (q (w 0x38400d848c8a4f 0x67c274c52709d2 0x185c09680d48a4f 0x44c27481850286) (w 0x542e945278a4e 0x13a408985270292 0x149e04c857c89d3 0x10da204c1c90811)) (q (w 0x71c23681c900fa 0x68c03085270382 0x196408484e9032a 0xf060cc83c08213) (w 0x26424785510d59 0x10de08984e900e6 0xac0a5804f0ba5 0x66c0a481430782))) (q (q (w 0x44c08484e900c2 0x14a2027c43708da 0x13c0708113002a 0x1f425541098a3a) (w 0x4240a581c703ce 0x11b408980610392 0x10dc02784e90332 0x13c0708113091a)) (q (w 0x12540448480809f 0xf0627886ca8213 0x127a108c21104e9 0x314029427586da) (w 0x8ae115867e80a7 0xb9221bc02d09b1 0x122a246c2e30a62 0xff4190448b8b06))))))) (q (q (q (q (q (q (w 0x1ab424743fd83ce 0x95611e825489d3 0x193a28ec5b100ed 0x5ac27445278126) (w 0x52423744e980e6 0xa2e14e828a8a53 0xa76233845b09b9 0xfe222dc69b03cd)) (q (w 0x90414e8257026e 0x31410d80550a7a 0x7d418b851f0016 0x33c24583270646) (w 0x1840b584c30be2 0x79a02ac1c90332 0x144c10b413787da 0xc5c2c582178d22))) (q (q (w 0x160c15c858703ea 0x11b424386ad091e 0x1540ed864f0696 0xd842748061037a) (w 0x7bc137837b06fa 0x192c1b581f10ac2 0x1560b5868b02ca 0x159c18b86cd01fd)) (q (w 0xae4062832303ea 0x1ab41fd848f0b06 0x121c03080b30762 0x54007809308da) (w 0x1540e240ff80fa 0x7bc0f8826f01fe 0xdec0b2864b06d6 0x5ac0cc84e906fa)))) (q (q (q (w 0x3542c3848a80ab 0x15408c810f062e 0x192c1b581ef06fa 0x1ada02ac16b02ca) (w 0xcb432740ff865a 0xc9c35b41bd8d6e 0x6f412bc3890d7a 0x3142b5436b802a)) (q (w 0xbf424681ed0486 0xdee220849485fb 0xec40fa83fb090e 0x11b435b80b70652) (w 0x147c17e82e3062e 0xdac2f985f1019e 0x654030816b00aa 0x64015846f0332))) (q (q (w 0x13a40278049001a 0x11ba024c015038a 0x94a02ac04f00aa 0xa7409b83ff0c3a) (w 0x6ea09bc53d0482 0x86c09b80530426 0x17cc2f881310042 0x5ac0e281c9037a)) (q (w 0x124027846f00c2 0x52c22d405389d2 0x14f422d404d809a 0xf9410c80c5009a) (w 0x24c23680b3094e 0x184029807d001e 0x124274804f08de 0x6640ca816b04ae))))) (q (q (q (q (w 0xc8c35b404980aa 0x9f403b404d862e 0x1442db826f03e2 0x80400f8011002e) (w 0x904119846c80a7 0x3f407d80530a7a 0xe0c06a832f065a 0x6fc0878119009a)) (q (w 0x13c23780490202 0x664030816502d6 0x3fc06a404989d2 0x1360b2816b021e) (w 0x1ab435b83dd091d 0x24c2614053862e 0x4cc0e24055813e 0xcb413080d5002a))) (q (q (w 0xcf435d83150636 0x5ac0268053045e 0x136024819902ca 0xc5419381fd00ed) (w 0x6640b5822f0d76 0x13602684e90092 0x5ac02680530091 0xbac24a40498332)) (q (w 0x8bc18b404d871a 0x1802029c3dd0a8a 0x9410a40fb8a66 0x204157843e804b) (w 0x11b407ec4eb094e 0xa5c1b240ff87ca 0x2a42ee838f024a 0xe9421d80a30142)))) (q (q (q (w 0xdbc236808101fa 0x75c0f380ed05de 0x169a050c0ff0ac6 0x28423186ad03b6) (w 0x3f60aa846e8153 0x2a61bb80a908f5 0x15da07fc16b06bd 0xa9c188845d0126)) (q (w 0x76423141258d5a 0x153a098c0df01aa 0x1404153813100ee 0x49418986ad02d6) (w 0x49615386ad01fe 0x4c6078852501a9 0xb4405481250d19 0x1aac1c440a18142))) (q (q (w 0x37c18e80d506d2 0x28424040a98cb2 0x49607085a08143 0x4de1b9827b08d5) (w 0x190c0b2c1170a31 0x19ba0ddc04700e6 0x15c20dec01b0a32 0x12d20dfc63f0096)) (q (w 0x12220ecc0d501b6 0x8f412f4137826e 0xf042b4420184c2 0x1b441a78320842b) (w 0x13bc287843d036e 0xbac2648089075e 0x67e024819e8433 0x8f62e48571038d)))))) (q (q (q (q (q (w 0x169c2d481290cb1 0x794255846c84a7 0x94c0e3807d0132 0x169c0e485a90346) (w 0xc22129c06102d6 0x95e20982630986 0x11b2137c63f08dd 0x1f412b84a70166)) (q (w 0x8f404f80990126 0x156a059c06102d6 0x9841368313056e 0xc7c0c480d4847b) (w 0x7c130823d01be 0x15442bb8129002e 0x2ce2d382530166 0x4c62a881290261))) (q (q (w 0xc7c06a85470a95 0x7400a826106fe 0x67407881850262 0x5ac2d380b30342) (w 0x4c42dd40b3890e 0x4c60b5819d0342 0x7420c4c19f0335 0x33c012419b85de)) (q (w 0x67e00a81bc804b 0x2d20d0c1e10349 0x6960168151095e 0x19a20dec151047d) (w 0x74616d82d300fa 0xd72012c0150049 0xfcc16b41e187c6 0x73c04584c8847b)))) (q (q (q (w 0x8fe1a585948117 0x94e32f855f0cc1 0x2be02f80c7015d 0x906120853d099d) (w 0x121a12bc1cf0dad 0x134214bc46d006a 0x75c22c429d8056 0x73c2bf42af839e)) (q (w 0xce4095833e85df 0xbf611685208257 0xcf2191c2310b39 0x99c178432f8b92) (w 0xe4a19fc3070616 0x3b41c785dd0242 0x47a1a5c1e703ca 0x404323411f840e))) (q (q (w 0x20422b8458869f 0x712040c65f08fa 0x47c183434f869e 0x79c0f283658612) (w 0x129c1d383e50826 0x221b5c1cd075e 0x13541f743738a86 0xf840dc437f839a)) (q (w 0xa8c06581f28373 0xa8e1c281888197 0xb622a802d08d9 0x12c21c1c1a30311) (w 0xcba1c9c5b30952 0x3442a4432f845e 0xcee320833a874b 0x2e604780370171))))) (q (q (q (q (w 0x3d607a82b70be9 0x7ca1e0c1cf0ced 0xb342e843e18402 0x73c1e343e383de) (w 0xfce1218570878f 0x106c1e3c3ed078d 0x121a21fc30707f3 0x114a220c1050c8e)) (q (w 0x120c22084850062 0x10fe261843e8063 0x10c26044418582 0xa1404d855888a7) (w 0x5b4259818088af 0xacc1be835c8303 0x24013808f0302 0x114c2d884570882))) (q (q (w 0xdc424f840d059a 0x62c0d98377091e 0x11cc0c784cc804f 0xfb41e984210062) (w 0x14f4185841b0826 0x2e2018c1b30c3a 0x141c23780310186 0xc4418682c1011e)) (q (w 0x114c2d884570882 0xddc247840d059a 0x9e0138371093e 0xc630e83f90615) (w 0xc205cc0470981 0x60c05c843f07e2 0x10340d98371093e 0xddc24782cd0582)))) (q (q (q (w 0x10fa05cc0270316 0x9c0c182c107e2 0x123c1b8849f0366 0x17f4018818b06ee) (w 0xb0420680270172 0x9e0c58377091e 0xf82018c3110ca5 0xf1c20740b983fa)) (q (w 0x121c175821f05a6 0x2e42fa8277092a 0x60c25e85790082 0xddc24781b3081a) (w 0x12741b8849f0316 0xdc424f840d0062 0x165c14080b8831f 0x7860f083888617))) (q (q (w 0x354125815704e1 0x7841b3836903e6 0x7c00880090692 0x12d40a4865b0216) (w 0x165c0fd831f0636 0x187a1bec2bb0572 0xf1e020831f056e 0xfbc1f2828f0929)) (q (w 0x130c23181cd839a 0x440738373015a 0xa1409f801b003e 0x61c0c283270346) (w 0xe2413983c70362 0xc4020837d06a2 0x123c206818f0366 0xdc424f818b06ee))))))))) (q (q (q (q (q (q (q (q (w 0x68c0e640e7804e 0xfc423182850986 0x34c073814502be 0xd441c482730362) (w 0xc40d9804106fa 0x127c2068027031e 0x62c1bb848f06e2 0x57c35a80bc81cf)) (q (w 0x6c00f80110692 0x12d40a480090216 0xcac18e830b03e6 0xa041e380e701ba) (w 0x63c020837d050a 0x9c20681b30062 0xddc2478371093e 0x86c173850c8013))) (q (q (w 0xb72018c2e505c2 0x129c10d84130d3e 0xc403e80b50852 0x39e0be84fa8063) (w 0x2ea09fc01f04c1 0x101c2b7414583c6 0x58432a417d8b6a 0x7cc0fb803e830b)) (q (w 0x16c42fd403f84d6 0x127a0c3c2f905ee 0x1ec24f418f8bee 0x736059827480f7) (w 0x78e04481cf036d 0x9ce11685ab0d65 0x127a13ac3e9090d 0xa1424f428f8a16)))) (q (q (q (w 0x5be1a6816e850b 0x127a0b3c167093d 0xd6c24f42f786d2 0xd661ac849e85f3) (w 0x127a1adc35d093d 0xd3418b43118622 0xd4e1a9849e862f 0x127a1abc357093d)) (q (w 0xa0424f435186a2 0xa0e141849e8503 0x127a146c34d0519 0xd9c24f416b82d6) (w 0xd9e2a1849e86bb 0x127a18ac34d0629 0x15dc24f43698ab6 0xf1e2c6849e86fb))) (q (q (w 0x127a13ec34d04f9 0x15e424f43d38822 0xfa6269849e87c3 0x127a1f7c4a1093d) (w 0xd342e343f98b0a 0x60e0c1849e880f 0x16b2072c34d01c9 0x5a424f4411869a)) (q (w 0x10a62ba849e82d3 0x127a21fc651093d 0x16f424f44418b52 0x11762fa849e88b3) (w 0x127a233c65b093d 0x83424f42ff85fe 0x82e105849e841b 0x127a235c589093d))))) (q (q (q (q (w 0xe8424f435f86be 0x11ce2eb849e8743 0xa62241c4bb093d 0x140c24f4299869a) (w 0xa261a68288890b 0x127a234c469093d 0x169c24f44898d92 0x12362fd849e8917)) (q (w 0x127a250c551093d 0x16ec24f44a98c26 0x2ce059849e8957 0x127a054c0a9093d) (w 0xd342e741318262 0x14e1a68052895f 0x127a145c34d0515 0xc8c24f434d86e6))) (q (q (w 0x22e045849e8647 0x127a1b9c381093d 0x32c24f43818d86 0x3d607a849e8197) (w 0x127a0f0c1e1093d 0xf8c24f430b8616 0x115e22b849e87c7 0x127a07fc0ff093d)) (q (w 0x61c24f44b38cfa 0x127e1b8847a830f 0xfc4319853902bd 0x10404c81c503b6) (w 0x71c02082e90226 0x57e04c8113038a 0x55e0ab815501a9 0x13f2174c08f0a0d)))) (q (q (q (w 0x12ee0238545003e 0xeca096c12d03b9 0xc4408a41dd8346 0x13360858672822b) (w 0xc2418382c90245 0x118a091c4130876 0xa32267c4810bce 0xa3612680b30512)) (q (w 0x96e01d826b04b5 0x1372269c03b04c1 0xac0308481039e 0x934059846f0a7a) (w 0x135623684d3008a 0x13a61db83910b6d 0x11fc1158105092d 0xe0c082c31506da))) (q (q (w 0x8cc06b84e90766 0x135400a827d09b2 0x184022846f0a7a 0xac23684d30566) (w 0x98412c84d30a46 0x9f604484308457 0xe0e227844b0d62 0x934228822d039a)) (q (w 0x8bc35341cd8436 0x6f421b80d70312 0x7340a885cb0346 0xe4418541bd84ee) (w 0x54421b405380a6 0x7340e38382839b 0x7402980d70332 0x9dc0de822d003e)))))) (q (q (q (q (q (w 0xacc115825f0436 0x12c20dec06108da 0xbec05741cd84fa 0x1ac1b6828108d6) (w 0x742035c40f076a 0x9dc16d8081018e 0x2bc035847e815f 0x352035c277039a)) (q (w 0xdb429b80af88d6 0x9dc0e6806b08fe 0x2cc145838880d7 0x4c100849500d6) (w 0xc4c12f84b90662 0x7c28c8149032e 0x11bc159822d045e 0x11b4115821b037a))) (q (q (w 0x8ac00c824d00c2 0x198c0e6865c80d7 0xa040ca8061038e 0x9dc12f826b00a6) (w 0x65c10d82b308da 0x74116806b0076 0x656115801f0456 0x62424981cd08fd)) (q (w 0x9dc030805306da 0x12020dec2810566 0x6640e38495039a 0x9ac13b8061037a) (w 0x65410d846d04be 0x7c116806b0076 0x1ae03b822b003a 0x1da0cac19906bd)))) (q (q (q (w 0x1ae03a806b056e 0x6f60358073091d 0x51c26680e10609 0x8220e6c04709fa) (w 0x8ae14381d1845a 0x7bc0f882d50405 0x67c05e81cd0456 0x1cc02381bb051a)) (q (w 0x133c24a41bb80d6 0x1cc14682770d82 0x1ac1f8826b0506 0x8aa0e6c1bd06de) (w 0x73429182870136 0x1ac021806b00e6 0x2b429e85ee839b 0x104c18384c30b82))) (q (q (w 0xac4202840307da 0x1864009829f0d82 0x15c412e81f5050e 0x9dc030825f06aa) (w 0x1cc021846f037a 0x6ee0dd806b039a 0x84c25d82d509fd 0x182a0dec5c30bfa)) (q (w 0x182a071c0e301e2 0x12ec29c83a50362 0xa04185803f01c6 0x14c0de831706a2) (w 0x7c2248043076e 0xacc117801d044a 0x6ec03c81bb00d6 0x6ec15b8078807f))))) (q (q (q (q (w 0xfe035803f0b02 0xfd4029c06f03c9 0x53c21d83e50342 0x165c01f86b880d7) (w 0x17f2071c5b100f3 0x8c409540f18622 0x686188858708d6 0x6c60e4807d0955)) (q (w 0x11ac2c3822f0255 0x128c27b412b8622 0x18c32641bb80f2 0x73613f81f2837b) (w 0x12a2061c0c308c1 0x32c3014213865a 0xa0415d422b83e6 0x32e065822b045f))) (q (q (w 0x2ba115c1090481 0x11b2057c3110b0e 0x3cc06080510456 0x14cc06a821301de) (w 0x11f2077c3110a6a 0x20414b8253047a 0x60423684c3055e 0x3bc17b82f90182)) (q (w 0x914057845d04ee 0x12fc1a6833908de 0x8a408b81110232 0x40429985350022) (w 0x119c18880cb0106 0x20618880cb0106 0x12ac34d80910141 0x123c1b7837708f6)))) (q (q (q (w 0x5e2041c4810392 0x9ac2e6409187fe 0xae401d8210815f 0x1b1a065c26104b2) (w 0x11b426884a70826 0x7f410084530056 0x11ec16685b10582 0x3ce1f8846281df)) (q (w 0x11cc188801d0c01 0x46407d401d8232 0x1a6c0ea80b481f7 0x8ec1a3411188da) (w 0x1a6c08880a30bba 0x3b41d7843d074e 0xf9422d84630ac6 0x48423680b5094e))) (q (q (w 0x129c1f2845b0222 0x1532051c46d016a 0x3b402d4111826a 0xfb41cf81e703ca) (w 0x60610a846282f3 0x11b20eac6c1060d 0x181405142118302 0xbac27385b28427)) (q (w 0x12040848256842b 0x8ae32a846e8453 0x2a211dc0b30891 0x70c0e381890252) (w 0xe840f2807d0346 0x11ec0b580ff0106 0x6cc247860906ee 0x106c1f682eb05a2))))))) (q (q (q (q (q (q (w 0xde2041c6c7082a 0xa9c1a581e5034e 0x70e18c81c90153 0x1e211ec421069d) (w 0x24c11e848701de 0x70c054869b0916 0xbac18c8311093a 0x18421340a9861a)) (q (w 0x1214241837d08da 0x2a605484490626 0xd8416b81b10641 0xbac1b4842904ee) (w 0x87c1f4849c8363 0x1bc20f41c38436 0xcdc06a830f01d2 0x12740e28101021e))) (q (q (w 0x46414740e98842 0x3a61a081c301d2 0x86c10f86bb0939 0x15bc03e80e8821f) (w 0xd841c583210392 0x43c276827706b2 0x11241ba85fd090e 0x2a40b481b108f6)) (q (w 0x106c1da83ed05d6 0x105421e841309d6 0x1302041c0830d8e 0x1e423682cd053a) (w 0xed41bb848f02be 0x13c23d86c70836 0x20c02784490106 0xd1407681528153)))) (q (q (q (w 0x7241c781e703ca 0x11b42e983970bba 0x1274315807d02be 0x2a42438449022a) (w 0x10f40418135009e 0x104c20a83ed09d6 0x20e17586c70836 0x1a4410f829b075d)) (q (w 0x1cc08c846d093a 0x2a6027846f00c2 0x9dc054801b0261 0xeac08f40a98166) (w 0x103c2b181e70612 0xb5c23183e7082a 0x72403e80930742 0xbac054843f0942))) (q (q (w 0x2a613b86c102d6 0x41a074c0790891 0x7a4128811d00d6 0xfb41fd842303ca) (w 0x103c20584eb061e 0xf0c16983c9083a 0x127411a821f0176 0x7d40fd808103e6)) (q (w 0xb2c16482c1057a 0x1ae18c82eb034e 0x11541f683f10d45 0x87c1698269081e) (w 0x57c00e846f093a 0xa0413b806b00ea 0x1124175847b034e 0x1ae0d986c10152))))) (q (q (q (q (w 0x2a403580e9090d 0x1282035c6c10582 0x77c08080a98126 0x33c030848b098a) (w 0xfe424180d701a2 0x13c23781a30882 0x122c204869081d3 0x1f4216410780c2)) (q (w 0x41c0f2813107ca 0x43e04f820a820f 0x17c415280cf0af5 0x29c22485b1091a) (w 0x2f430686250bca 0xb9400c820d0ab2 0x119c250828505c2 0x119c2508075013e))) (q (q (w 0x8ea087c09f021e 0x1ac0414115849a 0x47608784950576 0x47408fc2c10105) (w 0x125208ec10f092a 0x934059810f01de 0x18a2077c11500f2 0x43c24a808300d6)) (q (w 0x43c24a811f02be 0x45603a811c80d7 0xb4c02e815b03d5 0xfac27583a709c6) (w 0x1a8c34d83e507ce 0x9a422a83f108c6 0x45400e849d043e 0x20c0d382c90596)))) (q (q (q (w 0x1ac237844905d6 0x121c24a82a708f6 0xef200ec10f01de 0x6a407483bb0632) (w 0x137408380ed029a 0x11bc23682970392 0x62c02780730916 0x1840778487003a)) (q (w 0x123a00ec2a7023a 0x12bc2b6405d826e 0xfc172406b80f2 0x20e116809b086a) (w 0xa841bf831b07a9 0x98435382a507a6 0x182422a84730866 0x5423182af034a))) (q (q (w 0xb9403e801b012a 0x2cc240822d05ba 0x3a6041846d049a 0x69422a826b0ae1) (w 0x11bc03e846d055e 0x20c1418095033e 0x3b6142824d0166 0xd0c02881270235)) (q (w 0x96c011820f0042 0x8b401d826b015e 0x964131813a8043 0x14fc237860903f2) (w 0x840e8802b008a 0xb9c1b3824d0166 0x8b417182e50506 0xb9414181ed0602)))))) (q (q (q (q (q (w 0x14ba010c22d05c6 0xac01d853f0d4e 0x91c197820908de 0xbf40f98203055e) (w 0x93405980210b6e 0xb8c172828306ce 0x8b42524021845a 0x1582011c021002a)) (q (w 0x2be01080ed07e6 0x10bc2ff86810049 0x7cc1e98313018a 0x8b400a801b015e) (w 0x3b404a85610046 0x3a2011c0830042 0x6c28c846f0a8a 0x3b411680150046))) (q (q (w 0x137c223401b8042 0x151424c40218896 0x54116836f091e 0x6ec17140238036) (w 0x14bc1b78105091e 0x11bc29e801b045a 0x8c015803b008a 0x8e01181d1055e)) (q (w 0x822012c22d04d9 0x8c04a822d008a 0x7b40fb80ca8107 0x392057c22d04e6) (w 0x31600d80af007e 0x94021807701c9 0x6a012c01b018a 0x5fc0b740c588ca)))) (q (q (q (w 0xe1c063819d0156 0x155c01f83170b86 0x2bc01d800d0086 0x3142a280790376) (w 0x8c04a8083004a 0x1262011c01b045a 0xb8c00d82890376 0x6e011809f045a)) (q (w 0xd9c17181bb08ed 0x123a011c01b045a 0x8c00d80258d1a 0x20e00d84488047) (w 0x6c00a85450049 0x6e0418023045a 0xaba011c15102e5 0x1172041c099011e))) (q (q (w 0x45c34c40ab8622 0x31607385f8815f 0x33426e8121071d 0x129c1f285dd00de) (w 0x31e05b83af087a 0x1712065c0630729 0x12bc15f40cd844e 0x3dc24840e5857a)) (q (w 0xae2073c1470292 0x115c24640e98502 0x117a076c371004e 0x186c23740ef852a) (w 0x37606e846e81ef 0x104c0e58399067d 0x129c0a6814f07ca 0x1a401a869309ba))))) (q (q (q (q (w 0x11ba034c481039e 0x39c2fc4105824a 0x43e0a68178820f 0x31607080c5020d) (w 0x612083c06100b1 0x13bc1c981e30346 0x73c08384b1075e 0x4fc28c41078112)) (q (w 0x10aa08ac1fd008a 0x31423741178056 0x46e0708410818b 0x47613282f30611) (w 0xe6405dc0bb067d 0xf3a08fc11d0352 0x6ac0d480d90bc6 0x4740a2833e8243))) (q (q (w 0x4842d983eb09c6 0x6f40008395078a 0x45a000c1cf00ca 0x3340e6411784c6) (w 0x1042066c09505c2 0x47c2d94121856e 0x15a209bc3e50826 0xbd402c836b00c2)) (q (w 0x31a02cc1cf00fe 0xb0c18182c50786 0xb9c1b5407f855a 0x118c30285610936) (w 0x121c063c0b1006a 0x3e617680f88277 0x7ca065c0650195 0x2d209fc26b0a22)))) (q (q (q (w 0xf5c2ae414586d6 0xf3a0a8c2eb0772 0x7743174153839e 0x5940a583a50056) (w 0x38408d8061096a 0x46c18b84da8237 0x41c0ba82188237 0x12542438481039e)) (q (w 0xa5c045415b893e 0x1204058810708de 0x15ba083c15b092a 0x12c41278191095a) (w 0x121c04483c10992 0x56e23d84950902 0x11ec10a81910771 0x56e24a815b0902))) (q (q (w 0x19b2083c499020e 0x22c127817d0296 0x13ca0b7c0890c3a 0x5bc0e782eb00f6) (w 0xd4045407b890e 0x1ee03d846f090e 0x12020b7c27b091d 0x76203dc10700f6)) (q (w 0x1992083c15709f2 0x2c424e81b50daa 0x12040e782eb0112 0x35203dc07b090e) (w 0x1252044c10d0d2a 0x11ba03dc15b00f6 0x514231410d82ca 0x84a0adc605028b)))))))) (q (q (q (q (q (q (q (w 0x28a0b9c2e70b56 0x3340bac6050d52 0xcac19980b102e6 0xac01a810c82e7) (w 0xe40b2410d82e6 0x129c1b0812282cb 0x1840cb86910712 0xb3c0fd85af064e)) (q (w 0x48e19982e70b56 0x48a08dc1650235 0x5d42ab8521040a 0x8c408d846f006a) (w 0xc208dc3330162 0x43408d41238056 0xac28d410d80f6 0x2542d584dd05be))) (q (q (w 0x12d403084630296 0xcac20881cf00b2 0x38415a812101c2 0x16ac0ad411b862e) (w 0x5120adc0b105ce 0x51605886050d52 0x2090c1210651 0x3340a2400180c6)) (q (w 0x11bc01a832b02b6 0x1ec240810d0236 0x1a44253813680c7 0x14bc000814f029a) (w 0xc640c586a7039e 0xc5c26d846f006a 0x1194240810d00c6 0x1642374001890e)))) (q (q (q (w 0xa140c384630276 0x48a02cc2850ac2 0x55428c83570c3a 0x59c06a8491024a) (w 0xcb41c2866b0caa 0x18c0ff851680c7 0x99c03f806880c7 0x5340bc841b0122)) (q (w 0x1a9c0e7852f029e 0x7cc11a846f006a 0x11bc01a815b08d2 0x684247818b00c6) (w 0x1ec240800100b2 0x155415684dc80c7 0x1a60e784b50296 0x25432c86450ca9))) (q (q (w 0x146c28c8147024e 0xb9c18080690056 0x13ea034c0e1091e 0x1a42b0835700ee) (w 0x7bc0f680b109b6 0x1fc18340698656 0x5e420d8091023a 0x73c297814f029a)) (q (w 0x16a03fc0350d4e 0xf940f2806d09e2 0x53c0a6830f0872 0x73c308852f083a) (w 0xd424e86a705e2 0x1a4237807f05ce 0x62c0d08063040a 0x402c848f0632))))) (q (q (q (q (w 0x6243807b0902 0xf1c08340598932 0xa14018861d050a 0x522018c05900f6) (w 0xc4c0c784670332 0x82c2ac83010646 0xac14283e305c2 0x2bc1a0802080b7)) (q (w 0xac04483230c3a 0x18404a81808043 0x63c0b082850a82 0xbc02d80210626) (w 0x120414283c70062 0x182403d800100b2 0x7d41f740218002 0x86c030851d042e))) (q (q (w 0x2c4172820b0ab2 0x254063402f850a 0x18242408285005e 0x164000802108de) (w 0x11ec000c48700f6 0x634108402186e2 0xb9c0c38361088a 0x18418d856103c2)) (q (w 0x73c14282ff07de 0x156403e86d6805f 0xa140e7802f0b62 0x11ec0c184810162) (w 0x94010800100f6 0x1b1c24a40218002 0x1e416680b8805f 0x88412184888063)))) (q (q (q (w 0x101c0184059814a 0x16e06d846e8063 0x11ba031c14308dd 0x38423740698226) (w 0x106020846e80db 0x11ba01ec03d08dd 0x114237407b8282 0x11e023846e808b)) (q (w 0x11ba01cc03908dd 0x14e4237407f8216 0x24609a83f88113 0x11ba04ac60f08dd) (w 0x12d423740a58c2e 0x2c6284846e815f 0x11ba05cc4db08dd 0x4bc23740c78cae))) (q (q (w 0x36e27f846e819b 0x11ba070c3d908dd 0x58c23741078ca6 0x4362f4846e8217) (w 0x11ba089c2ab08dd 0x13c237411b89c2 0x48e09a8158809f 0x11ba092c1bf08dd)) (q (w 0x4d407a412783b2 0x26004846e81eb 0x11ba097c15f08dd 0x55c23741378a0e) (w 0x506266846e8277 0x11ba0a1c2e908dd 0x4d407841458a76 0x39e073846e81e3)))))) (q (q (q (q (q (w 0x11ba09ac51b08dd 0xac0a84115822a 0x3d404041478116 0xac01840f58622) (w 0x3d607a84788063 0xdc40a4c311020d 0x10341b880f5081a 0x7c411f40f58316)) (q (w 0xd7c0b6828701a6 0x2ae188801b0156 0x34e0fe820101c5 0x38c03c81f108a5) (w 0x16602c822882a3 0x123c236802101c6 0xdc4206800906ee 0x16423640098902))) (q (q (w 0x1661b8815101c6 0x3b418d835d03c1 0x60c142838107de 0xfc4231819b092a) (w 0x121c010846d004e 0x14f41bb848f00b2 0x103424e86a70326 0x2424083710316)) (q (w 0x8623d800981ea 0xbba013c141024d 0xbac0be85e1066a 0x11b424e84950212) (w 0x11ac013814b0902 0x126406683130036 0x49406440598042 0x1cc26580bf0286)))) (q (q (q (w 0xbec2dc40bf808e 0x6641ad80c906ba 0x4b409d8529007e 0x7c00982250162) (w 0x9b433780db004e 0x334189846b017e 0x16402380210036 0x1dc06240138932)) (q (w 0x1140098021022a 0x17c09680ac804f 0x148c1d285ff0192 0x46c2e480110096) (w 0x5142948687026a 0x840368027008e 0x43c20d40138026 0xfe07880aa804f))) (q (q (w 0xb42d8822f027d 0x51c04580610056 0x6c009805d092a 0x11e23684810932) (w 0x22c01582230059 0x6c023846d092a 0xb600984990902 0x9ec10c8031091d)) (q (w 0x6c0168495039e 0xb4095846d0902 0x9dc1ac402d8042 0xbac0dc839d06c2) (w 0x1a9c24a8109039e 0xc4c009801b0902 0xb62368499005a 0x34c28a82c1022d))))) (q (q (q (q (w 0x12540b781fd00f2 0xb4240801b0212 0xd94231402d88da 0xf6c1f286a303ce) (w 0x130c0db83a909c6 0x23c041816107be 0x1cc265811100fa 0x120400d802d0086)) (q (w 0xc630480130042 0xc4009849f007d 0x1cc00d80e4807f 0xc41b7848f03fa) (w 0xfc095803f005a 0xaa4303403f8062 0x118c207841b0832 0x14f40a683f102f2))) (q (q (w 0x13d2023c1cf06de 0x3ac0bd8237068a 0xbbc1fe82070586 0x175413c83cb0006) (w 0x127417581cf008e 0x2424084950d4e 0xdbc00d802d0026 0xb402180d3091e)) (q (w 0xe01f80310632 0x84001800108d9 0x4e18a81068003 0x1cc009806d0821) (w 0x4e23280210002 0xa64039809b026d 0x8400080730006 0x4841c382ba805b)))) (q (q (q (w 0xb403680c70172 0xc5c010800100e6 0x16fa009c4650026 0x14f40a9402d82ee) (w 0x26c265802b006e 0x105c02840318902 0x130c03e800f07be 0xdc06184cb098e)) (q (w 0x3e039814b0a7a 0x121c30e82750059 0x1004165821c805b 0xf3c1ef85a30066) (w 0x131c23184c300fa 0xb401b80c30996 0x3940fa8599001e 0x12642d78031092a))) (q (q (w 0x4c039841101ae 0xc24380010902 0x1502007c4650042 0xc940704013850a) (w 0x13ac039854104ee 0x10406240218826 0xc1888104805b 0xce03983808063)) (q (w 0xdca01fc0370181 0xbac231819d0346 0x41c0a1835706a2 0x1cc0098541092a) (w 0xb2021c609039e 0xc021803100e6 0x2423d8481001e 0x8418440318002))))))) (q (q (q (q (q (q (w 0x1b4c16c402185d6 0x30c265846300fa 0x73c010861d007a 0x1cc0098495043e) (w 0x42408609090e 0xc007800908f6 0x8aa010c031093a 0x9e432c84950c8a)) (q (w 0x4d40a2814b00fe 0x168402080af0c62 0x1b401680730d82 0x120400180310042) (w 0x86004847b0002 0x187429e827507a1 0x87c07c84630186 0x20424a849d0d4e))) (q (q (w 0x2423d80730066 0xb600184870902 0xc30e853d0ba9 0x1092018c0210902) (w 0x2141ef85410802 0xbac01880c308c6 0x40e78073092a 0x1204001800908f6)) (q (w 0x3c00180730026 0x4e000800908f6 0x1822018c09b007d 0x5dc11c40138026) (w 0x121c30e853d04ea 0x123c001800908f6 0x3c0108013005a 0xc400040338002)))) (q (q (q (w 0x14cc06040318066 0x3ca01ec311006e 0x1274353821f01f2 0xcc0188495007a) (w 0xc2438481001e 0xc600980210002 0xc440d081950965 0xa5401386068067)) (q (w 0x1b0424084c708c6 0xb401880330d4e 0x2423d80010026 0x9e0108003001e) (w 0x115416385050045 0x9a011c4870c3a 0xcc353802307e2 0x4c016848f0062))) (q (q (w 0xc004847b0042 0x2ea000c00f0002 0x6cc0004003823a 0x3e08c80008013) (w 0x2009c09f0001 0x2740004021812e 0x9e04c80008047 0x2016c0930001)) (q (w 0x71400040318382 0xf60e380008067 0x201fc0090119 0x1a4000404182d6) (w 0x11e0ed80008087 0x2025c59f0001 0x5a400040598122 0x17e07b800080bb))))) (q (q (q (q (w 0x2034c62d0001 0x193c00040738c2a 0x1e6220800080ef 0x2041c4590001) (w 0x43400040858942 0x23612480008117 0x2047c1130001 0x1a0c00040918526)) (q (w 0x13e02780008127 0x2004c0090141 0x2cc00040978a4e 0x26e0c480008133) (w 0x2024c0490001 0x122c000409d8262 0x15602a8000813f 0x2050c5650001))) (q (q (w 0xa8c00040ab825e 0x2be07f8000815b 0x2058c5e50001 0x2a400040b38c1a) (w 0x2fe07d80008153 0x352000c01d0001 0x17e02f801d8112 0x16e0d7805b0135)) (q (w 0x1ec06a81ad0135 0x112203dc05b00fe 0x2c402f404f809e 0x26004847480bf) (w 0x154c2d8834d0495 0xcb405283530712 0x24c1a4810b01ba 0x3400c8033008e)))) (q (q (q (w 0xf4022803904e2 0x12f2023c04f00be 0x3a415c81f306ae 0x7ca03fc5b1009e) (w 0x1fc18f81fb07c2 0x94027834d0496 0x77c2f9813300c6 0x640068271008e)) (q (w 0xf40a480450072 0x13c021805f0066 0x5400e400d893e 0x7600a80d28033) (w 0x11b413180670759 0x13c00e857100aa 0x139200ec00d00fa 0x187402a830903ae))) (q (q (w 0x6404a814b01fa 0x10c006802d08c6 0x24247400d803a 0x3402180b08013) (w 0xb042b980ee8033 0x14a40a5831d0712 0x54137805500e6 0x13c01680430026)) (q (w 0x1f413b82f700ba 0x127c00680190106 0x22c03b85f2801b 0x2b405c4019811e) (w 0x16c0318019062e 0x6b4073807b010a 0x34027806d0136 0x26c0d680e7002a)))))) (q (q (q (q (q (w 0x2ac027800d00da 0x8c4007833c801b 0x66296813c802b 0x54019813302b9) (w 0x4e0258013001e 0x560d780df0135 0x130c14b869d0145 0xccc006800f012e)) (q (w 0x11b424f80150026 0x7618a80be8027 0x9fc2dc40138026 0x1aa403480930052) (w 0xd8c06a838d05ce 0x1f405d839902e2 0x7941f284a7016a 0x53c0a6853d002a))) (q (q (w 0x106c08e8443001a 0xa41b1804c8053 0x110c001806f0732 0x340a7814d0836) (w 0xb6168803e8053 0x12541bd8007010d 0xe8c20983f7005a 0x1bc02b85e30006)) (q (w 0x79405b80b503a6 0xa41f683b50ac6 0x1e006814f090e 0x106c1da80cb016d) (w 0x1c0d4811f0bc6 0x121c006814d029e 0x7a40d5806e800f 0xc00283e503ce)))) (q (q (q (w 0x3400381390836 0xa5c2328499090e 0x11b4009800d093e 0x7240808030800b) (w 0x18402484dd0466 0x53c08f8052800f 0xf942098003029a 0xefc06c80188027)) (q (w 0x176a00cc14f0bbe 0x106c1f680190352 0x15c03281bd0006 0x4c25380b50d22) (w 0xe00984b7006a 0x66172801f0079 0x38c28a801704a9 0x7400281fd01a6))) (q (q (w 0x136200ec36f091e 0xf7406b806b00c2 0x14f2014c00d0036 0x123c06980290076) (w 0xa618b836f001a 0xa401580d3091d 0x1264002801d06de 0x1dc064400588da)) (q (w 0x132c3628037002e 0x141b7848f002a 0x140138499093e 0x7603a8080800b) (w 0x2d4030807d0139 0x1404c800d0d22 0x1404c800d006a 0xecc25380128053))))) (w 0xa5c243847b00e2 0x341488067091e 0x76002801d08da 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1761394),(1,32342529166296427836858399),(2,115),(3,6752188400912862273550),(4,119861130215582),(6,46),(7,1925291),(9,226504697323567),(10,15503646889),(12,120410617561242),(13,1794255),(14,1058472919850991774),(16,14698127515),(17,14698143899),(18,1753270),(19,1302683),(20,19194634271),(23,23624106072),(32,12282388594),(44,8486331036854419079215),(51,117659959279639),(60,101167352037490),(66,100616723710066),(70,15772041375),(72,120960977551519),(76,12281856078),(78,100615649935474),(79,12617965682),(80,120409141166239),(84,100616723734642),(87,1017933376915955826),(89,120408470012063),(143,1585310503369277480),(145,12148154415),(168,127008023109791),(234,23624073308),(281,1771099123350428106766),(321,120410819158130),(379,16443154546),(392,129208120270962),(413,129207784415402),(461,3481903),(473,252227969492369422),(483,115461003321458),(486,128657223237738),(548,1884342),(550,15436791990),(572,1753143),(595,3383583),(619,117659959279646),(757,119861331804371),(795,7600878300365559554063),(812,12416639148),(852,1278045),(864,1753177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2537569,get4 s2537569 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2537569 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x1122015c0050001 0x3c19d401d803a 0x3e0028311013e 0x77c09e81010151) (w 0x27c06880cf01ae 0x34002805900f2 0x7940e4809e805b 0xe6c1f2802d0346)) (q (w 0xd401483b1094e 0x3c00680050132 0x47a007c01d08da 0x8cc20981ab0206) (w 0x2dc00184a70766 0xf341bb863708e2 0xc64015848f00ce 0xe224800d001e))) (q (q (w 0xe001802b09ad 0x1aa400380210139 0x1b040ea802f0026 0xa4253802b0826) (w 0xc0028099006a 0x92001c46d001a 0x2c02840078056 0x7b412180d10246)) (q (w 0x29c064830103be 0x6404880bd0506 0x4a400f80170022 0x3401180b30142) (w 0x1400380410006 0xf1c2f583888017 0x1e406a831d05ee 0x4a40578659002a)))) (q (q (w 0x9c04680850626 0xc01580af013e 0x2c00280070082 0xac004801b0007) (w 0x14001824d0132 0x264000844c800f 0x60028003049a 0x1c23d815108f1)) (q (w 0x14001824d0132 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h56 h59 h69 h76 h95 h97 h124 h128
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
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
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u32 := (R (R (R Z4075 u56 56) u96 96) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u62 := (R (R (R Z4164 u56 56) u120 120) u126 126)
  have u16 := (R u48 (R u32 (R u12 Z796 12) 32) 48)
  have good : Claims4 f s2537569 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R Z1795 u67 67) u97 97),Z3697,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z622,Z2093,(R (R Z4061 u56 56) u120 120),Z622⟩,⟨Z1023,(R (R Z2381 u112 112) u126 126),Z1023,Z1023⟩,⟨(R u82 Z1322 82),(R u124 Z3113 124),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u69 Z244 69),Z1880,Z3801,(R u69 Z244 69)⟩,⟨(R Z694 u16 16),(R u98 Z2154 98),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u18 Z1089 18),(R (R Z2641 u119 119) u123 123),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3341,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u69 Z340 69),(R u98 Z1937 98),Z3878,(R u69 Z340 69)⟩,⟨(R (R Z776 u95 95) u111 111),Z2223,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1167,Z2753,Z1167,Z1167⟩,⟨(R (R Z1495 u95 95) u125 125),Z3496,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z512,(R (R Z2010 u111 111) u119 119),Z3955,Z512⟩,⟨Z961,(R (R Z2325 u111 111) u125 125),Z961,Z961⟩,⟨Z1235,Z2965,Z1235,Z1235⟩,⟨(R u32 Z1617 32),Z3596,(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R u98 Z1826 98),Z3735,(R (R (R Z189 u66 66) u67 67) u76 76)⟩,⟨Z634,(R (R Z2114 u73 73) u97 97),Z4114,Z634⟩,⟨Z1051,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z1051,Z1051⟩,⟨(R u82 Z1332 82),(R u124 (R Z3121 u123 123) 124),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z287,(R u69 Z1888 69),Z3823,Z287⟩,⟨Z717,(R u59 Z2173 59),Z717,Z717⟩,⟨(R u82 Z1107 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u32 (R u12 Z1406 12) 32),Z3456,(R u32 (R u12 Z1406 12) 32),(R u32 (R u12 Z1406 12) 32)⟩⟩,⟨⟨(R Z351 u67 67),(R u98 Z1949 98),Z3897,(R Z351 u67 67)⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R u48 (R u12 Z2236 12) 48),(R (R (R Z829 u76 76) u96 96) u112 112),(R (R (R Z829 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2801 u114 114) u120 120) u126 126),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1500,Z3525,Z1500,Z1500⟩⟩,⟨⟨(R u12 Z519 12),(R u48 Z2020 48),Z3970,(R u12 Z519 12)⟩,⟨Z970,(R u48 Z2331 48),Z970,Z970⟩,⟨Z1268,(R u124 Z2995 124),Z1268,Z1268⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z3617,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u98 Z1836 98),Z3756,(R u69 (R u65 Z226 65) 69)⟩,⟨Z647,(R u34 Z2125 34),Z4121,Z647⟩,⟨(R u69 Z1059 69),Z2525,(R u69 Z1059 69),(R u69 Z1059 69)⟩,⟨(R u59 Z1351 59),Z3317,(R u59 Z1351 59),(R u59 Z1351 59)⟩⟩,⟨⟨Z310,(R u69 Z1898 69),Z3850,Z310⟩,⟨Z724,(R Z2192 u47 47),Z724,Z724⟩,⟨(R u82 Z1119 82),(R (R Z2696 u114 114) u120 120),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1441 u76 76) u96 96),Z3464,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨Z402,(R (R Z1979 u47 47) u55 55),Z3912,Z402⟩,⟨(R u82 Z907 82),Z2276,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u32 Z1190 32),Z2946,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u62 Z1510 62),Z3542,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨Z531,(R (R Z2061 u112 112) u120 120),Z4038,Z531⟩,⟨(R u82 Z998 82),(R u62 (R u48 Z2341 48) 62),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1288,(R u63 (R u59 Z3031 59) 63),Z1288,Z1288⟩,⟨(R u98 Z1739 98),Z3632,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u98 Z1841 98),Z3763,(R u69 (R u65 Z233 65) 69)⟩,⟨(R u69 Z658 69),(R u98 Z2145 98),(R (R Z4154 u56 56) u120 120),(R u69 Z658 69)⟩,⟨(R u69 Z1069 69),Z2594,(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨Z1381,Z3328,Z1381,Z1381⟩⟩,⟨⟨(R u69 Z329 69),(R u34 Z1918 34),Z3868,(R u69 Z329 69)⟩,⟨(R Z772 u111 111),(R (R Z2217 u111 111) u123 123),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2747 u119 119) u125 125),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3489,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z2005 u111 111) u119 119),Z3945,(R u1 Z420 1)⟩,⟨(R Z941 u17 17),(R (R Z2300 u47 47) u61 61),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z2959 u123 123) u125 125),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1532,Z3560,Z1532,Z1532⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),Z2070,Z4045,(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R u82 Z1008 82),Z2364,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u18 Z1302 18),(R (R u59 Z3042 59) u60 60),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z1778,Z3682,Z1778,Z1778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z1796 u67 67) u97 97),Z3716,(R u1 Z100 1)⟩,⟨Z625,Z2096,Z4104,Z625⟩,⟨Z1027,(R u48 Z2446 48),Z1027,Z1027⟩,⟨(R u82 Z1323 82),(R u128 (R u124 Z3114 124) 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u69 Z275 69),Z1881,Z3806,(R u69 Z275 69)⟩,⟨(R Z695 u16 16),(R u98 Z2157 98),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u18 Z1094 18),(R (R Z2642 u119 119) u123 123),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1394,Z3447,Z1394,Z1394⟩⟩,⟨⟨(R u69 Z341 69),(R u98 Z1942 98),Z3879,(R u69 Z341 69)⟩,⟨Z805,(R u48 Z2224 48),Z805,Z805⟩,⟨(R (R Z1177 u95 95) u119 119),(R u62 Z2761 62),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3498,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u12 Z513 12),Z2011,(R (R Z3957 u56 56) u120 120),(R u12 Z513 12)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2326 u111 111) u125 125),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R Z1259 u17 17),(R u62 Z2972 62),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3613,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u98 Z1827 98),Z3738,(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨Z637,(R (R Z2115 u73 73) u97 97),Z4118,Z637⟩,⟨(R u69 Z1052 69),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨Z1341,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1341,Z1341⟩⟩,⟨⟨Z300,Z1892,Z3830,Z300⟩,⟨Z721,(R u59 Z2178 59),Z721,Z721⟩,⟨(R u82 Z1109 82),(R u124 Z2681 124),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u32 (R u12 Z1411 12) 32),Z3458,(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩⟩,⟨⟨Z399,Z1955,Z3902,Z399⟩,⟨(R u18 Z891 18),(R u48 (R u12 Z2241 12) 48),(R u18 Z891 18),(R u18 Z891 18)⟩,⟨Z1182,(R (R (R Z2805 u114 114) u120 120) u126 126),Z1182,Z1182⟩,⟨(R u32 Z1501 32),Z3536,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R u12 Z522 12),Z2041,Z3975,(R u12 Z522 12)⟩,⟨(R u18 Z972 18),(R u62 (R u48 Z2332 48) 62),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1274,(R (R Z3016 u114 114) u126 126),Z1274,Z1274⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3618,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u98 Z1837 98),Z3758,(R u69 (R u65 Z227 65) 69)⟩,⟨(R u69 Z652 69),(R u34 Z2131 34),Z4127,(R u69 Z652 69)⟩,⟨(R u69 Z1063 69),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨(R u59 Z1356 59),Z3319,(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩,⟨⟨Z319,(R Z1899 u97 97),Z3854,Z319⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2200,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1120 82),Z2700,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1447,Z3465,Z1447,Z1447⟩⟩,⟨⟨Z403,(R (R Z1982 u47 47) u55 55),Z3913,Z403⟩,⟨(R u82 Z910 82),(R (R Z2297 u47 47) u61 61),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1205 u56 56),Z2947,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z3543,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩⟩,⟨⟨Z557,(R (R Z2062 u112 112) u120 120),Z4039,Z557⟩,⟨(R u82 Z999 82),(R u62 (R u48 Z2343 48) 62),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u18 Z1290 18),(R u63 (R u59 Z3035 59) 63),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3639,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z1852,Z3764,(R u69 (R u65 Z237 65) 69)⟩,⟨(R u69 Z659 69),(R u98 Z2148 98),Z4155,(R u69 Z659 69)⟩,⟨(R Z1071 u81 81),Z2623,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3335,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u69 Z330 69),(R u34 Z1924 34),Z3873,(R u69 Z330 69)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2219 u111 111) u123 123),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2748 u119 119) u125 125),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1478,Z3491,Z1478,Z1478⟩⟩,⟨⟨(R u1 Z423 1),(R Z2006 u111 111),Z3949,(R u1 Z423 1)⟩,⟨Z948,(R (R Z2302 u47 47) u61 61),Z948,Z948⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z2960 u123 123) u125 125),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1534,Z3589,Z1534,Z1534⟩⟩,⟨⟨(R u12 Z575 12),Z2083,(R (R Z4046 u56 56) u120 120),(R u12 Z575 12)⟩,⟨(R u82 Z1009 82),(R (R Z2376 u112 112) u126 126),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1303 18),(R u128 (R u124 Z3108 124) 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1780,Z3684,Z1780,Z1780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1799,Z3724,(R u1 Z102 1)⟩,⟨Z628,Z2102,Z4109,Z628⟩,⟨Z1038,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z1038,Z1038⟩,⟨(R u82 Z1325 82),(R u128 (R u124 Z3115 124) 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u69 Z276 69),(R u69 Z1882 69),Z3813,(R u69 Z276 69)⟩,⟨Z707,(R u98 Z2160 98),Z707,Z707⟩,⟨(R u18 Z1095 18),(R Z2644 u123 123),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u32 Z1395 32),Z3451,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u69 Z342 69),(R u98 Z1943 98),Z3881,(R u69 Z342 69)⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),(R u48 Z2228 48),(R (R (R Z826 u76 76) u96 96) u112 112),(R (R (R Z826 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u62 Z2762 62),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3500,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u12 Z517 12),(R u48 Z2013 48),Z3964,(R u12 Z517 12)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2328 u111 111) u125 125),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1262,(R (R Z2989 u50 50) u60 60),Z1262,Z1262⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z3614,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u98 Z1828 98),Z3739,(R u69 (R u65 Z221 65) 69)⟩,⟨(R Z643 u5 5),(R (R Z2116 u73 73) u97 97),Z4119,(R Z643 u5 5)⟩,⟨Z1053,Z2488,Z1053,Z1053⟩,⟨(R u59 Z1345 59),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩,⟨⟨Z308,(R u69 Z1893 69),Z3848,Z308⟩,⟨Z722,(R u59 Z2180 59),Z722,Z722⟩,⟨(R u82 Z1113 82),(R u124 Z2682 124),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u124 Z1424 124),Z3460,(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨Z400,Z1958,Z3906,Z400⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u124 Z2252 124),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1184 32),Z2912,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u32 Z1503 32),Z3538,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨Z525,Z2044,(R (R Z3977 u56 56) u120 120),Z525⟩,⟨(R u18 Z981 18),(R u48 Z2333 48),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 (R u59 Z3029 59) 63),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u98 Z1735 98),Z3619,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u98 Z1838 98),Z3759,(R u69 (R u65 Z231 65) 69)⟩,⟨(R u69 Z653 69),(R u34 Z2132 34),(R (R Z4129 u56 56) u120 120),(R u69 Z653 69)⟩,⟨Z1064,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1064,Z1064⟩,⟨Z1370,Z3325,Z1370,Z1370⟩⟩,⟨⟨Z320,Z1905,Z3855,Z320⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2205,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1129,Z2710,Z1129,Z1129⟩,⟨(R (R Z1469 u31 31) u61 61),Z3467,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z405,(R (R Z1983 u47 47) u55 55),(R (R Z3914 u56 56) u120 120),Z405⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2298 u47 47),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1211,Z2948,Z1211,Z1211⟩,⟨(R u62 (R u32 Z1515 32) 62),Z3546,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R (R Z2063 u112 112) u120 120),Z4040,(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨(R u82 Z1000 82),(R u62 (R u48 Z2345 48) 62),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u18 Z1297 18),(R u63 (R u59 Z3036 59) 63),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1746,Z3641,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z1854,Z3773,(R u69 (R u65 Z238 65) 69)⟩,⟨Z660,(R u98 Z2151 98),(R (R Z4158 u56 56) u120 120),Z660⟩,⟨(R u18 Z1081 18),Z2624,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3337,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z334,(R u98 Z1932 98),Z3874,Z334⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2221 u111 111) u123 123),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2750 u119 119) u125 125),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1479,Z3493,Z1479,Z1479⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z2008 u111 111) u119 119),Z3950,(R u12 Z460 12)⟩,⟨Z950,(R (R Z2323 u111 111) u125 125),Z950,Z950⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z2961 u123 123) u125 125),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z1548 u96 96) u126 126),Z3591,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩⟩,⟨⟨Z618,(R Z2088 u33 33),Z4055,Z618⟩,⟨(R u82 Z1012 82),(R (R Z2378 u112 112) u126 126),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),(R u128 (R u124 Z3109 124) 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1789,Z3686,Z1789,Z1789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R u34 Z1810 34),Z3733,(R u1 Z103 1)⟩,⟨Z631,(R (R Z2112 u73 73) u97 97),(R (R Z4110 u56 56) u120 120),Z631⟩,⟨(R (R Z1044 u5 5) u17 17),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),(R (R Z1044 u5 5) u17 17),(R (R Z1044 u5 5) u17 17)⟩,⟨(R u82 Z1328 82),(R u124 Z3117 124),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u69 Z282 69),(R u69 Z1887 69),Z3816,(R u69 Z282 69)⟩,⟨Z713,Z2170,Z713,Z713⟩,⟨(R u82 Z1103 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u32 (R u12 Z1400 12) 32),Z3452,(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩⟩,⟨⟨Z346,(R u98 Z1948 98),Z3896,Z346⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),(R u48 (R u12 Z2230 12) 48),(R (R (R Z828 u76 76) u96 96) u112 112),(R (R (R Z828 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2776 u50 50) u56 56),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3505,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u12 Z518 12),(R u48 Z2016 48),Z3969,(R u12 Z518 12)⟩,⟨(R (R Z967 u67 67) u81 81),Z2329,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1265,(R u124 Z2994 124),Z1265,Z1265⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z3615,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u98 Z1829 98),Z3741,(R u69 (R u65 Z225 65) 69)⟩,⟨(R u69 Z646 69),(R u34 Z2119 34),(R (R Z4120 u56 56) u120 120),(R u69 Z646 69)⟩,⟨(R u69 Z1057 69),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨(R u59 Z1350 59),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩,⟨⟨Z309,(R u69 Z1894 69),Z3849,Z309⟩,⟨Z723,(R u59 Z2186 59),Z723,Z723⟩,⟨(R u82 Z1115 82),(R u124 Z2693 124),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u124 Z1429 124),Z3462,(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨Z401,Z1962,Z3908,Z401⟩,⟨(R u82 Z906 82),(R u124 Z2257 124),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u32 Z1187 32),Z2922,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z3540,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩⟩,⟨⟨Z530,(R (R Z2058 u112 112) u120 120),(R (R Z4030 u56 56) u120 120),Z530⟩,⟨(R u82 Z997 82),(R u62 Z2339 62),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 (R u59 Z3030 59) 63),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u98 Z1736 98),Z3620,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u98 Z1839 98),Z3762,(R u69 (R u65 Z232 65) 69)⟩,⟨Z654,(R u34 Z2137 34),Z4153,Z654⟩,⟨(R u69 Z1065 69),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨Z1375,Z3327,Z1375,Z1375⟩⟩,⟨⟨(R u69 Z328 69),(R u34 Z1917 34),Z3866,(R u69 Z328 69)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2211,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2726 u55 55) u61 61),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3488,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1984 u47 47) u55 55),Z3940,(R u1 Z417 1)⟩,⟨Z917,(R (R Z2299 u47 47) u61 61),Z917,Z917⟩,⟨Z1214,Z2958,Z1214,Z1214⟩,⟨(R u62 (R u32 Z1516 32) 62),Z3553,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),Z2064,Z4044,(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨(R u82 Z1007 82),Z2362,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u18 Z1299 18),(R u63 (R u59 Z3037 59) 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1777,Z3680,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z1866,Z3774,(R u69 (R u65 Z239 65) 69)⟩,⟨(R u69 Z664 69),(R u98 Z2152 98),(R (R Z4162 u56 56) u120 120),(R u69 Z664 69)⟩,⟨(R u18 Z1088 18),Z2636,(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3339,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z335,(R u98 Z1936 98),Z3875,Z335⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2222 u111 111) u123 123),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1156,(R (R Z2752 u119 119) u125 125),Z1156,Z1156⟩,⟨Z1490,Z3495,Z1490,Z1490⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R (R Z2009 u111 111) u119 119),Z3951,(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨Z952,(R Z2324 u111 111),Z952,Z952⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2964 u123 123) u125 125),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z1552 u96 96) u126 126),Z3595,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩⟩,⟨⟨Z621,Z2091,Z4059,Z621⟩,⟨Z1021,(R (R Z2379 u112 112) u126 126),Z1021,Z1021⟩,⟨(R u82 Z1319 82),(R u128 (R u124 Z3110 124) 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z1794 u67 67) u97 97),Z3688,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
