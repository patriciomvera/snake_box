import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 4094074909) (lf 974959) (lf 17314234378)) (node (lf 14429905047) (lf 1695823) (lf 1294366) (lf 14429905047)) (node (lf 11745435815) (lf 119311374647448) (lf 11745435815) (lf 11745435815)) (node (lf 63225878470707) (lf 129207851638955) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 110512261177481) (lf 34088618950688) (lf 3178821) (lf 110512261177481)) (node (lf 119857371906203) (lf 114912858316945) (lf 1490998) (lf 119857371906203)) (node (lf 12416524455) (lf 6241869901) (lf 12416524455) (lf 12416524455)) (node (lf 16443187381) (lf 67627817787475) (lf 16443187381) (lf 16443187381))) (node (node (lf 11745353871) (lf 15503909063) (lf 100065222246416) (lf 11745353871)) (node (lf 87971601793166) (lf 14564368595) (lf 1753174) (lf 87971601793166)) (node (lf 4094042157) (lf 6376087631) (lf 4094042157) (lf 4094042157)) (node (lf 1515577) (lf 16443662549) (lf 1515577) (lf 1515577))) (node (node (lf 116560313385109) (lf 129206509478091) (lf 1245208) (lf 116560313385109)) (node (lf 88521357631641) (lf 118761685926086) (lf 88521357631641) (lf 88521357631641)) (node (lf 96768768688270) (lf 61029942616135) (lf 96768768688270) (lf 96768768688270)) (node (lf 67624059232299) (lf 64878166081592) (lf 67624059232299) (lf 67624059232299)))) (node (node (node (lf 1630345) (lf 12685107357) (lf 909375) (lf 1630345)) (node (lf 119309428072601) (lf 4058707078566841499662) (lf 113261375242286) (lf 119309428072601)) (node (lf 15503532199) (lf 4501428942933745877066) (lf 15503532199) (lf 15503532199)) (node (lf 133603213631667) (lf 129207784521898) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 112161730035853) (lf 1745101) (lf 3318163) (lf 112161730035853)) (node (lf 121506840682651) (lf 1728595) (lf 119859250413626) (lf 121506840682651)) (node (lf 15637881001) (lf 14832853205) (lf 15637881001) (lf 15637881001)) (node (lf 4353710855362368126998) (lf 4501537041969656250418) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 114909770817679) (lf 7047159881) (lf 126453501706256) (lf 114909770817679)) (node (lf 2214846493) (lf 14832836821) (lf 1785946) (lf 2214846493)) (node (lf 12685025453) (lf 6375989279) (lf 12685025453) (lf 12685025453)) (node (lf 466999) (lf 974951) (lf 466999) (lf 466999))) (node (node (lf 47830836387863) (lf 128656686547147) (lf 117658213859356) (lf 47830836387863)) (node (lf 88521290514584) (lf 118211594469526) (lf 88521290514584) (lf 88521290514584)) (node (lf 3288719405) (lf 127558852591782) (lf 3288719405) (lf 3288719405)) (node (lf 103916399648939) (lf 8255266907) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 1368215) (lf 516143) (lf 3187075) (lf 1368215)) (node (lf 1269787) (lf 936862535504150670) (lf 1425454) (lf 1269787)) (node (lf 15503646887) (lf 121510733439131) (lf 15503646887) (lf 15503646887)) (node (lf 4094074931) (lf 7449960551) (lf 4094074931) (lf 4094074931))) (node (node (lf 43433863536651) (lf 118211393167559) (lf 3309941) (lf 43433863536651)) (node (lf 8117414155484147122316) (lf 133605361361107) (lf 119860592590926) (lf 8117414155484147122316)) (node (lf 58827831894059) (lf 14832803997) (lf 58827831894059) (lf 58827831894059)) (node (lf 101717107957911) (lf 133605898215603) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 7674566190327676371080) (lf 14564335817) (lf 86871619387416) (lf 7674566190327676371080)) (node (lf 2214846481) (lf 4353854988144777773126) (lf 1917034) (lf 2214846481)) (node (lf 8707709976289488486540) (lf 1859683) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101717107974297) (lf 7986896983) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 100615985504407) (lf 6241787981) (lf 95668115193886) (lf 100615985504407)) (node (lf 1417385) (lf 5973401673) (lf 1417385) (lf 1417385)) (node (lf 97318524526737) (lf 15638249672) (lf 97318524526737) (lf 97318524526737)) (node (lf 103366643826858) (lf 2007261) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 10268844169) (lf 4228243487) (lf 3227941) (lf 10268844169)) (node (lf 120407194837147) (lf 1712209) (lf 117659958689846) (lf 120407194837147)) (node (lf 3288670217) (lf 120960977551514) (lf 3288670217) (lf 3288670217)) (node (lf 12685058227) (lf 7449927727) (lf 12685058227) (lf 12685058227))) (node (node (lf 13892722831) (lf 15503794375) (lf 83572547584016) (lf 13892722831)) (node (lf 88521357615247) (lf 133055538430163) (lf 133054732320846) (lf 88521357615247)) (node (lf 129205167055019) (lf 778327) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352135830) (lf 133605831098546) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 7674638256168252833928) (lf 15638012041) (lf 117657945423896) (lf 7674638256168252833928)) (node (lf 270365) (lf 119311441748167) (lf 270365) (lf 270365)) (node (lf 4058562945784431820814) (lf 15705358563) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 101717040758936) (lf 7986667575) (lf 101717040758936) (lf 101717040758936))) (node (node (lf 118209782161559) (lf 13758980237) (lf 117658348077086) (lf 118209782161559)) (node (lf 1368103) (lf 729113) (lf 1368103) (lf 1368103)) (node (lf 97318457376912) (lf 4501501008774590709802) (lf 97318457376912) (lf 97318457376912)) (node (lf 1548349) (lf 1007735) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1171593) (lf 4094009373) (lf 974943) (lf 1171593)) (node (lf 3246879176145877778452) (lf 61028331806795) (lf 133051511095326) (lf 3246879176145877778452)) (node (lf 127005338443943) (lf 119311374549144) (lf 127005338443943) (lf 127005338443943)) (node (lf 102816619602099) (lf 129758144512202) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 95118293082253) (lf 178126521466952) (lf 3195205) (lf 95118293082253)) (node (lf 119859250954395) (lf 114912858284177) (lf 133053121708086) (lf 119859250954395)) (node (lf 15637749927) (lf 6241869853) (lf 15637749927) (lf 15637749927)) (node (lf 16443154581) (lf 67627817787443) (lf 16443154581) (lf 16443154581))) (node (node (lf 13892837519) (lf 5436416071) (lf 102264245534736) (lf 13892837519)) (node (lf 87971601760398) (lf 14832804051) (lf 133055269191766) (lf 87971601760398)) (node (lf 11879686315) (lf 6376087583) (lf 11879686315) (lf 11879686315)) (node (lf 3825655861) (lf 16443662517) (lf 3825655861) (lf 3825655861))) (node (node (lf 116560313417877) (lf 129207314784459) (lf 86871887822876) (lf 116560313417877)) (node (lf 88521357631633) (lf 118761685926038) (lf 88521357631633) (lf 88521357631633)) (node (lf 96768768655502) (lf 4353927053985891008550) (lf 96768768655502) (lf 96768768655502)) (node (lf 4501284810151336230938) (lf 8255332459) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 1237135) (lf 12684992669) (lf 778303) (lf 1237135)) (node (lf 6789122479188201341064) (lf 4058707078566841466894) (lf 117659421818926) (lf 6789122479188201341064)) (node (lf 12282355879) (lf 4501428942933745877018) (lf 12282355879) (lf 12282355879)) (node (lf 102266796671155) (lf 15906726093) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 1171471) (lf 14228750536) (lf 3162467) (lf 1171471)) (node (lf 121506572230797) (lf 63228026216531) (lf 128655343566906) (lf 121506572230797)) (node (lf 15637749897) (lf 14832853197) (lf 15637749897) (lf 15637749897)) (node (lf 4353710855362368028694) (lf 134706483716307) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 114910844559501) (lf 14027399367) (lf 128652524994576) (lf 114910844559501)) (node (lf 2214846489) (lf 16443449557) (lf 128658296356966) (lf 2214846489)) (node (lf 11879686285) (lf 51683221241888) (lf 11879686285) (lf 11879686285)) (node (lf 3825655833) (lf 974935) (lf 3825655833) (lf 3825655833))) (node (node (lf 47832447000599) (lf 128657491853515) (lf 119857237147676) (lf 47832447000599)) (node (lf 88521290514576) (lf 1777753) (lf 88521290514576) (lf 88521290514576)) (node (lf 3288719401) (lf 127008761233574) (lf 3288719401) (lf 3288719401)) (node (lf 103916399648923) (lf 8255266875) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 1630359) (lf 516127) (lf 3350935) (lf 1630359)) (node (lf 50031738724379) (lf 114363102478478) (lf 133052584837166) (lf 50031738724379)) (node (lf 1035927981531660455) (lf 120410684874907) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7852171315) (lf 7449960527) (lf 7852171315) (lf 7852171315))) (node (node (lf 43433863667727) (lf 13893181639) (lf 3252619) (lf 43433863667727)) (node (lf 8117414157133615890572) (lf 133605361377491) (lf 126457662455886) (lf 8117414157133615890572)) (node (lf 102816082665643) (lf 14832738461) (lf 102816082665643) (lf 102816082665643)) (node (lf 101717107859607) (lf 134156727894226) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 7674638247921714299016) (lf 15638077641) (lf 100065759117336) (lf 7674638247921714299016)) (node (lf 270367) (lf 4353854988144777773078) (lf 1982578) (lf 270367)) (node (lf 1433647) (lf 63229100089443) (lf 1433647) (lf 1433647)) (node (lf 101717107875993) (lf 7986896951) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 118208171548823) (lf 14027432139) (lf 100066161770526) (lf 118208171548823)) (node (lf 1482921) (lf 5973401625) (lf 1482921) (lf 1482921)) (node (lf 97318524493969) (lf 15638249640) (lf 97318524493969) (lf 97318524493969)) (node (lf 103366643826842) (lf 2007229) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 11342651529) (lf 4094107697) (lf 3309861) (lf 11342651529)) (node (lf 120409073885339) (lf 5436465229) (lf 119858981978166) (lf 120409073885339)) (node (lf 7046832169) (lf 120410617757850) (lf 7046832169) (lf 7046832169)) (node (lf 16443154611) (lf 7449731119) (lf 16443154611) (lf 16443154611))) (node (node (lf 96217938927759) (lf 127008023109831) (lf 85771570872336) (lf 96217938927759)) (node (lf 87421577519247) (lf 133055538446547) (lf 119861129461846) (lf 87421577519247)) (node (lf 102266259734699) (lf 778319) (lf 102266259734699) (lf 102266259734699)) (node (lf 828762948696850582) (lf 2007157) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 5570224147) (lf 8560262142083443769480) (lf 119856968712216) (lf 5570224147)) (node (lf 2214797329) (lf 119311441748119) (lf 2214797329) (lf 2214797329)) (node (lf 4058562945234340462606) (lf 16242229475) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 101716906541208) (lf 64878971519064) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 12282224791) (lf 14832771277) (lf 119857371365406) (lf 12282224791)) (node (lf 56628540203047) (lf 119311441764505) (lf 56628540203047) (lf 56628540203047)) (node (lf 97318323159184) (lf 130307900334283) (lf 97318323159184) (lf 97318323159184)) (node (lf 4094124085) (lf 1007727) (lf 4094124085) (lf 4094124085))))) (node (node (node (node (lf 1237129) (lf 12685107381) (lf 974911) (lf 1237129)) (node (lf 3246879176145877778440) (lf 61028331806791) (lf 100067235512366) (lf 3246879176145877778440)) (node (lf 12282306727) (lf 119311240331416) (lf 12282306727) (lf 12282306727)) (node (lf 133602945179827) (lf 129758144512170) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 112710479126669) (lf 1679561) (lf 3293509) (lf 112710479126669)) (node (lf 119859250970779) (lf 114912791199944) (lf 113262180548666) (lf 119859250970779)) (node (lf 12416589993) (lf 6241820701) (lf 12416589993) (lf 12416589993)) (node (lf 1499191) (lf 67627683307571) (lf 1499191) (lf 1499191))) (node (node (lf 13892968591) (lf 7047094345) (lf 113259361976336) (lf 13892968591)) (node (lf 87421510402190) (lf 16443416787) (lf 126458467762266) (lf 87421510402190)) (node (lf 12684992683) (lf 6376054863) (lf 12684992683) (lf 12684992683)) (node (lf 3825655849) (lf 134706416484532) (lf 3825655849) (lf 3825655849))) (node (node (lf 1237015) (lf 129207314800843) (lf 95667980976156) (lf 1237015)) (node (lf 88521357598865) (lf 972895731106496662) (lf 88521357598865) (lf 88521357598865)) (node (lf 96218677297294) (lf 127558852821190) (lf 96218677297294) (lf 96218677297294)) (node (lf 4501284810151336165402) (lf 8255332443) (lf 4501284810151336165402) (lf 4501284810151336165402)))) (node (node (node (lf 1368207) (lf 516155) (lf 549504033107984446) (lf 1368207)) (node (lf 7969714099905612644488) (lf 4058707078016750108686) (lf 119858445107246) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 4501428942933745811482) (lf 127005875364007) (lf 127005875364007)) (node (lf 133053122248883) (lf 15906726061) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 25840603766799) (lf 1630279) (lf 3211625) (lf 25840603766799)) (node (lf 121506572181645) (lf 120410953392339) (lf 1523770) (lf 121506572181645)) (node (lf 8560118009301034123400) (lf 121510733389981) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 4353710854812276670486) (lf 134706483716275) (lf 4353710854812276670486) (lf 4353710854812276670486))) (node (node (lf 114910844690577) (lf 14564270279) (lf 1179664) (lf 114910844690577)) (node (lf 2214846489) (lf 16443482325) (lf 1884262) (lf 2214846489)) (node (lf 15906250925) (lf 51683221176352) (lf 15906250925) (lf 15906250925)) (node (lf 466997) (lf 974903) (lf 466997) (lf 466997))) (node (node (lf 47832447049751) (lf 1679437) (lf 128653330300956) (lf 47832447049751)) (node (lf 88521156264080) (lf 729175) (lf 88521156264080) (lf 88521156264080)) (node (lf 3288719377) (lf 1908841) (lf 3288719377) (lf 3288719377)) (node (lf 103916399583387) (lf 8255135803) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 1630375) (lf 4228309039) (lf 3178789) (lf 1630375)) (node (lf 50031738740763) (lf 114363102445710) (lf 102266795671606) (lf 50031738740763)) (node (lf 1384489) (lf 120960977617098) (lf 1384489) (lf 1384489)) (node (lf 4094074901) (lf 7449960495) (lf 4094074901) (lf 4094074901))) (node (node (lf 10671497359) (lf 127008023060679) (lf 3187075) (lf 10671497359)) (node (lf 1302559) (lf 119861130461395) (lf 128656685744206) (lf 1302559)) (node (lf 129204361732267) (lf 995415378645057692) (lf 129204361732267) (lf 129204361732267)) (node (lf 828762948696850582) (lf 134156727894194) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 7674638256168252850316) (lf 15638143177) (lf 102264782405656) (lf 7674638256168252850316)) (node (lf 2214830105) (lf 4353854988144777674774) (lf 2214830105) (lf 2214830105)) (node (lf 61026184060967) (lf 194621209395299) (lf 61026184060967) (lf 61026184060967)) (node (lf 101717040857256) (lf 7986798679) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 12282175639) (lf 14832738507) (lf 102265185058846) (lf 12282175639)) (node (lf 1482925) (lf 729173) (lf 1482925) (lf 1482925)) (node (lf 97318457409704) (lf 15638003880) (lf 97318457409704) (lf 97318457409704)) (node (lf 103366643761306) (lf 1941725) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 92919001391241) (lf 34088887451680) (lf 3326245) (lf 92919001391241)) (node (lf 120409073901723) (lf 5436465225) (lf 126456051843126) (lf 120409073901723)) (node (lf 7046897705) (lf 1810525) (lf 7046897705) (lf 7046897705)) (node (lf 12685090997) (lf 13503516619794991923246) (lf 12685090997) (lf 12685090997))) (node (node (lf 113810124972175) (lf 14430101703) (lf 86871082516496) (lf 113810124972175)) (node (lf 720663361889681550) (lf 6241820755) (lf 126458199326806) (lf 720663361889681550)) (node (lf 128654538801323) (lf 778271) (lf 128654538801323) (lf 128654538801323)) (node (lf 101167352037526) (lf 7852679221) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 99516339658901) (lf 1663051) (lf 126454038577176) (lf 99516339658901)) (node (lf 270361) (lf 119311441649815) (lf 270361) (lf 270361)) (node (lf 97318524510375) (lf 16242262243) (lf 97318524510375) (lf 97318524510375)) (node (lf 1531963) (lf 64878971519032) (lf 1531963) (lf 1531963))) (node (node (lf 14429708439) (lf 15906611405) (lf 126454441230366) (lf 14429708439)) (node (lf 1324114369164148775) (lf 119311441666201) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1466419) (lf 130307900334251) (lf 1466419) (lf 1466419)) (node (lf 4094124077) (lf 1007711) (lf 4094124077) (lf 4094124077))))) (node (node (node (node (lf 1368201) (lf 12685107373) (lf 909407) (lf 1368201)) (node (lf 119309428007061) (lf 4058707078566841499718) (lf 102266258800686) (lf 119309428007061)) (node (lf 127005875314855) (lf 67626206978131) (lf 127005875314855) (lf 127005875314855)) (node (lf 133603213615283) (lf 129758144315562) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 112161729937549) (lf 1745097) (lf 3342661) (lf 112161729937549)) (node (lf 51131384569877) (lf 114912656949392) (lf 117660227125306) (lf 51131384569877)) (node (lf 15637815465) (lf 6241755165) (lf 15637815465) (lf 15637815465)) (node (lf 4353710855362368127014) (lf 63228563054643) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 113811198828687) (lf 5436416009) (lf 119856431841296) (lf 113811198828687)) (node (lf 1318945) (lf 14295916693) (lf 128657491050586) (lf 1318945)) (node (lf 15906218155) (lf 6376054815) (lf 15906218155) (lf 15906218155)) (node (lf 3825655833) (lf 974963) (lf 3825655833) (lf 3825655833))) (node (node (lf 30238650343447) (lf 119860593524939) (lf 113260167282716) (lf 30238650343447)) (node (lf 88521223381137) (lf 118761685827734) (lf 88521223381137) (lf 88521223381137)) (node (lf 1450033) (lf 127558852821158) (lf 1450033) (lf 1450033)) (node (lf 4501284809600976371738) (lf 8255332411) (lf 4501284809600976371738) (lf 4501284809600976371738)))) (node (node (node (lf 1630351) (lf 516151) (lf 3162371) (lf 1630351)) (node (lf 7969822190145161576584) (lf 114363102478534) (lf 128654538260526) (lf 7969822190145161576584)) (node (lf 15503581351) (lf 4501428942383386017818) (lf 15503581351) (lf 15503581351)) (node (lf 133053390684339) (lf 130307833036972) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 43433863553039) (lf 56630687948871) (lf 3244399) (lf 43433863553039)) (node (lf 8117414157133615939732) (lf 133605092925651) (lf 117661569302606) (lf 8117414157133615939732)) (node (lf 1400875) (lf 14832853149) (lf 1400875) (lf 1400875)) (node (lf 101717107957927) (lf 134706483585203) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 6493974569610265067656) (lf 15638012103) (lf 85772107743256) (lf 6493974569610265067656)) (node (lf 2214846481) (lf 1761367) (lf 133056342933606) (lf 2214846481)) (node (lf 15906218125) (lf 51682952740896) (lf 15906218125) (lf 15906218125)) (node (lf 466969) (lf 7986896999) (lf 466969) (lf 466969))) (node (node (lf 10671562903) (lf 6241755211) (lf 1277980) (lf 10671562903)) (node (lf 160532187676712) (lf 5973401625) (lf 160532187676712) (lf 160532187676712)) (node (lf 3288670225) (lf 1621353597059530792) (lf 3288670225) (lf 3288670225)) (node (lf 102816351084699) (lf 2007277) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 891803995751956616) (lf 4228309023) (lf 3195173) (lf 891803995751956616)) (node (lf 102815008792731) (lf 113813011087502) (lf 113261912113206) (lf 102815008792731)) (node (lf 3288670247) (lf 120960977617050) (lf 3288670247) (lf 3288670247)) (node (lf 12416622771) (lf 7449927759) (lf 12416622771) (lf 12416622771))) (node (node (lf 11745239183) (lf 14430052551) (lf 3219847) (lf 11745239183)) (node (lf 88521357615255) (lf 133055269994707) (lf 1687630) (lf 88521357615255)) (node (lf 129205167038635) (lf 778331) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352135846) (lf 134156727763122) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 7674638256168252850312) (lf 14564270217) (lf 113259898847256) (lf 7674638256168252850312)) (node (lf 2214830105) (lf 4353854987594686316566) (lf 2214830105) (lf 2214830105)) (node (lf 4058562945784431853582) (lf 133606435250403) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 101717040857240) (lf 7986798647) (lf 101717040857240) (lf 101717040857240))) (node (node (lf 14429659287) (lf 15906480331) (lf 113260301500446) (lf 14429659287)) (node (lf 12081004712) (lf 729161) (lf 12081004712) (lf 12081004712)) (node (lf 97318457409680) (lf 1925227) (lf 97318457409680) (lf 97318457409680)) (node (lf 102816283967642) (lf 134156258083004) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 110511187435657) (lf 34088887386144) (lf 3211559) (lf 110511187435657)) (node (lf 102265185861787) (lf 5436465169) (lf 128655075131446) (lf 102265185861787)) (node (lf 11879653543) (lf 6241869909) (lf 11879653543) (lf 11879653543)) (node (lf 12416622741) (lf 1990771) (lf 12416622741) (lf 12416622741))) (node (node (lf 113811198713999) (lf 15503843527) (lf 95667175669776) (lf 113811198713999)) (node (lf 87971601793174) (lf 7852499029) (lf 128657222615126) (lf 87971601793174)) (node (lf 128655344107691) (lf 6376087639) (lf 128655344107691) (lf 128655344107691)) (node (lf 100617260679318) (lf 1675403390463148084) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 117108525703317) (lf 58829979639883) (lf 128653061865496) (lf 117108525703317)) (node (lf 270353) (lf 118211661586583) (lf 270353) (lf 270353)) (node (lf 96768768688294) (lf 1892455) (lf 96768768688294) (lf 96768768688294)) (node (lf 67624059232307) (lf 64878971387960) (lf 67624059232307) (lf 67624059232307))) (node (node (lf 118209782210711) (lf 14832738445) (lf 128653464518686) (lf 118209782210711)) (node (lf 100617059377319) (lf 119311374647496) (lf 100617059377319) (lf 100617059377319)) (node (lf 63225610018867) (lf 130307900137643) (lf 63225610018867) (lf 63225610018867)) (node (lf 4094124061) (lf 1007679) (lf 4094124061) (lf 4094124061))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8aa26ac2b305c1 0xa5413084d784a2 0x92c14944d9852e 0x1dc17344db852e) (w 0x984115823109bb 0x13341cc849089bf 0x138e016815689c3 0x1182272c0fb06c5)) (q (w 0xe0c26f84e785f2 0xbac11e82e10756 0xc12274c3c107de 0xeac17084eb84a2) (w 0xf041f78383051e 0x13be1ab836489db 0xa54278c00b05cd 0x13d6129825509e7))) (q (q (w 0x8aa27bc07705d1 0x98426f84f985fa 0xfbc27b83ab0706 0x83c24244df8782) (w 0x7241ef44f78422 0x133425083c909f7 0xb6c00681bf09fb 0xd3a27fc3bb09b2)) (q (w 0x140e0698501867a 0x13fc173808109f9 0xd9427483bb075e 0xf04130822b09ea) (w 0x136226fc4df09da 0x136617082e90016 0x103226fc3c109be 0xeac26c44e987da)))) (q (q (q (w 0xeae11e83c109be 0x136610781c9034d 0xdd21d5c3ab0981 0x9cc26b44df8246) (w 0x1342276c29509af 0xa8c11543ab8756 0xa4a27ac2a10547 0x13ec25044fd801e)) (q (w 0xeb40df83cb05da 0x4c11582610706 0xf041dd8233002a 0x98415143ef87de) (w 0xa8e01c8297052a 0x42c27dc13902c9 0x7240de84a089ff 0x2c00683df0382))) (q (q (w 0x42c0de4505852a 0x141414c834e8a0f 0xbb419c83cb0776 0xa8c22683ef01be) (w 0xf0426883ab07de 0x1324191846e8547 0xfbe0ff846e8757 0x6e2282c2ed07bd)) (q (w 0x3e40df450980ca 0xfac254450b86c6 0x83c24a44a987d2 0xf2c25e450d841a) (w 0xe44266450f8792 0xcdc19c84ba8a23 0xf2c1e684988a27 0x13b627682968a2b))))) (q (q (q (q (w 0x145e1e483cd0939 0x41c1b48129036d 0xcdc19e847a8a33 0x147609881568a37) (w 0x147e108820d090d 0x116419180e108d1 0xd3417682f90976 0xda2290c0c7069e)) (q (w 0x1fc0624523821e 0x92c12882e68a4b 0x135e16084d68a4f 0x302294c10d06cd) (w 0x74c045452b808e 0x14be106821e8a5b 0x10741118413084d 0x107611d828e8827))) (q (q (w 0x125a213c2fb09f1 0x4340df44f9879a 0x14ce195822a8a63 0x88a29ac04702c1) (w 0x27406244218842 0x14e619c84a68a6f 0x31229dc139070d 0xfb4263453d808e)) (q (w 0xda2254c4a90956 0x4340b244ab821a 0x84c1088470898f 0x14fe109822088e3) (w 0x13422a0c21902b1 0xf3c26145438722 0x9cc153454587aa 0x151e14a829704a2)))) (q (q (q (w 0x13442a4c3950921 0x1536176848a8a97 0x153e1138229054d 0xa522a8c06b0355) (w 0x3cc0eb4553847e 0x6040f141d783b2 0x78e07080be83b3 0x3d40ea455580e6)) (q (w 0x8f414b455781e2 0x156e14c82948ab3 0x15760cb819d03e5 0x6208840f0001) (w 0x4fa207c0130529 0x59c11044118286 0x12e619d84b88abf 0x12c22b0c33b092d))) (q (q (w 0x79a2b1c3370676 0x159620583fd0302 0x30a2b3c1c708b1 0x99414b45698086) (w 0x15b619c84ae8ad7 0x15be19d851304ca 0x8722b8c1c90441 0x4e40b0457383fe)) (q (w 0x15de0c081a68aeb 0x14ca2bcc12f0ac9 0x14ce18a83298652 0xf122b6c33b0ad9) (w 0x5240b0457b8596 0x47c0b0457d828a 0x102c20381568aff 0xf601e80ec880f)))))) (q (q (q (q (q (w 0xf7a2c0c0430ac5 0x99418d45838776 0x161e0b6844c8b0b 0xeec1ee45898922) (w 0x163602182968b17 0x163e02180110189 0xa5a2c8c2b30635 0x5417445938476)) (q (w 0xb2411545958022 0x166602382928b2f 0xb8a2cdc01505cd 0x3d40bd459d849a) (w 0x135e26b82e68b3f 0x76a2d0c23d05d1 0x9d418b45a381e2 0x5e407881768b4b))) (q (q (w 0x5e6023829682ef 0x6fa2d3c583076d 0x6240fb45a98312 0x104e20980ee8b57) (w 0x12d2010c0210455 0xacc17145ad8676 0xcac13183188b5f 0x16ce21384dc8b63)) (q (w 0xa3a2dac1ff0a5d 0x167417445b784ca 0x134c15984c88b3b 0x14a2dcc3e707da) (w 0xb4a13fc27b04fe 0xc6a2ddc3fd07f2 0x6241dc45a58b4a 0x16fe1e3840c8b7b)))) (q (q (q (w 0x1706129824b06d1 0x170e0cd83af0789 0x7da2e2c09d03e5 0x171e04e831b0702) (w 0xde22e4c0950619 0xa7c1a7437984be 0x1a417782d48b97 0x173e11d82e88b9b)) (q (w 0xa3a2bfc57f02c9 0xe6c20644fd89fa 0x174e1c583828ba3 0x6241da45d584c2) (w 0x176603d80c48baf 0xb522edc0990181 0x1b416a45dd80d6 0x1786191834a8bbf))) (q (q (w 0x6f22f1c29d069d 0xd9a2f2c10503a6 0xb8a2f3c365002a 0x6f22f4c2e10026) (w 0x17b600a85eb8026 0x6de0db80110371 0xc2a2f7c06905a9 0xce416845f1812a)) (q (w 0x109421484308be7 0x6f21dfc223077e 0x15341a54431824a 0x17de00981be8beb) (w 0xdaa2fcc23f06d5 0x79a26fc36509be 0x1e418245fb812a 0x88a2fec2e105d2))))) (q (q (q (q (w 0x98c18a4425884a 0x35606a821c8bff 0x30a300c2630a65 0xfb42e44603806a) (w 0xfb4049830c8b93 0x2fc00580c08c0b 0x30a304c0970c0f 0x15a2305c04300f6)) (q (w 0x183e070860d80de 0x147a308c2670705 0x17a2309c471013a 0xe0414b46158592) (w 0x186611d82e08c2f 0xa2a30dc1cf0439 0x71c110461d845a 0x146e2c0851a8c3f))) (q (q (w 0x14822c0c0750bc9 0x85c0d445218a26 0xb5619c82d48bcb 0x1732310c3490b95) (w 0xcdc18545cd867a 0x177e1ec85de8c47 0x3ba2eec2ef0bb9 0x105c0774415882a)) (q (w 0x106620c80ee882f 0x88a077c41b01dd 0x10bc1ce42238846 0x106e21a842a873b) (w 0x88a20bc437082d 0x10cc20c4223886e 0x108e21484248833 0x1362212c2c50b85)))) (q (q (q (w 0xd0c2e44429879a 0x10ae06886208687 0x1772217c3470bbd 0xfa4206443387b2) (w 0xc2612f8308886b 0x7dc0f981450279 0xed416283b8886f 0x170e03685e489b3)) (q (w 0x7ca21ac3930869 0x4440de45c9812e 0x177e09483748bbb 0x1032310c3cd0819) (w 0xba2312c0690b76 0x24c18546278482 0x16fe1f285be8c53 0x18ae20b842d06dd))) (q (q (w 0xc52316c07d0185 0xb8a317c2a904ba 0x3c17446318552 0x47608e836e8c67) (w 0x8aa1b7c07305c5 0xea231ac3310666 0xae4170463786a2 0x18ee0e881b88c73)) (q (w 0x18f6120811106d5 0xe0a26ec24109b9 0xabc1d9463f86ae 0x1e417346418782) (w 0x19161e183b48c87 0x9be138826f050d 0xf7a138c27704d1 0xd3a08ec3db023a))))))) (q (q (q (q (q (q (w 0x9e402842878a9a 0x1536040862687b7 0xb82323c2b30bd1 0x66c1e242e1846a) (w 0x192e11c836a8c93 0xd9c0de82390bbd 0x81c09e423986d6 0x26c0f9464d83ee)) (q (w 0x18fc13a86108c9f 0x904173461186ae 0x7d40cc818c8c7f 0xe8c0d4465183ee) (w 0xf0c0c383b48ca7 0x195e04082e68cab 0x3da32cc2690631 0x1624110465b840e))) (q (q (w 0x197e03e863e8cbb 0xb9a330c07d05cd 0xac0604663846e 0x6f40cb818e8ccb) (w 0x1ec0888667837e 0xb9c015861c8cd3 0x20431f461d818a 0x174e13185d28cd7)) (q (w 0x23a336c18d03e1 0xd5c2f3466f803a 0x177603a85dc8ce3 0x7ca13dc27b0455) (w 0x8c02746738312 0x19de0ce865a8ceb 0x30233cc189036d 0x8ec1b2467b81c6)))) (q (q (q (w 0x19fe15582d08cfb 0x13ca0a3c1470275 0x10941fb44f3847a 0x1a0e13284fc8d03) (w 0x13cc342c25509bd 0x137a343c23b0cfa 0x8ec33e868704a6 0x1a1e11383348cfb)) (q (w 0x8fc344c0390529 0x1a3602180c48d17 0xc2a347c23d05cd 0x98414746318c62) (w 0x1a4e135841c8d23 0x1a56112822905fd 0x17e22adc22d0ab5 0x8fc1b446978222))) (q (q (w 0xb0415c46998222 0xd9634283648d37 0x1402342c01105cd 0xaac169469d8532) (w 0x19fe1e8867e8d3f 0xc32350c23109a9 0x1c406146a38646 0x95409383748d4b)) (q (w 0x137e1ab84de8d4f 0x4e40b1810f06b1 0x1aae03e80c48d53 0xd32356c3e9093d) (w 0x4e40fb46af8646 0x1ace00881628d63 0x9aa35ac3570711 0x13b2150c2970542))))) (q (q (q (q (w 0x168411e82e70582 0xbbc19c834e8d6f 0x5a40b584148d73 0x5a40b580ee882b) (w 0x7d40cc81f681df 0x1aee04d81f48333 0xeca35ec3230c45 0x58a35fc2cb0582)) (q (w 0xd5c35f46c1806e 0x58c20881648d87 0x1b1608183668823 0x9aa363c0470529) (w 0x9dc13346c984e6 0x1b2e1c48277870a 0xc0618082270605 0x1b0c2f382550455))) (q (q (w 0x3c173430386ae 0x57a366c0c30d87 0x340af41038206 0xf4434f46cf82c2) (w 0xcf619e84808d3f 0x1b4611e80390521 0xc5a344c23d0d11 0xe3c1fb46d38652)) (q (w 0x16d60b385b48dab 0x16d236bc0c702c6 0x15e40b045b5818e 0x71c10e45798b6a) (w 0x1b6e34d82e68db3 0x9ea36ec07d0679 0x92c18d83190586 0x5e42b7841084f7)))) (q (q (q (w 0xcf403e80130022 0xecc0cd818a8adf 0x16d40b046df8772 0x1b2636482948b6b) (w 0x135c14a46e182f2 0x8f42d0817909af 0x15b4316833c8dc7 0xee22b6c33d0082)) (q (w 0x66c1dc46e58566 0xee20cdc2b30766 0xece159819b0316 0x165415985790971) (w 0x1294048856d0dae 0x31404c8467013a 0x10419c84af00fa 0x15e619d833d0ac6))) (q (q (w 0x1294233810b0dad 0xcf404e80990172 0x15842b685630676 0x10429240b98af2) (w 0xcf42bc85610172 0x2e619c833b095e 0x1302233c10d0379 0x11c19c80c500fa)) (q (w 0x130a2b1c0b9067a 0x3d40c583b90aca 0x16d424c812f027e 0x5e4132831306b2) (w 0x1b5c0858015021e 0x24419c853908d2 0x2742b780c30132 0xcf405c80470ac6)))))) (q (q (q (q (q (w 0x168418981788acb 0x2742b78565047a 0xcf405c80470ac6 0x11c03e86e28ac7) (w 0x15b604480ec8acb 0x2e42b185650975 0x2e619e8339066e 0xcf403e851b0185)) (q (w 0x37422d44bb8a26 0x168416082e68a27 0x6fc2b0451b847a 0xe0a2b0c17d0302) (w 0xe220a3c389028e 0x4bc09885ad0c6e 0x2e424483fd0806 0x101a1c1c4b90676))) (q (q (w 0x12e42b0838302da 0xba415483130566 0xd4006800f088a 0xcf404e80bb094a) (w 0xce4257802b0976 0x2e619d80b90912 0x2c05c80bf0679 0x2ee11d836a8173)) (q (w 0x2e619e80430171 0xcf21b1c22d06c5 0x14e21c1c0b90186 0xcf4205809d0ae6) (w 0x12ec06b833d0182 0xce42b343fd8172 0xff42ed84688807 0xcf403784590806)))) (q (q (q (w 0x2e619c80b90976 0x9ee14b827b0525 0xcf403d80b90931 0x8aa05cc3830672) (w 0x1f405c43fd846a 0xe2205cc33d0706 0x2dc35b438384ca 0x31205bc0b9067a)) (q (w 0x2de05b833d0dba 0x8ec2c984d70b9d 0x95412782e68173 0x100e18982e8849f) (w 0x2dc203c33b096d 0x34007836a816f 0x12be11a82e688d3 0xd8a127c24f06e1))) (q (q (w 0x10c203437181f6 0xc6205bc33d016e 0xdaa19ec099065e 0x1ec0de44078026) (w 0x12ee16182b68973 0x130226bc1b10d19 0x154a05bc0b70672 0x7bc0df45398086)) (q (w 0x10f22b1c1650ac3 0x11122b3c02f0066 0xb62b38477005a 0x159e03683d905a5) (w 0x12dc266822f0519 0x102c1ff86a28adf 0x1bc02080c28ae7 0x16b615586228af3))))) (q (q (q (q (w 0x3da2b9c25f0ae5 0x84c24045b58266 0x176e02081628427 0x148231bc0410189) (w 0xa7c1a646a3853e 0x1b7604480c28daf 0x8fc00b436f86de 0x1b9e1ab836a8dc7)) (q (w 0x7c2374c35706cd 0x4840af46eb833a 0x39430146ed824a 0x16b61ff85ac8ddf) (w 0x752336c2070cd9 0xb0c15a46f18242 0x59409a84108de7 0x1bde1c683848deb))) (q (q (w 0x15f6099857d03e9 0xa1a37cc6370425 0x102c204861d0816 0x10c244829f018e) (w 0x22405f80e5087e 0x1be41088213017e 0x84c0378213018a 0x18760cb86ea850f)) (q (w 0x1282375c2a90c45 0xa7c25b46f9841e 0x1bee0858164853f 0x1bf610980410df2) (w 0x16b424586eb0c65 0x342d484930646 0x1be4038809107fe 0x25c2328613091a)))) (q (q (q (w 0x84414382130a3e 0x1c41b746eb8dfa 0xc8c20582a90bea 0x1be406c8613091a) (w 0x84c28f809708ca 0xc8c3118211050e 0x25c23286eb06df 0x1bf4309851f091a)) (q (w 0xa1c048821107fe 0xc8c2d645f58426 0x2441ff836e8b5b 0x25c232809d091a) (w 0x17d407b81330422 0xa1c37c81d103a6 0x15cc244436f8426 0x1194247836f0086))) (q (q (w 0x25c09b8133091a 0x3dc0488211013a 0x1be40e881d30bea 0x176a143c213050e) (w 0x50c143851f0216 0x1be40e881d301ee 0x1a12143c5f50426 0x6fc00a800d0dba)) (q (w 0x1af21b7c07103de 0x123e246846507fe 0x76c0858197037d 0x147a2b9c2870a3e) (w 0x15cc09281210bb6 0xc8c185451f80fe 0x15ce01d862c8617 0x1b6a286c51f0a19)))))))) (q (q (q (q (q (q (q (w 0x75a28fc595002a 0x42c2b145db850e 0x1f406285db0beb 0x9a22edc50d0082) (w 0x18da134c31b0b4a 0x42c0df461380fa 0x48430e81da8c5b 0x1b0a35ec2870a1a)) (q (w 0x172c24446c38582 0xb9c1758211087e 0x31c2058043001e 0x7ac0628035017e) (w 0x13dc286807f037e 0x1b6c319443f8bb6 0x178423245cb801e 0xbac108840b091a))) (q (q (w 0xc2c23245e185c6 0x17841548211091a 0x31c048809d012e 0x102c1ff80c30a4a) (w 0x176c27b807f0a1a 0x178603f86c28617 0xae2361c09d03e9 0xc2c36186330bc2)) (q (w 0x143435e85a9087e 0xc2e2ed84f700fe 0x14940f78595037d 0x178603f82e9001e) (w 0xd2a35ec28703b5 0x9c058831d0816 0xbac0638305044a 0x18435e80f101da)))) (q (q (q (w 0xb040df843f032e 0xd400782e7001a 0x178403f80bf018a 0x14342ed84f70616) (w 0x8442474027850e 0x9c048809d012e 0x13dc18585e10552 0x7c2013c5db0a1a)) (q (w 0x4e43654061840a 0xc2e09c83888163 0x58a188c3110de5 0x404360440b821e) (w 0x123e00586b2887f 0x1436078813f0dd9 0x18a22edc2090d75 0x9541ba45e187da))) (q (q (w 0x13ba359c1290c53 0xdd235dc255049a 0x72c0d346bd844a 0x1b2e1298374834f) (w 0x1b6e17682f908b1 0x58a2f0c3230bc1 0x10f236ec1270246 0x1472375c0d301be)) (q (w 0xd1c2b3451d872a 0x1a7e19f869e8acf 0x18b2377c06f0ddd 0xce421946fd8102) (w 0x10ce00586328673 0x187a37fc21102ad 0xd1c2f7461f841e 0xb461a282d08bdf))))) (q (q (q (q (w 0xd2a1a3c3470c49 0xcfc33f4625866e 0xde61c98378867f 0x186a1a0c3410869) (w 0x11c370443581ba 0x19fe08586668c37 0x9ea370c31d062d 0x42c0b1427b84ca)) (q (w 0xb4611782d08e03 0x1c0e1b3864b06e9 0xe12382c00b0379 0x42c25c413b8276) (w 0x42c03d81b48e0f 0x1c2601381b8836b 0x6e2162c2c505c5 0x60c07b470b80f2))) (q (q (w 0xd4e1a983a88e1b 0x7d21d4c04502c5 0x26c18c470f8142 0x1c4e01b81648e23) (w 0x6e238ac18903e1 0x1c5e00881050e1a 0x165a38cc04502c9 0x165e17182e9049a)) (q (w 0x1c1238dc24106d1 0x8cc1484705801a 0x1b8615486e08523 0x6e40de81070e19) (w 0x1c7604081bc820f 0x7ca2a8c1cb0aa1 0x3ec24b471f840a 0xe5426547218966)))) (q (q (q (w 0x83428e47238732 0x1c9605b834a8a3b 0x7620f2c3eb03c9 0x8bc2e641d987ce) (w 0xd0e12f83428b9b 0x1c9e07c812f02bd 0x1166036806708b1 0x118a2bbc20d0aed)) (q (w 0x1262049c093012a 0x116622c845300d2 0xc5a394c0b70819 0x165e15985a50b2e) (w 0x92e125825109a9 0xa322d2c3490519 0xe661cc822f0066 0x1bda395c06d0355))) (q (q (w 0x4dc38a46f7826e 0x154607d85508e5b 0x872397c263070d 0x6f2398c1c70196) (w 0x5b429f47338e2e 0xe6c1ca84b48e6b 0x5d609281748e6f 0xa2a39cc189076d)) (q (w 0x168a145c22f072e 0xbdc2f145a381ea 0x1cee08785f88bc7 0x49c094848f08cd) (w 0x14a6294810d0e06 0x1cf61b386dd0e05 0x1c0c09485eb06d5 0x8aa2f5c11106ce)))))) (q (q (q (q (q (w 0x43c360473f8c96 0x104602284108d83 0x8723a0c0450e01 0x8342064743841a) (w 0x1d1e13083868e8b 0x13661dc84d90569 0x762274c20d09d1 0xfac25f41d9841a)) (q (w 0x5542008576897f 0x1d26019815a8aef 0x1cfe1ab83c10e7d 0xe1a23cc45908f1) (w 0x130a3a5c143029a 0x157c0af44c3878e 0x1cfe1c5873e8e9b 0x132a37fc02f0dfd))) (q (q (w 0x872288c5110a86 0x5b42b8474f8392 0x102e022840a8ea3 0x7160e2816f0441) (w 0xc1e1a583070b75 0x1c4a2ddc22f09c9 0xf642e147138272 0x1d561c984b68ea7)) (q (w 0x127214fc29f0899 0x114a3abc3d907aa 0x11423acc1c9039e 0x1d6e167845900d6) (w 0x3fe0b980ff02c5 0x1a7a3a3c38b0e8d 0x7242e1475d80da 0x11b419186248b87)))) (q (q (q (w 0xcfe116833e8c4b 0x12d23afc02b02b5 0x1bfa3b0c4b107d2 0xe6c25b46ff82da) (w 0x5b40e484408ec7 0x9c2220c21f043a 0x7fc3a7427186fe 0x1d9e0e081bc8ecb)) (q (w 0x6aa3b4c0d30a7d 0x444371415582aa 0x1b8e00c80750072 0x1cb202ec05d0115) (w 0x74c337408b840e 0x7440c2870a8cdf 0x170e1e585c28e5b 0x10ea3b5c0fb0851))) (q (q (w 0x130a3b6c0d901be 0x4441ac44c38796 0x72417683e08edf 0x13441f484c88ee3) (w 0x16ee1ec85ba8ee7 0x2f220ac41b0829 0x125a05ec06f006a 0xf5c24c441b8392)) (q (w 0x133a1ebc757097a 0x12662a284bd07a2 0x11f210fc211043d 0xd0426844cf8792) (w 0x17ee09885fa8a8b 0x12720a1c14301ed 0x10323abc3d3079e 0xbb416a47758a2e))))) (q (q (q (q (w 0xf3424d4777845e 0x11fc1f584748ef3 0x132c1f484c48ef7 0x12541f5849e8efb) (w 0x120e1f384828eff 0x1252310c621092d 0x3742304495879a 0x34c06e84508f03)) (q (w 0x1e161e684a08f07 0x1a420682ef060d 0x334064844e860f 0x114406b8462889f) (w 0x8bc266444f889e 0xa4613582908f0f 0x11423c4c4e70695 0x10e206dc0d101b6))) (q (q (w 0x36e06d843d019a 0x11ba21ec3cb0981 0x51a06bc46101ae 0xfac256414784ca) (w 0x8bc2f7445189a2 0x1e2e00585a88bdf 0x16a23c6c2290609 0xd643c7c0810222)) (q (w 0x1e4e36582948f23 0x13323cac3c709a5 0x8ec17343cf879e 0x129e25f84a68f2f) (w 0xc1225fc5b90959 0x1e6617182e9049a 0xf123cdc23b09d9 0xa7a162c57b058a)))) (q (q (q (w 0x180a2bdc299052a 0x1fc061460380f6 0xacc219479d806a 0x1c2603f87088f3f) (w 0x79a3adc1a50eb5 0x8340f241e7841a 0xa2e1a2828a83cb 0xde22f0c3370bc1)) (q (w 0xd141cc437987d2 0xe661ec872a868b 0x178a395c20f0e61 0x83c0e2433b8676) (w 0x178e1e68770838b 0x1d422ddc3970b75 0xe6c37f47318422 0x1cd606787348dff))) (q (q (w 0x55a2fdc3e90bf5 0x83c2b847518736 0x85610a815a8ee3 0x1aba1a4c3490ba1) (w 0x85c1cc4337866e 0x174610685fa8733 0xcda1a4c2190691 0x8a432c40c98192)) (q (w 0xade13482b70586 0x147a19bc09d0c0d 0x10ea28fc07f013a 0x115221dc4470646) (w 0xc5a2fdc45f07d6 0xfb4223409f813e 0xaa41a346598886 0x13341cb84b6868f))))))) (q (q (q (q (q (q (w 0x1e8601387068d5f 0x8aa3d1c2b30629 0x107c07e42e185c2 0x5040c88117082e) (w 0x14742e881e502b6 0x3f604a83950262 0x11d208bc3930965 0xf9c25641918906)) (q (w 0xe4e17684c083cb 0x3f6019820d01f9 0x124220fc0dd08a9 0xabc1db44558422) (w 0x364069846288eb 0x120e069847688c7 0x11f228ec32f062d 0xfb426445d181a6))) (q (q (w 0x132a3d3c4ad0f4b 0xe5c25a4117822e 0xc5208bc1170722 0x10e21c8c2a9063a) (w 0x16921cbc0df01ba 0x42c208443984ba 0x59409285b48823 0x41c0c744b582c6)) (q (w 0x1acc07980f10376 0xae42d0410786ea 0xf0423a418f8a36 0x11d6342864a8377) (w 0x133223cc75b08f1 0xa2359c4a10ed6 0x15e02880570296 0x13520a5c6b30921)))) (q (q (q (w 0x7e436c44d587fa 0x1b6613582968d67 0x13423adc3cd093d 0x4c43a847558eaa) (w 0x13c600784f08263 0x12ca2f8c0b70be1 0xaa42f844b38792 0x149627885248ed7)) (q (w 0x111a3d4c0df0889 0x2dc1a647ab81be 0x11ee069847a8f5b 0x18123d7c0d308fd) (w 0x2dc3a24605816e 0x1b5e05b86d68f63 0xb82184c30908fd 0x28c292447f8ed6))) (q (q (w 0x1fc05486cc8ed7 0x10433d45258a4a 0x11de2f884768cf7 0x10ca366c3c90999) (w 0x12a43a247b38552 0x1ed605b874583ba 0x132a23bc4770961 0x8dc2d944b18792)) (q (w 0x197c3b587748f6f 0x1d540ee84a9041a 0x149428b47b9816e 0x1d54254820d0e52) (w 0x1ee60ee865f0f72 0x18c23ddc0b70f11 0x1e1405b87bb00f2 0x1ed404981dd0952))))) (q (q (q (q (w 0xc7426484630eaa 0xd0c25846318f72 0x1d543a24343899e 0xc7423b44b1816e) (w 0x2dc2f8830888ef 0x12a417082a908ee 0xc74199833103ba 0xb841a184b285c3)) (q (w 0x18c43dc831d0962 0xfd430842e18992 0xfb423f84808613 0x11de05b84e88687) (w 0xd5c13e86410685 0x188a1a1c31d0c22 0x190419a447f87da 0x12c6308835704fa))) (q (q (w 0x10320ffc1ff0e85 0x2dc1f6820d0d5e 0x12ce1128686881b 0x103423587650935) (w 0x774106876b0a2e 0x11fa206c2e10962 0xaa420684c90126 0x162049c31d0bd2)) (q (w 0x23c056855702ea 0x145c3d28728815b 0x83418486af0a4a 0x1322206c09305c2) (w 0x11dc26443438686 0x10341a186af08ff 0x20433144cf85c2 0x133c28b863509d3)))) (q (q (q (w 0xb84049840d0686 0xd0e06c846a8127 0x1abc3b5851708ee 0xb8404984630612) (w 0x14943ba41dd83ba 0x77418486af07da 0xb8605b82e1041a 0xb84184c0d30901)) (q (w 0x2b404642e18126 0x7c2b985250a4e 0x144c3d5847b00e6 0x31c0ee863505c2) (w 0x36423740738126 0x2b605b834b0127 0x77603982eb063a 0xbac1a584270f01))) (q (q (w 0xccc039831d016e 0x166c2d4407383ba 0xb42c3815683bb 0x7cc0c385b4805b) (w 0x25c2aa42e183ea 0x103612085228697 0x772235c0970d55 0x59c36741dd8102)) (q (w 0x9f413a853a899f 0x144e161861484fb 0xb0e16182cd0e71 0xb3626680fb0941) (w 0x12b2292c5130669 0x1cc4223407380e6 0x1d543b08620888f 0x3642364555816e)))))) (q (q (q (q (q (w 0x1e142a284c881b3 0x9fa236c6f90aaa 0x26173800909e2 0x19400482eb0159) (w 0x15c40b385870356 0xc7426681c901f6 0x882004c4a10a2e 0x24c00440ad899e)) (q (w 0x144c19a827d0922 0x26039846d0962 0x2427b827d0a49 0x1e22004c07308da) (w 0x18d43db80b7063a 0x1e0a13ec0090666 0x31c30486350f6e 0x24039833304fa))) (q (q (w 0xfd4133853a8013 0xfa422d427d8666 0x1ab424d427f88be 0xfc43c885d68667) (w 0x77219ac00900e6 0x74c07b41dd860a 0x774396870b07e3 0x22c16181890966)) (q (w 0x7760048073066a 0x1c006804f0059 0x11c424885a902ea 0x2ac0408679025e) (w 0x1c5435780970152 0x82413e878f0ce6 0xcd4039808b03ba 0xf1c25140098012)))) (q (q (q (w 0xa0c1a6402d879a 0x1ce05b830d016e 0xb5a054c0b7069d 0x2dc16941dd816e) (w 0xa0e05b830e84fb 0xa32144c0b70511 0x2dc2df428d816e 0x9be05b826e8587)) (q (w 0xc1a169c0b70add 0x2c37d40b7816e 0x116423c847285af 0xc3615485f2860f) (w 0x9f2187c22d05a9 0x1d4c24e43358552 0xa221a6c4bd08fa 0x2c2e5434f84ba))) (q (q (w 0x11660b886c087eb 0x1eb222dc0810d1d 0x9cc152445f8532 0x11c614c80a888db) (w 0x1ca2025c04b0165 0x19241fb44738736 0x126e108872888f3 0xc52251c5d30455)) (q (w 0xcc2d244b18872 0x94412685b68967 0x133e1758470849b 0x18607b870d00c1) (w 0xf6062803d017d 0x12e625c86790a3d 0x19e439c81a10969 0x144e364829689ef))))) (q (q (q (q (w 0x6fa16bc13905ad 0xf94394451f83d2 0x99e13a82668a4b 0x12b213ac20703e9) (w 0x254141453b8302 0x155639187288a8b 0x2b22abc3e30e51 0x7241cc40ad8272)) (q (w 0x15c610481f08adf 0x15ce3aa83570d5d 0x1c922cdc2130e51 0x1d429645a5863a) (w 0x43c38c452d8036 0x46e08d862a8b6b 0xeda1cac3950e51 0x3cc0c382e10622))) (q (q (w 0xc8e19186048b6f 0x3da2dfc5110e51 0x6740af86ed0292 0x42c28f810b033b) (w 0xd4c268451f8a0e 0x10426384fb099a 0xaac20283ff02fa 0x130428f86c30992)) (q (w 0x42c2d484d30f42 0x18da1a9c10b037e 0x84c1a981bf03de 0x7043a683538216) (w 0x11340208481019e 0x60c08584b5006e 0x1d542ab40cf8a0e 0x114067813909a2)))) (q (q (q (w 0x60c1a984d3096a 0x42c2d487950a0e 0xd4e0e883f0819f 0x33e08580cf037d) (w 0x32c204855f091d 0x70403d84610902 0x33a065c353019e 0xd1c27b43f18016)) (q (w 0xbcc2cd83e309a6 0x130421e84810426 0x13ec26886fd00f6 0x6c40d980cb07e2) (w 0x32e1a98461019e 0x32c099819d03e1 0x32e06781b30362 0x155c269419d8cf2))) (q (q (w 0x17e20d8c4d1033a 0x6c43aa8511021a 0x33a0d8c19d06ba 0x84c0d842d785ae) (w 0x20426083d105ae 0x1c1c0ce84d3019e 0x25425640cb8196 0xf4c3d840cf8992)) (q (w 0x6c61768724833b 0x8ac010825100a5 0x94603681dc8043 0x14ba16bc3fb02ad) (w 0x78601982d703c2 0x1c4216bc27307b5 0x99426d4347865e 0x58408f84fa87b7))))))))) (q (q (q (q (q (q (q (q (w 0xf9426441618272 0x196a1f8c4d307cb 0x8242e44405840a 0x131e14c85528813) (w 0x12a26dc0c70185 0xffc110404b809a 0x147e0f483f689ef 0x1172297c4e10e51)) (q (w 0x11722abc47d019a 0x131423e84bd016e 0x1c94370827c816f 0x157e1f8872888fb) (w 0xe12232c5ad08c9 0x62426c43858272 0x4842ae80f68b37 0x24404b84648b5b))) (q (q (w 0x7ca048c20d090e 0x244246446589ae 0x9c2458465013a 0x122a013c20d090e) (w 0x123425c80918122 0x11961068487013a 0x1194245c0430bb1 0x9e2448493004e)) (q (w 0xf2232c0710d19 0x121c104846500f6 0x1c24048403d841a 0xf404e81eb091a) (w 0x12241068487004e 0x122c24440278926 0x19dc30b8714807b 0x44400a810506b2)))) (q (q (q (w 0x1ec02185a90372 0x1c2401e809d09b2 0x83424380270312 0x83c24084850912) (w 0x1ec24040278422 0x65c07b403d8df2 0x58c37a81bf024a 0x24602387070216)) (q (w 0x1c6414381ef0369 0x24404b80ed0216 0x1be401e853d0186 0xf60138481008e) (w 0x24609f82650145 0x59404881ef0c59 0x1664023853d0216 0x30c0718171009a))) (q (q (w 0xf4380807b008e 0x1be40138481008e 0x8342fa84a4807b 0x31401e80270df2) (w 0x9c24080410902 0x9e24086f900f6 0x9e01380b50425 0x9cc14a403d8e52)) (q (w 0x7e421a4091852e 0x31c30586ea827f 0x5400985a8836b 0xa1e17680a884e7) (w 0x14641b485c106e9 0xc4c1f98672886b 0x9ac1ac85bd076a 0x82405044658312))))) (q (q (q (q (w 0x13641c0871503ee 0xa5c21a84650ad6 0x1ec00582950122 0x9cc0c480110102) (w 0x187404580f6886b 0x6fc08286790702 0xa8c1da44858312 0xa5c2328377090a)) (q (w 0x6fc00681110122 0x10d61398189086a 0x12da232c00d0f15 0x5142d64435886a) (w 0x6e40df86730b56 0xfe42f741458312 0x121e07a866c890b 0x162244c31d0361))) (q (q (w 0xab4369405981d2 0x71c06a448d844e 0xf8e1f184d081ab 0x64074449389a6) (w 0x124a02ac05500a6 0xffc3a444b98cf2 0x113c10e44d787f6 0x12e41ff81f90382)) (q (w 0x1c5403a807b0412 0x1af41c7444f8926 0xd642db84ab07ee 0x3d41e18645027a) (w 0x3d6249827301e6 0x12e40d984b50279 0x7b407a849308ca 0x12e42d1844f0102)))) (q (q (q (w 0x12d421b40f580ea 0x124c23280f50aba 0x76a07ac4b90366 0x135c240413d8caa) (w 0x12441038715025e 0x195421a810b01ee 0x16a409080f90ede 0x6ce25c849301ea)) (q (w 0xe3e38a861d0cb5 0x1dbc26c836f0279 0x4840d9809d071e 0x12e407a85a9028a) (w 0xaa42d340f58926 0x191c249413d84fa 0x160a0d9c0f50952 0xe3e1db836f85d6))) (q (q (w 0x10de22183eb0895 0x6ce17581b30725 0x110e0e083f907bd 0x6fa0dbc1b3036e) (w 0x19413e444b8ede 0xaa40d983f90896 0xeec1db82b3094e 0x3d424984a9036e)) (q (w 0xeec22185088367 0x6cc37283b50726 0x6de07a84930952 0xaa41fc839304f9) (w 0x6cc37284a70772 0x6dc07a84930952 0x17ec377843681eb 0x34c06e80df0ef6)))))) (q (q (q (q (q (w 0x6de104864e8367 0x31c0db833708c5 0xfa406c43378366 0xfa43d740d98686) (w 0x6cc06c840908f6 0xe6c25940d9866e 0xcde11287b68367 0xb4a1a1c3ed0a89)) (q (w 0x8640ab42d38d5e 0x10de10c815a82af 0x4c210bc2170355 0xf442924131841a) (w 0x86610c84e28887 0x11020f0c20d03c1 0x155c05b42118422 0x41e12a8106816f))) (q (q (w 0x18da0b6c16d0431 0x1b6c13e421980de 0xaa416783f904ab 0x7cc24983f3076e) (w 0x110602080c500ca 0xf0c0b1812701ed 0xedc020810f06d2 0x3da225c4930996)) (q (w 0xedc35481270786 0x43c1b583690082 0x8bc22583e9098a 0x8b4154861b0ec2) (w 0x4cc17982d504fa 0xccc035849307f2 0x7c2225c0f5013a 0x9fc199844b0d66)))) (q (q (q (w 0x3d41ff8441013a 0x72c09e444181b2 0x1ac24983f905e6 0x4f613f80f50666) (w 0xbce04e864d0b89 0xbca09ec441027a 0xbce09e809d0432 0xffc0f981f90e9d)) (q (w 0xbcc07a833301b2 0x3641f486248883 0xc4411486d487d3 0x160c24983b7056a) (w 0x11040f682ed0392 0x3d419982cf07f2 0x3da188c2f30266 0x81c10280410afe))) (q (q (w 0x111a102c31103e2 0x102406c82ed07d2 0x1bbc24880f50666 0x366179813d040a) (w 0x114209ec09903c5 0x1143c940d981b2 0x8fc291840b024e 0x8160e484a083c7)) (q (w 0xfe428282f381ea 0xc4624983b70776 0x12821f4c1690235 0xbb42b3440b81ea) (w 0x120418882a90816 0x191c26040d981b2 0x102e24980d90623 0x102a220c2b30c4d))))) (q (q (q (q (w 0x13041fc82b3071e 0x1dcc179849301b2 0xe3e27a868885e7 0x11a411d879b0d09) (w 0x624254440b8176 0xbc22640f581ea 0x111e1e68728805f 0x112e36281270205)) (q (w 0x10c209ac1350d9d 0x19c10b4431823e 0x13e41bc875a889f 0x139c05444a78ef2) (w 0x12dc01984808957 0x29605280ae8967 0x2be18c84bb0635 0x12da18dc01509f5))) (q (q (w 0x39404644b98f0e 0xbb418844bb8032 0x43c0b2431185d6 0x23c0cf808c898b) (w 0x132e28a8728833f 0x100416a82850a05 0x8d435d8474850b 0x54289423586ae)) (q (w 0x135e023816508eb 0xfd2251c24d0945 0xbb413e43f5873e 0xb461ea82d089c7) (w 0x1e0a128c2a904a1 0x13fa1eac0c70c16 0x9c2df44ff808a 0x13fc1ae86970926)))) (q (q (q (w 0x122a281c281086a 0x1a5c2aa448b813a 0x124421a835d0926 0x141614080270a06) (w 0xe24097816d0899 0x1c120b6c49106b6 0x1a642e0856b0bbe 0x99427e8111047e)) (q (w 0x1384132816c8a13 0x140c28285090902 0x5b62458281086a 0x5400985610711) (w 0x14242b580af06b6 0xe4140843504ca 0x12640b685050917 0x10d4245835d0d2e))) (q (q (w 0x130c0b6448b8502 0x5b614084350916 0x122e14084350985 0x7d40a880ab08f1) (w 0xdd420282270e1e 0xe040df81290e1a 0x14e427e800b0e0a 0xd7434c81110aa6)) (q (w 0x2ae14084350d2e 0xa9c09487050121 0x8fc08885c10d96 0xdec05541518d32) (w 0x13fc0bb815109fa 0xa0421a869706ba 0x94c14840ab82da 0x9c2974151844a))))))) (q (q (q (q (q (q (w 0xa0421a848b07e2 0x24413584ff0523 0x1c142f6829702da 0x60c2fb44798156) (w 0x42c27f84b50a26 0x54c29744b5808a 0x1244140802709fb 0x10d41f88479096a)) (q (w 0x2ac245816d0502 0x11e614384bc8157 0x126a07ac0f507e1 0x5b4148448b89c2) (w 0x118435c84c08523 0xa44371829907aa 0xe414885530156 0x5441ba42918156))) (q (q (w 0x1a6428785be82a3 0x1c4c07f80f502a2 0xa0401382910216 0x2ae055803902da) (w 0x1b4207fc00b081d 0x8f42d984f505ae 0x146c06380190072 0x74402e415180ea)) (q (w 0x234164804a80bb 0x52402884f500be 0xbfa011c6750046 0x19bc00b805f0466) (w 0x8c07b81050a5a 0x544305846300ba 0x31c0da80390032 0x5dc096401980ea)))) (q (q (q (w 0x2cc0a783f68047 0x624228404b8416 0x1682028c49305e6 0x13ac18082c10102) (w 0x17c00c80a880bf 0xf5202fc29905d6 0xa1c26040198032 0xa6402f845b0032)) (q (w 0x6434187a68033 0xd6c251401980a2 0x146c21a82b90a12 0x2ac22d80810b42) (w 0x6602882810032 0x101a02fc0f30b3d 0x43c39e408d8022 0x44411c414f88d2))) (q (q (w 0xd9c094870282a3 0x96409583748253 0x42c2b180c48257 0x6d603d816d8082) (w 0x50a0e8c1a50a2d 0x1c1c0df8431032e 0x82438a420b82ba 0x8e60e5844e8467)) (q (w 0x966249858507e1 0xa46008800b09f5 0x2a2164c1970a61 0xda216bc2d50ab6) (w 0x5b217fc127023e 0x1b9c269416d80fe 0xd9e37284d28603 0xf56230806b0941))))) (q (q (q (q (w 0x13021f8c6330189 0xee426944078ea6 0xe9e1548351074e 0x119a1dcc59502c9) (w 0xbbc142440f80ca 0xbc25b406980d2 0xace15984d2805f 0x134a0c2c18509a5)) (q (w 0xf0c2694187830e 0xed61da84d28787 0x134a1dbc3b709a5 0xe7c1e2435786ae) (w 0xd761cf835c878b 0x134a1d6c3ad09a5 0xe7c0c643b18762 0xae61cf82b8831b))) (q (q (w 0x134a1e0c3c109a5 0xabc26942a38546 0xac615884d2855f 0x134a15dc39f0575) (w 0x62426943af875e 0x10c62c884d28313 0x134a1adc39f06b5 0xe7c31c44938b52)) (q (w 0x12d632084d28947 0x19a225ec4ef09a5 0x19e426944ef873e 0x137e26f84d289ff) (w 0x134a281c6bf09a5 0xecc26945058d42 0x66e0cd84d28767 0x134a284c39f0ccd)))) (q (q (q (w 0x19c426943038606 0x148e32384d28a33 0x134a292c64509a5 0x16bc269452d8dbe) (w 0x92e12584d28aab 0x134a2abc59709a5 0x1364269455b8caa 0x157635a84d289b3)) (q (w 0x130a2b0c73f09a5 0xe7c24c44c3873e 0xb161cf82c48933 0x63a0ddc1bb09a5) (w 0xe7c083418f873e 0x6461cf8190820f 0x134a016c39f0059 0x1e3c26940098012))) (q (q (w 0x159e3d184d28ac7 0x134a170c2e109a5 0x1354269408b8116 0x160e2d584d289ab) (w 0x134a15bc39f056d 0x10d426945858dd2 0x5160a284d2886b 0x1a6a2c8c39f0ca1)) (q (w 0x11942694597873e 0x9ce13984d288cb 0x2ba243c39f090d 0xc4426940af873e) (w 0x8ce11984d28623 0x134a11ac23509a5 0xe7c33f44418882 0x9661cf82588b3f)))))) (q (q (q (q (q (w 0x157a2cdc59b09a5 0x1e7c269439f873e 0x134e2b984d28abf 0xc1416c8257002d) (w 0x156c07b42d98f32 0x15d436783590266 0x15ce20281f0860b 0x30c17580c70e49)) (q (w 0x54342804100fa 0x3dc0a683f68aeb 0x15cc0f58187084a 0x15d418e830502ba) (w 0x40434285950b2e 0x184c04e810f002a 0x8f430d41018082 0x5743aa872882bb))) (q (q (w 0x83c08084fb0ee6 0x184c04e84a1079a 0x1ca2080c16d0082 0xacc134415d8d5e) (w 0x7ae016872882db 0x11b2134c2250f19 0x1962125c5670496 0x1d8c394430581be)) (q (w 0x2be1a780ae884b 0xd3e0f7837d0769 0x11b625685e108dd 0x4e4262c0410989) (w 0x159c1ae814e8acf 0x14c07645678922 0x15d6040859e80a7 0x116a0c7c081031d)))) (q (q (q (w 0x954260445b85b6 0xaa4032850f04ab 0x1b6203ac07508b6 0xad415d82290602) (w 0x1704158822a8b2f 0x15ac07f809106ba 0x165c07fc00b06d6 0x4422d80750016)) (q (w 0x19427140758026 0x116e1eb84c10552 0x4c00880ff00ea 0x12b42a284c889c7) (w 0x44180845a8a8b 0x138c15d80750026 0xa5c15a822904d6 0x9ae271800b0026))) (q (q (w 0x116e13582af071d 0x12b2271c07704d5 0x165e28b847f88fe 0x75c09686f701ed) (w 0x13842cb855b02ee 0x75c09685728b4f 0x165c1c083b102ee 0x1422d84e10b4e)) (q (w 0x94c14b80110602 0xb7c00580910456 0x1d427184f3055e 0x1ca2002c26b05b6) (w 0x145c1408027097e 0x9ac16f80110602 0x24603a80050522 0x2441fd85450901))))) (q (q (q (q (w 0xa5c12e80050522 0x9ac16f82a90016 0x128c2a784f2800b 0x9ac16d82df000a) (w 0x1a2414c84aa800b 0x16002826b09c6 0x9ac00280770f05 0x14005856a800b)) (q (w 0x16fa002c26b05be 0x9c00880bb0eae 0xd741f180750502 0x9e13580050566) (w 0x9c16f800b0a25 0x1f4002c26b000a 0xaa40328254804f 0xf5c07f86c88123))) (q (q (w 0x14021801100ea 0x2ee01380910026 0xaec18083d70121 0x4400980bb04ca) (w 0x140378075004e 0x9c2c68004804f 0xbec27640058026 0xae4004402785ba)) (q (w 0x2460f2872880eb 0x1d6114832d00e9 0x2ee30c80050f2d 0x14ca07fc36d0b15) (w 0x140c205412d87b6 0x14120bbc3570176 0xacc1328533049a 0x11411e84ec849b)))) (q (q (q (w 0xa4402286b684a7 0x1bdc22580f684ab 0x9ae1ab81390ab6 0xf614080190079) (w 0xaee165833107ed 0xbac13986570db5 0xb54032850a85b7 0xd5c05b84c1045e)) (q (w 0xfec109859b06a2 0x10d407a818907f2 0xd3c1fb40b787ca 0x6fc08280f70342) (w 0xb6c05b80090102 0x13fc0f681890032 0xd4c07a813707ca 0xf9407a813709fe))) (q (q (w 0x84e06584ac816f 0xf7216ac0790a11 0xb6e1fc83ff0ca6 0x56a16ec1370e2d) (w 0x1aaa16fc3fb07fe 0xd4062432d813a 0x2741a7c07d0663 0xf9429b81e486db)) (q (w 0xc4c2c8440b8056 0xf9413284b28897 0x165222dc40b07c6 0x4e427d810b0896) (w 0xf8c1f2845b0922 0xd6a225c1e50056 0xc2e27d830b021e 0x124420585590965)))))))) (q (q (q (q (q (q (q (w 0xac0f2844b0616 0x3a402b440b87c6 0x5a02bc5b309d6 0x12cc24840e98256) (w 0xac009856b0522 0xf941f1840b00fa 0xf941c5872e8817 0x102c0f2444b87c6)) (q (w 0x116e04087328817 0x7d40cc8207031a 0x1d62103c1c103ee 0x8ac0e0845b066e) (w 0x4dc1f285b1091a 0x1c72103c3e3040e 0x100c1c344a385ba 0x121c1c680810bda))) (q (q (w 0xf8c09b83e507c6 0xe1c22d8204870f 0x8aa103c2070382 0x100e1c5837d096a) (w 0xf9404080b70289 0x116e259815a816f 0x121e09783fb07fe 0x121c00284ed0bd1)) (q (w 0x20403e800b059a 0x8d411381390922 0x1ada271c23707ca 0x120424384370056) (w 0xb34271812f07f6 0xf9411a81390922 0x121e02186b6886f 0x13ae1fd83ff0ebd)))) (q (q (q (w 0xa408f802101d9 0xb64061846b0226 0x4bc166843709d6 0x89c09c8491026e) (w 0x138c1738337046a 0x86112823707ca 0x1024061802900a5 0x62405b846502ea)) (q (w 0xb9c12b80210946 0xcdc11b84e30a4e 0xf9409b8139044a 0xfdc1e180f68043) (w 0x124c00481ed0242 0xf9400c84a3028a 0x1b5c2264053826e 0x102437780930756))) (q (q (w 0xfec1ff845b096e 0x8541f884b2816f 0x2dc09783af03de 0x128409783fb07ee) (w 0x1244166800903ae 0x2de1f280530272 0x87425081c10945 0x1132076c4630e9e)) (q (w 0x1f406280350dfe 0x7e410481ed01da 0x12dc09c8491025e 0x93c05b8022823f) (w 0x197c25d801b002a 0xf7c17584e70cc2 0xeec09c83f900c6 0xfdc1e180f70782))))) (q (q (q (q (w 0x1f40298205026e 0x100c00483ff023e 0x13c200dc02107ca 0x6c1a5846b04d2) (w 0x47c1fb83c10456 0xf94201800907fe 0xbd41ef401b8042 0x55c14e84130436)) (q (w 0x3b406482010406 0x4bc1fc83fb08de 0x8ac13683bb096e 0xf0c07b81150782) (w 0x1244259813707ee 0x47c00d84810272 0x100c00483ff0992 0x13a011c02107ca))) (q (q (w 0x7407382e7001e 0xf7c17584e700ee 0x13dc0b38587004a 0x81200ec0d307f2) (w 0x8c00e81c109fe 0x8ac07b801b0902 0xfdc1dd83c10786 0x124409b8009023e)) (q (w 0xf9420183ff0272 0xa8c1fb40098042 0x7610486350037 0xbac27380770d1d) (w 0x6c18e80930e4a 0x6e1bb8403003a 0x24c10f838f0b0d 0x6c0fc81e90376)))) (q (q (q (w 0x842018009003a 0x4e424883e506ee 0x6e1f281ea8013 0x1dc200ec0e30f39) (w 0x86250844d01be 0x8e190831f077d 0xd5c2c280ff0769 0x6ac0be80f905e6)) (q (w 0x1dca027c3cd0352 0xc0c25740538882 0x90426f40638456 0xd5c25a8063044a) (w 0x8d426f405380a6 0xec417440638482 0x2de31f824106ca 0x145c064c1530915))) (q (q (w 0x6018800081db 0xbac21384710d21 0x118426087970476 0x1284032806700da) (w 0xc40aa853e8063 0x12840a9849b0a96 0x1152018c4fd040a 0x83c250820d0426)) (q (w 0xa1a08ac72901ff 0x3fc0d4411f853e 0x4de1bf851e8243 0x44431f810706d1) (w 0x1820aac0630482 0x165415980090116 0x1440408493020a 0xdec09f83f68353)))))) (q (q (q (q (q (w 0x109c28182cb08c2 0xca429982630456 0x1e9c25f85550b3a 0x3fc02880810352) (w 0x8b421c8480827f 0x167417485370a66 0x1620d4c4b70c66 0x176c14f802906da)) (q (w 0x95c09b81750512 0x13a419b82c50b46 0x974131822b0a4e 0x20400c84b707f6) (w 0x144065840b07ca 0x16609f81e50306 0x16418c81ef0711 0x102c0d482ad06b6))) (q (q (w 0x64028808103ca 0x16609f83e507f6 0xca404983370f75 0x16209bc31d065e) (w 0x2040de813702aa 0x16609f805107ca 0x3dc16e838704e9 0x60c02c8105035e)) (q (w 0x16609f81e500a2 0x1134097844b00ad 0x14dc240873502b6 0x5400682ad05ce) (w 0x102c1fd80070b2a 0xf940db80cb0922 0x6e40e081bf01f2 0x20409f81e500b2)))) (q (q (q (w 0x31c3a7400781fe 0x7e410480a10186 0xacc00481f703e2 0x342ca80070942) (w 0x112a02bc0ff0022 0x11840ad85b3025e 0xc2c2488207089e 0x12841fc83fb0626)) (q (w 0x12041f2840b000e 0x4bc16f405981fe 0x16435885910922 0x15c1f2840b0a6e) (w 0x442ca8015001a 0x10c2008c0f9000e 0x7dc00483670702 0x166120830080af))) (q (q (w 0x118209bc5710141 0x35607f846f01aa 0x35437780930421 0x25c0f8849103f2) (w 0x1c25081370202 0xfec1b1405780ae 0x118206ac4cd07f2 0x35417480770472)) (q (w 0x120427d8491059a 0xd9c2e3855f06a2 0x1c25083f90566 0x15a008c01100b2) (w 0x187a008c0110012 0x16242d98461072e 0x95411e838f0e8e 0x15e00384a10376))))) (q (q (q (q (w 0x1d1c2d981a708c1 0x8f42488177059a 0x3fc0be84a104aa 0x1c1f283f900ae) (w 0x52a02bc7730012 0x166008817d000e 0x2c41d884330771 0x2402b801100b2)) (q (w 0xf94031877307ca 0x1e1439440098ee6 0x164a008c0ff0eaa 0x2400840578d92) (w 0x90400580570ac6 0x1e141a0401180c6 0x13442b180ff0992 0x1e14018405780c6))) (q (q (w 0x120407f844d01a2 0xe3c02280430922 0xabc02b84b70172 0x158c120801105d2) (w 0x1a439440118012 0x15e07f84c108c2 0x87202cc0ff02b9 0x3fc2124069840a)) (q (w 0x35612c811481a3 0x12da09bc5110229 0x1c9202bc48100ae 0x45206bc3ab01ae) (w 0x1b6c06b413f879e 0x52e29281da81af 0x1d3a0aac0ff0aa1 0x3fc32e415d81fe)))) (q (q (q (w 0x5de07f852e82eb 0xf4c25681810241 0x1a607f80688307 0xf7c39281930045) (w 0x10bc28087530486 0x128410280d307b2 0x64c1228022834f 0x4841ef83e10e4a)) (q (w 0x243d340238a02 0x56607f81588013 0x8820adc0ff02b5 0x3fc0d5419381fe) (w 0x6ae07f821c8353 0xb0a0d6c0ff0359 0x3fc3a841af81fe 0x7ae07f844283af))) (q (q (w 0x111a056c0ff0159 0x3fc1cf420181fe 0x81e07f83948407 0x242106c0ff08e5) (w 0x3fc265409181fe 0x6e07f801a841f 0xc2027c0ff009d 0x1dcc08a403181fe)) (q (w 0x16628b805881ff 0x4520bbc51702ed 0x2408a42118eaa 0x8560be81208427) (w 0xbac15985a5062d 0x1c9210dc0d30a46 0x19c3958083014e 0x6fa053c0d3038e))))))) (q (q (q (q (q (q (w 0x3da10ec1890102 0x12440b881730336 0x98c259805506b2 0x14cc22684b104f2) (w 0x10ac357832b0496 0xba425b822d0482 0xcdc03b84270b42 0x26c23780a708c2)) (q (w 0xbac2af80b50436 0x165410e84a10a46 0xcb424040a78566 0x452053c55f014e) (w 0x1b3408a419b809e 0x16210ec6af0437 0xb9c11e801104e6 0x87202cc0a70012))) (q (q (w 0x87605380090022 0x146c06482530921 0xa0421a87850022 0x29c0048059043a) (w 0x5dc148851280b3 0x24009800b0022 0xa0421a8059014e 0x1abc135875482ef)) (q (w 0x84e0538212843b 0x84c008c0110a2d 0x84e0bb821d014e 0xe6c05380090935) (w 0x5dc25b82130922 0x16404080a70022 0x1661e487768023 0x1212053c3c902a9)))) (q (q (q (w 0xf8c08a415585de 0x1ec2109c72302ef 0xec42a6421f8a92 0xaa41a1422186b2) (w 0x8f62bc8490846b 0x1ada121c50f0229 0x150c08a42458102 0x19c0c1424b87a6)) (q (w 0x2e4260424f838e 0x6040c1875300ca 0x92c2664253895a 0x92c33e82108497) (w 0x13040f2835d07a6 0x92e25681810ea6 0x464190831f0825 0x6540c987250282))) (q (q (w 0x20c28081ab048e 0xbe424080cd010a 0x1bac06385788107 0x336063860c810b) (w 0x12441cd84450dd6 0x37c06e8461010a 0x3743778460810b 0xd5c2964085810a)) (q (w 0x50604283088233 0x65623084b90671 0x452123c53b0941 0xb242334255878e) (w 0x10a439381e684af 0x966016811483cf 0x65e0d08197076d 0x18a134c1e30921))))) (q (q (q (q (w 0xf9c08a426b87ea 0x45213ac3d304db 0xbcc08a4279822e 0xa8e03281a88513) (w 0x9e05c80270175 0x21c07b83af0095 0xe6c1e6849a8097 0x6fc02581bc810f)) (q (w 0x21c250858100ba 0x1ea40068003018e 0xd2c18283f50eda 0x10cc3b68075027a) (w 0x124403e86610b66 0x3c01a80c70af2 0x37c224404b8086 0x1d60e8811480bb))) (q (q (w 0x1f4063804b0185 0x136c01a83968097 0x50a01ac07d0096 0x12e0b18165024a) (w 0x8aa01ac0350611 0xfc24840878b3a 0x4960e381a88173 0x4f6345823f0541)) (q (w 0x50e02380050185 0xbca03bc07700a5 0x4cc24841a9842a 0x6f62be84908267) (w 0xe9a0b0c1610921 0x3ec2dd81ad02fa 0xabe26181148543 0x76a0a7c14f0921)))) (q (q (q (w 0x69c24042c38a1a 0x2b60568490858b 0x6a60e581a90229 0x128209ac1710269) (w 0x18c260417180da 0xcfc14741cb80da 0xd0c054825d0532 0xbac280428f8556)) (q (w 0xb2e04085ce8593 0x17f216cc3570d2d 0x894114825d046a 0x89611d8693083a) (w 0xa5412e87b30685 0x139a114c23b083a 0x434226842b05aa 0x11341c9842a846b))) (q (q (w 0x12441e3820c85ab 0x12dc16a823505bb 0x4340408508846b 0xa141a9840e85ab) (w 0x130422c839300ae 0x2d41e3811505aa 0xf9411a84b705ba 0xbdc0b7841280af)) (q (w 0x29211ac42b0326 0x39c17182b9058e 0x2cc0d183c4814b 0xbec1c5802507ee) (w 0x113407380a5084e 0xc7418f8321046a 0x194260847700e6 0x7e41f781fd03f6)))))) (q (q (q (q (q (w 0x92c0c1875308c2 0x814123824f03b2 0x25401680b50942 0x15c25684b707ca) (w 0xe4c14740258992 0x9ac01340578982 0x5d40e7846100ae 0x1072013c1e30a96)) (q (w 0xb0414184f504ba 0x2ec11d82e90552 0x9c04a80570102 0x12b401283e508ee) (w 0x1062013c4c9078e 0x11dc0c9839d02de 0x7ec01f8377089a 0x1244129824b03fa))) (q (q (w 0x33c018820503b2 0xf941af84a1095a 0x9c01680250502 0xb0a012c0d30992) (w 0x3f4248846704ae 0x20c032806309a2 0xd7c05a8461039e 0x1e1426484ad004a)) (q (w 0x4a2013c3cd087a 0x43423385310442 0x18c26880fd0922 0x10f41e6802700f2) (w 0x12b425b835f0f0a 0x14a2013c0250992 0x834248811509a6 0x8c031839280af)))) (q (q (q (w 0x11dc3aa80238396 0x9c02b84a1040a 0x13243d384ad096e 0xd5c2944027804a) (w 0xd5c34e822480af 0x2ec11d82eb06ca 0x9c01284ad087a 0x104410f40738992)) (q (w 0x6425682d909a2 0x1ce0398027004a 0xb2201fc03f0279 0x145405d82290532) (w 0x1cc01384950ef2 0x1284102802280f3 0x8e012807900e6 0x151a041c73b0921))) (q (q (w 0x2ec11d803f008a 0x69a01fc0310922 0x9401f84c10726 0x12a403c8073004e) (w 0x8e06984c90046 0x7040e785dd08c1 0x123c28440258326 0x59c1068491021a)) (q (w 0xf1c25683e7004a 0x10ac21f844c804b 0x18fc1b482eb0c52 0x1304032810f0482) (w 0x8343a981210922 0x1284102819302ce 0x9401683e7048e 0x832012c4b7095a))))) (q (q (q (q (w 0xafc0d840278796 0x12d426a403f823a 0xa6c01f841280e7 0x105c21680a9053a) (w 0xf2c176835f039a 0x174c18180730982 0xfe0b4816b06ae 0xf840d581fb0235)) (q (w 0x5a401f80a9053a 0xbb41e5802703c2 0x174c18180730982 0x1244011835706be) (w 0x9e256802500ae 0xbb428a83350231 0x8c1ab83b30982 0x9c1d984c102e2))) (q (q (w 0x12dc01283570046 0xbb42388682804b 0x107201fc4c1004f 0x15e13280bb099e) (w 0x960118025007e 0x66a039c2b10231 0x34c01240798392 0xd7431e84c2804b)) (q (w 0x96401283e3022a 0x1d54052c02507c6 0x19f415740b3804a 0x29439d854a819f) (w 0x296059802506ba 0xb2a059c2b30a99 0x157c26340e78566 0x2ee05d82eb0a02)))) (q (q (q (w 0x13041e580510229 0x9401187550166 0x19409040fd814a 0x804179805302fa) (w 0x1e60368078821b 0x12841e681c90219 0x145403c84a0821b 0x3f4052810d0982)) (q (w 0xf207ec0250eaa 0x8c07384c10796 0x39c208854a81cf 0x39e05280fd004a) (w 0x43602284710aa5 0x152a08dc0e70941 0xbb408d8079021a 0x3f401280bb0982))) (q (q (w 0x8c05280e70f0a 0x167c248402381a6 0x2960b381e680f3 0x2ee04a81c90326) (w 0x39e1f28023027d 0xbb434f80650b3d 0x2ea07ec5750982 0x132427083e50302)) (q (w 0x132427080fd0942 0x2ee01184ad01ce 0x1304073c3930619 0x15ac2ac8533045a) (w 0x3f6132804507b6 0x43601183cf0121 0x1abc27083cf01f9 0x2ee01180bb021a)))))))))) (q (q (q (q (q (w 0x2ec07ec51102ed 0x4da05dc023079e 0x42c025410d879e 0x8c10d411b8a0e) (w 0x46c0c281be827b 0x61431d411b8216 0x5ae3d3813c82d3 0xfe40d581df0241)) (q (w 0xdec15d808682df 0x14cc0fc809f04c6 0x16740ae83590652 0xacc25083b30aaa) (w 0x164032811a810f 0xa1c14f84cd006e 0x39c18a409f8032 0x122425c82d304ba))) (q (q (w 0x1c260801907f2 0xcc04f849081cf 0x1c26080e7096e 0x2ec09e80230032) (w 0xe44168409f82d6 0x109a073c3110362 0x5bc25641758c02 0x72405a808700ca)) (q (w 0x16426640878942 0x8c04384c102e2 0x2ec0b5809f027a 0x16740ba8456810f) (w 0x5bc03280670aaa 0x128412681c9094a 0x5c40b741758566 0x9c24b84a50836)))) (q (q (q (w 0x4f404381750982 0x21e05d816b013e 0xecc0be81c9080d 0x21c1ac82f30efe) (w 0x8c0b5813d013e 0xdc24840878176 0x27e3a08490806f 0x130403282ed05ad)) (q (w 0x138402282450236 0x8aa08dc6af0802 0xa4c14a82610462 0xbdc0e28412827b) (w 0x2a418f8321089a 0x4f414c845f09ea 0x144427086af008a 0x64c0be80a4827b))) (q (q (w 0x13841fd813d0376 0x6ac0fd81fd0392 0x25625081c9012a 0x25426082ed0589) (w 0x21c01180bb016a 0x21c08d84c9095a 0xfa04ac0230176 0x1abc28880a5849a)) (q (w 0x2ec04a8023010e 0x21e02282448047 0x1c6a011c0d30045 0xab41fe40958222) (w 0x2d621382e305ce 0x4b205dc6950605 0x34e1328143008e 0x11c2cc83db054d))))) (q (q (q (w 0x1664248411b84ca 0x4f60c583b4825b 0x11820a1c4b909c9 0x54c089416b814e) (w 0x4e609c84908227 0x1242085c10b0921 0x43c2484045808a 0x1060208490821f)) (q (w 0x12420afc15f0921 0x594248416382c6 0x5be0a984e082cb 0x124201dc03b0921) (w 0x5cc2484047808e 0x5ce0a9854a82e3 0x12420bac1790921 0x1aa424841778afe))) (q (q (w 0x6062b2849082f3 0x12420c1c61b0921 0x1b3c24841038206 0x2c605884908337) (w 0x12420d1c6fd0921 0x1c1c24841bb8a7a 0x72e2478490838b 0x12420e6c6c70921)) (q (w 0x54c09d41cf8dba 0x76638c84908277 0x12420a3c153028d 0x1034248415385c2) (w 0x78e358849083c3 0xf3c5350921 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1751943688910684175),(2,14161666199),(3,14429905019),(4,14631493755),(8,14429937778),(12,13893034107),(13,119858982183022),(14,968374535870193809),(16,12214992944),(17,1523743),(18,129208119935007),(19,1058466322847555616),(22,12214788211),(23,113259361722383),(24,62568626329403918947450911),(26,1761313),(27,9731956782),(29,87420906364974),(30,113811735363694),(31,1058466323318300704),(32,10671480878),(34,13892706350),(35,113810124955694),(37,833264898855452814),(39,8522949767483900747798),(40,15704973435),(41,1040449721489907826),(42,62870636585529175610343564),(43,8671010166568365187104),(44,56630687948822),(46,126453501706273),(47,12148154512),(48,842273747176341672),(49,129208120172658),(52,12214304800),(57,71032915284526946693070962),(58,126452025376823),(59,1040449721691234418),(60,837770146072125486),(65,127008761307182),(66,10671218721),(67,118211393020079),(69,1058448729051603058),(70,15503999127),(72,102262501171310),(73,1277985),(74,127558852731063),(79,113811735838766),(82,1058466322847776800),(83,463918594066341913),(84,5906235424),(85,117661637238967),(86,1058448720527736864),(87,542282420420461092204861579278),(88,8670987648019868377134),(89,1040451924875731058),(90,8523382168583398432918),(91,1040449723436286066),(92,113809185431598),(93,1058472920589451378),(94,720663361889706129),(100,126452025442351),(101,12550856879),(102,113810125037601),(103,8523413689377240277102),(104,113257885909039),(105,8670956116773082235039),(106,7748564840751192498286),(107,119861130002584),(108,128654806835287),(109,86871620321313),(115,66196141621973714182201376),(116,1049447575969775758),(118,126456052006959),(119,222104838873135),(122,128657491681403),(126,128658296455283),(127,128657491148910),(128,118210050777247),(129,1040428282355720238),(131,70428452365695938834120819),(133,12282290222),(134,128658296488051),(135,15503515694),(137,1035927981128998959),(138,8188248174),(139,128658297176175),(140,8671010161618616500338),(141,71032472508621033594675344),(142,13282187221605427118152),(143,113259362050080),(144,531455546046693398),(146,531454995149824022),(148,127008761127078),(149,1908873),(150,936862535503831086),(152,3947959048583220944910),(153,102815948431406),(154,129204361732241),(155,128658296488054),(156,129205167022126),(157,8707921672960638025775),(158,9003029023752843591794),(159,126452025417838),(160,909345),(161,4665464275803440200433546517995567),(162,842273745968218226),(163,8670987648569691291695),(165,8338761585115591278706),(167,15503999022),(168,127008761110678),(169,6936818037214422122542),(170,4538362960728226521113),(171,4058499894839557218318),(172,495422350444249102),(173,495421800352890894),(174,4026982432),(175,96768433111086),(176,1058448728111824942),(177,96768164479022),(178,93469629595694),(180,824258247879999602),(181,684603774048067631),(182,8634062633025789968498),(183,15435948079),(184,97318121644078),(185,15704383535),(186,932356186828955694),(187,93469830922286),(188,8375664079362954739758),(192,118211392823342),(193,8634058125027579256878),(194,100617462112370),(195,102816485367922),(196,102816619585650),(198,100067639189619),(199,981902930159788147),(200,837756400364838942),(201,3758489632),(202,1035941174194135095),(203,115461137539186),(204,102816485294234),(205,11812552750),(206,549502383840256055),(207,7969808679346279465096),(209,118209782366254),(211,6715128303221482381343),(212,8633607711728930594838),(213,4026990624),(214,531454995955236886),(215,7718420571),(216,6174728224),(217,355825057190502431),(218,102816619552927),(219,120409074057373),(221,932332544376094766),(222,842268248410013742),(226,101167351980078),(229,11812397102),(230,936862535235395630),(231,128104447197230),(232,15436013623),(235,355810761995796494),(236,113810863341614),(238,531472590289027094),(240,127558852730926),(241,1058448728715903022),(242,12483256435),(243,932341891298746414),(245,63229301317719),(255,32439351377949),(256,8188182583),(257,119854687215726),(258,1491001),(259,67078129016879),(261,6752305564330484818070),(263,117659958984814),(264,128656685875318),(265,1053968764561678383),(266,806209208243904534),(267,4353683833213707083798),(268,96217939001497),(270,927844339320504431),(273,216059672625224),(281,842273747042017394),(284,531454995149873177),(286,87971601784878),(289,126458199490670),(294,1058466323385409650),(296,7785057471694914379807),(298,8188223598),(307,121510666289355),(308,15503843374),(310,64878904459323),(311,495447091603677254),(312,130305953980587),(313,109413957820530),(314,63229301055543),(315,8670987648019868508330),(316,1053968770467315830),(317,1058466322848104590),(318,531473140380483606),(319,1053962169773678616),(324,128654806794350),(325,463918595744325646),(326,495439394686681102),(328,129205167054999),(335,13825605713),(336,292184982321312132606376402966),(337,680108418677530662),(345,120410953375858),(347,8634062632476034154611),(358,126456051392551),(360,463919145969926223),(364,1058472919918108786),(365,4538417013268060495894),(377,15704932475),(383,127006882013353),(384,1058472919313989746),(387,963870386419859479),(388,1294369),(391,896281202939060246),(392,14697775193),(397,1058455326389821582),(401,50032745603101),(408,87421510402193),(409,1053962171786944566),(412,47833453879321),(413,5302198304),(414,120410080534685),(418,3800421135787424604191),(419,120410080764061),(420,549504031027224607),(422,69521130654046725679284274),(423,118208171557009),(425,101717107900569),(427,129208120270962),(429,15436898419),(430,15705333875),(435,1017933926738837618),(439,134704737992760),(440,60148413452881787332517935),(444,481939042305957930),(449,1058470171944542378),(450,1062978719843836079),(457,1753177),(460,391843957598109727),(468,113811266068646),(469,14631010397),(470,134705409581170),(473,8338914727845095194738),(474,134155586650226),(487,15436013683),(490,100065759387671),(491,126458199982199),(493,1058466322848489614),(497,15704481907),(498,14630740083),(500,3874275662226906292271),(503,10469482555),(514,12685107368),(516,102816283877533),(517,118205755318287),(522,195166803992623),(525,113261912113209),(527,102264782405665),(528,213310893555784),(529,222656742391880),(531,119311441690777),(532,3691397158),(535,396364600662482975),(538,102816619053134),(541,981870490338172944),(542,1753207),(543,96768768680081),(549,112711351361651),(551,4353683833213707083801),(552,15704998011),(559,14026506272),(561,10604478497),(562,102816619290738),(564,15503999119),(566,102265051111506),(570,1053962173465026702),(572,1035945568885145632),(573,119857371365409),(574,66194370752548790237134870),(575,119859250643054),(577,113260301500449),(579,118211392823446),(580,14831771680),(582,120410953392282),(585,842273746773524594),(588,126458199466099),(589,67078129041455),(595,70730204155713530868023338),(597,10201202720),(601,113260301246479),(602,124259244089458),(604,126457662332999),(606,1058473471284658290),(609,14362271859),(610,127005338452127),(619,8634058125026035843231),(620,1017933376915914866),(622,127008090284185),(631,1040433780786192499),(632,14497276047),(636,113261912449102),(639,102816686727282),(647,15436791927),(648,15705358447),(650,14362787959),(651,15436529783),(652,129208187412594),(654,120410617389210),(656,981902377316769872),(657,120411020517490),(661,932341340871843994),(665,120410617757896),(667,986391133402873998),(668,127007553347743),(671,30789547065375),(672,4058499894839288782862),(683,986406526230118514),(684,118211393175694),(685,124257364779122),(686,1058472919582457970),(687,120410952818802),(688,9039972078437486870642),(691,1040434328931033134),(692,113810192195734),(693,1058466322848465038),(694,977382834770772112),(695,47832447107103),(699,34760712756848120325087279),(701,108861315989585),(705,842273747041992818),(706,1058473471284396146),(707,9664077871),(711,113810661957786),(712,842273197286178931),(714,14430126247),(717,8338910223695779127410),(718,118211594494102),(728,129207314784410),(730,127007485976746),(732,118211660963899),(737,47832447205407),(742,4353895519991131004953),(744,126454441230369),(745,129207784661197),(746,129207784562893),(749,120409073991837),(753,6980034615),(754,4353683833214512390166),(755,15571149026),(757,15503999159),(761,531473140380483654),(767,1058466873409683661),(769,100616052662417),(771,10738720922),(772,102815075917981),(774,113810192195737),(775,113810125070489),(788,15638143144),(791,120960976576587),(801,972895730301067417),(805,127008761258150),(815,127008090284191),(818,87971601793039),(821,127008090284215),(829,788217356501598353),(832,1062970472500002995),(833,129207314809039),(838,113810125045910),(843,127008761307319),(844,127558852665527),(849,8043744274978978783249),(850,824246703410585742),(851,15638143153),(855,15436726383),(859,118211392749710),(869,15638077608),(870,1884279),(877,14362542169),(885,10604380193),(887,10671562897),(888,101717040857255),(889,121510666354899),(891,129207784399021),(897,127008760987814),(910,118209849516198),(911,102816485359770),(912,8486430115490425069607),(913,128658296397871),(920,30239724142609),(923,128656685785135),(933,129206173704365),(937,391843957598208031),(938,15705161839),(939,126456051982451),(940,12215058489),(941,128655075237994),(942,4243161012903638130719),(944,1053962173397557326),(945,13825335343),(947,100616455241785),(948,3758489631),(950,10470162465),(951,128658095661223),(953,15705260155),(956,119858982215770),(958,1053968771272630374),(960,1245217),(962,1491063),(972,968390482211307670),(979,14631256187),(980,113259361976353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x12420fdc52b0921 0xe1424840cb8196 0x8362da849083fb 0x124210cc2190921) (w 0xc6c248421b887e 0x88626b8490843f 0x1242105c20b0921 0xea424841b5836a)) (q (w 0x8a61488490844b 0x1242118c4c50921 0x19ec24841018202 0x87610e8490846b) (w 0x1242025c04b0921 0x4d424840d381a6 0x21e0438490826b 0x130208dc11b0921))) (q (q (w 0x8c240423b806a 0x13400a8224848b 0x46c096817501a6 0xd6c2ea8265028e) (w 0x38c2bd84aa81a7 0x58c061801501c2 0x560c981670396 0x11c0e4815d07de)) (q (w 0x12b40e8811502de 0x1e02070c3e5048a 0x34c07080c70c1a 0x74404840d3848a) (w 0x107a048c0d30d5e 0x1322069c0c7047a 0xfb40c084c1004e 0x91425681d1022a)))) (q (q (q (w 0x183c051821881c3 0x178c1b0833908c2 0x13340c084c1004e 0x1e02013c24501c2) (w 0x9c051c0c7047a 0x5bc03a4027848a 0x1d405287a680eb 0xcf203ac0270122)) (q (w 0x3243d3809304ca 0x914013807503a2 0x5941c08532804f 0xecc03e85950b3a) (w 0x1e9c02084ad0b72 0xa7c377819480eb 0xc4403a84c10152 0x2440e881150f4e))) (q (q (w 0x9140d280270d5e 0xdc203ac2450146 0xecc03e82e906a2 0x1e9c25681a50b72) (w 0x1bbc0b584cc814b 0x29426080a9053e 0x133435781d10622 0x24407682450f4e)) (q (w 0x2460d28075004e 0x29635781d10935 0x1e9c22680990179 0x37423080a50126) (w 0x244063824501be 0x11ba013c02700ea 0x50c266407583fe 0x24e02080c08123))))) (q (q (q (q (w 0x1202052c269004d 0x58a054c027004a 0x43c02081e10d4e 0x2a601380a90cbe) (w 0x120404c8235023d 0x2660138025014a 0x130404c81c900e9 0xec00a4075895a)) (q (w 0x1304240811f0392 0x11b40138025014a 0x130403a84c90556 0x50408a40158152) (w 0x940c88015079a 0x21413a403b804e 0x5600a803b01a6 0x672010c5870041))) (q (q (w 0x7241f381930aee 0x9b200ac4ad002a 0x12041e684ad010a 0x5600a8027004a) (w 0x9c01dc357029d 0x77c0d54075802a 0x192c07c81150852 0xf3403985d30456)) (q (w 0x694013801506ae 0xf3423f81c9095a 0x3cc1ba851880e7 0x136415a818b044e) (w 0xd5c3b181470232 0x5403a807300c6 0x1572039c1a5004e 0x4ac2f3408584ee)))) (q (q (q (w 0x67c378409986ae 0xf3407c82a3011e 0x5404c8073018e 0x4f2052c1a5004e) (w 0x3cc078813b0ac2 0x1d41ab80a50e06 0x1d60d28027002a 0x1d40e0806f011d)) (q (w 0x120405d80dd08c2 0x1cc01a80c7004a 0x5601380150132 0x452012c35d0105) (w 0x1444100402782e6 0xd600a8451002a 0x5410082690ea9 0xd41e68015004e))) (q (q (w 0xd41f584d0806b 0x1e200ac4ad002a 0x5412284a100f6 0x27c10581d8806b) (w 0x914250807b0216 0x54250406f802a 0x121c0b7824280e7 0x1cc00c824500f6)) (q (w 0x1d616c806f80de 0x1bc03984ef0489 0x3a203ac07300ea 0x1dbc34c823f0086) (w 0x1d4039869700f6 0x1ada037c06f048a 0x4fa03ac04300fa 0x79403780350ec6)))))) (q (q (q (q (q (w 0xd6039824509de 0x7140df81850095 0x914085807b0082 0x542025c03500e6) (w 0x114408a407386ae 0xa34000842080f3 0x974137805b057a 0x39c02c81b10be6)) (q (w 0x1e9c26083930972 0x1b3408a833b000e 0x5425084b7099a 0x1bc0258763006a) (w 0x161c01781308003 0x97c191846f003a 0x2cc03184c909a2 0x12dc25680150942))) (q (q (w 0x1cc250401d80de 0x1bc3b18079002a 0x12c000801d087a 0x128403d8245006a) (w 0x180a000c245002a 0x12840118481018e 0x113200ac0150002 0x6000801501be)) (q (w 0x11f403280410189 0x410280ac802b 0x4e42ed8463003b 0x8e00080cb0002) (w 0xcbc28e82710d01 0x26c1048347036e 0x8c07e40358002 0x1644000404b8eae)))) (q (q (q (w 0x16e0c3800080b3 0x2037c1390001 0x7bc0004073813a 0x20e04b800080f3) (w 0x204bc1f10001 0x7cc000409b83ea 0x27e1048000813b 0x2052c1f70001)) (q (w 0x4cc00040a98312 0x2ce0f48000815b 0x205ec1ed0001 0x13fc00040c18926) (w 0x3760bc800081a7 0x2058c0b10001 0x176c00040df837a 0x38e38f800081c3))) (q (q (w 0x2073c55b0001 0x182400040e982a6 0x3e62c1800081e3 0x207ec1e30001) (w 0x7f400040cb8196 0x4660b080008217 0x208dc4350001 0x1bdc000412b880a)) (q (w 0x4c60a28000825b 0x2099c4090001 0x9cc000413988ca 0x4f610f80008277) (w 0x20a1c1b50001 0x2ac00041458b36 0x51e11480008157 0x20a8c1990001))))) (q (q (q (q (w 0x404000408b8116 0x54e2b380008203 0x20aec2330001 0x18400041618a6e) (w 0x46008800080c3 0x3da000c21d0001 0x37e06f816382ee 0x8c09bc517026d)) (q (w 0x5ae0b8821a82cf 0x1d4a025c04b0021 0x5f42508481040a 0x59c02584c105e6) (w 0x21c055404b8046 0x436028810c810f 0x43405483670485 0x12c02883590a22))) (q (q (w 0x1dcc09b40238046 0x11d2025c02300de 0x58a022c1d9008a 0x74022410d80b6) (w 0x120209bc04b0046 0x128411d847b0eba 0x25a0b1c23b05da 0x27c05c8135021a)) (q (w 0x11205cc4630dd6 0x4dc0b180b90046 0x3fa022c0230096 0x1abc28b8023003a) (w 0x10bc240401d808a 0x174424182ed045e 0x11400e84a10476 0x1161ad80b0803b)))) (q (q (q (w 0x2c4025c0870039 0x282043c02306b6 0x1bc04380f902ba 0x9e2043c01d0046) (w 0x21c07a83cf0096 0x512025c01d0046 0xd6402580a90346 0x7600e8023010e)) (q (w 0x8e039806f00b1 0x6ec0028489062d 0x7408080730982 0x4040118073056e) (w 0x7ec15b404b803a 0x1cc011804b018e 0x30a011c01d0202 0x7340a3817b009a))) (q (q (w 0x11c0a6813d0232 0x1bc085804503ce 0x7ac264404586b6 0x8c02284c10a22) (w 0x1b6a011c01d0202 0x5403981010432 0x1cc08084c10a1e 0x31c0494015803a)) (q (w 0x5600e8073002a 0x15a400a81010a41 0x4f40e68299028e 0xfda022c01d008e) (w 0x3dc1c6874b04ce 0x4ac04b805b075a 0x11405880410232 0x8c00e806f0336))))))) (q (q (q (q (q (q (w 0x1e426c4045802a 0x40400981bb06b2 0x5402282210306 0x90a011c01d0046) (w 0x11401181170202 0x1a8c21d4047803a 0x20c377823d0362 0x8bc19c827f0432)) (q (w 0x11c19987610efa 0x8c00a81010982 0x74051801d008a 0x540a1801c802b) (w 0x760a880de802b 0x3da011c05b01c5 0xa22022c0ad02d6 0x9400a4047805a))) (q (q (w 0x12e1348014804b 0x3f40258755008d 0x3f43aa8288808f 0xde43bc404d8096) (w 0x14543ad84f902da 0xfcc1da8351009a 0x12c023809d01fa 0x92023c0a5025e)) (q (w 0xf8c012c21100de 0x72a026c02d00de 0x21e05b824105fe 0x1bac049c11f0981) (w 0x3a41348045010e 0x54059804d00b6 0x13602c8045808e 0x26c0a4810f02bd)))) (q (q (q (w 0xbfa043c015008a 0x3dc00e8103001e 0x134023805b010e 0x179200ec045002a) (w 0xbcc012404580ca 0xb4037801d00f2 0x7840e78628804b 0xbcc10785230abe)) (q (w 0x4037801d00f2 0x11e01280150096 0x53c1a884a70229 0x7403c82f3025e) (w 0x54025800100de 0x5200ec047004a 0x24a012c01d041a 0x3c1b486a709e2))) (q (q (w 0x43c0cd8165006e 0x9600a801d004a 0xda40ea86a7011d 0xc06d805f05fe) (w 0x59401b800b001e 0x94063819b021e 0xe065801d002a 0xbfa000c0010229)) (q (w 0x53c06280dd0026 0x5405680f70082 0xc00a82310006 0x2c0a980228017) (w 0x2005c003002a 0x8c403c82f304d2 0x5400581530076 0x50c00181010a2a))))) (q (q (q (q (w 0x118c03440018006 0x272001c1f9013e 0x322001c003031a 0x562005c0010eae) (w 0x3e00080fb07f6 0xcc13d841b0ed1 0xf8c1f2800f0056 0x2c26684810002)) (q (w 0x5c024825a801f 0xbf400f819f046e 0x8e410b846100ca 0x15bc260848d0456) (w 0x3cc0898373040a 0x161c2d884cd01f6 0xf941f187570002 0x120400780030016))) (q (q (w 0xa840ee40038942 0x4e1328558801f 0x56c00980fb08f1 0x4bc0ab85870072) (w 0x41c186830532 0x8b412885328027 0x102c2b583db0982 0xd6c13280130056)) (q (w 0x4e1f283fb0eae 0x6b41d284b903b9 0x1d5c00084cd01f6 0x1304036800b0026) (w 0x19421382e4802b 0x81411c821708c2 0xc4c25b81b3045a 0x56c097838904ba)))) (q (q (q (w 0x5420584cd01f6 0xfec3ab80010ba6 0xc00583e50026 0x84c250848106b6) (w 0x2001c0010eae 0x2e1e983e3004e 0xf8c01682070001 0x2005c00b093e)) (q (w 0xdbc1fb401381a2 0x16c422580bd09ba 0x118405a838b0656 0xf4c032806707ca) (w 0xf7c12483e8802b 0x17941d1817f05b6 0xf4c1af80150a7e 0xf4c00982050002))) (q (q (w 0x56001800b0902 0xf7c1ee82f107d1 0x1d4c29f83a302fe 0x1304102801787a6) (w 0xc1af8013002a 0x4e000848107a6 0xf4c02b83e50061 0x1204001800b0002)) (q (w 0x72400b400b8026 0x2c260848106be 0x401880010006 0x1284240801307a6) (w 0x19ac08380948007 0x2e26081110102 0x64a009c03501c1 0x9f407780650ece)))))) (q (q (q (q (q (w 0x10b408e83a1077a 0xc9c19282230846 0x12dc1af81b10676 0x2c16783930222) (w 0xc009846f0002 0xf1c0008763022a 0x43b182548017 0x452005c00b07ca)) (q (w 0x43b18003000e 0x18ba003c00b079e 0x13341a282d10912 0xf9425b84c10726) (w 0x454003800b0002 0x1c24c80010ec6 0xf4003c4810016 0x15c0c7400b8006))) (q (q (w 0x1c00584c3002b 0xd74067400b8006 0xc00380190016 0xc0038019027e) (w 0x5cc00a80068017 0x2c000816f0006 0xc2400180070156 0xf4403982028007)) (q (w 0xd741c08058800f 0x163c021829706d6 0x352005c003047e 0x8ea002c68d000a) (w 0xd3c0104007800e 0x11f200ac0030002 0x75a00bc02d07aa 0x5c3778587005e)))) (q (q (q (w 0x12dc00a84c10726 0xc0008059025e 0xc002802d0406 0x1cc00d4005805a) (w 0x15b2002c003000a 0x34278871d0026 0xac1f280af07ca 0xf1c08a84b7053e)) (q (w 0x1a3406280bf0662 0x16002800300f6 0x1403981af0991 0x1d405540058006) (w 0x14e2005c0030016 0x1cc04183ab08be 0x143b1816f0016 0x181a002c0030002))) (q (q (w 0x140638003000e 0x115a001c0050282 0x3a002c721024a 0x5542294007845e) (w 0x42005c5e5069a 0xb341cc400d8006 0x3e3ac84810942 0x3dc084830f0601)) (q (w 0x3c1ab80e7025a 0x130418385150db6 0x3e0018001001a 0x5600183570bd5) (w 0x130426686cd0b99 0x46c008848108c2 0x3e00780150006 0x5622b81c7092d))))) (q (q (q (q (w 0x41a4804f0941 0x1c22e40178006 0x1272003c001038e 0xd24003845302aa) (w 0x1d6409040078002 0x41a482f302fa 0x5f402284a08033 0x1d6408a82f300a6)) (q (w 0x6e00180010e6e 0xc1c25b8759002d 0x5e3c2800f0036 0x1943cc82b301fd) (w 0xd6425a87370032 0x4001800f002e 0x5422740198942 0x6422b84970e42))) (q (q (w 0x5c28b80170002 0x3640be800a802b 0x13040008349000e 0x125a003c3d7060e) (w 0xc1c1eb8007000a 0x3c0008017002a 0x14410840058902 0x10f2002c00f000a)) (q (w 0x160028007801a 0x155a005c00300c5 0x4c200ac07300fa 0x5e001807300f6) (w 0x6e4082876f0295 0x21200cc07f0182 0x58406284d900f2 0xc1ab8469011a)))) (q (q (q (w 0x6c0ca84a08037 0x7600684c1000a 0xf5407f807308f9 0x130428a87810db6) (w 0x43b1801d001a 0x5c002401d800a 0x1bcc1fb4017803a 0x4ac0d0819706fa)) (q (w 0x6e408281db00c2 0x340a2807b0182 0x7405480050116 0x1200fc0170006) (w 0xc00e80a90032 0x14099801f01ae 0x5c001801d0152 0x126c10a80d8800b))) (q (q (w 0x128400bc00102e6 0x1d6400783070982 0xa0408d800d0a2a 0x932007c003000a) (w 0x48c36540198006 0x14e411f84bd0602 0x1ac0d4401d8006 0xf3400e800d0982)) (q (w 0xa0408d800f0942 0x5cc2308003000a 0x3c0028001003a 0x3c00a8008803f) (w 0x29c26640098006 0x242608001003e 0x7c00080ed08c2 0xc00282810236)))))))) (q (q (q (q (w 0x14140811b0942 0x5bc04840058006 0xd540e184148013 0xb3400483990a82) (w 0x5bc00184810966 0xc29140098002 0x5600c803e801f 0xa94047805501d5)) (q (w 0x16143258129024e 0x3dc04684690212 0x4b42e980e70052 0xd5c00580990176) (w 0x4e00980050006 0x3c213832b0bfd 0x3e00280030566 0x128426085170011))) (q (q (w 0x541bb8013001e 0x3e1a980d28013 0x2400280030116 0x13240d384c08013) (w 0xc24080110726 0xc00740098012 0xc004808b000a 0xc03b40098612)) (q (w 0x72400b400f800a 0xfe400784c100da 0x3c3c28114801f 0x1284004800102e6) (w 0xbcc0be85c2801f 0x145c0008723022a 0x3c004800d0982 0x126a007c4810942)))) (q (q (q (w 0xc08d839b000e 0x2400780510002 0x74005801a800f 0x161c0c94009800e) (w 0x48403280bf01ca 0x1400084a1040a 0x24179817d07f2 0x243b9800700e6)) (q (w 0x3e37780048017 0x2c00685150935 0x26000800902e6 0x31c07886ef0ed9) (w 0x2600380050012 0x1132005c00f000d 0x400584a10e62 0xa2c04186648003))) (q (q (w 0x1743b687a9053e 0x31c11d80cd0016 0x2400380050002 0x51404583588003) (w 0x44435280890c86 0x74c07b81390276 0x4c40dc816900e6 0x405480710182)) (w 0x28003000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h48 h56 h67 h95 h126 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u32 := (R (R (R Z4075 u56 56) u96 96) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u32 Z1512 32),(R u63 Z3241 63),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨(R u67 Z558 67),Z1958,(R (R Z3977 u56 56) u120 120),(R u67 Z558 67)⟩,⟨(R u67 Z949 67),(R (R Z2272 u112 112) u124 124),(R u67 Z949 67),(R u67 Z949 67)⟩,⟨Z1248,Z2745,Z1248,Z1248⟩⟩,⟨⟨Z186,(R (R (R u32 Z1631 32) u64 64) u160 160),Z3632,Z186⟩,⟨(R (R Z666 u69 69) u73 73),Z2041,(R (R Z4046 u56 56) u120 120),(R (R Z666 u69 69) u73 73)⟩,⟨(R u82 Z998 82),(R u48 Z2331 48),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),Z2918,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u67 Z343 67),(R u67 Z1792 67),Z3901,(R u67 Z343 67)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2145 98),(R (R Z4120 u56 56) u120 120),(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z1087 18),(R u63 Z2396 63),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1394,(R u126 Z2997 126),Z1394,Z1394⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1881,(R (R Z3936 u56 56) u120 120),(R (R Z509 u66 66) u73 73)⟩,⟨Z804,(R (R Z2217 u111 111) u123 123),Z804,Z804⟩,⟨(R (R Z1179 u95 95) u119 119),Z2600,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1456,(R (R (R u60 Z3096 60) u64 64) u188 188),Z1456,Z1456⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u126 Z1536 126),(R u63 Z3245 63),(R u67 (R u65 Z118 65) 67)⟩,⟨Z610,(R Z1982 u167 167),Z4022,Z610⟩,⟨(R u67 Z953 67),(R Z2297 u173 173),(R u67 Z953 67),(R u67 Z953 67)⟩,⟨Z1274,(R (R Z2752 u119 119) u125 125),Z1274,Z1274⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u98 Z1739 98),Z3756,(R (R Z298 u66 66) u69 69)⟩,⟨Z701,Z2064,Z4055,Z701⟩,⟨(R u82 Z1011 82),(R u126 Z2361 126),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1364 u155 155),(R Z2938 u185 185),(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨Z388,(R u34 Z1813 34),Z3912,Z388⟩,⟨(R u48 Z781 48),(R u98 Z2154 98),(R (R Z4129 u56 56) u120 120),(R u48 Z781 48)⟩,⟨(R u82 Z1113 82),(R u63 Z2402 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R u63 (R u60 Z3023 60) 63),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩⟩,⟨⟨Z519,(R (R Z1901 u69 69) u97 97),Z3950,Z519⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z2222 u111 111) u123 123),(R (R Z826 u96 96) u112 112),(R (R Z826 u96 96) u112 112)⟩,⟨(R u32 Z1184 32),(R (R Z2645 u119 119) u123 123),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1478,(R u63 Z3138 63),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u63 (R u32 Z1562 32) 63),Z3318,(R u67 (R u65 Z128 65) 67)⟩,⟨Z618,(R Z2006 u111 111),(R (R Z4030 u56 56) u120 120),Z618⟩,⟨(R u67 Z963 67),Z2309,(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R u18 Z1293 18),(R u63 Z2817 63),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z316,Z1777,Z3848,Z316⟩,⟨Z722,Z2096,Z4104,Z722⟩,⟨Z1038,(R u126 Z2374 126),Z1038,Z1038⟩,⟨Z1370,Z2958,Z1370,Z1370⟩⟩,⟨⟨Z401,(R u98 Z1836 98),Z3919,Z401⟩,⟨(R u48 Z786 48),(R Z2191 u171 171),(R (R Z4158 u56 56) u120 120),(R u48 Z786 48)⟩,⟨Z1126,Z2488,Z1126,Z1126⟩,⟨Z1423,(R u63 Z3030 63),Z1423,Z1423⟩⟩,⟨⟨Z544,(R u34 Z1916 34),Z3963,Z544⟩,⟨(R u82 Z906 82),(R u60 Z2231 60),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1211,(R (R (R Z2694 u114 114) u120 120) u124 124),Z1211,Z1211⟩,⟨(R (R Z1495 u95 95) u125 125),(R u128 (R u126 Z3215 126) 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u63 Z1573 63),Z3491,(R u67 Z172 67)⟩,⟨Z648,Z2011,Z4039,Z648⟩,⟨(R u18 Z982 18),(R (R Z2326 u111 111) u125 125),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u82 Z1319 82),(R u63 Z2824 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u67 Z333 67),(R u67 Z1782 67),Z3895,(R u67 Z333 67)⟩,⟨Z752,(R (R Z2115 u73 73) u97 97),Z4111,Z752⟩,⟨Z1064,(R u63 (R u48 Z2388 48) 63),Z1064,Z1064⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z405,(R u98 Z1841 98),Z3929,Z405⟩,⟨(R u48 (R u32 Z793 32) 48),Z2198,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1154 u151 151),(R (R (R Z2537 u81 81) u97 97) u114 114),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R (R Z1445 u96 96) u124 124),(R u63 Z3037 63),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩⟩,⟨⟨Z548,(R u98 Z1938 98),Z3970,Z548⟩,⟨Z917,(R u60 (R u48 Z2242 48) 60),Z917,Z917⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z2726 u181 181),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1500,(R u63 Z3237 63),Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u32 Z1514 32),(R u63 Z3242 63),(R u67 (R u65 Z115 65) 67)⟩,⟨(R Z588 u140 140),Z1961,Z3978,(R Z588 u140 140)⟩,⟨Z950,(R (R Z2274 u112 112) u124 124),Z950,Z950⟩,⟨Z1262,(R (R Z2747 u119 119) u125 125),Z1262,Z1262⟩⟩,⟨⟨Z287,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3633,Z287⟩,⟨(R (R Z669 u69 69) u73 73),Z2044,Z4047,(R (R Z669 u69 69) u73 73)⟩,⟨(R u82 Z1000 82),(R u48 Z2333 48),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1334 82),Z2919,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u67 Z344 67),(R u34 Z1800 34),Z3902,(R u67 Z344 67)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2148 98),Z4121,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R u63 Z2398 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u32 Z1395 32),(R u126 Z2998 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1886,Z3940,(R (R Z510 u66 66) u73 73)⟩,⟨Z805,(R (R Z2219 u111 111) u123 123),Z805,Z805⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2620 u179 179),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1470 u157 157),(R u63 Z3135 63),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u126 Z1546 126),(R u63 Z3246 63),(R u67 (R u65 Z125 65) 67)⟩,⟨Z612,(R Z1983 u167 167),Z4023,Z612⟩,⟨(R u67 Z960 67),(R Z2299 u173 173),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R (R Z1282 u73 73) u81 81),(R u126 Z2787 126),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z300,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3765,Z300⟩,⟨Z706,Z2076,Z4060,Z706⟩,⟨(R u82 Z1012 82),(R u126 Z2363 126),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z1366 u155 155),Z2946,(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨Z395,(R u98 Z1826 98),Z3913,Z395⟩,⟨(R u32 Z783 32),(R u98 Z2157 98),Z4153,(R u32 Z783 32)⟩,⟨(R u82 Z1114 82),(R (R (R u48 Z2458 48) u64 64) u176 176),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u60 Z1404 60),(R u63 (R u60 Z3024 60) 63),(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨Z522,(R (R Z1903 u69 69) u97 97),Z3951,Z522⟩,⟨(R (R Z827 u96 96) u112 112),Z2223,(R (R Z827 u96 96) u112 112),(R (R Z827 u96 96) u112 112)⟩,⟨(R u32 Z1187 32),(R (R Z2646 u119 119) u123 123),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1479,(R u63 Z3139 63),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u63 (R u32 Z1563 32) 63),Z3328,(R u67 (R u65 Z129 65) 67)⟩,⟨Z628,(R (R Z2008 u111 111) u119 119),Z4031,Z628⟩,⟨(R Z965 u81 81),Z2320,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u18 Z1297 18),(R u63 Z2820 63),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z320,(R u67 Z1779 67),Z3854,Z320⟩,⟨Z723,Z2102,Z4108,Z723⟩,⟨Z1051,(R u126 Z2375 126),Z1051,Z1051⟩,⟨Z1375,(R (R Z2959 u123 123) u125 125),Z1375,Z1375⟩⟩,⟨⟨Z402,(R u98 Z1837 98),Z3923,Z402⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z2193 u171 171),(R (R Z4162 u56 56) u120 120),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1129,Z2499,Z1129,Z1129⟩,⟨Z1428,(R u63 Z3031 63),Z1428,Z1428⟩⟩,⟨⟨Z545,(R u98 Z1932 98),Z3964,Z545⟩,⟨(R u82 Z907 82),(R u60 Z2233 60),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1214,(R (R (R Z2695 u114 114) u120 120) u124 124),Z1214,Z1214⟩,⟨(R (R Z1496 u95 95) u125 125),(R u128 (R u126 Z3216 126) 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u32 Z1617 32),Z3495,(R u67 Z175 67)⟩,⟨Z654,(R u48 Z2013 48),Z4040,Z654⟩,⟨(R u18 Z983 18),(R (R Z2328 u111 111) u125 125),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u82 Z1323 82),(R u63 Z2826 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z334,Z1789,Z3896,Z334⟩,⟨Z761,(R (R Z2116 u73 73) u97 97),Z4114,Z761⟩,⟨(R (R Z1070 u69 69) u81 81),(R u63 (R u48 Z2390 48) 63),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R Z1391 u123 123),Z2965,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u1 Z421 1),Z1850,Z3930,(R u1 Z421 1)⟩,⟨(R u48 Z795 48),Z2200,(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R Z1155 u151 151),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R u60 Z3092 60) u64 64) u188 188),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨(R u67 Z555 67),(R u98 Z1942 98),Z3971,(R u67 Z555 67)⟩,⟨Z935,Z2253,Z935,Z935⟩,⟨(R (R Z1234 u96 96) u120 120),Z2732,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u32 Z1501 32),(R u63 Z3238 63),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u126 Z1533 126),(R u63 Z3243 63),(R u67 (R u65 Z116 65) 67)⟩,⟨(R Z590 u140 140),Z1964,Z4017,(R Z590 u140 140)⟩,⟨(R u67 Z951 67),(R (R Z2275 u112 112) u124 124),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨Z1265,(R (R Z2748 u119 119) u125 125),Z1265,Z1265⟩⟩,⟨⟨Z288,(R u98 Z1735 98),Z3639,Z288⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z2058 u112 112) u120 120),Z4053,(R (R Z670 u69 69) u73 73)⟩,⟨(R u82 Z1007 82),(R u48 Z2342 48),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1341,Z2931,Z1341,Z1341⟩⟩,⟨⟨(R u67 Z345 67),(R u34 Z1811 34),Z3906,(R u67 Z345 67)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2151 98),Z4127,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R u63 Z2399 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u32 Z1399 32),(R (R Z3015 u114 114) u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨Z512,Z1892,Z3943,Z512⟩,⟨Z808,(R Z2220 u123 123),Z808,Z808⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1471 u157 157),(R u63 Z3136 63),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u63 (R u32 Z1557 32) 63),(R (R (R u63 Z3247 63) u64 64) u191 191),(R u67 (R u65 Z126 65) 67)⟩,⟨Z613,(R Z1984 u167 167),Z4024,Z613⟩,⟨Z961,(R Z2300 u173 173),Z961,Z961⟩,⟨(R (R Z1285 u73 73) u81 81),(R u126 Z2788 126),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z308,Z1746,Z3794,Z308⟩,⟨Z715,Z2091,(R (R Z4061 u56 56) u120 120),Z715⟩,⟨Z1021,Z2364,Z1021,Z1021⟩,⟨(R Z1367 u155 155),Z2947,(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩,⟨⟨Z399,(R u98 Z1827 98),(R (R Z3914 u56 56) u120 120),Z399⟩,⟨(R u48 Z784 48),(R u98 Z2160 98),(R (R Z4154 u56 56) u120 120),(R u48 Z784 48)⟩,⟨(R u82 Z1115 82),(R (R (R u48 Z2459 48) u64 64) u176 176),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R u63 (R u60 Z3025 60) 63),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩⟩,⟨⟨Z531,Z1905,Z3956,Z531⟩,⟨(R (R Z829 u96 96) u112 112),(R u60 (R u48 Z2229 48) 60),(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R u32 Z1190 32),Z2647,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1481,(R u63 Z3140 63),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u63 Z1571 63),Z3488,(R u67 (R u65 Z130 65) 67)⟩,⟨Z634,(R (R Z2009 u111 111) u119 119),Z4034,Z634⟩,⟨Z970,(R (R Z2323 u111 111) u125 125),Z970,Z970⟩,⟨(R u18 Z1305 18),(R u63 Z2821 63),(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨(R u67 Z331 67),Z1780,Z3866,(R u67 Z331 67)⟩,⟨Z724,(R (R Z2112 u73 73) u97 97),Z4109,Z724⟩,⟨Z1053,(R Z2377 u112 112),Z1053,Z1053⟩,⟨(R Z1388 u95 95),(R (R Z2960 u123 123) u125 125),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z403,(R u98 Z1839 98),Z3924,Z403⟩,⟨(R u32 Z789 32),(R Z2195 u171 171),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨Z1136,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1136,Z1136⟩,⟨(R (R Z1442 u96 96) u124 124),(R u63 Z3035 63),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨(R u67 Z546 67),(R u98 Z1936 98),Z3965,(R u67 Z546 67)⟩,⟨(R u82 Z910 82),(R u60 (R u48 Z2235 48) 60),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z2699 u114 114) u120 120) u124 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u128 (R u126 Z3217 126) 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z184,(R (R (R u32 Z1629 32) u64 64) u160 160),Z3496,Z184⟩,⟨Z660,(R u48 Z2016 48),Z4044,Z660⟩,⟨(R u18 Z985 18),Z2329,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u82 Z1325 82),(R Z2829 u56 56),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z335,(R u67 Z1790 67),Z3897,Z335⟩,⟨(R Z771 u95 95),(R u34 Z2122 34),Z4118,(R Z771 u95 95)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u63 (R u48 Z2392 48) 63),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u60 Z2969 60),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z497,Z1852,Z3934,Z497⟩,⟨(R u48 (R u32 Z796 32) 48),Z2205,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1156,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1156,Z1156⟩,⟨Z1447,(R (R (R u60 Z3093 60) u64 64) u188 188),Z1447,Z1447⟩⟩,⟨⟨(R u67 Z556 67),(R u98 Z1948 98),Z3975,(R u67 Z556 67)⟩,⟨(R (R Z941 u3 3) u17 17),Z2258,(R (R Z941 u3 3) u17 17),(R (R Z941 u3 3) u17 17)⟩,⟨Z1235,Z2733,Z1235,Z1235⟩,⟨(R u32 Z1502 32),(R u63 Z3239 63),(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u126 Z1535 126),(R u63 Z3244 63),(R u67 (R u65 Z117 65) 67)⟩,⟨Z607,(R Z1979 u167 167),Z4018,Z607⟩,⟨Z952,Z2282,Z952,Z952⟩,⟨Z1268,(R (R Z2750 u119 119) u125 125),Z1268,Z1268⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u98 Z1736 98),Z3641,(R (R Z296 u66 66) u69 69)⟩,⟨Z690,(R (R Z2063 u112 112) u120 120),Z4054,Z690⟩,⟨(R u82 Z1009 82),(R u48 Z2344 48),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1363 u155 155),Z2932,(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨Z346,(R u34 Z1812 34),Z3908,Z346⟩,⟨Z777,(R u98 Z2152 98),Z4128,Z777⟩,⟨(R u82 Z1109 82),(R u63 Z2401 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u32 Z1400 32),(R u63 (R u60 Z3019 60) 63),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z518,(R (R Z1900 u69 69) u97 97),Z3949,Z518⟩,⟨Z814,(R (R Z2221 u111 111) u123 123),Z814,Z814⟩,⟨Z1182,(R (R Z2642 u119 119) u123 123),Z1182,Z1182⟩,⟨(R Z1473 u157 157),(R u63 Z3137 63),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u63 (R u32 Z1560 32) 63),Z3317,(R u67 (R u65 Z127 65) 67)⟩,⟨Z616,(R (R Z2005 u111 111) u119 119),Z4029,Z616⟩,⟨(R u67 Z962 67),(R Z2302 u173 173),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2802 u114 114) u120 120),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z310,Z1763,Z3821,Z310⟩,⟨Z720,Z2093,Z4103,Z720⟩,⟨Z1023,(R u126 Z2365 126),Z1023,Z1023⟩,⟨Z1369,Z2948,Z1369,Z1369⟩⟩,⟨⟨Z400,(R u98 Z1828 98),Z3918,Z400⟩,⟨(R u32 Z785 32),Z2170,Z4155,(R u32 Z785 32)⟩,⟨(R u82 Z1121 82),(R (R (R u48 Z2460 48) u64 64) u176 176),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R u63 Z3029 63),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩⟩,⟨⟨(R u67 Z543 67),(R u34 Z1910 34),(R (R Z3957 u56 56) u120 120),(R u67 Z543 67)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u48 Z2230 48),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1199 32),(R (R Z2670 u50 50) u56 56),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1490,(R u128 (R u126 Z3214 126) 128),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u63 Z1572 63),Z3489,(R u67 Z139 67)⟩,⟨Z647,(R (R Z2010 u111 111) u119 119),Z4038,Z647⟩,⟨(R u18 Z971 18),(R (R Z2325 u111 111) u125 125),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u82 Z1316 82),(R u63 Z2823 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u67 Z332 67),(R u67 Z1781 67),Z3868,(R u67 Z332 67)⟩,⟨Z751,(R (R Z2114 u73 73) u97 97),(R (R Z4110 u56 56) u120 120),Z751⟩,⟨Z1058,(R u63 (R u48 Z2385 48) 63),Z1058,Z1058⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2961 u123 123) u125 125),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z404,(R u98 Z1840 98),Z3928,Z404⟩,⟨(R u48 Z790 48),(R Z2196 u171 171),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R Z1153 u151 151),Z2525,(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R (R Z1443 u96 96) u124 124),(R u63 Z3036 63),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩⟩,⟨⟨(R u67 Z547 67),(R u98 Z1937 98),Z3969,(R u67 Z547 67)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u60 (R u48 Z2240 48) 60),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1232 u96 96) u120 120),Z2700,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u126 (R Z3228 u125 125) 126),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z185,(R (R (R u32 Z1630 32) u64 64) u160 160),Z3500,Z185⟩,⟨(R (R Z665 u69 69) u73 73),(R u48 Z2020 48),Z4045,(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z997 82),(R u48 Z2330 48),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1328 82),Z2912,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z336,(R u67 Z1791 67),Z3900,Z336⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z2134 34),Z4119,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u63 Z2394 63),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2990 u50 50) u62 62),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z498,Z1866,Z3935,Z498⟩,⟨(R u48 (R u32 Z797 32) 48),Z2211,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2594,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1454,(R (R (R u60 Z3094 60) u64 64) u188 188),Z1454,Z1454⟩⟩,⟨⟨Z557,(R u98 Z1949 98),Z3976,Z557⟩,⟨Z948,(R (R Z2270 u112 112) u124 124),Z948,Z948⟩,⟨Z1239,Z2736,Z1239,Z1239⟩,⟨(R u32 Z1503 32),(R u63 Z3240 63),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
