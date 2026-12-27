import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 548875) (lf 62126769446953) (lf 106993846205060452603936802) (lf 133051108442136)) (node (lf 30238650343447) (lf 101717040857240) (lf 133605898215603) (lf 102266795671606)) (node (lf 8117414155484147122316) (lf 598025) (lf 3522847) (lf 126458199326806)) (node (lf 3288670247) (lf 6241820693) (lf 3260771) (lf 3288670247))) (node (node (lf 112711552868493) (lf 133603213631667) (lf 1612345848116297798) (lf 10469900316)) (node (lf 14429708439) (lf 103366643826842) (lf 13872496542763149099064) (lf 113262180548666)) (node (lf 35736342749209) (lf 128657491853515) (lf 3522863) (lf 15704342624)) (node (lf 1400875) (lf 118211661586583) (lf 3539313) (lf 1400875))) (node (node (lf 95668115996815) (lf 12416622741) (lf 108807456308923179341512744) (lf 128653464518686)) (node (lf 17044376608779) (lf 12684992669) (lf 16443482301) (lf 827456)) (node (lf 88521357598865) (lf 113813011087502) (lf 3473729) (lf 15436021862)) (node (lf 3288702989) (lf 119311374647496) (lf 3383707) (lf 3288702989))) (node (node (lf 1269911) (lf 101167352037526) (lf 15906726061) (lf 983075)) (node (lf 120409073901723) (lf 56630687899719) (lf 3211535) (lf 16241279043)) (node (lf 1876149) (lf 12470512453668838203458) (lf 3244369) (lf 1876149)) (node (lf 1360113478899384334) (lf 53332555816989) (lf 133050571571216) (lf 1360113478899384334)))) (node (node (node (lf 4764852231) (lf 97318457409704) (lf 133056343867619) (lf 100066027552796)) (node (lf 47830836371463) (lf 4094124083) (lf 133605831098546) (lf 117659958689846)) (node (lf 1288047087694594062) (lf 15638012103) (lf 3260709) (lf 14362280022)) (node (lf 7046832169) (lf 16443416787) (lf 3424615) (lf 7046832169))) (node (node (lf 25840603750411) (lf 4094074931) (lf 128108608643239) (lf 95668115193886)) (node (lf 48930482233367) (lf 35738222026805) (lf 876635) (lf 12483076154)) (node (lf 53330676293663) (lf 630797) (lf 3359031) (lf 15436914790)) (node (lf 129204361732267) (lf 118211594469526) (lf 3342709) (lf 129204361732267))) (node (node (lf 1187857) (lf 31339772698647) (lf 7315742763) (lf 12214255651)) (node (lf 32437673615371) (lf 1441187618913386528) (lf 3187075) (lf 917568)) (node (lf 319523) (lf 7584096335) (lf 3178821) (lf 16241279088)) (node (lf 11611234445) (lf 6241869851) (lf 95667175669776) (lf 11611234445))) (node (node (lf 1728667) (lf 66524279136309) (lf 1657386792527921200) (lf 11677491246)) (node (lf 51129237069845) (lf 118211393167559) (lf 3277079) (lf 13825212494)) (node (lf 56628540203047) (lf 133605361361107) (lf 3473751) (lf 56628540203047)) (node (lf 96768768688270) (lf 14832853205) (lf 95667712540696) (lf 96768768688270)))) (node (node (node (lf 92919001391241) (lf 63225878470707) (lf 860261) (lf 113260167282716)) (node (lf 10256777044238889312262) (lf 3959840795) (lf 13724904574675183108148) (lf 15369420854)) (node (lf 87971601793174) (lf 1044953874296258696) (lf 3326247) (lf 126458467762266)) (node (lf 11342766217) (lf 16443482325) (lf 3211625) (lf 11342766217))) (node (node (lf 43432789794823) (lf 7852204085) (lf 127558852591782) (lf 10603749406)) (node (lf 119309428072601) (lf 35738221912093) (lf 2007277) (lf 12483166266)) (node (lf 53328528777233) (lf 15906611405) (lf 3522871) (lf 1876080)) (node (lf 128654538801323) (lf 53332287348761) (lf 3449251) (lf 128654538801323))) (node (node (lf 792713258540826760) (lf 1396146674501730326) (lf 129207851638955) (lf 13825064995)) (node (lf 10671595675) (lf 680003) (lf 3293443) (lf 14362001475)) (node (lf 434217) (lf 7583932433) (lf 3293509) (lf 434217)) (node (lf 15906349229) (lf 121510733373595) (lf 9664225296) (lf 15906349229))) (node (node (lf 46731190542357) (lf 66524279136297) (lf 7852679219) (lf 11677728814)) (node (lf 85837127663781805736280084) (lf 117661570236615) (lf 3522841) (lf 128656685744206)) (node (lf 100617059377319) (lf 14698602707) (lf 3318163) (lf 100617059377319)) (node (lf 35737416622125) (lf 14832738461) (lf 10201096216) (lf 35737416622125)))) (node (node (node (lf 2885902347) (lf 12550840499) (lf 1908965) (lf 10469810204)) (node (lf 100615985504407) (lf 103916399648923) (lf 1693419988130267224) (lf 133053121708086)) (node (lf 1318945) (lf 129207314784459) (lf 3359023) (lf 14630715482)) (node (lf 15637815465) (lf 1540279456911474710) (lf 3375473) (lf 15637815465))) (node (node (lf 96217938927759) (lf 12416622771) (lf 62129454243913) (lf 10603986974)) (node (lf 7969822186296669536392) (lf 103916399599773) (lf 1941693) (lf 13825065024)) (node (lf 53330676293657) (lf 113813078204559) (lf 3350935) (lf 1876088)) (node (lf 3288703019) (lf 66526963769417) (lf 3187075) (lf 3288703019))) (node (node (lf 1237141) (lf 828762948696850582) (lf 129207784521898) (lf 1876003)) (node (lf 14698127515) (lf 1745097) (lf 3482023) (lf 1876035)) (node (lf 1482921) (lf 12396644405983100600336) (lf 3260743) (lf 1482921)) (node (lf 26941189316623) (lf 120410617757850) (lf 9664462864) (lf 26941189316623))) (node (node (lf 14295441557) (lf 66524816023577) (lf 13651113095330339110962) (lf 128654538260526)) (node (lf 6936696433977169445004) (lf 1646665) (lf 3408159) (lf 119861129461846)) (node (lf 100067236446375) (lf 7852433491) (lf 3514795) (lf 100067236446375)) (node (lf 35737416622097) (lf 6510288929) (lf 10201333784) (lf 35737416622097))))) (node (node (node (node (lf 1161964990027087878) (lf 62126769446929) (lf 106994141370980030466244642) (lf 10201530392)) (node (lf 47830836387863) (lf 101717040758936) (lf 134156727894226) (lf 12214337590)) (node (lf 8117414157133615890572) (lf 7047159881) (lf 3178789) (lf 128657222615126)) (node (lf 3825541159) (lf 7852433429) (lf 3309923) (lf 3825541159))) (node (node (lf 112161730035853) (lf 16308953267) (lf 1612345848116297766) (lf 133051376877596)) (node (lf 14429905047) (lf 103366643761306) (lf 942187) (lf 117660227125306)) (node (lf 53328528793625) (lf 1679437) (lf 3277107) (lf 917600)) (node (lf 32438747504683) (lf 118761685926086) (lf 3359091) (lf 32438747504683))) (node (node (lf 113260302041231) (lf 16443187381) (lf 108807751456828358694338600) (lf 10604118046)) (node (lf 32437673631771) (lf 35738222010417) (lf 15906611389) (lf 1876032)) (node (lf 88521223381137) (lf 7583948877) (lf 3506497) (lf 15704391786)) (node (lf 7315365933) (lf 119311240331416) (lf 83572547584016) (lf 7315365933))) (node (node (lf 1466519) (lf 100617260679318) (lf 15906480301) (lf 100067235512366)) (node (lf 14698373275) (lf 56630687948871) (lf 3293461) (lf 983107)) (node (lf 125356406571176) (lf 120410953392339) (lf 3342675) (lf 125356406571176)) (node (lf 1360112928808026126) (lf 53332555767837) (lf 9664659472) (lf 1360112928808026126)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 133056612303075) (lf 102265050841116)) (node (lf 47832447049751) (lf 4094124075) (lf 2007157) (lf 119858981978166)) (node (lf 1288047087694561294) (lf 13490512009) (lf 3309861) (lf 14630518874)) (node (lf 7046897705) (lf 14832836821) (lf 3457383) (lf 7046897705))) (node (node (lf 43432789794827) (lf 7852171315) (lf 127008828350631) (lf 100066161770526)) (node (lf 84628054252200188107210772) (lf 35738222026797) (lf 876603) (lf 15369453626)) (node (lf 35736342732825) (lf 14832738507) (lf 3424567) (lf 15704342629)) (node (lf 129205167038635) (lf 1777753) (lf 3252619) (lf 129205167038635))) (node (node (lf 2214731791) (lf 30239992635415) (lf 130307900334283) (lf 12482723875)) (node (lf 50029859659787) (lf 1441187618644951072) (lf 3195139) (lf 16241279040)) (node (lf 352291) (lf 6510206993) (lf 3195205) (lf 983152)) (node (lf 15906218155) (lf 6107586587) (lf 100065222246416) (lf 15906218155))) (node (node (lf 1728691) (lf 35737953558569) (lf 1990771) (lf 113261375242286)) (node (lf 51131384569883) (lf 127007486189767) (lf 3375385) (lf 13825253454)) (node (lf 56628003266567) (lf 14698586323) (lf 3490135) (lf 56628003266567)) (node (lf 96768768655502) (lf 14832853197) (lf 100065759117336) (lf 96768768655502)))) (node (node (node (lf 110511187435657) (lf 11289920815357093109794) (lf 893029) (lf 117658213859356)) (node (lf 10671562903) (lf 3959775259) (lf 16443662549) (lf 126456051843126)) (node (lf 87971601793166) (lf 1663051) (lf 3162411) (lf 128657491050586)) (node (lf 15637749927) (lf 16443416725) (lf 3342697) (lf 15637749927))) (node (node (lf 43433863536647) (lf 4094074901) (lf 127008761233574) (lf 113260301500446)) (node (lf 6789122479188201341064) (lf 11658617006051033448476) (lf 2007261) (lf 133053390143546)) (node (lf 53330676293661) (lf 1062970472097464460) (lf 3440955) (lf 16241279077)) (node (lf 128655344107691) (lf 66526426882121) (lf 3473785) (lf 128655344107691))) (node (node (lf 792721505079378060) (lf 1396146124410372118) (lf 129758144512202) (lf 14362001443)) (node (lf 102815008792731) (lf 811075) (lf 3326211) (lf 14630469699)) (node (lf 434221) (lf 7584096329) (lf 3342661) (lf 434221)) (node (lf 15906218125) (lf 120960977617098) (lf 113259361976336) (lf 15906218125))) (node (node (lf 1243039680132481045) (lf 66524279136281) (lf 64329148424243) (lf 11677769774)) (node (lf 85837127663781805736280076) (lf 126457663258823) (lf 3244315) (lf 13825343566)) (node (lf 127005338443943) (lf 16309215443) (lf 3375457) (lf 127005338443943)) (node (lf 62125695688749) (lf 995415378645057692) (lf 113259898847256) (lf 62125695688749)))) (node (node (node (lf 24740957888523) (lf 133603213615283) (lf 1941733) (lf 15369207836)) (node (lf 118208171548823) (lf 103916399583387) (lf 1693419988130267192) (lf 12214796342)) (node (lf 18144022470681) (lf 129207314800843) (lf 3440943) (lf 827488)) (node (lf 12416524425) (lf 1540279456911376406) (lf 3441009) (lf 12416524425))) (node (node (lf 113810124972175) (lf 12685058227) (lf 66527500755017) (lf 10604027934)) (node (lf 7969822190145161576584) (lf 12685107373) (lf 1810621) (lf 14362001472)) (node (lf 53330676293649) (lf 13893189830) (lf 3375425) (lf 128658296356966)) (node (lf 4094009387) (lf 66526963769369) (lf 3219847) (lf 4094009387))) (node (node (lf 1269909) (lf 101167352135846) (lf 1941613) (lf 15704342563)) (node (lf 120409073885339) (lf 1745101) (lf 3514795) (lf 15435874371)) (node (lf 1876137) (lf 12396716463577138528272) (lf 3359055) (lf 1876137)) (node (lf 25841409253391) (lf 1810525) (lf 126453501706256) (lf 25841409253391))) (node (node (lf 99516339658901) (lf 101717107974297) (lf 134706483716307) (lf 11677859886)) (node (lf 8117288054694580748428) (lf 598087) (lf 3440927) (lf 14362083414)) (node (lf 126455515512999) (lf 7852466261) (lf 3539297) (lf 126455515512999)) (node (lf 62126769446959) (lf 1585320401323098144) (lf 126454038577176) (lf 62126769446959))))) (node (node (node (node (lf 1006706695) (lf 97318524526737) (lf 133606435250403) (lf 86871887822876)) (node (lf 47832447000599) (lf 101716906541208) (lf 134156727894194) (lf 12214362166)) (node (lf 1302559) (lf 7047028745) (lf 3195173) (lf 14362214486)) (node (lf 3825606697) (lf 14564368595) (lf 3342691) (lf 3825606697))) (node (node (lf 1171471) (lf 16308986035) (lf 1612345848116068390) (lf 10469965852)) (node (lf 1253401) (lf 102816283967642) (lf 942171) (lf 119859250413626)) (node (lf 35736342749201) (lf 761933) (lf 3309875) (lf 16241279072)) (node (lf 90068884532266470469812234) (lf 118761685926038) (lf 3277173) (lf 90068884532266470469812234))) (node (node (lf 113261375783055) (lf 12685058197) (lf 128108407095464) (lf 133051511095326)) (node (lf 50029859676187) (lf 1441187618913452080) (lf 134156258083004) (lf 15435874368)) (node (lf 88521290514584) (lf 6510207049) (lf 3522881) (lf 133056611369066)) (node (lf 11879686315) (lf 1794139) (lf 85771570872336) (lf 11879686315))) (node (node (lf 1728663) (lf 1515577) (lf 1067481769849749676) (lf 102266258800686)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 3326229) (lf 117661569302606)) (node (lf 1368103) (lf 133605092925651) (lf 3359063) (lf 1368103)) (node (lf 96218744414351) (lf 53332555702301) (lf 85772107743256) (lf 96218744414351)))) (node (node (node (lf 4764917767) (lf 32439284441139) (lf 1876069) (lf 10469507100)) (node (lf 47832446984199) (lf 4094124059) (lf 66528306159701) (lf 12214599734)) (node (lf 88521357582479) (lf 15638143177) (lf 3326245) (lf 14630559834)) (node (lf 11879653543) (lf 16443449557) (lf 3506535) (lf 11879653543))) (node (node (lf 43433863536651) (lf 4094107701) (lf 127558852821190) (lf 102265185058846)) (node (lf 84628054252200188107210760) (lf 35738222026781) (lf 745531) (lf 126456320278586)) (node (lf 53328528777241) (lf 15906480331) (lf 3473719) (lf 15705350250)) (node (lf 129205167055019) (lf 66526426882133) (lf 3375481) (lf 129205167055019))) (node (node (lf 88520417992841) (lf 1396146674501828646) (lf 130307900334251) (lf 524323)) (node (lf 50031738740763) (lf 581699) (lf 3227907) (lf 983104)) (node (lf 417827) (lf 7583948817) (lf 3227973) (lf 16241328242)) (node (lf 12685025453) (lf 121510733439179) (lf 102264245534736) (lf 12685025453))) (node (node (lf 945853788618670228) (lf 35737953558553) (lf 7852679267) (lf 117659421818926)) (node (lf 51131384569877) (lf 127008023060679) (lf 3424537) (lf 15369617486)) (node (lf 88859811084653856798556166) (lf 16309199059) (lf 3539287) (lf 88859811084653856798556166)) (node (lf 96218677297294) (lf 14832853149) (lf 102264782405656) (lf 96218677297294)))) (node (node (node (lf 1812062219) (lf 102816619602099) (lf 958565) (lf 119857237147676)) (node (lf 12282175639) (lf 11584825526706189451290) (lf 16443662517) (lf 128655075131446)) (node (lf 87971601760398) (lf 120410416455883) (lf 3309867) (lf 14630649946)) (node (lf 12416589993) (lf 1761367) (lf 3244397) (lf 12416589993))) (node (node (lf 43433863667727) (lf 7852236853) (lf 1908841) (lf 117658348077086)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 2007229) (lf 12483231802)) (node (lf 35736342700049) (lf 1695823) (lf 3473723) (lf 16242221170)) (node (lf 128655344124075) (lf 66526426882073) (lf 3506553) (lf 128655344124075))) (node (node (lf 792721505079378056) (lf 101717107957911) (lf 129758144512170) (lf 14630469667)) (node (lf 120407194837147) (lf 11953940565911115726914) (lf 3350935) (lf 786499)) (node (lf 10773348927599370633250) (lf 7583899665) (lf 3162439) (lf 10773348927599370633250)) (node (lf 8707709976289488486540) (lf 120960977617050) (lf 117657408552976) (lf 8707709976289488486540))) (node (node (lf 1243039680132513813) (lf 66524816023605) (lf 7718199347) (lf 15369355310)) (node (lf 103914654638229) (lf 126458200129735) (lf 3391773) (lf 133054732320846)) (node (lf 127005875314855) (lf 16309248211) (lf 3440993) (lf 127005875314855)) (node (lf 35737416622121) (lf 6510321753) (lf 117657945423896) (lf 35737416622121)))) (node (node (node (lf 95118293082253) (lf 16308936883) (lf 2007269) (lf 126454307012636)) (node (lf 118209782161559) (lf 102816351084699) (lf 1693419988130136120) (lf 12482773050)) (node (lf 35736342749213) (lf 119860593524939) (lf 3457327) (lf 1876064)) (node (lf 15637881001) (lf 1540278906820018198) (lf 3457393) (lf 15637881001))) (node (node (lf 113811198713999) (lf 16443154611) (lf 66528037642313) (lf 15369224222)) (node (lf 7969822190145161560200) (lf 12685107357) (lf 16443613405) (lf 14630469696)) (node (lf 88521357631641) (lf 13893189774) (lf 3408193) (lf 15435956326)) (node (lf 7315234859) (lf 119311441764505) (lf 3342715) (lf 7315234859))) (node (node (lf 1466517) (lf 101167352135830) (lf 13429720636300764741676) (lf 917539)) (node (lf 12550660251) (lf 125358554317000) (lf 3547567) (lf 15704342595)) (node (lf 1482925) (lf 1728595) (lf 3457359) (lf 1482925)) (node (lf 1360113478899417126) (lf 53332555817045) (lf 128652524994576) (lf 1360113478899417126))) (node (node (lf 954862087519273109) (lf 101717107875993) (lf 134706483716275) (lf 133052584837166)) (node (lf 8117414157133615939732) (lf 729161) (lf 3473695) (lf 14362124374)) (node (lf 126456052383911) (lf 5973385237) (lf 3162467) (lf 126456052383911)) (node (lf 62125695688721) (lf 1859683) (lf 128653061865496) (lf 62125695688721))))) (node (node (node (node (lf 2617368583) (lf 97318524493969) (lf 128658297356515) (lf 95667980976156)) (node (lf 30238650327047) (lf 1531963) (lf 134156727763122) (lf 113261912113206)) (node (lf 1288047087694594070) (lf 14564270279) (lf 3227941) (lf 133055269191766)) (node (lf 3288670217) (lf 14832804051) (lf 3359079) (lf 3288670217))) (node (node (lf 43432789811215) (lf 3825639475) (lf 1612345298024710182) (lf 10603487262)) (node (lf 31338296188951) (lf 1548349) (lf 942139) (lf 12483035194)) (node (lf 53328528793617) (lf 893005) (lf 3326259) (lf 983136)) (node (lf 102816082665643) (lf 118761685827734) (lf 3309941) (lf 102816082665643))) (node (node (lf 113261375897743) (lf 1499191) (lf 1925227) (lf 10604183582)) (node (lf 50031738724379) (lf 1441187618913452064) (lf 3162371) (lf 15704342592)) (node (lf 88521156264080) (lf 7583948873) (lf 3547567) (lf 15704457322)) (node (lf 12684992683) (lf 6241869907) (lf 86871082516496) (lf 12684992683))) (node (node (lf 1466523) (lf 35737953558581) (lf 7584161841) (lf 11677466670)) (node (lf 33537051025429) (lf 98531217785703672605851654) (lf 3211543) (lf 119860592590926)) (node (lf 30239724216359) (lf 14430150867) (lf 3424599) (lf 30239724216359)) (node (lf 96768768688294) (lf 12839352759550854397980) (lf 86871619387416) (lf 96768768688294)))) (node (node (node (lf 4765048839) (lf 63225610018867) (lf 827491) (lf 10469531676)) (node (lf 10256632915856673923078) (lf 3959840811) (lf 66528306159669) (lf 12214640694)) (node (lf 720663361889681550) (lf 15638012041) (lf 3211559) (lf 15369715802)) (node (lf 12416524455) (lf 14564368533) (lf 3539303) (lf 12416524455))) (node (node (lf 25840603750407) (lf 3825639445) (lf 127558852821158) (lf 10603724830)) (node (lf 119307817394325) (lf 35738221977629) (lf 1702423338423107642) (lf 128655343566906)) (node (lf 35736342732817) (lf 13758980237) (lf 3506487) (lf 917605)) (node (lf 102266259734699) (lf 66526963769431) (lf 3424633) (lf 102266259734699))) (node (node (lf 720655664502898824) (lf 1396146674501828630) (lf 130307900137643) (lf 548899)) (node (lf 10404369013426366930954) (lf 614467) (lf 3285391) (lf 13825065027)) (node (lf 811043) (lf 7584096333) (lf 3260741) (lf 811043)) (node (lf 15906250925) (lf 121510733439131) (lf 9664200720) (lf 15906250925))) (node (node (lf 29139004497941) (lf 66524816023607) (lf 7852679251) (lf 119858445107246)) (node (lf 85835946946058649289785356) (lf 127008023109831) (lf 3490073) (lf 126457662455886)) (node (lf 88859811120682653817520134) (lf 133605361377491) (lf 3244381) (lf 88859811120682653817520134)) (node (lf 1450033) (lf 14832803997) (lf 10201071640) (lf 1450033)))) (node (node (node (lf 2885804043) (lf 133602945179827) (lf 1876195) (lf 10469769244)) (node (lf 14429659287) (lf 103916399648939) (lf 1103514964915290292) (lf 12214730806)) (node (lf 87421510402190) (lf 129206509478091) (lf 3326251) (lf 133055537627226)) (node (lf 11879653513) (lf 1540279456911474758) (lf 3285391) (lf 11879653513))) (node (node (lf 81605370651179753903570950) (lf 7852171285) (lf 66528037642343) (lf 119857371365406)) (node (lf 7969822190145161576596) (lf 12685107381) (lf 1941725) (lf 548928)) (node (lf 53328528744465) (lf 1504245711217672206) (lf 3277117) (lf 983141)) (node (lf 1417261) (lf 66526963769429) (lf 3539321) (lf 1417261))) (node (node (lf 792721505079361672) (lf 101717107859607) (lf 129758144315562) (lf 786467)) (node (lf 12550643867) (lf 1679561) (lf 3449251) (lf 827459)) (node (lf 1417385) (lf 7584096273) (lf 3211591) (lf 1417385)) (node (lf 1433647) (lf 120960977551514) (lf 119856431841296) (lf 1433647))) (node (node (lf 10537345173) (lf 66524816023593) (lf 63228563054643) (lf 126455514972206)) (node (lf 121508719763613) (lf 126458200178887) (lf 3359007) (lf 13825409102)) (node (lf 127005875364007) (lf 5973385299) (lf 3490145) (lf 127005875364007)) (node (lf 62125695688745) (lf 6510321697) (lf 119856968712216) (lf 62125695688745)))) (node (node (node (lf 112710479126669) (lf 12550856883) (lf 1892455) (lf 128653330300956)) (node (lf 12282224791) (lf 103366643826858) (lf 1693419987324829752) (lf 12482797626)) (node (lf 53328528793629) (lf 128656686547147) (lf 3506479) (lf 15435874400)) (node (lf 15637749897) (lf 119311441748167) (lf 3482023) (lf 15637749897))) (node (node (lf 113811198828687) (lf 12685090997) (lf 66528037642281) (lf 126454441230366)) (node (lf 1269787) (lf 12685058205) (lf 16443613373) (lf 786496)) (node (lf 88521357631633) (lf 13893157006) (lf 3440961) (lf 133056342933606)) (node (lf 4094042157) (lf 119311441666201) (lf 3416479) (lf 4094042157))) (node (node (lf 1728661) (lf 828762948696850582) (lf 15906726093) (lf 16241279011)) (node (lf 14698143899) (lf 1630279) (lf 3383707) (lf 917571)) (node (lf 1876141) (lf 50033618231379) (lf 3178833) (lf 1876141)) (node (lf 1360113478899417102) (lf 53332555817037) (lf 9664593936) (lf 1360113478899417102))) (node (node (lf 1237015) (lf 101717040857256) (lf 134706483585203) (lf 11677925422)) (node (lf 8117414157133615939724) (lf 860233) (lf 3490079) (lf 15369683030)) (node (lf 1384489) (lf 7852499029) (lf 3228003) (lf 1384489)) (node (lf 62126769446957) (lf 63229100089443) (lf 10201464856) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11723a7c36f0745 0x80c33344138826 0x7ec2e741fd83fa 0x1bda0fec1fd0b92) (w 0x1d4e39387518692 0xdcc1d147558e96 0xb743acc2e90eaf 0x10843a0475b862e)) (q (w 0x1d7e2e085868ebb 0x1d8e21387618a76 0x14ec3b2c5c109ed 0x146a3b4c1070ecf) (w 0x1db62c4876b8b62 0x19fc0b4842703ba 0xe923b7c7410d36 0x114c23d8771812e))) (q (q (w 0x124c17482dd062e 0x1dce1d584b1083a 0x1dd638f84370e4d 0x14ea3bbc3bb0bf5) (w 0xeec2ff47798b82 0x41a3bdc74b0e46 0x1ad4094877d819a 0xcf23bfc7190c8e)) (q (w 0x18415047818082 0xccc01081af0f07 0xc5c22b80a10f02 0xcce01e833c8043) (w 0x162c24d84d90b65 0x1a34210826f0f03 0x15123c2c71f0e4e 0x1e1e165854589ba)))) (q (q (q (w 0x4a413782030b1e 0x179c2f585c30842 0x13ea3c4c3bb0bf6 0x1dfc3c5c5890b62) (w 0x1d763c287890eba 0x1dde3a087770e3d 0x13fc16584db0a85 0x4a413682030f0b)) (q (w 0x191c30185e30efe 0x1d743ba84370d36 0x6b405183330eee 0x1dcc3bd80a10042) (w 0x11f41d283d300fe 0x115c22983fd08f6 0xbbc17482dd062e 0x12c4245841d05be))) (q (q (w 0xeac24984b50966 0x1d7605f82a08043 0x14fc3b9c5b10b5d 0x166a3bfc49b0eef) (w 0x1d5a3c4c5af0b62 0x1a9a010c3ab0042 0x4840838757819a 0x28403086390542)) (q (w 0x1e3603f831b0e16 0x140424e84dd0b6d 0x9e424580630f1a 0x1e3e202842c8f1b) (w 0x12d43c683730751 0xcec39380210bf2 0x1e4604b83a88f1b 0x1d6c3c9c3bf05b9))))) (q (q (q (q (w 0x1e4423d8453062e 0x1d6e24984b1083a 0x16b43c8c5c10a31 0x17a421b849903be) (w 0x10dc33b47958bf6 0x14642d781df0942 0x14ec29f84df09ae 0x1e5409c82790596)) (q (w 0x1e563b285ac8943 0x15d23cbc49d0216 0x12623ccc5af0b62 0x18c244479b886e) (w 0x15ca3cec3730752 0x12b435a479f8eca 0x1e6c3d1c7190f43 0x1a5c137849c8f4b))) (q (q (w 0x137c2d687a50e96 0x1e96094810b09ee 0x1e9e31b84ad0c59 0x17042d647a58f4a) (w 0x4e413c87968f53 0x1e943a085fb0c7e 0x1fc01280a10146 0x11441d4829f067e)) (q (w 0x1e74202847b08fa 0x1d6c19d878d0636 0x1d6e01084b50916 0x15ca3c6c0250679) (w 0x1d7c2d647978b82 0x10dc3cd84210f3b 0x1cf41ab85da8f4b 0x1eae3d287a28bb7)))) (q (q (q (w 0x5542a885710a15 0x1ac23d7c2d50f5b 0x1eac3d8c715095a 0x12b435647ab8916) (w 0x1eac3dac7110f67 0x114c1fe82ef05be 0xc5c25983d30962 0x1eae20e82e905ba)) (q (w 0x1ede24e87770595 0x18fc13781fb0252 0x1cf43a086930cee 0x1eee26c858a8f73) (w 0x12740b485b3084e 0x16ce3d2826f0cf6 0x1d2c33f81fb0edd 0x1e942d986968edf))) (q (q (w 0x3743dc876f0b67 0x122c3d582a1035a 0x68417782df096a 0xc5c22983fd08ae) (w 0x12c420e82e905ba 0x58c0d4817a8edf 0x1eae131825d031e 0x115c177876f0146)) (q (w 0xba416e83170962 0x1e9438f476f883a 0x11f43b787230e4e 0xc5c22983fd08f6) (w 0xb7c17782e905ba 0x122c20e80210eb6 0x8624a84930962 0x8943adc4ad0d45)))))) (q (q (q (q (q (w 0x6a411181788edf 0x10cc216819302c6 0xa843ad47bd85d6 0x1de428c475b80d2) (w 0x7ec0f182cb0ef3 0x12d423f875a8f7f 0x84229831b0df2 0x1ea4294475b8962)) (q (w 0x1d6c3b784888f53 0x84229831b0df2 0xc6c1e9475b8962 0x1a8c0d6829e8edf) (w 0x108c0b484ad0cda 0x126c2d684df0b0e 0x1e5408347c184de 0x1a8c06687958936))) (q (q (w 0xa8431a813904f2 0x254030809f0bea 0x1e0421147c380fe 0x9740b282650f03) (w 0x1f0434487c304c6 0x1c0421b876f0df2 0xff4202847b08fa 0x1c2437d87050eb6)) (q (w 0x12d4259848b0042 0x1d6e16f833a8043 0xcea3e0c26504b9 0x64c22247c385de) (w 0x1f1e1b984888f8b 0xf523e4c36f07a5 0x12b435747cb80ce 0x1f2c38982250f9b)))) (q (q (q (w 0x1f3e01084b30912 0x1f3a3e8c5c10b31 0x1f3e010870306e6 0xf0c1ea82d70641) (w 0xea41d1809700c2 0x101c23d82ef0676 0x107401087030f9e 0xe5a010c4930966)) (q (w 0x13dc2b281090796 0x1f4e111825c8f9f 0x17f434a87d5812a 0x1f5e132827904de) (w 0x1f3c26f853b0596 0x19e432081fb0252 0xd5c2ee803d0076 0xcec16f833d004a))) (q (q (w 0x1d0c25983d30e26 0x843908747075e 0xcbc03b81028f9f 0xbac2fe814305ba) (w 0x1cec13c85dd0c3e 0x1e6c24e835707c2 0x10742b985ad07f6 0x1f4c34a41038916)) (q (w 0xfea3ecc26504de 0x16bc26b8575078e 0x1fc24587d9093a 0x137c2b283970736) (w 0x124c25a84b30206 0x1c843a383af0e86 0x40e16f87cf0042 0x101c3ecc0670911))))) (q (q (q (q (w 0xf5418a82dd05d6 0x187c06881128fb7 0x46409481330c82 0xce43ed87130206) (w 0x1c8424984b3083a 0x1f5c3db41038f9e 0x19e432081fb0252 0xd5c2ee803d0076)) (q (w 0x1d0c2458103067e 0x843908747075e 0x1c4c15087cc8207 0x11fc25a837500d2) (w 0xc5c19e41038206 0x1f3e26e85008f9b 0x117428385ab0b29 0x141e0d681ec88bb))) (q (q (w 0x9723ebc16903b9 0x11ec22947db8442 0x12c418d87dd87a6 0xd5c38a47df8966) (w 0x1f8e110829e8fc3 0xb1c07581fb0c0d 0xd6c04781090596 0x1324267855f09d2)) (q (w 0xb9c19285550ab2 0xe641fd82cd001a 0xb2a006c3af072e 0x1c8c338808f83f6) (w 0x1c541f0862085cf 0x341fd835706b7 0x14fc2ba82e7075e 0x137c26b84f70aca)))) (q (q (q (w 0x3624d85ad0b5e 0x343a587bf0cfd 0xa1405280b50232 0x404123825d04ca) (w 0x6a40e4802502f2 0x17c0348163067e 0xc340b2835d00ca 0x122421a8193061e)) (q (w 0xbac3de842d0866 0x114c18b82dd05f2 0x122c20e841f080a 0x124c25a84b3066a) (w 0x68425887df092a 0x1284228878c801b 0x1eac03280950912 0x684245841d0446))) (q (q (w 0x44c06b861c8203 0x12b408c81330d5a 0x14fc0ef82cb004a 0x16bc26f84d70a32) (w 0x1ee4137849d0b5a 0x19dc0fd81010d26 0x1cf40d084950916 0x1f7c388871f0e82)) (q (w 0x25411187aa8203 0x4040d687b28393 0x1d0438f8711075e 0x1a2a080c00d0fbe) (w 0x17b2173c5f70392 0x1eac04a80610542 0xc1c1e044a18446 0x77c05c8025067e))))))) (q (q (q (q (q (q (w 0x16c030801103f6 0x6b415081630cc6 0x172c2f582250356 0x146425684a10d02) (w 0xd5c3cd85ad09be 0x68424984b50916 0x107424a87df05ce 0x1a5c0e485fe80b7)) (q (w 0xebc13c826f00b6 0x341ca8495083a 0x1e8202dc2650202 0x88c3d580610542) (w 0x12b438c41c98e32 0x14742cf84fc8943 0x4cc045810709d3 0x5a4312864703ba))) (q (q (w 0x2fc06b80dd03f6 0x1ad40d682a10cfe 0x15663a581a10942 0x1a6c2ac82250f45) (w 0x107402d81c98392 0x343ef8495096a 0xb7c2d9405b8202 0x1eac1fe84510676)) (q (w 0xa8403480610912 0x122c20e8225035a 0x1df22acc495096a 0x18822afc1290116) (w 0x20c17345b3855a 0xb1c14681070116 0xb9e25686370252 0xf43bec2df067d)))) (q (q (q (w 0x7ec1e38665072e 0x18b409482cb07f6 0xb9e17386a50b9a 0xf1c19f82df072d) (w 0x18408947a187f6 0x1e8408c87b3822a 0x1e8635285cd0076 0x4fc16382ad0c29)) (q (w 0x175c01d87b30232 0xd5c17387a1095a 0x14fc2ba85590f62 0x137c26b84f70aca) (w 0xebc24e85ad0b5e 0x122c20e805b0392 0x343ef8495096a 0x374150405b8202))) (q (q (w 0x1a9a0e4c2250203 0xb9e25a81c9095a 0x1a34137808b0f29 0x18430b87ab023a) (w 0x89415080bf01ae 0xb9c31c84ad0d4e 0x1c8c39387750e16 0x12d4245841d00b6)) (q (w 0x3600687df092a 0x173402dc03b067d 0xebc3d2835705be 0x1a9c35686b50d62) (w 0x12b402d85d685cf 0x15663d2835705be 0x15643cac4ad0e21 0x943be4559875e))))) (q (q (q (q (w 0x122c2ac84a08f43 0x1eae29f82ca8ab3 0x15643dcc4ad0e29 0x1ef6256870a8ab3) (w 0xff424582e70ab2 0x12d414f84b108aa 0x156604a825c85cf 0x9e413785fb0d26)) (q (w 0x1efe3cd849d04ca 0x19bc14981fb03bd 0xcfc012803d0212 0x12b42eb86370252) (w 0x1e541ab87a505be 0x16b426f84f70a32 0x128625083af0f7e 0x7a426b81ef0f55))) (q (q (w 0x63c24e817b0b5e 0x94131825d04ca 0x41c084869700fe 0x33409483af0abe) (w 0x17fc2ac86968abf 0x1274132827904de 0x157c27b84df0b5a 0x1d2c38a8643075e)) (q (w 0x422250c7bd0942 0x15d401283fb0792 0x137c26b833f09ee 0x1e942d685af05be) (w 0x10dc1d781290932 0x1ad435286b10c5a 0xb9c25086a70d5a 0xff4202847d053e)))) (q (q (q (w 0x12d4245800d08aa 0x40c3ef84b10042 0x86256869c801b 0x40e24480690542) (w 0x12d408182250041 0x3436387df0d7a 0x114414f80208207 0x122c3d282df0676)) (q (w 0x1dc42f7402187fa 0xeac1d783bb0d76 0x11ec23e86c50042 0x1f7c35e8103080a) (w 0x1afc36386c90d9a 0x1a92006c4b5001a 0xf52010c4a90956 0x334084410381be))) (q (q (w 0x4a409285d885cf 0x1be4177871088fb 0x13de137824c8943 0x7de0fb843f08d1) (w 0x11a22afc7d10b0d 0x13a408445af8f12 0x424153875c8f13 0x136429d84fd058e)) (q (w 0x137e28c851d09be 0x146609180810215 0x1854308831b0c3d 0x1eae2d5854c8f2b) (w 0x42a3dfc177085d 0x4423e8c2c90ece 0x1f7e314866d0136 0x15da3f2c03f0225)))))) (q (q (q (q (q (w 0x1f9e2a185778af2 0x14aa2aec59f0ab9 0x36435244d789ae 0xc541eb47e981ae) (w 0xef43c947eb87d6 0x19bc01f86e68f27 0x147626c851c8fdb 0x14a23f7c54103c2)) (q (w 0x1ea412847f18b82 0x1fd63bb849c8fe7 0x9443fbc7f10a75 0x1fee26d852e8ff3) (w 0x159a3fec4ff04a2 0x1ffe27d85678b62 0x17042b248018736 0x13ea402c5ad1007))) (q (q (w 0x146c0f0480789ae 0x137626e85209013 0x1aec344826f0e11 0x202e0bb82628a43) (w 0x1a6a406c3eb05b9 0x203e3468689075e 0x1c9a26dc4db09fd 0x204634686bf04de)) (q (w 0x142410984cf0a45 0x148e37f8162899f 0x1432409c54905a9 0x1eb226ac15509aa) (w 0xa7a117c2d5045e 0x69c286c2a300ce 0x205604981108f5b 0x1074242481781ba)))) (q (q (q (w 0xb2240dc4171033 0xdc41d2481d8fce 0x20860d681e6903f 0x45a411c1ad08ad) (w 0x11740aa4825807e 0x209e202845488bb 0x442414c7ef0591 0x17042ad482b81be)) (q (w 0x20b6177833e8ab7 0x13f2417c2e9067d 0x1eec2b448318aba 0x14ae3b5852a9067) (w 0x1c4a3b5c8010215 0x20d601086af095a 0x20de35682ad0c39 0x20e631182ad0d65))) (q (q (w 0x42a41dc4370849 0x1074241483d8f0a 0x13a4085483f882e 0xd9c1d2484183c2) (w 0x87c12e4843877a 0x1672423c095108b 0xebc33f484989b2 0x564140484b8cda)) (q (w 0x7e416541598506 0xa0e2e085a28503 0x168e04d813d0221 0x9fe0ab815d04fd) (w 0x1c42426c3570bad 0xa7a427c68b02d2 0x214e0d088518416 0xa8242ac5ad093d))))) (q (q (q (q (w 0x78a42bc239047e 0x16e4263452b8a56 0x554001850310b3 0x217621a849a90b7) (w 0x173242fc48d0939 0x2186350862d0076 0xb22431c3bb0939 0xa432c1df0ef2)) (q (w 0x127a263c4c9098e 0x6ca264c2510f52 0x9bc30141b3838a 0x9bc33347a984da) (w 0x3841ea48678cc6 0x21ae139849c90d3 0x218a436c31b08a5 0x1fc08b486384e6))) (q (q (w 0x21c60b4842690df 0x14b2204c4170811 0x116c22a487389b2 0xc6c1a048758342) (w 0x21de18d833c8683 0x1bca43cc26f0595 0x10dc24f487b86ae 0x167426c854090fb)) (q (w 0x18ba2cec2cb09b3 0x130c229487f84de 0x20361f4880c9103 0xdc41ec488387a6) (w 0x1fdc127488581c6 0xf52444c2c7110f 0xba4406488b81c6 0x71c0e681e8911b)))) (q (q (q (w 0x22460c681e8911f 0xf62439c8730b15 0x10d424f48938636 0x19ec0fc85de912b) (w 0x22660eb81fb112f 0x1b3244bc1fd112d 0xba41d3489b84e6 0x227e1b783d8913b)) (q (w 0x9722c4c5b10b11 0x126a450c17b031e 0xe2c16e47f38fe6 0x229601f833c9147) (w 0x45a453c3070749 0x55c14248a981be 0x22b61da849c9157 0x22be212887304a1))) (q (q (w 0x5ea458c48b0935 0x228413148b3831e 0x27c0888067116b 0xc42c8548916f) (w 0xff4242485985aa 0x22ee11082629173 0x101a45ec2210549 0x20741fd4407882e)) (q (w 0x22fe1b783a4903b 0x23061f5831907ad 0xda41ea83910905 0x231618d833a9187) (w 0xea2463c3b107f5 0x1fdc16548a7914e 0x133e26781549193 0x1c52465c22b08e2)))))))) (q (q (q (q (q (q (q (w 0x129c256874906de 0x41c3ff8398919b 0x41c3cf83fa919f 0xf6419583d491a3) (w 0x2356110848891a7 0xf4a46bc42b0811 0x201c08548d9863e 0x11fc24b48db849e)) (q (w 0x1fd4163447f847a 0x1fd607082a0892f 0x158246ec4510549 0xd661ac82d50f56) (w 0x41a1afc35f10b1 0xbbc1d445618186 0x237e00684868f57 0x1992448c89103d9))) (q (q (w 0x12a425688df0442 0x238e22f845291c3 0xb7c02d48e5862e 0x23a60a0811491cf) (w 0xd5c2e448eb8076 0x23be18a833c91db 0x44a478c2210909 0x4a4314803b01a6)) (q (w 0x26c47548f38232 0x15ae3fd856a91eb 0x93a3fdc2a10cc9 0xf2c1cc48f7900e) (w 0x17042808565020e 0x14062bd85730a8e 0xd2433d45658116 0x22c400810691f3)))) (q (q (q (w 0x108421b867a9003 0x5ea2c6c58d11f7 0x48c2f448fd831a 0x2406256866491ff) (w 0xf84481c2bd0c0d 0x241e1328496920b 0x8a2b2c56507f5 0x14602880550286)) (q (w 0x120a2a9c55305a9 0x242e20289098926 0xe34486c0a30749 0x244604e85e8921f) (w 0x243c24382211201 0x10843ce849e921f 0x244e33b867b086e 0x244a294c7970a51))) (q (q (w 0x18c13983a905be 0x198c1d583bd0bd2 0x124c24183fd090e 0xb7c43389128f2f) (w 0x9408549158746 0x15e427f83f9067a 0x26c31486770b1a 0x1fc48a83bb0bd2)) (q (w 0x1e5c1d183a505be 0x19fc249848307fa 0x13fe338866f121e 0x13fc17ac2f50675) (w 0x163647c867089ff 0x19aa3cbc1190221 0x13fe27f890f8b1a 0x13fe27f83e907a5))))) (q (q (q (q (w 0x112e27f844b1211 0x14c227fc3490cd5 0x242c22545318a8e 0x245617983a28897) (w 0x112c48bc45f05b9 0x22c083444b8cea 0x15f42dc85489233 0x15c42d3454985aa)) (q (w 0x246e16a84910aa2 0xb5248ec4370841 0x19d448b454d8a9a 0x10ca225c44b06da) (w 0x18a23e2c42d0f8a 0x23fe050809711fe 0xbd248fc4ff0cf5 0x154416a42f5862e))) (q (q (w 0x111c11288de8aa3 0x19c427f89219202 0xc6444144ff8cf6 0x248c27f866e9247) (w 0x181a27fc67505ba 0x4cc3ef862901a2 0x1f7e1ca81190252 0x33406289030cc9)) (q (w 0x23ce47986069207 0x17a2491c08b049d 0x29c03f85c911d6 0x15a41fd839b06ae) (w 0x162c2e0859f0ae6 0x10dc48984210b0e 0x1592053c6770cf6 0x238433145658252)))) (q (q (q (w 0x159633386710aca 0x159431488e7014d 0x19ec33888ed0cda 0x13144828900814f) (w 0x23e433580a707b6 0x120c1fe86711096 0x114a053c67f0896 0x124c0534565863a)) (q (w 0x23ec33b40a789fe 0x219c13c89108b0f 0x248448a458b8cce 0x1ddc163459f814e) (w 0x9e409c85c1893e 0x1e4c26285e9054e 0x10dc2cf83ab0716 0x124c33d86710cce))) (q (q (w 0xb6c2258675014e 0x29e33b867f09fe 0x13fc48783e90edd 0xe8a053c0a70cde) (w 0x242c05343e985de 0xb7418b891e89ff 0x114c33a867109fe 0x29e22580a7080a)) (q (w 0x422225c805072d 0x9b41654027804e 0x119620d846489ff 0x11fa222c4190889) (w 0x1044220447f883a 0x124620a84908883 0x110a0d2c14b0349 0x53410944438822)))))) (q (q (q (q (q (w 0xd8616883608427 0x5b20b7c14902dd 0xb34172416d8292 0x10060a7840085cb) (w 0x210a201c14f0805 0x1054465459f812e 0xd7e168835e9087 0xa268c4d10005)) (q (w 0x132c00144d389a6 0xe26680028997 0x552266c50302a9 0x14240aa45038a0a) (w 0x55628581548a0b 0xb52284c54b05a9 0x16f425742d58a9e 0x13d62df84f4895f))) (q (q (w 0x13ba276c5b109d9 0x151c27844ef8af2 0x142e2dc857c89e3 0x144a2a3c5b90aa9) (w 0x16ec26545138b72 0x140e2dd85028997 0x15fa284c5bb0a11 0x16ac001454b8b56)) (q (w 0x15362d5854c8007 0x14122a7c5970b01 0x165c16a45058b2e 0x138e2b884e285ab) (w 0x1542268c57109a1 0x14e427245518ae2 0x144629c851089cb 0x149a28bc5390a2d)))) (q (q (q (w 0x14e426945278a72 0x1006169840089a7 0x1002201c2d30805 0x103c2014401881e) (w 0x102e20b840a8807 0x210a207c38908fd 0xeb42a8447f829a 0x112c3cd45398766)) (q (w 0x1556254866e8897 0x22d22b8c2ad058d 0x71c0d8457980ca 0x1a42bec2a50542) (w 0x149626885248aff 0x160624e88050731 0x12222cbc0c51231 0x4221c4c4850712))) (q (q (w 0xcea2d5c3371062 0x34c15043218642 0x16e625486788b63 0x16ee1658777093d) (w 0x9722dec20b1171 0xe622dfc223013e 0x2142c0483186ba 0x210e3b382c68b03)) (q (w 0x11022c0c2730b01 0xf52220c5030b22 0x160a2c8c3a500c2 0x1fc08a48b98a72) (w 0xd7418983d29197 0x15e6035857891c3 0x10ba473c1331039 0x23b621a88eb82ca))))) (q (q (q (q (w 0xb7247cc09b0749 0xb1a1f7c3ef07e2 0x1f7c2f448fb8272 0x241603283a28fbf) (w 0x4e43ef490b874e 0x243e13d825c8fbf 0x114a3efc7df0ccd 0x8c42484911880a)) (q (w 0xd942414231893e 0x8c424c49138926 0x247e24a84848463 0x29a490c32d063d) (w 0x249633a82dd06d2 0xf9e2a6856f07cd 0x16422a6c2df074d 0x13542c9456f86de))) (q (q (w 0x164e3f383fa8b23 0xc242174927858e 0x130415049298866 0x36c150492b890e) (w 0x24be15688e6925b 0x1014488832b0ac9 0x24ce238824e9263 0x97249ac06907ad)) (q (w 0x1ac2bf493780ce 0x242e176890a8aff 0x2f249cc22104b5 0x2f605d805980b2) (w 0x44249dc0d50c0d 0x464336862911fe 0x24fe0bc842e927b 0xf524a0c93507a5)))) (q (q (q (w 0xc64471494381b2 0x251610f826291c7 0x251e11081ab053d 0x41a4a4c3750911) (w 0x884150494b8102 0x15262a48402929b 0x253e241806b0909 0x100c4a8c50b0999)) (q (w 0x18a449d893c92a7 0x10b249dc123025a 0x23fc08a493d85de 0x4dc31485c90076) (w 0x1dba4aac1190246 0xc5c16e4957870a 0x256e0e581ae92b3 0x255a47fc8ff074d))) (q (q (w 0xbac19d49578716 0x257e18d87c292bb 0x1dba4b0c40f0989 0x203449ac31b126a) (w 0xc6c19d896385d6 0x19f433a84a50cde 0x24d24b2c58d0cd6 0x19bc18d8453096e)) (q (w 0x19ac4b28409094a 0x1b24b2c67d0b1a 0x1e641fd407980f2 0xc543c988fe8f33) (w 0x24ec2f486750676 0x14242ab48ff872a 0x259425186788a13 0xb641f9493b8cfa))))))) (q (q (q (q (q (q (w 0x7fc10084d485b3 0x18a405f810892cb 0x11ce239824e92cf 0x29a4b4c08b0215) (w 0xb7c21040a785d2 0x25b619588a292d7 0x253a3efc7df07f5 0x19ac2238405001a)) (q (w 0x24922dcc5b90b1a 0x101418d88e312ba 0xf54112892a924b 0x38c1ba84ab0cca) (w 0x249433c84ab0cca 0x24ae2c6866b124b 0x47c30383ed1285 0x25be01d83750c52))) (q (q (w 0x24ec2dc892b0cdd 0x219c2c587da9257 0x12b424f866504ca 0x10dc3ef85750ee6) (w 0x1d6a2c5c67b0cee 0x101c2c3875b8636 0x1e6c245848307fa 0x15cc2ba875f0ee6)) (q (w 0x1e4a2c3c6770cf6 0x203419e856f062a 0x23fc2e482e912de 0xfec4aa83570bd2) (w 0xdbc33d86750b0e 0x1634335858b0cde 0x237c03f88308b17 0x994433822104ba)))) (q (q (q (w 0x12a4256849f0cca 0x15cc2ba88030ee6 0x23ca3efc58d0cd6 0x2404333c6670266) (w 0x1f7c1fd83570b92 0x19dc21b858d0cd6 0x162e2c5866d0cf6 0x163433583750b0d)) (q (w 0xc6c25586788b0f 0x25bc333833d0cca 0x161c1fd83570b92 0x19bc33d858d0cd6) (w 0x19c433f892b0b16 0xdcc48645879276 0xdcc05383a28b17 0xdd407183d8814f))) (q (q (w 0x1634053866a8ccf 0x108c00782e4814f 0x1d3c446856e8fbf 0x29c33c85550cea) (w 0x19ac2c383ab1096 0x29e49d86710b1a 0xbd22aac3730749 0xb6c1e042f585ae)) (q (w 0x122c24343c185ae 0x161e11282a48adf 0x1fea33ac5510b4d 0x19e605f8903019a) (w 0x29c3fdc3db1269 0x250a418c58d0cd6 0x87c33c484b86ea 0xb9c28c86650cc6))))) (q (q (q (q (w 0x1941f442e78212 0x1eaa332c2ef074e 0x3f233cc06900c2 0x17a448180770286) (w 0xec31482e70212 0xc343e242e7804a 0x259c17345e9885a 0x1082173c0250076)) (q (w 0x119c16544218fbe 0x18a63b9853b093e 0x16e633785b91275 0x12a419f840312d5) (w 0x16b43e7875f05ce 0x142c2d382310b6e 0xd4c2e488130aa2 0x19ac334867306ae))) (q (q (w 0x24ec23583db0b1a 0xf8430383dd07be 0x10dc33880a70cde 0x19fc33d85b90cee) (w 0xb9e053867107ea 0x19ac17389251275 0x1f641ea43f58b1a 0xf6c418840706ea)) (q (w 0xfd4173893b014e 0x29e33880a707ee 0xa82173c0d1021d 0x27c08843f5844a) (w 0x1636174874e87ef 0x108a2dcc08111b5 0xd3c2a945c987fa 0x1a04256868a8cd7)))) (q (q (q (w 0x1a1c1a486968cdf 0x19de1a486868ce7 0x704194837d045d 0x70607980f1030a) (w 0xf62117c1a103bd 0x1a5a33dc31b06ea 0x1f7e34687d986ae 0x20c634b83490d19)) (q (w 0x1f7c2e5803b0ce5 0x6b42c347df8d1a 0x223634a869910cf 0xdc41d4833907b1) (w 0x23fe13c869a91e7 0x1a32480c1ad0549 0x23fc163490387c2 0x5042f581190a8a))) (q (q (w 0x4fc3048681055a 0x1f7c03081150d06 0xeec34d490d8b96 0x374486857b07f6) (w 0x46406f868b1206 0x18240a085eb0d1a 0x1f7c0308115027e 0x1a4a3ecc7d90b96)) (q (w 0x1f64346487d90fa 0x1a54254868a8fb3 0xf84081868a9207 0x4fc1fd860907b6) (w 0xd5c40185cb0ae6 0x1a241d886970736 0x24c03280a10bd6 0x44c08c811700fe)))))) (q (q (q (q (q (w 0xcfc16f868d0fb2 0x1f6634686730fbe 0x1f7e1dd8279124d 0x134a486c77903bd) (w 0x32c26840c98192 0x7c40fa8154924b 0x24ee18b83329257 0x250e151823b0549)) (q (w 0xa8a4aac69102c5 0xe14241496781b6 0x6b41514385871a 0xe16202838492d7) (w 0x2246448817d03d9 0x6ce0f581b303d9 0x10ba3b5c0830ed5 0x200c42a496f82e6))) (q (q (w 0x1154196831c90ab 0x1d84211497188b2 0x8c633a82308ec3 0x16ee0fd84370b75) (w 0x19d624f879d0849 0x79a3cec2251291 0x314084497382e6 0x169e2d3849092eb)) (q (w 0x20341ea49778456 0xb741c583d492f3 0x25f6259848692f7 0xb2a454c0a11151) (w 0x28441547f98ff2 0xe9418382f29057 0xd342ec497f8752 0x260e1b784889303)))) (q (q (q (w 0x25ea4c2c1bb10b5 0x5dc130497b91a6 0x1fe613687f8930f 0x10b4219819302f1) (w 0x262609c85f682f3 0x256e22c895b08a5 0x284088498b87fa 0x263e18d8458931b)) (q (w 0xb924c8c5130999 0x932284c2cd0a12 0x24f439442118422 0x13fa49ec4170832) (w 0xe7c19f44ff83f6 0x1de63bc81dc873f 0x9324c9c2ef0861 0x25ea4cac53b0fe2))) (q (q (w 0x25ee1d483a505da 0x21924cbc2ed074d 0xfb41eb4999854e 0x5a438f499b81aa) (w 0x267e0328486933b 0x268616e836912f1 0x125a4d1c1a10a19 0xcb422c49a58916)) (q (w 0xd2435c49a788aa 0x1afa4d5c6bf1353 0x260437449ad8692 0x26c61a486c8935f) (w 0xe624cec99d0d19 0x26ac36449b38116 0x18bc09385ce936b 0xd2431c41278d7e))))) (q (q (q (q (w 0x1bb24dcc633136f 0x20c434349bb8692 0x26fe1a4873c937b 0x190a4e0c0811079) (w 0x22c46d49b99372 0x190c1a486329387 0x271e1a486e4938b 0x18ba4e4c1fb0d71)) (q (w 0xa924e5c6b9006a 0x37c40a49cd81c2 0x27461a486a0939f 0x1eb24e9c63d02c5) (w 0xd5c35f49d58576 0x2766361816293af 0x276e04980dd022d 0xf624eec7990939))) (q (q (w 0x24a417849df80d6 0x275e4eb85ce93c3 0x1aea4f1c4050865 0x10ba4f2c6c505c6) (w 0x8fc14f49e7880a 0x6540c781e693d3 0x27b615d850c93d7 0x6a44f7c46108a9)) (q (w 0x69c44782a293e3 0x8e611c89e8911f 0x171243dc34b10f5 0x1a9a4f4c62106ae) (w 0xd2430849f381ba 0x27de1a4871493eb 0xeec2f249f98dce 0xeec2fb49fb8c4a)))) (q (q (q (w 0xf8430549fd8e32 0x3444c649ff8d4e 0x280e1b9897e9403 0x1b224c6c0dd1319) (w 0xd242ef4a059352 0xf64469831e940f 0x282e1a587209413 0xa8a3f0c7e10e15)) (q (w 0xd5c2f04a0d81c2 0xa82508c749141f 0xb8c3434a1380c6 0x25c60d68970942b) (w 0x1c8a50bc1ad08b1 0x174a4c0c6e91302 0x1f842eb4a07940e 0x21ee43d8a068fc3))) (q (q (w 0x64402a49819302 0x28664ca82c4940f 0x7ec50dc43708d1 0x287e00980b4943b) (w 0x18da4b3c2bd12cd 0x1e3a510c645094a 0x2442511c30d060e 0x24fa512c31708be)) (q (w 0x289e0ab81a9088a 0x289416e836d1211 0xdb6202863d05d6 0xbc4256897b0c6d) (w 0x274c0d781731252 0x18b41b684050c7a 0x24fc1848a269213 0x18c48481570352))))))))) (q (q (q (q (q (q (q (q (w 0x1ac10e822300ce 0x159210ec225080a 0xdcc17882d706ea 0x1014227821d0912) (w 0xdd418e421d86da 0x12f43e5831c9213 0xdb448484830912 0x101410e89a708aa)) (q (w 0x245c2028912843b 0xbc410e89110c7a 0xed42c0436d86da 0x17c05c85e70b03) (w 0x894244835d00ca 0x5d40b9862b12b6 0x72c24a89d3031e 0x122c20284591222))) (q (q (w 0xc2c4948635129e 0x8741b6830705da 0x253a02fc4050c8e 0xdb64e9821d892a) (w 0x101421981930396 0x8720e5c05f0f1e 0x88c0bc421d880a 0xb5c00685648f97)) (q (w 0x12140e58447088a 0x6a43e5848906ea 0x10cc0c9821d13a6 0x72e02f878f080a) (w 0xdb210ec1d702f1 0x1e3c219819308c2 0x10140e5845500be 0x1ad41da85ec80bf)))) (q (q (q (w 0x1a6c1da85ea8397 0xebc1da85f886db 0x180c1d887268f1f 0xeec2fa47cb8f1e) (w 0x1f2c38489098df6 0x17cc1d886e4922f 0x274e03483a4934f 0x1912512c3490c85)) (q (w 0x64c0f5405f80be 0x46c4a54a278332 0x171c09d86388237 0xd4343447d88fa) (w 0x49e23e81268b8f 0x25da23ec78f1211 0x4e43ef478f88e2 0x242635581628fbf))) (q (q (w 0xcca4a5c06113a5 0x9443743338636 0x17141a5861090df 0x274e20d856492ef) (w 0xfda11dc23b04b9 0x4b43064a2981a2 0x10bc49484449457 0x28be0328488945b)) (q (w 0x1bbc518c3490e3d 0x27c49b83f69467 0x28de04c8110946b 0xd7a221c5910885) (w 0x10dc3a6435f85c2 0x10dc3a345918e7e 0x1ce40b14a398e76 0x10ce4f084329477))))) (q (q (q (q (w 0x154249bc09f126d 0x105c0b1435586aa 0x1416282853693c3 0x126a1b6c36d0d11) (w 0x277c1504537886e 0x6b428649df81c6 0x28fe1b78482947b 0xf5a060c0c109a5)) (q (w 0x1841524a4181b6 0xea418388a29487 0xd0c2a948a3874a 0x291e171839c948b) (w 0x18ca524c0a304b9 0x2142644a4b85c6 0x2782526c273076a 0x96a527c23913d6))) (q (q (w 0xadc1504a5180c6 0x2956396816294a7 0x1a1a52bc6ed02c5 0x78252cc6ef02d2) (w 0x30c30a476d8eda 0x128c3574a5b819a 0x2042fa4a5d894e 0x5a44574a5f8116)) (q (w 0x298603f83a4915f 0x31e06380cd0c09 0x297c2f580830d11 0x5a404085fa94bf) (w 0x299638e816294c7 0x1d02394c72902c5 0xf52533c69b02d2 0x29a61b788d31146)))) (q (q (q (w 0xc26184830d0e9d 0xb741c88063090d 0xf544698a690612 0xd419b430986de) (w 0x29ae0458250861b 0x100a536c0671305 0x24743cd83431172 0x14cc17187bb0ee6)) (q (w 0x29b414a86fb0a6a 0x3422a86e90342 0x12b4255870b0e42 0x82c235871b0daa) (w 0x12c405f848b0912 0xa5639187270906 0x594299ca5104c1 0x109413288110a6b))) (q (q (w 0x1c9c3b985890936 0x22e620f87230eea 0xaac16481190179 0x9d413b896502aa) (w 0x1d7c2d6849b04ca 0x154c2c18403123a 0x11f41d685390026 0x195c38d86d50756)) (q (w 0x107c3ba86bf0e4e 0x124c18c82dd05f2 0x26bc1a1853f0e3a 0x1c84256870b1172) (w 0x1ba437d82e30916 0x1c94255800d0e46 0x104c23440bd894e 0x165415482ab12ca)))))) (q (q (q (q (q (w 0xf542c2854b052a 0x1e941ae83fd0806 0x166c1a180bd0896 0x1c9c32b871b1172) (w 0x1dd435f84ad0e16 0x12cc245841f0e46 0x3437486fb05c6 0x2f625387250956)) (q (w 0x1e9416f80610751 0xf5424587230e4e 0x1f741fe80bd06de 0x12ac39084b10966) (w 0x129c39284ad0e16 0xd0e03083a4852b 0xd0c1d5829514d9 0x1f7405e836f07aa))) (q (q (w 0x129c39284b10966 0x12ac39084ad0e16 0x19c0318a68817b 0x1c2c1b784870e3a) (w 0x2f42538725095a 0x5940f38670852b 0xb1427b81ef03f6 0x24742c785450a62)) (q (w 0x1ba430b82e3055a 0x204418d845107da 0x88c1ec83d50d1a 0x12b4385872700ce) (w 0x1c8c35f84ab0e42 0x120c1fe82950df6 0x129c39284870416 0x129c3928375017a)))) (q (q (q (w 0x287205ec4ad0e16 0x1a9a14ac1fb0b3a 0x24021a1c0bd044a 0x1d84162441380d2) (w 0x104c33881fb02d2 0x121424383fd080e 0x10dc35f841f0686 0x204434687270e46)) (q (w 0x2f435384b5054e 0x5a43bc82c48687 0x6840d6867103f6 0x1024251872108aa) (w 0xa9c25c83430e4a 0x1afc05e86a7083e 0xd0e408868d0e46 0x104e24d846d0845))) (q (q (w 0x11a2225c7730b12 0x146c2cd81dd10ea 0x102425187210896 0x1c9c21b841f0e4a) (w 0x112e39186bf03f6 0x11241fe84550e41 0x1eec234842308b6 0x82c126852d1092)) (q (w 0x2f435381a1053e 0xd0c4088727086e 0x5a439186bf03f6 0x122c2de45398d1a) (w 0x162424d84f70846 0x146c2a5c77309ae 0x5a4225853903ba 0x1c8c21b86bf03f6))))) (q (q (q (q (w 0x112e408868d0e4e 0xfd210dc21b123d 0x128c385872501c6 0x19c451e87210952) (w 0x2f435383430896 0x1c941ba88d48687 0x12a425184070e16 0x63c532444b888e)) (q (w 0xadc15d826304ba 0x6b4480850d00c2 0x112e10f844b0e42 0x14e648b81210b75) (w 0x17e22cac1ab13dd 0x166e1328279108e 0x27c2dd81210c71 0x292412e85f9122e))) (q (q (w 0x1c8c2258671108e 0xd0c2cd821f083e 0x2f435387270d7e 0x28c29c86388b3b) (w 0x251404a85f9013e 0x19c42cd859d1166 0x1afc39183430896 0x2f4353841f0e4e)) (q (w 0xa9422888d4817b 0xd0e071866706ea 0xb22225c8730845 0xc6422b445183f6) (w 0x9b409082c68a73 0x88c4cf825c8b37 0x16f6031899e8b3b 0x2102338c0350dd1)))) (q (q (q (w 0x149c2d44761806a 0x22640fe86c88fbb 0x21ce0ca820883fb 0x14c02781970411) (w 0x14e1108486809f 0x65e478844d0fc5 0x826136888709fd 0x1aea226c15d1155)) (q (w 0x1b9243ac705143a 0x84c50c48878636 0x127c3bb82c49133 0x11b41a785488eef) (w 0x14fc3b9849b0a93 0x22ae1dc83b7058a 0x6b420184a70d45 0x116c2a884550b06))) (q (q (w 0x15044248469069e 0x1c0c1fe86fd0da2 0x4a451a86349173 0x22e44cfc2c90232) (w 0xee445582650a42 0x1bec37e86d1076e 0x26be3828709086e 0x122c236859d0e0d)) (q (w 0x1c1429f87730f36 0x14844cf846d8e12 0x10dc4d7877704ca 0x267e37d87090e0a) (w 0x18d42ea80390f65 0x26be08c81290276 0x254e25382ab12a5 0x27be4a988470d45))))))) (q (q (q (q (q (q (w 0x99413b852104ea 0x245c45c89af0596 0x194c37e83b70772 0x1c2421b899f0df6) (w 0x11b429048b98e0a 0x14fc3b9849f04ca 0x11b63848705086e 0x9d44a98a3d0d45)) (q (w 0x11b44d782cb04ee 0x1bec4cf82a71172 0x1c2438186530dfa 0x4a445b86349173) (w 0x267e509811092a7 0x22ac3bb4a1981a6 0x100c25286f88eef 0x1b9422985830636))) (q (q (w 0xd3c1a4845b0aa2 0xff437e86d1143a 0x160e1dc83b70e06 0x160a455c11912a5) (w 0x11b62a0846d1092 0x1ddc29088ab0592 0x107c37e86d10df6 0x19b43848705086e)) (q (w 0x16bc24d45839172 0x1c1423687088b5f 0xec3d9446d8df6 0x18d42ea83490dca) (w 0xb2c08c81290276 0x19b438286fb08da 0x27bc2fa446d9172 0x9dc290827904ea)))) (q (q (q (w 0x1bf42c1846d04ca 0x1522236c7090ca6 0x127c24d83b70772 0x10dc163853f0ee6) (w 0x115425c850c8a93 0xaa42a44583835a 0x100c2c284d504ea 0x26bc2c186a3094e)) (q (w 0x7fc100866d0df6 0x1bf4368846d03f6 0x1c0c38483fd0ca6 0x127a0ffc6bb0e0a) (w 0x184a236c2cb07f2 0x4a409986351432 0xb1416582a70232 0x1f6c03288d48a93))) (q (q (w 0x15223d9c2650a42 0x1be226cc46909b2 0x12a4351879d8f3a 0xffc38383fd0956) (w 0x205c31a41ff83fe 0x22e600b81a487ff 0x782455c9af1155 0x1a2245cc1dd1172)) (q (w 0xffc2fa49539452 0xffe08c81390252 0x254e31a89530c25 0x7740ef800702dd) (w 0x261e528898682df 0x1efc0bb8a2d033a 0x7fc38083fd13df 0x13540db8522946b))))) (q (q (q (q (w 0x13dc105820d123e 0x10fc217816502e6 0x129c3bb8707086a 0xff432986fd0da2) (w 0x1a2438487050e02 0x1fc40ff84010b0a 0x28d429082cb0a76 0x12420dbc6fb135e)) (q (w 0x126c0b283b70422 0x5fc21f8a2d093e 0x6dc15582a909aa 0x14ec29f87f10ee6) (w 0xff432986fd0596 0x26bc38487050e02 0x28d429086890df6 0x10042a785a50b0a))) (q (q (w 0x2c0b641b783fe 0x14ec3f884f7049e 0x2594154820d058e 0x161428881b70402) (w 0x7fc32986fd0802 0x26bc0eb87090e0a 0x28d429086890df6 0x221a0dbc6a30956)) (q (w 0x68422c820d8692 0xff4217816503ba 0x1c1437d81ff0e02 0x5bc0d184d48423) (w 0x1ddc13a826f04ee 0x12b437c8211086a 0x194c37e86d10f22 0x7ec35187090df6)))) (q (q (q (w 0x1c0c38281b70cda 0x7fc20085850a22 0x4cc137895282df 0xb2416281190252) (w 0x1c2437d816f0a76 0x1c140db866d03f6 0x1dcc29d846c82df 0xa2c0ee851b0f22)) (q (w 0x9dc21f8a2d02ca 0xaac15484d502fe 0x1bf4200858502de 0x7fc38083fd0ca6) (w 0x7ec35187090df6 0x12ac38281b70cda 0xff42c1416f8d46 0x12e42588196836f))) (q (q (w 0x1c1c44c84550d12 0x77425281530342 0x8440b286f91172 0x1b443bb8435085e) (w 0x1bec38083fd0dfa 0x149c28b82870e12 0x1e440ff84010b0a 0x5bc38181b70cda)) (q (w 0x5fc51641978e0a 0x145c45c84d502ca 0x8d442e842e8423 0x145c45c821102ca) (w 0x136447681dc8423 0x65c10881c30376 0x1bf4165853f0ee6 0x1c2438083fd0ca6)))))) (q (q (q (q (q (w 0x161437d83ff050e 0x6dc33681ff0802 0x1e44382816f0e06 0x9e442385f4832f) (w 0x7fe1328521036f 0x65e0b78709032e 0x14ec0ffc1ff0a91 0x1bec0b78709032e)) (q (w 0x7ec2c1866c832f 0x1c141fe8703032e 0x1e74383419782de 0xff425184a90423) (w 0x254a0b7c19702de 0x65e08c81290266 0xaa62178a271459 0x1006138826909a9))) (q (q (w 0x10bc516819d0a65 0x5be0b786ba887f 0x1a8c256820d0df1 0x116c22a8453035a) (w 0x99429a45118df6 0x1d7c16584230a2f 0x11a42d085990a8a 0x1c2421b816f0a22)) (q (w 0x27bc38086fb135e 0x1524245877e8a4f 0x1a8c38387b311e2 0x149c38184ab0946) (w 0x27bc38084370df6 0x1c0a293c6bb0e12 0xe2438345118a22 0xb7437c820b094a)))) (q (q (q (w 0x5941758877049a 0x10bc21688e5007a 0xd5c38086e50baa 0x11a421a84370692) (w 0x1fc437f87030a22 0xb2c2a088490a76 0x1a8a216c6fb135e 0x84625184a90422)) (q (w 0x148421685118956 0x1aec29386890e12 0x6de13281b6885b 0x148a106c20d08a5) (w 0x1c0410b843f02ea 0x11842588875090a 0x1be4383820d08b6 0x1c2437d84ad094e))) (q (q (w 0x10fc2bc88d48a4f 0x77425281650e0e 0x115410681a10df2 0x149c35187910df6) (w 0x9443b420d8cda 0x59437c81e10a67 0x1c1c21f86e5094a 0x21d447887010692)) (q (w 0x1a8c106845b0962 0xb242a088490a4e 0x1bec3368247032e 0x1c0221fc7910e12) (w 0x55c0b28169145a 0x11540d081af03ba 0x12c44a741578cda 0x1a8c253870702ae))))) (q (q (q (q (w 0x1442ea45358d12 0x1b9448b835711ca 0x67c21a8349093e 0x1c04516842f0332) (w 0x77c0b28169004a 0x11540d081ab03ba 0x1463c887090df6 0x10bc0b289a303b9)) (q (w 0x11a42a7c701086a 0x14422d84b910ea 0x15043b988490a6a 0x1a2429082c50a7e) (w 0x1e4438486bb087e 0x18d221fc42d0cda 0x17d403f8099020e 0x23c132827904c2))) (q (q (w 0x7742d081650a8a 0x1c24146828b0a4e 0x91c0cb87910eca 0x6dc2a442618df6) (w 0x1bec10685a10a8a 0x24d437241b78e12 0x129437c86fb0692 0x12dc25888f10e0e)) (q (w 0x19b413086a3036e 0x1c0449482dc836f 0x120c0b2816906d2 0x12c437c870709ee) (w 0x12b4253828908be 0x19b437f86a302ae 0xa542a741578e12 0x1dcc028845b09b2)))) (q (q (q (w 0x55c1ff85490a7e 0xa9c0db86890a42 0x1aec3c887f1087e 0x1c2437d842d0cda) (w 0xc6c25686f880a3 0x17d442386a312b6 0xd2413282790dca 0x1bec12381970596)) (q (w 0x20520abc53b0e12 0x184c2fa81b781a2 0x4a409981390c6a 0x55c290808f0232) (w 0x19b435d80510a76 0x14638186fb085a 0x1c0421b81690845 0x146288805082af))) (q (q (w 0x2402106c4ab0d45 0x98610f894500c2 0xa561a488c50dc9 0x1014380891d05be) (w 0x12b425386f90e0e 0x5dc130442d82de 0x594527893884c3 0x10dc3f184230576)) (q (w 0x6b413087010812 0x1bec384842d0d46 0x19b4381875f02de 0xcfc01e85d484c3) (w 0xccc2ea442d86ae 0x1be41a483570dca 0x10fa26cc4ad087f 0x10fe37d8707094a)))))))) (q (q (q (q (q (q (q (w 0xee41a783490a11 0x126c24f800f06f6 0x1c0421b891d0846 0x14fc3b9843f080a) (w 0x1c2429089af0596 0x1bf433682610df6 0x1d7c02886bb02de 0x10140ab400f8e06)) (q (w 0x986406876e82af 0xbac46b894500ca 0x1bfc1a482950dca 0x129435186f90812) (w 0x1bec3818707094e 0x12b414a86f88773 0x245a21fc2df0df6 0x24e413285bb012a))) (q (q (w 0x59421f86a31176 0x1c0421b891d0846 0x91c0cb83b9080a 0x1bec381875f02de) (w 0x258c37241978e12 0x129437c8349052a 0x1c0c37f87070812 0x65c34481570df6)) (q (w 0x1aec0b7800f0e12 0x3e381875f00a2 0x9ec13e89d50a45 0x127424585bc82af) (w 0x14fc3b9815708fa 0x22ec49c82650596 0x144203840b02ee 0x1bec35d83ff0e12)))) (q (q (q (w 0x5be1ba888a82af 0x23bc17580e31341 0x1b942ea842d007a 0x102c37f834906ae) (w 0x1a8c37d8447080e 0x65e25486f90956 0x102c11280e30af9 0x12a435186f9032e)) (q (w 0x3c22381978956 0x1842be400f80a2 0xb24155845c852b 0x148413a82771156) (w 0x10dc234834f08da 0x129c38384050e02 0x14435d86530dfa 0x3c2d685990a76))) (q (q (w 0xaae38187090df6 0x1c2415581ff0d45 0x3c29d86bb0df6 0xa52106c20d03ff) (w 0x14843ed81570442 0x1bec106854904ca 0x102c007853b0d76 0x3e02881ff088e)) (q (w 0x6b40f4803d138d 0xe408940518d46 0x1c0c26c86fa82af 0x3c35d81fb0cda) (w 0x19b40f786fb00a2 0x3c10185d503f6 0x12ac007c7030d76 0x19aa028c00f0422))))) (q (q (q (q (w 0x65c02841ff92ca 0x3e382800f088e 0x41a028c31708ad 0x1c0a0cbc7650522) (w 0xc6c4ad420d8956 0xa562d284908423 0xaae017802909a1 0x77a1dcca5f0c69)) (q (w 0x101421943ff89d2 0x7140e78456885b 0x73e0bb8986838b 0x182221fc2231291) (w 0x1494109446d84de 0x13460fc887888fb 0xe00184f3019d 0x33e08584e903c5))) (q (q (w 0x136616682d10739 0x764274c1eb014d 0x13ce0f7802502ca 0x246223ec14d08f9) (w 0xaca284c08b11ee 0xf1c46742b38a0a 0x14461a487488a0b 0x21c2290c3490e85)) (q (w 0x314468452585c6 0xd5c1d7874a8a4f 0xbc492453587f6 0x153e294824e8a93) (w 0x160e13680851111 0x18aa102c20503d1 0x23fc2f545a58b8e 0x226c2f745c78f52)))) (q (q (q (w 0x195400145d58f52 0x297c04285e68beb 0xd40854635872a 0x14622f80508ca7) (w 0x19ae25284a90e89 0x11f2336c95908a5 0xf8429346898456 0x1bf641f87348a4f)) (q (w 0x78a37fc4a90e41 0x128c37a477789be 0x1cd40b1479d8de2 0x1b9c25486f08f67) (w 0x20561f0881c8fb7 0x172e2f1826f0b95 0x248241fc3490e95 0x128c3a4444f889e))) (q (q (w 0x21d6251872c90bb 0x154a443c1fb1395 0x134c44cc3e507c6 0x10963b684249137) (w 0x105620a84110931 0x126637c808b0d15 0x14123b6c7f714d5 0x1db416545058792)) (q (w 0x14141fd47f78252 0x128c38b45018a02 0x3fa282c66b0e26 0x33434040ff803a) (w 0x3ee00f80fa8cd7 0x3fa389c4a70de9 0xafc07e40ff8582 0x139c04848ab80f6)))))) (q (q (q (q (q (w 0x139e22f84568123 0x1912295c52b04a5 0x4ec2e248d18946 0xd2435845c58266) (w 0x214e42984f691af 0x23b613783af093d 0x23be3a184a90e29 0x1bda236c46d0c49)) (q (w 0x28ea47bc68704de 0x1a8247fc95504de 0xafc48448d791ae 0x4cc30842bf8582) (w 0x195436987ae8583 0x1b7c3d749218e1a 0x5ea3d7c65d0e5e 0xd2437a49258322))) (q (q (w 0x253e0c880ba9293 0x19b616e845f0cd9 0xe6a4a9c4370d91 0x18321afc39906be) (w 0x26b43644955823e 0x256e253869c92b3 0x258e48484ab14a9 0x297435984ab0e89)) (q (w 0x1c1c2518702930f 0x1a8425586f09347 0x1ac429b86b4935b 0x12ac3a349af8d5a) (w 0x12ac31649c78d6a 0x12a438c49d58c82 0x12ac34a4a278e8e 0x129c3224a358d02)))) (q (q (q (w 0x29b608f856094a3 0x29be25284ad0d65 0x29c609481230bdd 0x29bc35284a70e2d) (w 0x4a409c85e694e7 0x17dc25685ec94eb 0x17dc252860094ef 0x20c1d8850094f3)) (q (w 0x29ee04187008a03 0x1cf253ec73102c5 0xd243b58a7f85c6 0xeec37b4a81806a) (w 0x23443204a838be6 0x2a16387816291a3 0x2a1e2f683bb0d69 0x2a262ff812d0c41))) (q (q (w 0xf5a545c0d30545 0xe6a3f4c31b0fd2 0x129c46b4a8d8efa 0x1d0c25586b0951f) (w 0x2a4e171876a9523 0x2a061d881231501 0x1cea549c0351525 0x242254ac6ad0956)) (q (w 0xea254bca85095a 0x17a41d34a998856 0x1eac177893d0902 0xb6c1e14a9b883e) (w 0x17a448587c485b7 0x17a620f82ef127a 0x1a8a3e2c2ef074d 0x149c308420d841a))))) (q (q (q (q (w 0x242e1ad83490dce 0x24f630e85270e21 0x2a7635084ad0dcd 0x23343584a9f8692) (w 0xea418383c2919b 0x27fc35243c3874a 0x2a8606286a493ff 0x1bba3e1c7c3001d)) (q (w 0x129438a4aa38692 0x1e240ef4aa58e92 0x2a9e30d81628f13 0x2aa62ff83b10e09) (w 0xc220fec1d703f9 0x4f40db43098832 0x18d612386349557 0x1e0a15fc2bd057d))) (q (q (w 0x8941a1478380c6 0x8ee11f823a8687 0x17d2221c4110885 0x105411845f58da6) (w 0x2ab620284828463 0x1c7a293c11f0a4d 0x292c31f4aaf817a 0x2ac616f83409497)) (q (w 0x17862f084a70b99 0x17b2559c76f0de9 0x2ade3008ab5894e 0x2ae62fe84ab0bd9) (w 0x2aee2e684ad0bad 0x1a8a55ec4a50e15 0x2af439241cb8396 0x136626c86d0957b)))) (q (q (q (w 0x2afe38183b50bf9 0x1a9a410c1711041 0x17ea351c6a3075e 0xd52560c701076a) (w 0x1c4c350435186a2 0x28ec1d78a6486ab 0x294431647138a46 0x242425387b29477)) (q (w 0x1a9c25387249213 0xd06012834094a3 0x1c8a561c4a70d61 0x2b163a58705075e) (w 0x1d34563c4a70d69 0x2b2e35186b49593 0x72c4e384ab157d 0x2b3625587208397))) (q (q (w 0x29a438c4acf8d4e 0x2b4e3b9823095a3 0x2472524c21f1491 0x12ac3534ad585be) (w 0x2b660d3816295af 0xf0a2e4c5c90909 0x88c0518487071a 0x207a56dc3730b16)) (q (w 0x9e42dd481f8146 0x29c453a862e95bb 0x4de09b85ce95bf 0x221e0ee888703c5) (w 0x46456f80dd07ed 0x1a7409c85ec95c3 0x88445088ba95c7 0x87c05188b49143))))))) (q (q (q (q (q (q (w 0x211c459894495cb 0x50440b48b3812a 0x2ba608c881695cf 0x51a474c03911d1) (w 0x2ba457041478072 0x1e0c25a85bc95c3 0x2bae25286bc95d3 0x1af2576c4a90d79)) (q (w 0x2a0428086b91126 0x184032857d0d76 0x27c317821f0146 0x45a540c0a70bde) (w 0x2502577c0dd0076 0x15f4150831b1102 0x18bc28086bd01c6 0x1aec1a486b915de))) (q (q (w 0x2284204821f15ca 0x17bc1ab85cf1502 0x37415e899e9503 0x4b456f860d15df) (w 0x2a062f78a810232 0xa82575caeb0d95 0x2bce15e8af1843e 0x170a540c8b31501)) (q (w 0x176c2dd835704f2 0xbd4485863295eb 0x514445804f0046 0xf6c03f809f00ca) (w 0xa140cd80548047 0x45c12c814510e6 0x7740b283490046 0x219429d80250f22)))) (q (q (q (w 0xaf457a82c9103a 0xa840d581a1054e 0x2b942be82a514a6 0x29c54081fb043e) (w 0x179429385f68047 0x24f431f404f8bce 0x13e02782790b76 0x9e42dd8a7b0c7d)) (q (w 0x374450804f14f2 0x2b9403080e301ae 0x8e54080a70046 0x8e0118ae5122d) (w 0x4e456f8aef0bc9 0x2a0401181190266 0x13e0d089988047 0x8a0a2c2a50542))) (q (q (w 0x129437340239166 0x21d439a419b8dea 0xd6c2bc83d485eb 0xb22293c7df07b6) (w 0x22cc2ff46e78ef2 0x2bc415382bd0a4e 0x2a92293c0230d92 0x149c03080e31142)) (q (w 0x9e453b40238046 0x12b435e45278b76 0x20dc40e47798d3a 0x17ba439c3db07da) (w 0x19ec3654137826e 0x26a425584a70d8e 0x8c34e84ad0d7a 0xebc2c5800e90eb))))) (q (q (q (q (w 0x50451b490b8756 0x242c1ab85271576 0x16fc2f0452794e6 0xec0a085f28b7f) (w 0x27c08881170b7e 0xd5c13282790692 0xdc447c45bf8b76 0xeec485800f156e)) (q (w 0x149c2df83ab075e 0x137415581e08a4f 0x2074158857b02aa 0x1aa44ff860b07f6) (w 0x2ca2dfc64b0d3e 0x248247cc0770286 0x24bc37383e30346 0x16fc2568615055a))) (q (q (w 0x97c0b2892511f2 0x2aec53b8223012a 0x68e05387a714e6 0x17cc55b867b1571) (w 0x102410889868b7f 0x1523e9c7d30cf7 0x64c47e8311015e 0xbdc036801302f6)) (q (w 0x88c1ba89a104be 0x1bc437a88c114d2 0x1bb42e984ab094e 0x2543e980470d42) (w 0xd3c1a981a30b7e 0x9e413b82750692 0x7ec2dd835704ca 0x29ca0bdc0a70a4e)))) (q (q (q (w 0xebc007881f0b16 0x21ca0bdc17b0756 0x1cfc1ba83d51216 0x1ab425684a70e22) (w 0x21d40fd802302f6 0xfdc3d3417b814e 0x97e1f6884a8327 0x64e1fb81931476)) (q (w 0x4cc09483f70c0a 0x8c43a817b0232 0xebc1d2800e82f7 0x231435c42f78756) (w 0x122c3d2834905be 0x1b2c244848707fa 0x12ac25386bd0d8e 0x18403482f7095a))) (q (q (w 0x149e362869d00ce 0x68a2dfc9550c5d 0x9e413b8275126e 0x16ec1a7835304ca) (w 0x18403482f706ae 0x68e05381fb0f6a 0x101c245875b0f49 0x19ec244848707fa)) (q (w 0xf8c569853e8ba7 0x129c156892f0592 0x174c35086cf0c22 0x36421b806700d2) (w 0x7ec1a4834f06a6 0x1a43b78aa28ba7 0x7ec2e98a9510e6 0x1a417b45d3814e)))))) (q (q (q (q (w 0x149c0d185d300c2 0x18120d1c02302f6 0x4a445b87a701b2 0x149c0d181190266) (w 0xf520bdc02302f6 0xdd424381a38966 0x1d242e9c2230a4f 0x1ac425684a70e2a)) (q (w 0xab43e084968cf7 0x36424386210916 0x12b425387150e92 0x19c030806905ee) (w 0x8c35886c90cf6 0x28a4321402382f6 0x46409981290c42 0x5ec36480230eb7))) (q (q (w 0x5ee1b284868047 0xa923e0c0a31289 0x207e0d687d3843e 0x12c624284b108a9) (w 0x10744a2817102c5 0x21ce46a88f100ca 0x21d636384a30d95 0x22de2fe84a30c01)) (q (w 0x19444583db0fbe 0x9942e048fd812a 0xebc10f88fd04b2 0xbd40b1817110ea) (w 0xaec43985051346 0x2bc45298407054e 0x2a7a47ec21f103e 0x88c010806511be)))) (q (q (q (w 0x342e4490b94e6 0xb8c2d68a9d0ebe 0x5941328675093e 0x88c485826304ba) (w 0xebc21b8a730042 0x129c2e986ca8b93 0x10fc4c3490b8d3a 0xd241aa4921880e)) (q (w 0x88c1ec831b06ab 0xd5c2f0492580d6 0x178618d833d007a 0xd52497c4a70d41) (w 0x249429383558bc2 0x23f400785c91242 0x21cc17a4527886e 0x101c15d817102c6))) (w 0x207c578894514a6 0x25fa2e4c0a3043e 0x84111837311be 0x2f0c0a314e6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222849156487367541195838406662),(6,134706483552362),(7,1753174),(16,14631256171),(17,1035928531287089249),(19,10551893412126692425745),(39,57128054056024804384047118),(40,129206509478058),(41,1099011913835569335),(44,7969822190145161584776),(45,113812742332561),(47,1058472916629209118),(60,7859258829188887683222),(71,11806425149669892284448),(72,14462634693044667080710),(83,1425454),(94,843872),(96,123615100178952994481725446),(99,711654509138894875),(100,123615100291544634567647238),(103,14206428078128464511811598),(125,66498483964537087903039633),(127,8117346603139205382289),(128,103366643826847),(129,120960977617055),(141,10551785325185745502233),(147,10604380193),(155,684626314707599393),(162,463043377573595008880301309966),(163,6457085592759994351759),(170,14905419600110310195234),(171,788217906391629969),(172,12416630936),(182,10847144907794660253702),(183,133605428519099),(188,1040455772025569454),(189,1099011914171326642),(201,6863013042123229577246),(203,15237276345301798739990),(205,133055538380878),(209,134704872964250),(210,10994736881380184383498),(217,1053944579131490446),(219,87971601817753),(224,25942769225122153478127861994331950864809295323162),(226,129206173704365),(228,133603280773279),(229,1053959973032362073),(231,127005942538415),(251,13577348635934796931113),(254,9664077871),(255,18777373921608059592012769921887248418),(258,788225053955334286),(260,279794095952431733781381193750),(262,128657223270486),(264,8670987648569691291822),(265,1378164162030895155),(269,133605830910133),(270,1040455772025569327),(279,1360181098931675150),(280,7626485626920758319577906935300162),(284,102816753819818),(285,103916131229846),(303,16309248157),(304,8670996655769147531464),(319,12416630957),(320,11806208971939372072977),(321,3383667),(330,1801504180029521972),(340,1040455770481934478),(341,14942159963120948469775),(345,247606446115881701997610811420),(351,103915124400186),(352,7600761173241754034209),(362,14794739153262386675778),(364,995415378108162204),(365,119310770569368),(370,12027664488512367419398),(371,720663362091008142),(378,16242262245),(379,945838393240854617),(388,1094502817254269082),(390,12322780866295170981919),(400,1053962173465329862),(409,1058466322848276625),(416,1058466322848464911),(417,1094503916765667511),(424,14942371661443848749073),(426,73148683042790293279481953),(428,247617025176151133020431597584),(429,981870488190722141),(431,465523393786755840861655188370248951742470),(432,1522279352254496851),(438,963870386016690230),(450,1094503917571219669),(452,133605831123122),(463,977399330801049742),(476,7896026205551489368087),(480,14564376781),(481,968390482211307670),(499,247616118703174372530829410332),(500,1040450275608510671),(503,125359158263965),(506,133603280773274),(507,100616052662426),(511,1292559484488859662),(512,123617129618052973334986786),(513,194621209395299),(515,15705358563),(516,16242229475),(517,16242262243),(519,16443400371),(521,931039112868091513011654033446),(522,206716307021912),(528,886463599420017561080559157320),(530,31435871654537908059422734),(534,8966176092743230144678),(537,1040455773099507878),(543,133605831172279),(544,2271889873848535090615370251567138),(545,297137347494716228791800496162),(546,15638003880),(549,1400676665629884454),(550,12416557208),(551,130305953980587),(552,11806425149670160719904),(558,269902968788123804504984715298),(562,130307833036972),(566,819740898450939932),(569,93696068076206599713513494),(574,34456821090472030252384262),(575,526953045662466088),(584,1675403390463148084),(587,36574286084320138514333728),(588,8043744286519219970071),(592,8043712770668483002454),(599,1837531327244222522),(600,1094503917235355818),(611,1751936541212622854),(612,36573843362457421347078166),(613,1769950939722104838),(614,14315123789751604543522),(615,282280554242613596177798856738),(616,96718529974000387191210001),(617,1842008533760032774),(618,15089887040847405711394),(619,3449143),(620,188030850195478),(621,3514655),(622,3547439),(623,750248187656341085507639566350),(625,3318037),(626,3350805),(627,129206375235754),(628,96768164479022),(630,3449113),(631,3514649),(632,3547417),(633,3288653839),(634,3416349),(635,11437526296992653131814),(639,96718234826095207838384153),(640,3579078225696647274521),(641,14499591230488700059682),(642,16242262234),(643,1058448728514674830),(644,26296202859679909463449626),(645,3187043),(646,12617998506),(648,133048558166095),(649,3186987),(651,12281389095),(652,10551974489564368805902),(654,3481903),(656,128649974784079),(657,963869287847886934),(658,108202661326189092844003375),(659,38219645767610463368654670721081679904),(660,2892087),(661,16624574905800796888285198),(664,3547447),(665,129207314800655),(666,12986944727638752886801),(667,13872496542763753201720),(668,1062978719374221482),(674,3547457),(675,3187015),(676,1002758937318736161087940681743),(677,8539496118570289373311757392994342),(678,118761685434439),(679,1589801458478759958),(680,14942313105852063088706),(681,15052993570294320398402),(682,133605160050838),(684,101167352135833),(685,3383631),(686,3481935),(687,3023207),(688,10551803340134145040406),(690,8707921672962785788108),(691,3449175),(693,2810167),(695,133604757094517),(696,11806208973589243494429),(699,3514721),(700,126457998663854),(702,1053945129088696474),(703,128657021952174),(704,4464634531228745654297),(705,26296534923593984359268377),(707,133603213525146),(708,3449191),(709,133605160050871),(710,8966104026902922125513),(712,1089997561312190569),(713,1445708812874612768),(714,129207784399021),(715,86441553801710807428620317),(717,11806208974138932191257),(718,134156727550135),(719,14430150809),(721,968361341596418201),(722,7600878300365559554063),(723,1819518578539003956),(725,23879015370781403396653070),(727,36574286196933771651383344),(728,846779546229530781),(729,702623118883528763),(732,16926990841650492131713038),(733,299615645461891771489036132384),(734,16376553623),(735,711654509541589025),(736,36573843362462369485094944),(738,702640713217089569),(739,100065759207481),(740,8486470650642897952922),(741,819734301381173264),(745,133605361115290),(746,10201014327),(749,126453501706337),(752,1035947775492571319),(756,127008761372879),(762,65889777844154731103076358),(788,1042470036902331519248535846944),(794,711652309847171095),(809,10551893420373096783894),(818,127008090284239),(819,133605361270971),(821,6863008500583537827867),(822,8670996659617572446408),(823,119859251167286),(824,927794302950825999),(825,113261912268854),(826,36573843430029008950460454),(827,927841586380546102),(828,127008023109787),(829,102266863566960),(836,35365286378646173804216326),(849,963872582959571002),(883,19647258394225192691089440),(894,15369650290),(895,15704260699),(905,963869287847886937),(916,1035926881885814886),(935,1094495120471548102),(936,113257751650401),(937,13825409137),(938,1687672),(939,837722313356206107),(940,1094493471136932041),(941,824220310970048545),(942,103366643826715),(943,3383655),(944,23878056036510077672480790),(945,1445712111812001830),(946,3383583),(947,2629919),(948,1445673074652561430),(949,26599578080260235488075790),(950,11843201539279130247199),(951,1058466873409683663),(952,118761685926041),(953,3449209),(954,126451421356128),(955,31074314831330990329219108196030078990),(956,14631256128),(957,10201464921),(958,13892698183),(959,1445722008624889912),(960,36574286156398625823326246),(961,12617998487),(962,1292568830941724704),(963,1950094376537817120),(964,14508844018487257410519054),(965,2941215),(966,13893189647),(967,222109201236019),(968,3383599),(969,1026940026482163865),(970,7490080713748104462364),(971,87421510402081),(972,1697910392007360544),(973,13872496542763753201752),(974,133056612122702),(975,2892063),(976,13892116495),(977,14631256184),(978,36574286196931022469922886),(979,119859250970654),(980,83567246254135),(981,1040449725517127830),(982,103366643802285),(983,33853022344527157685223464),(984,14631256176),(985,1089970077414260850),(986,126458468450406),(987,36574286084320138245832736),(988,14630649915),(989,3481959),(990,14630518843),(991,1044962122311065775),(992,118210050842790),(993,127007486197846),(994,1040450275608486038),(995,133605831139506),(996,1094495670428688586),(997,10201276503),(998,129206509478030),(999,3547423),(1000,19647258394216945615552526),(1001,102816619511962),(1002,133603012305049),(1003,11142297321521979711530),(1004,12215115830),(1005,128657491869774),(1006,3055923),(1007,4464548965583463874585),(1008,14630912090),(1009,1094478076094898346),(1010,932341340871843994),(1011,2892097),(1012,71032509456154024601141306),(1013,120410416455834),(1014,8043496567099238236206),(1015,1445681871819423758),(1016,3383607),(1017,36574286156372784414244886),(1018,986391685037965471),(1019,240186664156269352916145717279),(1020,19647073926779507122053142),(1021,129207314800733),(1022,1292563883072208918),(1023,2810143),(1024,26599578080272879938953242),(1025,3383639),(1026,3088727),(1027,2547999),(1028,1891538234929102862),(1029,1040432131183337622),(1030,125359158419656),(1031,117659958714422),(1032,12214599737),(1033,14315123807345938333762),(1034,240187873930679730081385152541),(1035,102815075917977),(1036,133606032556210),(1037,16309330098),(1038,29319845722916825407553568),(1039,1058448729051619482),(1040,8670811988390934077609),(1041,1062978718233223343),(1042,932341340804694166),(1043,1094504467595583658),(1044,19647258394225192422604814),(1045,120410952958111),(1046,127008023109774),(1047,118211393167502),(1048,12214460470),(1049,2941271),(1050,15705260218),(1051,8486340029205837258813),(1052,8929061886975671803965),(1053,13208413754460270542886),(1054,19647110820264355939139598),(1055,8053858383),(1056,14508844000472858901004302),(1057,1292568831210225696),(1058,102816686727318),(1059,102816686727321),(1060,3481969),(1061,133605428519069),(1062,981863891188064346),(1063,8486484158686758821927),(1064,103366643761203),(1065,767579650770084912868771586086),(1066,1544801199621603384),(1067,102816753819802),(1068,247613398103517356855681695750),(1069,247607957051759260403119505414),(1070,16241262699),(1071,13872496542212319518776),(1072,6862832853051513225232),(1073,13872496542762679066649),(1074,19647258394225192691040270),(1075,1094503914618085530),(1076,990912328639144095),(1077,13872496542762075086873),(1078,1062978719844098255),(1079,87421509361679),(1080,13208332681418425950255),(1081,73450582312183786793984172),(1082,16242262080),(1083,129207314800782),(1084,11806461178466844147744),(1085,13825605729),(1086,931000429492393648415188647990),(1087,711635265403674654),(1088,1058470172078719165),(1089,1026941125658230984),(1090,120410953302203),(1091,91281500151093737711550502),(1092,19647258430258388293386262),(1093,120960977617083),(1094,56523997470041349030756406),(1095,842269349196808334),(1096,1035927981598785678),(1097,1058466323049865370),(1098,1693481561116835896),(1099,95667175825457),(1100,123314123386407213708361757),(1101,2028481148842970340611067096416262),(1102,972895730905194646),(1103,1094495120404332698),(1104,8966153550553756844182),(1105,8412710711340798935190),(1106,113813010899103),(1107,118211594494102),(1108,120410952949902),(1109,8117382631936224346265),(1110,13872496542762007986201),(1111,31435871654542306642878486),(1112,1693488158186733624),(1113,1035930730914758809),(1114,1035928531555958934),(1115,133056611680280),(1116,747805852612901954708832616486),(1117,1094477526070509718),(1118,1094477526070542490),(1119,1094495120471548054),(1120,129207314784410),(1121,1094498968963555482),(1122,129207314800838),(1123,12986944727638752886809),(1124,1400655221998616608),(1125,87971601694743),(1126,118211661480048),(1127,26599578134303431016529942),(1128,133056611729438),(1129,120410617782426),(1130,1094498968359362743),(1131,113262180704314),(1132,8634067138824709456076),(1133,16926990841650492131688462),(1134,8670992143371883397274),(1135,1094490172064940138),(1136,120960976576587),(1137,129207784661197),(1138,129207784562893),(1139,29319845722916825407553565),(1140,788217356233130129),(1141,127558852821031),(1142,113643491624268673533354039),(1143,15705260144),(1144,1099011914909311159),(1145,8080642292014457733263),(1146,968387730009694353),(1147,927841584031473721),(1148,6789108968389319205000),(1149,11806353092076122865689),(1151,6715425585332478287929),(1152,1058448728716075162),(1153,128657491673142),(1154,118761685827735),(1155,55917283791708376690819104),(1156,1089973376486047912),(1157,986390585257705536),(1158,1445681871819456526),(1159,824258249557745814),(1160,1094504467595583690),(1161,133605831139541),(1162,8486475169637500305608),(1163,14362542169),(1164,10551929453568162258970),(1165,289712427268365160154757873716),(1166,13208413754460270772294),(1167,133605830860978),(1168,1053968771340255415),(1169,11437373169657520209951),(1171,29319845722916825407619104),(1172,127008761258150),(1173,122105197422654854925770786),(1174,986391685037965469),(1175,113262180851790),(1176,73450951463264434129682638),(1177,11437508310082001494038),(1178,129207382008015),(1180,1094477526137757862),(1181,1058459725644292241),(1183,8560329705972183711912),(1184,14765744330),(1185,102816485294234),(1186,102816619479190),(1187,8966176069101918019757),(1188,1089984367172657249),(1189,14497276059),(1190,1094478076094898330),(1191,65288783422209257534333078),(1192,13097638680886774136866),(1193,66527500755008),(1195,1058466323519676623),(1196,647232),(1197,12483190848),(1198,127007486197961),(1199,1058472920723677391),(1200,1062970472500002995),(1201,1053944579467083944),(1202,123616834470152191827386402),(1203,120409073991837),(1204,10551929453568162258958),(1205,1058449279075868826),(1206,1026942225639629000),(1207,1044962122311000233),(1208,8670987648019868377263),(1209,1040428282691272873),(1210,10551947455322220896270),(1211,927827294809759772),(1212,1026941125658214554),(1213,69823878784448976383066262),(1214,133605495554226),(1215,1035946125889749142),(1216,1687696),(1217,1094498968963571890),(1218,2028404386888390116774549011906566),(1219,16242262202),(1220,8043465016613079097377),(1221,1058456975590146147),(1222,118210050654367),(1223,1058470171944542378),(1224,11031603344631304355874),(1225,1044962121573064870),(1226,1445686270402904102),(1227,1040450275608436886),(1229,120410080534685),(1230,1035927976296177703),(1231,846779545021571226),(1233,133056612188246),(1234,74051170959814380025741344),(1235,7896134288640320413774),(1236,113257281757248),(1237,13825351744),(1238,128656686399566),(1239,13872987473606244515896),(1240,6510207040),(1241,12617969311018801094687),(1242,1687616),(1243,86869002543134),(1244,13825720350),(1245,125907906732129),(1246,13825916982),(1247,126450683093071),(1248,160949132097932079029763121166),(1249,26296202859679909463449614),(1250,113260301656094),(1251,15704998008),(1252,927803650880184367),(1253,927828388952268815),(1254,986391134678106271),(1255,120407261962393),(1256,927843785403801658),(1257,8671001163217602461900),(1258,128655343992862),(1259,9664602176),(1260,98967590600768),(1261,102815008759950),(1262,36574286124867380446691360),(1263,120410080772283),(1264,124806650757288),(1265,1094503917571063974),(1266,1035945567341568064),(1267,1094503917638443174),(1268,85771571437596),(1269,101716571013289),(1270,12550774954),(1271,127008761110703),(1272,129207784300717),(1273,87421577068602),(1274,927827292729384988),(1275,119853277724751),(1276,119860592648282),(1277,702645111263797276),(1278,981868288160776281),(1279,981886983817895994),(1280,118208238706845),(1281,1094501167718318230),(1282,13825220672),(1283,6494015114102747308174),(1284,1053962723422486682),(1285,128649974636561),(1286,986391685037899935),(1287,1089950282312196193),(1288,133050571571297),(1289,103366643630231),(1290,7600878270131204579382),(1291,1058470170803527855),(1292,846779545021571229),(1293,13577348635934797389872),(1294,111225640025577860217970735),(1295,65289410570967669760229521),(1296,133055537987614),(1297,1094503917571219657),(1298,86867928801310),(1299,15705260152),(1300,100616052662429),(1301,702614872478982169),(1302,127008760987814),(1303,133605830836375),(1304,126451421331535),(1305,126457662546022),(1306,128655344189494),(1307,824246703410593945),(1308,1053968764226060393),(1309,133053390503966),(1310,129205234262191),(1311,1099011914909573335),(1312,990912328102273181),(1313,102816283967639),(1314,123314603015258981706301506),(1315,12618036865013211848726),(1316,118210050850999),(1317,8486430102296889712670),(1318,4464580488031405129753),(1319,8375664084311025746090),(1320,16241868896),(1321,102816485359770),(1322,1053941280395296874),(1323,927840490828922958),(1324,8486430115490425069607),(1325,981870484633411611),(1326,15704998003),(1327,963870386016215063),(1328,118761685925911),(1329,69518842685763405895426071),(1330,98967590600800),(1331,1035927977906790439),(1332,8966144560948835467414),(1333,11437373169657520111647),(1334,10551974491763392094230),(1335,16241868891),(1336,83569393541151),(1337,16242131130),(1338,711652310518341665),(1339,119859250921496),(1340,133055537938456),(1342,98967590600816),(1343,1035889492785487943),(1345,927825092632322126),(1346,981883686357368922),(1347,837753100084912186),(1348,702645112270495777),(1349,846779545692659869),(1350,12618505269611430862870),(1351,113262180851809),(1352,15704998000),(1353,255042247670909137507758366745),(1354,128658297012326),(1355,981886985429156008),(1356,8523418197380820164758),(1357,8966158069548157657238),(1358,119860593377358),(1359,981897980947603553),(1360,8043618117555973234715),(1361,1035941171577012321),(1363,810742502202245148),(1364,963853890657984601),(1365,10671595673),(1366,1099011915513651410),(1367,1884256),(1368,1058466322848006215),(1369,73148683047312037197529166),(1370,102264782872600),(1372,128655343943704),(1373,119859250855952),(1374,16242131040),(1375,8634040080387332194393),(1376,8486466127797655748697),(1377,12483190896),(1378,14362214489),(1379,12483231859),(1380,16241868920),(1381,117660227149882),(1382,15704260667),(1383,15704997984),(1384,73450656225244926266245210),(1386,13208765039629923311714),(1387,12483125344),(1388,8412557569709665771688),(1389,133605092679832),(1390,299615645461891771488432029721),(1391,86871619936289),(1392,842273746303328289),(1393,837753100084658209),(1394,1035946124346056878),(1395,102815008759953),(1396,16308986007),(1397,16242131008),(1398,14630608960),(1399,102815075917981),(1400,103366643867802),(1401,102816619405466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24841ec831b12fd 0x28c2e485e106e2 0x128c439873e8bc3 0x294c203873b0576) (w 0x23f610f881f15e2 0x1ed425385d30e7d 0x178429388fd0d5a 0x111c46f45278046)) (q (w 0x5c44f582588ba7 0xadc15d841b02c6 0x14140d6850d08aa 0x12d428642598812) (w 0x23540298407035a 0x18403380e304b2 0xff43c0425980d2 0x1224245816504ca))) (q (q (w 0x1786243826304ba 0x17844c3835514e5 0x122c4834355886e 0x1cfc41b848704ba) (w 0x1ab43da84a701b2 0x96417b83550d8a 0x149c033806100d2 0x4a430243558046)) (q (w 0x16fe2df85278266 0x1e0635c81290c65 0x18fa41bc3ed07a9 0x16fa47ec6c50252) (w 0x10dc2f0490781ae 0x37c2f0ca730f6a 0xfdc033806100d2 0x1de2490c11915c2)))) (q (q (q (w 0x2bcc0c981291216 0x1de20c9c5bf0232 0x3642f0490b8252 0x241c033806100d2) (w 0xd5449085bf0326 0x1d0c439885c8327 0x207c15b82bb080e 0x64c011867b15e2)) (q (w 0xeac1d28ac48bc3 0x1d8e17187628cf7 0x122c13282ad092d 0x121c12e867b0c42) (w 0x19c030806901b2 0x12b425387150e92 0x8c2f082590d62 0x1b243ad81930d92))) (q (q (w 0x245c40a40238326 0x19fc459862503f6 0x2bc440f8af3054e 0x1c6451384ad0d6a) (w 0x9443b87508327 0x19fc0d881fb028a 0xadc43945e1854a 0x101c3a384a30e9a)) (q (w 0xa940e385e1103e 0x1b340c98af1043e 0x1d422f0c0230e96 0x2b241ba83d90636) (w 0x1d2c0c985e1138e 0x2b920c9c0230d9a 0x12b456845c98b92 0x28c2e486b51592))))) (q (q (q (q (w 0x64e01187390326 0x140430182591165 0x64c06e86470e12 0x2b92280c0230e32) (w 0x38c0c9850104b2 0x1d8c16342598326 0x237c13281650dee 0x1b34384825d04c6)) (q (w 0xfac3b745018e82 0x162c56d897f0f26 0x18941fe82ad0a02 0x18403480d90912) (w 0x12b4255871900ce 0x96435a89c71592 0x8c36687390326 0x189451486468327))) (q (q (w 0x64c08c81330252 0x28da011c0230d9a 0x209418f4193827a 0xc1c18580b884b3) (w 0xc7e4f286b88617 0x140639f84a30e75 0x172603380690911 0x170e09d81390b85)) (q (w 0x173a2f0c90b0f4d 0x4c62e2860d0262 0x171631e81290d85 0x17ca33dc0a314d1) (w 0x65456c467f8242 0x5ea0f6c1eb03da 0x87c2be417b8926 0x7ec3f7470981c6)))) (q (q (q (w 0xdc4445475b811e 0xee631a83b88ec7 0x267a31ac16909ed 0x26c47447ef81c2) (w 0x1a5c31a873c902b 0x21ce05085548c6b 0x22ce20b841b08a5 0x19022eac5d50d05)) (q (w 0x1ba2485c6370952 0x4a436347818f02 0x4a435e49218e42 0x26c40948a24924b) (w 0x24964928636926f 0x1e0249ec9210c81 0x262435e4937926e 0x1b1c09c85fc92ab))) (q (q (w 0x26661a486a69313 0x166e2cd80810ed1 0x17624d0c41713a5 0x170e2e185f9026a) (w 0x1c824d8c9250e15 0x20fc39345218a42 0x274e4eb86c8907f 0x23ea4ebc9f70e15)) (q (w 0xd2439348fb84da 0x56c20c893e93cb 0x262439049f7882e 0x185c08e86389313) (w 0x41a2dfc5bf0d7e 0x25c05a4a258ffa 0x244c1f94a2980ee 0x29ee49884050662)))))) (q (q (q (q (q (w 0x27e216cc2d705b1 0x1852540c7bd095a 0xb12552c6bd0266 0x4dc35f4ab783f6) (w 0xb0435c41378b86 0x170e254872c8583 0xb2a2d9c5b30d91 0x6843c44ac98b8e)) (q (w 0x2b4e112857c95a3 0x1ac256cc0d71299 0x2b8635089999332 0x17cc09c859309fd) (w 0x1ba435c86f30d0e 0x2bce06b82a095cb 0xe2e1c3838b1229 0xb1c48ac2a70a19))) (q (q (w 0xcc4195882295eb 0xcc6137854a8657 0xe1e1c3839100a5 0x1e0a013c125004d) (w 0x34c089811701ee 0x1cf40b4869681ef 0x152e5408ae08723 0x194a2e1c5c30e1d)) (q (w 0x13b429f47fd8ffa 0x275c254852095ef 0xedc42c45218fb6 0x10ec1fd8033005a) (w 0x1e44198857703c2 0xb2c29d853f0a86 0x1b1a21dc26f02d2 0x14fa57cc61f0266)))) (q (q (q (w 0x1a1c52c808f0662 0xcc257dc6ef086e 0x2bec3794afd886e 0x1eba57dc6f711ee) (w 0xfec1a282af076e 0x2bfe29f8575058e 0x1272179c2f3074d 0x1fc17983ab08fe)) (q (w 0x1dcc26b863504a2 0x10ec0fa81f115fe 0x1cf4391826f02d2 0x1cbc32e86df0c42) (w 0x2bec19183db0e96 0x14fc0b4833085e7 0xd24047871f0eea 0xbcc4f2832384de))) (q (q (w 0x20c457d82d91502 0xb0437442f395f6 0x188409987228583 0x26c4f981108877) (w 0x46430b812b0bf2 0x16fc160843b0692 0xcac0538a8105e6 0x29ec16c838b07e6)) (q (w 0xb064da854b0a42 0x228a16cc6ff0e15 0x5a43fe807f06e6 0x9bc191873d0c86) (w 0x242a179c83f1062 0x191a191c2d90252 0x18aa1c5c7270252 0x202223fc68d0252))))) (q (q (q (q (w 0x5a40fd803515fa 0x18d638f87230c72 0x1bfe25b89310a41 0xa84086848112fd) (w 0xbcc0698a1901ee 0xc7441180a715f6 0x1bfc29089a10aca 0xb042a582bd07e2)) (q (w 0x24c419140f7896e 0xaf408c8a19096e 0x43616080f70a96 0x2b7c1df80131451) (w 0xfbc41180a70c6a 0x43419189a1063a 0x1e04093838b08fe 0x12dc07b81191432))) (q (q (w 0xb042a582bd07e2 0x12a42fb40f7936a 0x51c08b410d8bfa 0x20f431941478222) (w 0x1d9c22842c18d72 0xc7615387d085e7 0xcac56d809d1141 0x14841c38a7b07e6)) (q (w 0x2b6204ec0f70a96 0x3dc2a5809d057a 0x3de0518262813b 0xc8e52f83b90c55) (w 0xe72195c0970aa9 0x270c34943878ffe 0x1c921dcc7010c7e 0x23a405343f18692)))) (q (q (q (w 0x12063b3810887e7 0x42a25bc0c30211 0xe0442c43ff87fe 0x23c57b80aa8703) (w 0x2c0c189848a43 0x4240f081df0032 0x8b43e784dd0216 0x661b887aa8017)) (q (w 0x110a0c1c57912fd 0x2c164418b8316 0x442005c5450596 0x10d4476444381a2) (w 0x4cc22186228aab 0x24c08c81290c8a 0x4a409c86450c02 0x1bd2221c7250d96))) (q (q (w 0x261c18d874907e2 0x15e63e7810a8acb 0xfec1f080df0e2d 0x9e404785430aee) (w 0x4fc0a086230c02 0xec2218117022a 0x8dc1a7891a8c6b 0x12741fd843d06fe)) (q (w 0x150c3b98577093e 0x9e404785210a7e 0x8dc0498600846f 0x1b84399863500fe) (w 0x1d344a4867d0886 0xd2447a86f4846f 0xebc1dd87070c02 0xb7211bc74d046e))))))) (q (q (q (q (q (q (w 0x20341e9836311c6 0x1f7410943d38e6a 0x7ec3a442138922 0xebc3328706887b) (w 0x135c53546358756 0xc1c46246ff89f6 0x5c410f825a8e03 0x1e0610f8a4284b7)) (q (w 0x28223eec1ad1121 0x171c2ea47ff904a 0xe7447083368b8f 0x13ec27e85670aba) (w 0x166a2aec9690116 0x6b457a459b8242 0x202647b86b88bab 0x20c61da80830731))) (q (q (w 0x422102c1a90409 0x65402b47858f0a 0x13ec3b286289123 0x23860d5850c8c53) (w 0x7ec04780351219 0x2436279825091eb 0x21da498c877080d 0xbac46249858076)) (q (w 0x279611484ce9343 0x42a220c1890881 0x21c060490d921a 0xa7a521c1090216) (w 0x940844a5f8362 0x2a06085862a94f7 0x291243ec87d0d35 0x18c4804347868e)))) (q (q (q (w 0x12a4252888c948b 0x6fc119885a911b 0xb2c0558187000a 0x25b20c3c10b015a) (w 0x8ce19e833f060e 0x1c8a4b6c11d0ae1 0x2bd60bb8adb8046 0x79c4f581cd14f9)) (q (w 0x9f453e41cd847e 0x2bd44a24af784f6 0x61e0c382c695eb 0x210a57dc09f15e9) (w 0x943c1810b054e 0x99403f873103da 0x17fc57d86430242 0x2bdc57a82570d92))) (q (q (w 0x7b411f878283db 0x1da416341ed95ea 0x69c0e6829e8ed3 0x2bd412b825503da) (w 0x7b63c08af4839b 0x5dc032840711a9 0x217412ac1ad1272 0x6b43a18af5039a)) (q (w 0x9bc34e41cd83da 0x33435841ed8d6a 0x9bc04740cd8e2a 0x210e34c86cb0e9a) (w 0x2af242eca710d7d 0x12ec25a83d50b7a 0x1a9c150806500c2 0x772538c06100c6))))) (q (q (q (q (w 0x16442104abd83f6 0xebc20186350e7e 0xedc40985470a16 0xd3c17e87330dc2) (w 0xede3a683490dea 0xe6c1ce837706c1 0xdde4d0880c86c3 0x1374164828b0fad)) (q (w 0x20b438344218a8a 0xa34432450b8116 0x120416445478f12 0xd42a3828b0526) (w 0xa2c179429383f6 0xa2e0fd85470212 0x1206071857f1411 0x25022a3c3ed1481))) (q (q (w 0x287a31aca7307da 0x1594539473f8286 0x1fa435045658c6a 0xfb45378a510692) (w 0x129c4c386b114e6 0x129454245658aca 0xd240cd46358f66 0x130e261850c8fd3)) (q (w 0x141a4e0c26d1381 0x287e0d681e9031a 0x25cc20484b908a9 0x1cd451e82bb02c6) (w 0x29065398505035a 0x1c943d982071421 0x14140d68a4113da 0xadc51e4a4194e6)))) (q (q (q (w 0x290653985051482 0x232613788c909ed 0x8dc5074a6f8416 0x191452087250e92) (w 0x283e15e8a8a846f 0xbc194837d10b1 0x25d407980f10052 0x14f417e876509ea)) (q (w 0x4a4164881d0a76 0x29cc48a80c507c2 0x1c5c39986e10cbe 0x8dc52080a7087a) (w 0xaf428640f18e4a 0x3c6078862314e6 0x134a079c3b70e91 0x1e242a98029005e))) (q (q (w 0x1b8432f83c907ba 0x29c21e87170e66 0x68411b81291482 0x1d241a9834f01e2) (w 0x145c0ee43298e4a 0x151426e82cb1086 0x3cc19483fa86fb 0x1414223857b0b1e)) (q (w 0xdf439282370252 0x4a452080a7087a 0x3c40d08725046e 0x1852078caeb0e92) (w 0x4940978637141e 0x26c406e815681e7 0x3c425280f30bae 0x4645398505035a)))))) (q (q (q (q (q (w 0x10244b840f395d6 0x6b4103803d12e6 0x12944eb4125943e 0x1e4c332423781e2) (w 0x27ac12d84090932 0x12e43e8863508aa 0x143415382b70576 0x66c3f680511442)) (q (w 0x75c3878025046e 0x12940798aeb035a 0x8de539850501e2 0x29cc15b82bb0c69) (w 0x232410f868a84b7 0x59412d829f0416 0x6b411b8a1f0a0e 0x29cc28280f315d6))) (q (q (w 0x3ce07884a50e32 0x28f42eb812504b5 0x2bac38a80f30406 0x141407884a514e6) (w 0x175c101871481e7 0x28f412d8aeb024a 0x29cc28280f1094a 0x2fc40f868a8407)) (q (w 0x1fb451081091382 0x287c012820303ae 0x141409285d7026a 0x29e407884a514e6) (w 0x14ec1a6876501e6 0x29cc28281250bae 0x8de07884a50e2a 0x4d411b89150591)))) (q (q (q (w 0x3c425281250bae 0x29e45398505035a 0x1432079c20301e6 0x14140d680f304b6) (w 0x16e2079caeb14e6 0x1eac38841258242 0x1d6c46d81690932 0x11c4d881358d16)) (q (w 0x9407980a71442 0x80e07884a515d6 0x8de573884d0e15 0x1c541018a7302b2) (w 0x1ac03180f1094a 0x29ca0acc20b04ca 0x5660ac8329843e 0x4d43e882491051))) (q (q (w 0x29e209ac68b03f6 0x2ce08c81210166 0x2da092c26d0249 0x80a026c0b9009a) (w 0x18c38a871904de 0x1a2c1058aeb00d6 0x2de07884a50652 0x66a05ccae70fc1)) (q (w 0x160c37c87ab13ae 0x5a438880b914f2 0xb1c29d87f1049a 0x2bac053871904de) (w 0x1ac194868b0416 0x3cc03380630f2e 0x143415380f1094a 0x29e205bca73016e))))) (q (q (q (q (w 0x1e4429d84ff046e 0x9405381fb03be 0x684194868b15d6 0x2dc14e80630f2e) (w 0x3c425280f314e6 0x2e607884a50e2a 0x1e242bd80eb07f5 0x1c540fd81350016)) (q (w 0x2cc47c86150e16 0x11c02680110756 0x18c02e81630082 0x1c34387821900d6) (w 0x3cc05386550da6 0x2dc0d581a102b2 0x49453c850514e6 0xca434580b91442))) (q (q (w 0x2bac10580f1094a 0x12944d84041804a 0x2fc568404d81e2 0x29cc059c145053e) (w 0x7ec5108041004a 0x13407980a715d6 0x42405f8144816f 0xa9c228853b0eca)) (q (w 0x29cc0fd804d016e 0x2bac01280f3014e 0x129438a8a210082 0x35c07c404d81e2) (w 0xa9c1798108816f 0x7ec0a280b3017e 0x175c0fc81448167 0x29c06e8ae70f2e)))) (q (q (q (w 0x10401280f30126 0x1294539804d15d6 0x255438540b981e2 0x49615e85b081d7) (w 0x1c540fd80dd0289 0x10402680b901d6 0x1294539802515d6 0x10607980a701e2)) (q (w 0x45a026c0dd14e5 0x22b438c40b98126 0x1a2c2c1826d08e2 0x45c050809f0df2) (w 0xb2429f8773094a 0x29e4075871503f6 0x3c4252804d0172 0xa9c02080f3014e))) (q (q (w 0x9ec542404d95d6 0xcfc0cd40b984fa 0x11c423a858081d7 0x3743c18116826b) (w 0x1360268a730082 0x12720acc26d04a1 0x66e49183af08e2 0x1c2c020834901d5)) (q (w 0x129438a80f1094a 0x26c43c340eb81e2 0xb7c137883b0b1e 0x29c0b481fb01d6) (w 0x2bac38a804d01e6 0x1c6407884a50d16 0x7e607884a50e22 0x1dcc0cd84a10fd1)))))))) (q (q (q (q (q (q (q (w 0xb2c29d853f0fe2 0x1c2c38c892504de 0x3ac345804d1442 0x3c4252871503f6) (w 0x107c07980a715d6 0x5d44a240eb83f2 0x15dc07488c683f3 0x150c014802f0bea)) (q (w 0xb2c41e8521020e 0x7ec09082790c52 0x238405c40e98762 0x14140fc884704b6) (w 0x29cc07580f1094a 0x129438580eb0046 0x2e6075809501e2 0x2e453c808301d1))) (q (q (w 0x3cc0538a73050e 0x1c54575804d1442 0x3c425287190e16 0x1fa441683548173) (w 0x1c6449280b90df2 0x13407587150e16 0x10607884a50082 0x13613d821504b9)) (q (w 0x200c29885ad0335 0xf6c4ee40b98ada 0x26cc1ae846f07aa 0x18a448c80bf0172) (w 0x16dc20940b9875e 0xe1c4b440e98b1e 0x48442e40eb8116 0x3c656f85f90c72)))) (q (q (q (w 0x1c8a079c34f06bd 0x2724379419b9552 0x85601a863e8407 0x115211bc5c50e39) (w 0x1ef43534249835a 0xbce030880a84b7 0x62e23482ff0315 0xca60c7885702c5)) (q (w 0x4521a6c0850735 0xd5601f87e500c2 0x98a1bec4b5090d 0x8842de859d0652) (w 0x1a44a688bd038e 0x8c374438780a6 0x14c202857e876f 0x95c110880b11e2))) (q (q (w 0x202c24087da8827 0x744413443d8442 0x58c21e81ab128e 0x63c1db84130486) (w 0x1e0a0e8c6ed04ae 0x18ca12bc781038e 0x1b9c04f87d50cfe 0x68412a80a703f6)) (q (w 0x1ae437982a70f02 0x8840e8825d02ca 0x8840e8825d0f06 0x4841da849683a3) (w 0x28c319848b0dca 0x1ae4376809f070e 0x17cc37b8783054e 0x1e040e38a5704fa))))) (q (q (q (q (w 0x24e41328783047e 0x20620e8c1d11176 0x71c19483b793c2 0x8fc0c78221117a) (w 0x104e25a8484847f 0x12d41c3443d8442 0x1d6c3174475882e 0x136c2df81090c86)) (q (w 0x99401281e30a3e 0x29c450842b067e 0x1eb40e480bf0342 0x11d44a687e315b2) (w 0x105c1c3824313c2 0x98c12e818f02ca 0x17244a6442b8442 0x10f2215c42b087a))) (q (q (w 0x10ae215878308ea 0x8fc4a641d183a2 0x8fe110825d04c6 0x4ac3208a370bf9) (w 0x23a21ec119023a 0xebc3cd44758efe 0xa7e25f829e8943 0x1514298890d0595)) (q (w 0x9bc47686290b6e 0x1d342c880bd075e 0x22c221874910ea 0xfc43ce40bd8a02) (w 0xd405944bf8fd6 0x261c0eb870889ff 0x265404745178a0a 0x154e3eb85008a43)))) (q (q (q (w 0x7ec50e84490fad 0x15fc17589788893 0x112428081790902 0x14ec2a087911092) (w 0x145c34c874d1086 0x1d243a282f50816 0x14144c380e30886 0x14020bcc6cb03ae)) (q (w 0x12fc3a4444985c6 0x1206282898701c6 0x12fe01180bd0d31 0x12fc28bc1731251) (w 0x120416e825911a2 0x294c15d87b30e4a 0xdac03289a30542 0xf541eb876300d6))) (q (q (w 0x141407182f50816 0x12064c38179014e 0x228c4d185170179 0x86403588d10f66) (w 0xa844ef82590d32 0x12ec50987ad15e2 0x5e405380e30816 0xbd440683eb130e)) (q (w 0xfea05ec4810a0a 0xd40054179875e 0x47407088d084b3 0x187c43a8505087a) (w 0x261c05e84a3057a 0xf6c3ef8720887b 0x261c38485048903 0x29540b887c0897f)))))) (q (q (q (q (q (w 0x12fc4c382b70576 0x211a28bc0bd0946 0x128c15d8a5504fa 0x16064c382b7017a) (w 0x20943df84490f39 0x1fc468843501c2 0xe5c1cc8831093e 0x14ec29f88030ee6)) (q (w 0x9e424b82c708de 0x268c2c088b7157e 0x1414205843d0a2e 0x1d1c4c38875054e) (w 0x10f625f80bd0946 0x268c2c181350e8d 0x187c095843d0d2a 0xa9c05e84a3057a))) (q (q (w 0x1d8a09ac98710ea 0x141409a87470902 0x21d415380bd0946 0x10bc2804135930e) (w 0x11be2bf88688893 0x5940b484350891 0x1fc43b984f7093e 0xb1c238853b0a7e)) (q (w 0xa9c205811d092e 0x1a5413782bd0c3e 0x21d405e84a3087a 0x4cc4934449930e) (w 0x21d415383db0e42 0x128c4c382bd0c3e 0x11bc4684481817a 0x120428280a70892)))) (q (q (q (w 0x128c21e869504de 0x11264c38875017a 0x20942ee8a0b0f39 0x11c4444807f11d2) (w 0x4d42fe82a7092e 0x9bc28280e10892 0x2f4251843d0d2a 0x1c82224c98710ea)) (q (w 0x6c07744818266 0x135406084d300e6 0xfec17f889909ca 0x15dc043849f0e42) (w 0x234444484f50ee6 0x123429e853f0a86 0xb1c2248471091e 0x1d1c1378481092e))) (q (q (w 0xa9c36e865b0e56 0x5fc15e861f10ea 0x261c15b82bb14aa 0x128c09a843d0d2a) (w 0xb8c2ae401b817a 0xebc3b1800e80e7 0x6c25d87470e42 0x2f425189870a0a)) (q (w 0x1e442f485528037 0x23d4007853b0de2 0x234449080b9011e 0x1434237826f0342) (w 0x261c282840b0d2a 0x7ec39087470036 0x128c3a18875014e 0x261c2828709017a))))) (q (q (q (q (w 0x131419684648183 0xf541eb81a7081e 0x8a077c2a30542 0x38c077413593de) (w 0x6c4c385050182 0x1e0c1b888a28183 0x261c17a80b9001e 0x4cc1f587430036)) (q (w 0x141406083ed0c3e 0x1d1c34a826f0e42 0x2e643a80bd0946 0xa8403587830ffd) (w 0x141405c88d101c2 0x102c09a801b130e 0x2e605e84a30e42 0x24a428040ef897e))) (q (q (w 0x1e440ee87d702ca 0x9bc0d0808f0a76 0x7ec07786950a1a 0x187c09980b9014e) (w 0x102c060880d07da 0x6c4c382f50a0a 0x1c843a3874310ea 0xa8200dc0bd0946)) (q (w 0x95412e40b981c6 0x2f41218386817b 0x1cb400d87e314be 0xe6205ec2b702ba) (w 0x104a060c703157e 0xa6c2be40ef880e 0x63c3c088ba826b 0x5d4077415d8036)))) (q (q (q (w 0xaec52a815d1272 0x3be05e801b026a 0x6c2e482f3080d 0xd74060413581de) (w 0x14ec245880300a6 0x48455f82c7092e 0x3dc36387470bfa 0x994194827d0c82)) (q (w 0x69c12a8a55013e 0x4d411f88bd00fe 0x1cb400d82a701de 0x1e0c45d4053817a) (w 0x2f40d38a5502e2 0x2f600d80530fc6 0xd40f1892109bd 0x9940d086c703a2))) (q (q (w 0x1f8c3c188bb02ca 0x6c02980bd014e 0x2f406e8640817b 0x2f600d8053129a) (w 0x2f4060c78304b9 0x95c0d8405380a6 0x235420381770f02 0x24e412e801b00ca)) (q (w 0x2ba400d40bd8036 0x4d61db816281df 0x8fa0aec0350eed 0x95600d80ef01c6) (w 0x1f8c11c82bb1509 0x29c0ae81d08473 0x68431b816504ca 0x2f445d818f0472))))))) (q (q (q (q (q (q (w 0x12a435e801b01de 0x247a0aec25500a6 0x69c0bb8135080e 0x6c07788bb031e) (w 0x4a43854135817a 0x4d431b86bd02ba 0x22ec0c782550472 0x14c25480bd01de)) (q (w 0x3bc11f80dd0036 0x12ac36340538036 0xdd424340bd8d3a 0xebc5668aca81df) (w 0xeac2c58135801e 0x2a64203415d8036 0x68a0bbc98306de 0x20d400d848701be))) (q (q (w 0x6c41a837500a6 0x1a7c001423980a6 0x5400280e70c96 0x42c05680ab051a) (w 0x15143e784f1058e 0x48446783990ada 0x192c00142558106 0xa3400a800501ce)) (q (w 0x41c08580ad0156 0x125c2db87cf09e2 0x121c24589c7093a 0x20c12a835d05a2) (w 0x48441a83c50036 0xe029823913aa 0x90c142818f01ed 0xc007836f090e)))) (q (q (q (w 0x2ae441a801b017a 0x6a041c26500a6 0xeac0e580f78b16 0xa041c0530106) (w 0x2ae410681cb04f2 0xe02980bd138e 0x73c053808f1521 0x122c24e85b70a8a)) (q (w 0x3dc20384870756 0x9e4001898306de 0x6c4e380bd0242 0x2ae411c89d5106a) (w 0x121a001c08300a6 0x16fa041c49306d2 0x156400140f7906e 0x24840948ad68397))) (q (q (w 0x12ac2ee4255817a 0x5744e342578b9a 0x29ec19f415d80a6 0xf5446c80bf05d6) (w 0x15c0588310850b 0x98c44b84290026 0x74c03f82df1016 0x8342628399072e)) (q (w 0xa141ae836f08f6 0xf6c203841705ba 0x2b3c24b82a713ba 0x7bc2d688030f9e) (w 0x12742db85450596 0x9ec4b1825502ba 0x20c13280bd04fa 0x72c41a89c70036))))) (q (q (q (q (w 0x14c11c89d50006 0x1fc40581b48027 0x2fc197810703aa 0x131423d89791106) (w 0x7bc00982d708c6 0xa9c2a287cf0596 0x127424b83db0b6e 0x954203841713ba)) (q (w 0x9f413d8963159e 0x6c0e58265017a 0x8e44ea8003138e 0xe0ae8053106a) (w 0x20d4001848b01dd 0x20d421f80530036 0x187a001c0530036 0x20d2009c60b0956))) (q (q (w 0x27540968ab9139e 0x6a029c119023e 0x15e00983ed1096 0x14e567883500a6) (w 0x5ba041c2bd1259 0x16fc07082a10976 0x3be029801b0106 0x4b655284a915f1)) (q (w 0x49449284a91279 0x3bc02982d9025a 0x3be09089c080a7 0x60a0aec4110881) (w 0x13041ea41838146 0x1c34441b58542 0x545358923093a 0x74e57686c68397)))) (q (q (q (w 0x6c08b806506f9 0x223434541d58542 0x121c1ae8399010a 0x289c1da80030036) (w 0x125c29d848b1006 0x289c1da81d3058e 0x171c1538053021a 0x2822086c2a10006)) (q (w 0x75401f810d06ea 0xe0c109410d8036 0x21ac055824f0456 0x13c41da808504e6) (w 0x200c2d6856d0a62 0x43606e810c83ab 0x43608680dd0af9 0xa940d8c2bb0361))) (q (q (w 0x1ffa106c0e10fea 0x384106809306ea 0xb62106c10d0036 0x23a4106882510f6) (w 0x43404980dd021a 0x83606e82a4821b 0x406080810d0361 0x832086c4a90e75)) (q (w 0x1a7c2a841018202 0xc941bf82ff02aa 0x5240c082890452 0xfec20a849d093e) (w 0x15cc2d68251049e 0xe642b688030a62 0x95a0d8c1bf075e 0x12ac354420d87e6)))))) (q (q (q (q (q (w 0x6c416542138e56 0xe642b68545058e 0x1a7a0d8c3af04de 0x95636e82398956) (w 0xbec192837f1235 0x15dc1cb849d07f6 0x14fc2a188030ee6 0x6a13dc3af0a76)) (q (w 0x40a142c83506ea 0x121c24589dd07b6 0x14c00d83af050a 0x28d44e3826f106a) (w 0x40456780030202 0x2b3a080c101017a 0x22c029835d0362 0xc51a810113aa))) (q (q (w 0xe5409a41b1817a 0x524114885a850b 0x6fc0c080150012 0x25a4128824f0736) (w 0x14c440182cb1232 0x16dc2d685450f9e 0x122c1428497093a 0x6c13781b1090e)) (q (w 0x2f412a821300a6 0x28d408089d50116 0x2782004c9c70006 0x289a0d8c2bb056e) (w 0x6a142c01b06ea 0x289c25982b782de 0xa14243800905e7 0x21fc31542858036)))) (q (q (q (w 0x5760f8815c85eb 0x5e2188c4bb0541 0x22c523432d8fce 0xade15b8008865f) (w 0x6c33383cd12f9 0x11f215bc2b70012 0x248c1578015000e 0xb1c4b4891914d6)) (q (w 0xda62a287cf0a62 0xe1e11482b1099d 0x248c16382cb0302 0x1d9426b853b14d6) (w 0x165c1dbc26f09f6 0x6fc0c082b2881f 0x14ec16382cb0452 0x142451289190eca))) (q (q (w 0x6fe15e875d0116 0x6c235840f0c3e 0x9bc004828700a6 0xa140e980031206) (w 0x196c08082b71216 0x133a114c4a90e56 0x13cc53541818302 0x103e1d782d88567)) (q (w 0xa1c02981bf0c29 0xa140e9826f0012 0xc48181011216 0xadc114870d0caa) (w 0x1fc420781ca837f 0xa8415382c70a76 0x1b4c0df83690b6e 0x240c142826f0452))))) (q (q (q (q (w 0xadc48581d30006 0x14c00482870202 0x72e05f801b08d6 0x19540e583b712d1) (w 0xa1411481bf0e1a 0x242c0e980031206 0x241438101056e 0x72e00d846b00a6)) (q (w 0x6fc0e583b71231 0x242c11486550e1a 0xa1415b890303a6 0xc0808009050e) (w 0x26029801b08d6 0x12441bf83fb05b1 0x135424385a906de 0x127c24e81890916))) (q (q (w 0x3c23585730b5a 0x14c165801b0012 0x107c20387c68203 0x143c12681d902da) (w 0x3c2358503099e 0x7aa0b6c01b0012 0x7d405388ef02ee 0x21c012816d0402)) (q (w 0x1fc4083810900fe 0xac40f781010eca 0x14c16382cb055e 0x40600d8009001e) (w 0xd141f086d31135 0x1f6c01582d907f6 0x12141b78407105a 0x21c012848b090e)))) (q (q (q (w 0x15dc0838109093a 0x14fc2a187650ee6 0x3c02981010a76 0x29a2080c01b0012) (w 0x6fe03f816d81c6 0x7663e781cb820e 0x105425485b70e1a 0x14c080872b0d52)) (q (w 0x6c004800f1036 0x125c1b7856e8203 0x14c14382ad106a 0x7d600d8009001e) (w 0x122c24e81d90b6d 0x1a04481836f090e 0x206c02981f50202 0x6c0018009001e))) (q (q (w 0xbb403089788203 0x260c3a783a5080e 0x24007881b06de 0x6241c341d98036) (w 0x93c16382cb0822 0x1dcc26b853b0936 0x298408384fb0eca 0x14c23584870916)) (q (w 0x240c00d8009001e 0x76441a82870006 0x6a080c1010756 0x404004800f06e6) (w 0x19540b6864a8203 0x289425484ab00fe 0x4040a486490cb6 0x24007881b00a6))))))))) (q (q (q (q (q (q (q (q (w 0x1d8a080c01b0006 0x240c0ec83bf101a 0x206c2e3826f146a 0x6c0018009001e) (w 0x9440c0824e82db 0x18ec31385310303 0x11ac3fa862b037e 0x6fe06f8a688313)) (q (w 0x192c0df807f0301 0x62451a821313aa 0xac42a285310596 0x125c2db82a7055e) (w 0xeac24581f5093a 0x11ac1b781d9090e 0x24007881b00a6 0x5b4080801b0006))) (q (q (w 0x121c25a81c88303 0x24007883506e6 0x4040c0890b0036 0x12a430a410182da) (w 0x20d409281818c3e 0x62405081be8313 0x6c004800f1036 0x20c0e586048313)) (q (w 0x12742db87cf00ae 0x76424383ab0916 0x3c40d805306de 0x6240b6801b0012) (w 0xaf457940578202 0x40402b8181106a 0x2e4080c1d300af 0x3c1b78487096a)))) (q (q (q (w 0x2f4080801b0012 0xbcc243405780ae 0x24007836f138e 0x15c51380b98036) (w 0x40641a875d00af 0x3c080837306f9 0xb1a080c01b0012 0x13c405586bf01ce)) (q (w 0x16dc30b85f90a8a 0x2e4029849d13ba 0x29a403f83ab106e 0x206c3c983d507b6) (w 0x76402b80bf11a6 0x4041b784870916 0x14e00d8009001e 0x6d451a82731571))) (q (q (w 0x234c243879300a6 0x4041b781d90172 0x3c40d8057017e 0x14e00d80030012) (w 0xe00182211069 0x1a9a02bca5b1541 0x20434540b995c6 0x6644b940e78bee)) (q (w 0x894244410192de 0x89c23e416d86e6 0x6261c586cc8303 0x1a020dac2f50c8d) (w 0x9bc3a541bf83da 0x23e20e4c6970d92 0x1e4c51441cb812e 0x20840ca893883b3))))) (q (q (q (q (w 0x19c431c417182e2 0x1bdc5418adc832b 0x7b637786f30be6 0x7d632180350de5) (w 0x213a109c2e3072d 0x242a086c169021a 0x46409681291432 0x4b415e81d3106a)) (q (w 0x894029412d906a 0x8a6020883503a7 0x14c110810d1205 0x1afa086c8350082) (w 0x29fc37942858046 0x1a4c045863e855f 0x1a0425386988563 0x56c0af8908856f))) (q (q (w 0x12b435542d982c2 0x4bc2ec42f38e1e 0x4be09886170d7e 0x2e2098c1231525) (w 0x1de453b81390f7a 0x9ee13d82c68173 0xe5c4d98a150561 0xac61cb8a4b0732)) (q (w 0xd243778a1b0ded 0x286c2af891c868b 0x179c13c864686fb 0x70617e81c0870f) (w 0x22ba05bc077016d 0x21f217ec2e30116 0x21e43a3436d86da 0x2d21c5c6c70d2a)))) (q (q (q (w 0x182a05ac0bb0482 0x296c35280c5018e 0x31e1058052818b 0x1882120c66b0d15) (w 0x18321dbc643023a 0x7041fd440f84f2 0x14ec2b982c9058e 0xab427c876509ea)) (q (w 0x104609987268383 0x104e393813b0bc5 0xe62207c40f0bc9 0x105640187f108e6) (w 0xe92214c4050b91 0x17ba1dec365077a 0x10f62f285f90266 0xb72095c12b0c2d))) (q (q (w 0xe02220c9570e02 0x6ac19444498602 0x37c4494463854a 0x11964ac86b906ea) (w 0x11be1ba88931369 0xf6c35f81790d99 0xc4c2b9894108f7 0x1a7425b85ab0eca)) (q (w 0x9435c831f0b7e 0x183420f83950c5e 0x1d942b9847a863f 0xc7c3b785bf096e) (w 0x2fc1ba80e30d3a 0x9412f860d08de 0x276212fc4650c5e 0x7940b9882708c2)))))) (q (q (q (q (q (w 0x12242198047047a 0xdd42148893155a 0xe5412f86c5080a 0x10a4534404788ca) (w 0x1b0c202898300c6 0x9820f2c0470d76 0x18445f897f0e02 0x11c35d836f0d86)) (q (w 0x2b7c4ee41e583ca 0x1b342e386bf0776 0x19ec2f784870916 0xf541ed809700c6) (w 0x1aec1b781e514d2 0x11e3618465008e 0x1b342e389530fe5 0x1de443380a702d2))) (q (q (w 0x121c2458683008e 0x1fc04b80630146 0x1de20f2c3730d8a 0x684273423d808e) (w 0xb742c784dd03c6 0xff40b48393084e 0x1a0c053806d090e 0x744433822502da)) (q (w 0xba419c8335047a 0x7941d4897f05be 0x1b14361802506e6 0x1a403385d283cb) (w 0x288c16e41e583ca 0x89400d423d870a 0x34262425f80a6 0xc7e1d7839684c3)))) (q (q (q (w 0x17e2001c0030081 0x23c4020433995ba 0x9821c2c41d082e 0x258a130c44708c2) (w 0xf621c9c15b02be 0xc6c3c0829b00ca 0x1e0c215801b0082 0x118607187d28537)) (q (w 0x58c44081f90811 0x22cc1eb8af10476 0xc6c14d84610356 0x38c215801b0082) (w 0x8a0fcc42b0082 0x25044068a511342 0x6c02082d90636 0x174c029423b83f2))) (q (q (w 0xa6e11d822306ea 0x202c215c02304b5 0x982230c1f90446 0x22d420284850966) (w 0x11840d781c700a6 0x8ec0fc82230536 0x121c25e8456835f 0x14c1ba831b0ede)) (q (w 0x7e421581af0446 0x71e1118053080a 0x12c211dc1f90855 0x6bc1118053038e) (w 0x25041bb8408838f 0x10416c831b08b2 0x7e40d781c70036 0x10140318a2e835f))))) (q (q (q (q (w 0x6bc02080030476 0x7e60308892838f 0x71c0d7823b80ca 0x6c1118052835f) (w 0x18520d7c1af038f 0xcfc4fa4261894a 0xdd40d184828537 0x12d41fa41a38b92)) (q (w 0x1214256860b05b3 0x68c30a85c900d6 0x894256860a86ef 0x68c30a83770912) (w 0x10bc0ce8a2c86ef 0xc3c0cf8444833b 0x74e0e98012833f 0x237c25a87831405))) (q (q (w 0xc3e1b98225090e 0x19c53484ad0c29 0x27d400688df0b7a 0x186c1b9830f0c16) (w 0xddc20384470c42 0x644011817c861f 0xb2c159896882fb 0xace2a287cf0a62)) (q (w 0x99420787d508d9 0xc3c007442b8c4a 0x10be30b8625075e 0x181c308803d13d1) (w 0x1824309816905c6 0x107c30b8023061e 0x16b43af891d0846 0x107c21b842f093e)))) (q (q (q (w 0xc3e1bb83fd0c4a 0x18740e9c40503a5 0x3a187c377061e 0xeac1d789fb0656) (w 0xa6a195c6170c4a 0x16b43af891d05be 0x189421b832b093e 0xc3c30b837707fa)) (q (w 0x74e0e983768537 0x10ac0e9829b0c39 0x1020e9c6210c1a 0x25c17b81d306e2) (w 0x18941d789fb001e 0x129c305429b8c2e 0xc3e0e9862305ef 0x113406e83291289))) (q (q (w 0x69c1524329908a 0x9f406e8aa7043e 0x13604f804d108a 0x211c4a284630af9) (w 0x186c04f80dd043e 0x27c30d8329009a 0x1360e9862305ee 0xfec17f834f07cd)) (q (w 0x1dcc2bb885f093e 0xb2c252853f0a86 0x273c13041a783f6 0x69c08c81390bca) (w 0x183c30c86170c42 0xa6c0e986230c4a 0x136306804d08da 0x98601c803f12ed))))))) (q (q (q (q (q (q (w 0x182c0708a45022d 0x188c020801b094e 0x181c30b826103a6 0x21dc308404d809a) (w 0x10400d86170692 0x1882130c62103a6 0x18943078619034e 0x185c14d81d30c46)) (q (w 0xd243ca83d6834f 0x42405f896b0976 0x10400d84a50946 0x185c310830f0c52) (w 0x74c31181a70c0e 0x1814306829b0c4a 0x69e1308025009a 0x103c2368847061d))) (q (q (w 0x183431281a704ca 0x1c9a026c04d0b7e 0x69e34685f9149a 0x1020e9c2bd0fc5) (w 0x1f12130c01b1126 0xeac1d78707012e 0x24d437a427d8e9a 0xfec14dc34907b6)) (q (w 0x23c2a1801b0aee 0x1b2c13c81390cfa 0x9e630087490776 0xbde34c81af1291) (w 0x1c9402082790e99 0x6c49a804084f3 0xd740758706861f 0x38c16f826106e2)))) (q (q (q (w 0x110c43b88c5004a 0x6bc34c80410036 0x29b2075c3f10dea 0x9f401286290a16) (w 0x1d34204828b04de 0x19f435982110186 0x1b2c221872504f2 0x6bc34c80410036)) (q (w 0x3ae07583f10dea 0x252402083ed061d 0x3ae39280eb0c46 0x9f617183af0735) (w 0x273a075c0eb0e91 0x3ac32282790282 0x3ae39280411422 0x117213cc5651071))) (q (q (w 0x9cc128428b864e 0xca61da834c861f 0x73e07581cf0045 0x238c1e984411139) (w 0xc6c39a80190812 0x10411d801b0082 0x661a486f50036 0x10400d806b1125)) (q (w 0x6600c87488657 0x1b8413d826f05ed 0x1a6217bc4430e66 0x110c2b8826f039e) (w 0xd241ed8ab2839f 0x10400d844302f2 0x15ec2a281ce869b 0x1d2417b835d069a))))) (q (q (q (q (w 0x159431186b304f2 0x15dc1a641cf8e9a 0xb1c13d854306ba 0x1ccc37081cf04ca) (w 0x73e3a682790886 0x150c2bb829b02f1 0x1d240e78275058e 0x10422182790e9a)) (q (w 0x6438386cb0036 0x38c19589008033 0x6c02085110dea 0x2a3200cc01901d6) (w 0x10c2075c4fb0ace 0x1c920e7c199031a 0xfc21940198032 0xa6e2b1836084f3))) (q (q (w 0x2e217bc9e30031 0x17e453a811915de 0x16a1a6c3c5087a 0x20da02dc2dd05d2) (w 0x17dc06a811100ca 0x29d421e8119069a 0x260c00c434d8bf2 0x1c8c21b81a686c3)) (q (w 0x69e393899d0e3e 0xdde2ff80850d2d 0x59c535818503c1 0x13f428e84fb09ae) (w 0x146c2b3835e830b 0xed6244801886bf 0xf4e1ae83fd08ee 0x621f8c5870031)))) (q (q (q (w 0xb64242440f9406 0x17ba16cc2250b92 0x524295442b869a 0x1d0a0a6c14b029a) (w 0x209c00c442f9472 0xdbe1b780188863 0x6210bc2170031 0x121400c4433892a)) (q (w 0x11062438018887b 0x62202c4050031 0x11ac2054225844a 0x3600680188817) (w 0x621b2c3650031 0xdcc00c437586ea 0x886110801886e7 0x62111c2230031))) (q (q (w 0x11ac2044443913e 0x111646180188813 0x62226c8bb0031 0x244c00c445791be) (w 0xe261c4801888bb 0x62230c9110031 0x1d6400c44638cce 0x11be2c6801888cb)) (q (w 0x6223bc84b0031 0x28fc00c43f587ea 0x1206478801888f7 0x62241c7e30031) (w 0x247c00c44859272 0x122645f8018890f 0x62184c3090031 0x86c00c449194d2)))))) (q (q (q (q (q (w 0xd0e1a180188437 0x620b7c16f0031 0x2ab400c44939536 0x128e2358a50892b) (w 0x6221fc43f0031 0x11ac51d417b82f6 0x12c62e48018894b 0x6204ec09d0031)) (q (w 0xcc400c44b38f92 0x12d643980188663 0x6225ecad30031 0x279c00c44bf917a) (w 0x7460e880188983 0x6211fc23f0031 0x11ac020417782ee 0x6e235801a8083))) (q (q (w 0xada26ac81b0031 0x11ac2b242b788d6 0x5b60b6801889bf 0x62272c8a10031) (w 0x74c00c417182e2 0x10a6214801883a7 0x6211ec23d0031 0x219c00c4047808e)) (q (w 0xef61de801889cf 0x62130c46b04c1 0x79400c41a38346 0xcae235832a83cb) (w 0x62216c42d0031 0x172c2e7401985b2 0x19bc13787a285b3 0x13ce2d986b088d7)))) (q (q (q (w 0xec068c0d1025d 0x45608c81150222 0x1d8a27ac36f1411 0x91403e44f98976) (w 0x1b4057838f01ea 0x8941fa8373074a 0x102036c0a1131a 0x97c273896b09f2)) (q (w 0xdc44bd407d81ba 0xebc38c40af81be 0xd4c0ff40f58e16 0x91622f853883ff) (w 0x1a0a16bc2d705b5 0x110216dc7d908fe 0x1044312438f80ce 0x104c36644118d9a))) (q (q (w 0x96c09d8aba8827 0x4cc353447f8ef2 0x133a27cc69d0c16 0x4aa280c24d0456) (w 0x28ac35f412b8272 0x1872095c42b0256 0x140e38f86c50266 0xd8425880630921)) (q (w 0x198a282c6910963 0x16ac01285a50366 0xc5418c868702ee 0xb7c183838d05ba) (w 0x18ac1d484890882 0x5bc06f806100ce 0x12cc1ea8313017e 0x5de1b7869105b6))))) (q (q (q (q (w 0x124403f80a11501 0xfec2bd87cf07a2 0xeac16d86910d1a 0x6ce012817707b6) (w 0x2fc08480df0c55 0x8cc01281b30886 0x1a341fd857b0f9e 0xf6c1d582db0d22)) (q (w 0x101a0bbc9bd02ee 0x14141b783e903f2 0x5de4de81770912 0xaa20d9c9a70dd1) (w 0x293c18541f984f2 0x6c40e7814705e2 0x283c01f806300ba 0x141c480896b03ce))) (q (q (w 0x3740fc840b035a 0x12e4124405d814e 0x6c0d6850d0362 0x176053805d02e6) (w 0x29a0a3c26f058d 0xcb40a3407d80fa 0x79e1c282f2839f 0x26ec20d841710d9)) (q (w 0x3a2119c7310e3a 0x9e621b87d709ba 0xa7408c899f046d 0x1ce422a88c9052e) (w 0x29c39481fb02d2 0x92434889f70416 0x10417981e709aa 0x276420d84170466)))) (q (q (q (w 0x1cc40af816102b6 0x29c070882483cf 0x1fc0b4863d0dda 0x93c12689230426) (w 0x16dc2d685311006 0x23fc3898437093e 0x57c29189d90e72 0x1ca4348815b02c2)) (q (w 0x11ec029820b0e62 0xd740ad815f0b86 0x107400d84810dfa 0x5840f38393082e) (w 0x1fc447585008427 0x9ec29d815302a2 0x186c0998147092e 0x106420682a7057e))) (q (q (w 0x12ac38e86d90cb2 0x1bf41ae85230e5a 0x23fc39c82130d22 0x1c4c1c9848113b2) (w 0x107400d847b02c2 0x57c20b81e70b86 0xf3c1fa415182b6 0xe4c37e8151098a)) (q (w 0x5840f385c30036 0xe620a8c41b083a 0x4a4364415390aa 0x57e1ce800e82b7) (w 0x57a0b0c8970591 0xd7403f82df0742 0x79e0a882dc82bf 0x2032109c1510f25)))))))) (q (q (q (q (q (q (w 0x5440b1423382a2 0x8de0a883ee82c7 0x25e213dc1511105 0x5444bd429782a2) (w 0xafe0a888a28553 0x19b2164c1510921 0x54411e42dd82a2 0x2be0a880ae847b)) (q (w 0x16a0ecc15103b1 0x544258405b82a2 0xbc6042830e82a3 0xc9405584490159) (w 0x1b4404584d885e7 0xc2e18f86d0860f 0x79a187c4ad0da5 0x10d445843139252))) (q (q (w 0xc7e09486d4862b 0x46415387ef0c62 0x1adc0fd808f058a 0x124c185432d8dbe) (w 0xb4416683490d9e 0x1fc36a86e30dbe 0x82c3f88803049e 0xc2c29d832c8617)) (q (w 0x6c37186b704de 0x13dc371432d80a6 0x5a4213858f0a62 0xb4c166832d0db6) (w 0x111c029820b0d6e 0x21c2196c4a90da6 0x13da1c2c2d3059a 0x1994367438d90a2)))) (q (q (q (w 0x9443b86ce8727 0x14ec3c881df0692 0x1fbc0d081190596 0x1b6a1d0c1fb141a) (w 0xc1c1c286cf12be 0x156c401875f061a 0x18c418f82cb0a76 0xb3402086d50742)) (q (w 0x9bc36f81fb059e 0xe4c183431f8dc6 0x156c16782cd061a 0x1d7c1c286db1006) (w 0x9445484d88727 0x68455e81df0496 0xeac1c98631139a 0xb4c23c849d0416))) (q (q (w 0x9bc36f81fb05a2 0x92e14188030f22 0xcdc0a2832b0d9d 0x45c08880250232) (w 0x10416782cd01c2 0xeac44a89928507 0xc3418383930d9e 0x59403f82830c62)) (q (w 0x92c23884f7049e 0x1d7c3b983850db6 0x14fc3f8855b1006 0xa9c16280410a76) (w 0xb34371826f063e 0x1adc36f81fb059e 0x92e334832d0dba 0x2adc3eb82a710a5))))) (q (q (q (q (w 0x163c2a284dd0a62 0xb4c1668169123a 0xa0e13786df03f6 0x133421a82350b5d) (w 0x1b5c0b281670982 0x281a0b3c6df0c9e 0x1744260893f031a 0x2124234804b086a)) (q (w 0xe340f0852d004a 0x101436f81fb048e 0x1b6c218845b0232 0x27920c6c6690506) (w 0x135c2cc824d03ee 0x59c0c6851b0f22 0x10c40d2845b0a26 0x193c36b81a10376))) (q (q (w 0x1b7c0fd82870002 0x1b7414186db04de 0x253a000c2a70cd2 0x130449f85f1031e) (w 0x127421a83ab0152 0x82c21e848b0936 0x91c128824d00fe 0x135c3b98119080a)) (q (w 0x127c1fc86d482cf 0x59c0b284c1086a 0x17c20c6c51b0ee6 0x82c05d824f0152) (w 0xeac24a843d02be 0x159c24d849f0916 0x464202877309ae 0x12c02a85d08153)))) (q (q (q (w 0x1304516819f0332 0x7740ef8165004a 0x1b7c0fd8001031a 0xa0c36d840504de) (w 0x46436e86690dc6 0x10d40cf80a88003 0x59417b84c1033a 0x4162853f02ce)) (q (w 0x101413786df03f6 0x19a437182830db6 0xc2c21e40018dba 0x1014371849b0916) (w 0x10c414f843c8097 0x2af412681a10416 0x12c21a84c102ca 0x14fc3c887f10ee6))) (q (q (w 0x101400082cb0a76 0x1b8c13782830db6 0x1b7436f86b703f6 0x61258669065a) (w 0x1a7a025c3490da9 0x57e00080a9894e 0xb341cb83af0da9 0x1b7a0b3c6d105a2)) (q (w 0x1014108418d8096 0x12b436d86d30333 0x8e40af83850dba 0x1b3c000869f0cd2) (w 0x7762b487bb031a 0x12b42e889850da5 0x1b7c11c86dd06ae 0x63436780010d3e)))))) (q (q (q (q (q (w 0x1c0423741f78daa 0x92e1b7831b04f6 0x1b7418384ad0da6 0x18c411c815f03ba) (w 0x1a7c0c686cf03ee 0x8ec24440018002 0x139a0afc69f061e 0x57e000815f1296)) (q (w 0x77612a840702d9 0x1a422b415f82be 0x4273822503ef 0x1e943714239888e) (w 0xb3403384410916 0xeac36f86db05a6 0xdcc449837302be 0x8e434f84ad0da6))) (q (q (w 0x20cc0b3415f83ba 0xb4c16686e3123a 0x57e0af86db0dbe 0x6c020831b142d) (w 0x57c20480a90002 0x2a40c686ce8153 0x208c26189348153 0x6b40c686cf0636)) (q (w 0x129c00d80410d3e 0x4040b1415f8002 0x10140d6821b0b2a 0x10a41ba88928203) (w 0x12b4369804b0d9e 0x436f81010d3e 0x95411280528003 0x6054815f0002)))) (q (q (q (w 0x1a141a481af0d9d 0x636f86d50002 0x55a025c40513dd 0xd2425140a9827e) (w 0x57e269829a82af 0x126a0b3c0cb0211 0x6363b984d71266 0x486090826d0ff9)) (q (w 0x60c1b880a30551 0xfec238854e83bb 0x9cc040812313ba 0x24bc0ab8ac28473) (w 0xfac1b882be82af 0xafa11dc0411282 0xc6c0ab424d879a 0x8ee00d80410476))) (q (q (w 0x1d8a10ac21514b1 0x6c0208319049a 0x10411d88850476 0x1d8c25d87828477) (w 0x8e2126c23b0082 0x2ad41ed84a30776 0x25c1ea82b70c5a 0xdc403080a30142)) (q (w 0x9342538041158e 0x91402042398476 0x250c0b1423b8036 0x9160d68a1f111e) (w 0x103a126c8771409 0x9561b983a905d2 0x110a090c1210d91 0xd9c03c42838636))))) (q (q (q (w 0x29ac00a818080f3 0x14c448c896904a6 0x231a0c0c0010f9e 0x40ff429b8a9e) (w 0xf7c1ee891a83ff 0xc5421e429f8002 0x59402984050982 0x1dcc12782510416)) (q (w 0x19c16442a989ae 0x8f215bc22900a6 0xb36202848911c6 0xb3e0f3823d132d) (w 0x118418b816d0a95 0x117416782cd08be 0x131a15bc2b7080a 0xce0008033005a))) (w 0x41a166c13f05cd 0xb3e000810b0a92 0x168c3c907f5 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,15705260215),(4,15704932439),(5,71946493676246668789299004826024402958),(6,134704066871402),(7,1753174),(9,128655343976476),(12,15168135282),(13,1917043),(16,14631256171),(17,15436537953),(19,10551893430268634284049),(25,1751943688910815247),(32,1785971),(35,1058466318552809536),(37,1058472918307430514),(38,1277980),(39,57128054056024804384047118),(40,129206509478058),(41,1917106),(43,8043618171432042995739),(44,7969822190145161584776),(45,7933054828629254725777),(46,69823362131476081516896302),(47,1058472916629209118),(54,968376734893424754),(57,4462672361673624434188937089769486),(60,7933059316282608001174),(62,118210050646062),(65,120409074057373),(71,11806425149669892284448),(72,14462634693044667080710),(78,995415378846400626),(83,1425454),(84,788217356501598353),(87,1040451924875534486),(89,463043376060961994285355622414),(90,7969808679346279465096),(91,6936818032816577257612),(92,119859250921505),(94,15704997952),(96,846779546632380594),(98,8043618172539943247899),(99,1916979),(100,123615100291544634567647238),(102,981886980864598043),(103,14206428078128464511811598),(104,87421577461793),(115,8043600154838469697559),(116,130568453148416927244681254),(117,10589363421503380185110),(119,2398324453952106733582),(120,10604445729),(121,3813581253694423748267124231403134580783398918),(122,119852807954519),(123,986403777719517217),(125,66498483964537087903039633),(127,8117346603139205382289),(128,1058472918575865970),(129,120960977617055),(134,1053968771272007719),(138,113810125013025),(141,10551785325185745502233),(144,277322447114216108686942871574),(146,102816283877533),(147,10604380193),(149,10470228001),(150,128657490976801),(151,10470162465),(152,255044967790932804961032200217),(154,1053959973032108121),(155,10201727009),(162,463043377573595008880301309966),(163,11806461178467179749408),(166,247723820377620494),(168,124259512541298),(169,36573843362474465589395478),(170,14905419600110310195234),(171,13825949811),(172,11437274089914821189654),(173,61579160985631),(174,2271889873847502041422045460684834),(175,56826809237355473647852576067941384198),(176,11806699912678475268128),(177,12081004712),(179,10551947455322220773387),(182,124259243876466),(183,120960977428594),(184,8670811988390866919538),(187,986406528108871734),(188,12987052816778924843040),(189,118211795632242),(190,126455045496929),(192,71946777681972486200700469567958466566),(193,1035946125621125294),(194,86743637538542289527496718),(195,239478555724302879372056982676053456799775627191435274),(196,10604183585),(197,61146921975065661993044060364001869858),(198,127243907144476693860114454),(201,824246153520562329),(202,927828391099752463),(203,15237276345301798739990),(204,71032915284523648158122098),(205,117657945636953),(206,127008761127078),(207,1908873),(209,15168397426),(210,10994736881380184383498),(211,8486322012607902048303),(215,1695927),(216,124807254859944),(217,963883580156223566),(218,100066161795102),(219,87971601817753),(223,102266795671609),(224,390660774542806199975480254115423709274138),(226,129206173704365),(227,1917111),(228,12214730809),(229,7932928700348474990728),(230,102816619552880),(231,299610809352780439751368302624),(232,102816619053134),(233,842273747042017394),(234,849263441162063704976221536281),(236,7933018773990558343304),(238,8080642291466648273050),(242,71032878373021099343364160),(243,14228750536),(246,569514683359232170312969084960),(250,927828392173494287),(251,932342989803372650),(252,8523413693229088161951),(254,9664077871),(255,279804675603032996262539829282),(257,113254932553775),(258,1058442131310518414),(260,279794095952431733781381193750),(262,70729023352407690131652624),(264,8670987648569691291822),(265,119311441690777),(266,569514684466311547505743290383),(267,100617462112370),(269,124257364779122),(270,1040455772025569327),(272,102816619585650),(273,12282388594),(274,12550824050),(276,1917146),(279,1360181098931675150),(280,7626485626920758319577906935300162),(281,14832853192),(283,14832697501),(284,1761395),(285,13758709875),(286,1058472920589369458),(287,842273745968218226),(288,8043618185727237677083),(290,1058448728514576526),(292,1062978719843836079),(293,1058466323385409650),(294,1058466318485561408),(298,1035946125285310578),(299,128655343878160),(300,71946493708433412669367604883407241247),(301,14631256160),(303,1917115),(304,115462613713011),(316,20106906193156853304402915175497547814),(317,120410617757896),(318,103367622153040725921095702),(319,12416630957),(320,11806208971939372072977),(321,8670956121173276180594),(322,15436537920),(325,32947139744630824428175394),(329,34155069282443334821085215),(330,1801504180029521972),(331,120410617741466),(333,1967621538817643400773374277001238),(335,289712427268423716297037643828),(340,127247965455200005283831830),(341,14942159963120948469775),(343,1035941171509780551),(344,846820507706706249576388157522),(345,130869429999517199419834399),(347,127008022642802),(351,995413729243398294),(352,510079051633395754579089604622),(356,986406526230118514),(358,716158662482206862),(359,1002817873374779577945752330262),(360,12986944727089064181787),(362,14794739153262386675778),(363,14564303000),(364,100065222270992),(365,12214255649),(366,1058470171474780360),(370,12027664488512367419398),(376,11437526309087280939033),(377,3122240456195116081670165679185334792821489670),(378,819742001720664094),(382,257522661221303457866307723295),(388,1049459124130234482),(392,121508585685146),(393,1040455772965273766),(398,57124143269711187126960142),(400,1053962173465329862),(401,963870386419859479),(404,12618117929805699014681),(405,113811467223155),(407,103366957998188231465033759),(408,1042382087290659613793833115686),(409,1058466322848276625),(412,3083225875400515832252913238269984),(416,1058466322848464911),(417,1058466321506164850),(418,111229661834623443360555056),(419,15053052125886106165314),(422,83567246057496),(424,14942371661443848749073),(426,113811198836895),(428,247617025176151133020431597584),(429,981870488190722141),(431,412439344547089440561368749610893110755334),(432,1017933926738837618),(434,118211795902578),(436,589388002770738417019819339684221330645021),(438,931000430673260010152024014902),(439,120410953375858),(441,14430134386),(442,14698569842),(443,819738702582046743),(446,36574175493948582075613232),(448,2028471240184721324206693374050310),(451,711652308370792478),(452,124259109585010),(453,11806970149549589790752),(455,134154512719986),(456,1035927977369919527),(463,977399330801049742),(474,124258908258418),(475,711654510548230177),(476,4665484102188652763256395961466894),(478,968391028141899890),(480,14564376781),(481,968390482211307670),(489,97863179329587),(499,247616118703174372530829410332),(504,102815746965618),(505,716156463458951214),(506,103366643630194),(507,100616052662426),(511,14508844018487257410486286),(512,123617129618052973334986786),(513,194621209395299),(514,129208120270962),(515,15705358563),(516,15436898419),(519,1035946125620854898),(520,10469965857),(521,9664659489),(522,1022573837773095336522956595222),(528,1072087206259336866963938205728),(530,31435871654537908059422734),(532,129208119681138),(533,10200817688),(534,8671010163818981802098),(535,128658296356969),(536,1062978720179241074),(537,16443154546),(541,85769423691809),(542,134155586650226),(543,124259512279154),(544,134154512908402),(546,1017933926604423282),(549,1400676665629884454),(550,842273746773524594),(551,130305953980587),(552,11806425149670160719904),(555,945869733147590762),(558,124259244089458),(561,120410080764018),(562,972895730905194610),(565,981886985562497081),(566,819740898450939932),(569,93696068076206599713513494),(570,299616552525263421529146122272),(571,120960977182834),(574,34456821090472030252384262),(575,119859250855969),(577,846779546565165170),(578,842274297670320242),(579,124256962101362),(580,986407080079573106),(586,1099007517198532722),(587,36574286084320138514333728),(588,8043744286519219970071),(592,113643491678320666228826199),(593,12483190880),(594,102265185525790),(599,1837531327244222522),(602,118761685508210),(603,10551803340134145040398),(606,1053945128820097138),(607,842273747041992818),(608,1058473471284396146),(611,1751936541212622854),(612,36573843362457421347078166),(613,1769950939722104838),(615,282280554242613596177798856738),(616,96718529974000387191210001),(617,1842008533760032774),(619,3449143),(621,3514655),(622,3547439),(623,12483534963),(625,3318037),(626,8486344547653704138866),(627,1058448728514576498),(628,96768164479022),(630,3449113),(631,3514649),(632,3547417),(633,102265051283517),(634,8634062633025789968498),(635,11437526296992653131814),(636,102265050841121),(639,463043376061025054576750100511),(641,126454307012641),(644,26296202859679909463449626),(646,12617998506),(652,10551974489564368805902),(654,3481903),(656,279794095989347741577211330592),(658,108202661326189092844003375),(659,711654509541597217),(660,2892087),(664,3547447),(665,129207314800655),(666,12986944727638752886801),(667,13872496542763753201720),(674,3547457),(675,120410080764061),(677,14631420090),(678,118761685434439),(680,14942313105852063088706),(682,113647623771502378138214455),(688,10551803340134145040406),(691,3449175),(693,2810167),(696,11806208973589243494429),(699,3514721),(700,1950076232918024206),(705,26296534923593984359268377),(708,3449191),(713,1445708812874612768),(714,129207784399021),(717,2398346975798534291481),(719,14430150809),(721,968361341596418201),(722,7600878300365559554063),(723,1819518578539003956),(732,16926990841650492131713038),(733,299615645461891771489036132384),(735,10604478497),(736,36573843362462369485094944),(739,12215058489),(746,96722736381154319414001696),(749,126453501706337),(752,981886983952146465),(756,127008761372879),(788,86744892178370621763682336),(809,10551893420373096783894),(818,127008090284239),(823,119859251167286),(825,113261912268854),(826,36573843430029008950460454),(827,927841586380546102),(828,127008023109787),(849,963872582959571002),(883,19647258394225192691089440),(895,10588822942266880737311),(927,65289410557456870878118033),(936,113257751650401),(937,13825409137),(938,1687672),(939,837722313356206107),(941,34154552733070276633559054),(943,3383655),(944,23878056036510077672480790),(946,3383583),(947,2629919),(948,19647258430245742634549270),(949,26599578080260235488075790),(950,11843201539279130247199),(951,1058466873409683663),(952,118761685926041),(953,3449209),(954,126451421356128),(956,14631256128),(957,10201464921),(958,13892698183),(962,19647110820264355939172366),(964,14508844018487257410519054),(965,2941215),(966,13893189647),(967,222109201236019),(968,3383599),(972,1697910392007360544),(975,2892063),(976,13892116495),(977,14631256184),(979,119859250970654),(980,83567246254135),(981,1040449725517127830),(982,103366643802285),(983,33853022344527157685223464),(984,14631256176),(986,126458468450406),(987,36574286084320138245832736),(988,14630649915),(993,127007486197846),(994,1040450275608486038),(997,10201276503),(998,129206509478030),(999,3547423),(1000,19647258394216945615552526),(1003,11142297321521979711530),(1004,12215115830),(1006,8671005645374336917646),(1016,3383607),(1019,240186664156269352916145717279),(1020,19647073926779507122053142),(1021,129207314800733),(1022,195611453197918226425913270294),(1024,26599578080272879938953242),(1025,3383639),(1026,3088727),(1027,2547999),(1028,113261912113209),(1031,117659958714422),(1032,12214599737),(1033,14315123807345938333762),(1034,968370137823649937),(1035,102815075917977),(1038,29319845722916825407553568),(1042,932341340804694166),(1044,19647258394225192422604814),(1045,120410952958111),(1046,127008023109774),(1047,118211393167502),(1050,15705260218),(1051,120410617389210),(1053,13208413754460270542886),(1054,19647110820264355939139598),(1055,983119),(1056,14508844000472858901004302),(1060,3481969),(1063,8486484158686758821927),(1066,1544801199621603384),(1071,13872496542212319518776),(1072,6862832853051513225232),(1073,13872496542762679066649),(1074,19647258394225192691040270),(1077,13872496542762075086873),(1079,87421509361679),(1080,13208332681418425950255),(1083,129207314800782),(1091,91281500151093737711550502),(1092,19647258430258388293386262),(1093,120960977617083),(1096,6826056503580221866120),(1097,1058466323049865370),(1099,95667175825457),(1102,972895730905194646),(1106,113813010899103),(1107,118211594494102),(1108,120410952949902),(1109,8117382631936224346265),(1111,31435871654542306642878486),(1114,1035928531555958934),(1116,747805852612901954708832616486),(1120,129207314784410),(1125,87971601694743),(1126,118211661480048),(1129,120410617782426),(1131,113262180704314),(1133,16926990841650492131688462),(1134,8670992143371883397274),(1137,129207784661197),(1138,129207784562893),(1139,29319845722916825407553565),(1140,788217356233130129),(1142,113643491624268673533354039),(1143,15705260144),(1145,8080642292014457733263),(1146,279798327561762288056119066655),(1147,927841584031473721),(1149,11806353092076122857497),(1150,1035914782559707169),(1152,1058448728716075162),(1153,128657491673142),(1154,118761685827735),(1155,842260002139545633),(1159,824258249557745814),(1163,14362542169),(1164,10551929453568162258970),(1166,13208413754460270772294),(1169,11437373169657520209951),(1172,127008761258150),(1173,122105197422654854925770786),(1176,1035952723563503758),(1178,129207382008015),(1179,113260301656097),(1181,1058459725644292241),(1182,128653464518689),(1183,8560329705972183711912),(1185,102816485294234),(1186,102816619479190),(1192,13097638680886774136866),(1197,12483190848),(1198,127007486197961),(1200,1062970472500002995),(1202,123616834470152191827386402),(1203,120409073991837),(1204,10551929453568162258958),(1205,1058449279075868826),(1206,11806208973589243486237),(1208,8670987648019868377263),(1209,1040428282691272873),(1215,1035946125889749142),(1216,1687696),(1220,128653061865505),(1221,1058456975590146147),(1222,118210050654367),(1223,1058470171944542378),(1224,11031603344631304355874),(1225,1044962121573064870),(1228,12482895930),(1229,120410080534685),(1230,1035927976296177703),(1234,74051170959814380025741344),(1236,113257281757248),(1237,13825351744),(1238,128656686399566),(1239,13872987473606244515896),(1240,119857371365409),(1241,12617969311018801094687),(1242,1687616),(1243,86869002543134),(1244,13825720350),(1246,13825916982),(1247,126450683093071),(1249,26296202859679909463449614),(1250,113260301656094),(1251,15704998008),(1253,927828388952268815),(1254,986391134678106271),(1255,120407261962393),(1256,927843785403801658),(1257,1179712),(1258,128655343992862),(1261,102815008759950),(1262,36574286124867380446691360),(1270,12550774954),(1272,129207784300717),(1273,87421577068602),(1276,119860592648282),(1278,981868288160776281),(1279,981886983817895994),(1280,118208238706845),(1282,13825220672),(1293,13577348635934797389872),(1294,111225640025577860217970735),(1298,16926990787607296603275286),(1299,15705260152),(1304,126451421331535),(1305,126457662546022),(1306,128655344189494),(1310,129205234262191),(1313,8296213649545309759541139105619982),(1316,118210050850999),(1318,4464580488031405129753),(1321,102816485359770),(1324,8486430115490425069607),(1326,15704998003),(1329,69518842685763405895426071),(1330,98967590600800),(1331,1035927977906790439),(1333,11437373169657520111647),(1335,54103894832584708849975328),(1336,10134224954),(1342,98967590600816),(1347,837753100084912186),(1348,702645112270495777),(1351,113262180851809),(1352,15704998000),(1354,128658297012326),(1355,981886985429156008),(1358,119860593377358),(1359,981897980947603553),(1361,1035941171577012321),(1365,10671595673),(1367,1884256),(1368,1058466322848006215),(1371,11806425149670160793647),(1372,128655343943704),(1373,119859250855952),(1374,11142342363015744405542),(1376,8486466127797655748697),(1377,12483190896),(1378,14362214489),(1380,11806735945873540644896),(1381,117660227149882),(1383,15704997984),(1386,13208765039629923311714),(1389,15436537968),(1392,13825949754),(1394,62266395009593959575568431),(1395,102815008759953),(1399,102815075917981),(1400,103366643867802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4e246848f0f5d 0x912173c4330929 0x25a448c8025017e 0x17fc1bb829a85ef) (w 0x201c083429b8d2e 0x5e43914307849e 0x884548430b87b6 0x22d2186c01b00a6)) (q (w 0x28c15b8221039a 0xc3c466897e861f 0x28e05181af056e 0x2b0c0e680e303b9) (w 0x28e0d780a30082 0x8e41b9844708ad 0x29c1c88120839b 0x25c32189010bfe))) (q (q (w 0x103c03f80a100c2 0xed420281cd0de6 0x28c34b823906e6 0x28e4778041044a) (w 0x14a090c0e31585 0x75c45a41dd8852 0x1bca187c06700c2 0x7142ef831b004e)) (q (w 0x12dc01281e9040a 0x25b40d4853b0eca 0x994121818f02c6 0x9e364825d04c6) (w 0x1104013830f014d 0x18405f843f080e 0x1ac4321806900ce 0x1b241db862101c6)))) (q (q (q (w 0x38c56180d901be 0xd84498840e804f 0x57a0d4c06700c2 0x1bcc157802b0062) (w 0x15cc3a5830b0ede 0x13ec3b280530ace 0x6a4382808b1232 0x2fc1e2865d004a)) (q (w 0x37c321806900ce 0x409080270d2e 0x1dbc03986f28057 0xc6c13d40738616) (w 0x1cc382840f04aa 0x1d942b980530e96 0x18405f802b0212 0x37c321806900ce))) (q (q (w 0x48401386970e7a 0x9e06c80df0b7e 0x1884321811f0e45 0x19c0ee80268057) (w 0x2772013c0e31586 0xf6c3a587230ef6 0x1862ff874b04e6 0x18432181230e45)) (q (w 0x18c2ff84410916 0xf5416480a1012e 0x582030c375004e 0x19e0a0813d09e6) (w 0x1a61ba8027106d 0xac2b0879f02f1 0xf6c39180690c42 0x1ac41ba802707aa))))) (q (q (q (q (w 0x1c14321808b0e96 0x20dc279402b80c2 0x1d2c34b86c9039e 0xdd401383d507b6) (w 0x1a5c03087230e0a 0x20dc544872280c3 0xac1ba8027139e 0x1a5c12380610232)) (q (w 0x8c20280528057 0xac111843f0e46 0x89446e83b48057 0x9c1ba83d90056) (w 0x2b0c015c02b04be 0x234c15f83d480c3 0x1a6035802700c6 0x1c1418582b30af5))) (q (q (w 0x3dc453874b0392 0x190c3648697052e 0x9c195802a80e7 0x5040e4829a823f) (w 0xf6c10580730222 0x188436487230266 0x1c8c1a585df106e 0x47c37980690e0a)) (q (w 0x1ac030888b043e 0x222a030c02700c6 0x1a603080270622 0x1a5c011817504c5) (w 0x194030874b039e 0x1ce15383710e0a 0x2b141698275092d 0x5140f8892b0e96)))) (q (q (q (w 0x154440986f30066 0xf6c1f183e5126a 0x29f40bf872300e6 0x294c0d582a70c42) (w 0x197415282a10106 0x18448080a70e5e 0x79c17c83710d92 0x9c460806906d6)) (q (w 0x9e000802b04be 0x9c041843b0d91 0x9e0158ac300c2 0x1c8c2ef835b0a69) (w 0x205c5738119027a 0x9c3d8402b804e 0xae382802b0067 0x24c41288e91301))) (q (q (w 0x2b9c02289da80c3 0x582034c0270f62 0x24c1fa8115054e 0x1514364803b0066) (w 0x43c08c80668067 0x184034803313b6 0x15ec2a280930d92 0xae013802b0082)) (q (w 0xce0a0803b021d 0x12d2033c06100d1 0xd6a034c0270082 0x150c2bb83fb0b46) (w 0x1c8c0e4813b0502 0xcc2ef80690756 0xac03080a700ce 0xae04986c9004e)))))) (q (q (q (q (q (w 0x2c44738a4909e5 0xd6c31086c90756 0x1f140114061804e 0x13ca030c72300c2) (w 0x2b1447382a715e2 0x1c8c1ad86210d92 0x209444b8061004e 0xfdc0a080930d92)) (q (w 0x5044c0802b0326 0x1ec2015c02b07ee 0xae013802b01ba 0xfea030c0a1056d) (w 0x66c033c35b1512 0x9c3dc40698e46 0x1ac401380a280e7 0x10411f40b180e6))) (q (q (w 0x1ac406e8027013e 0x23ec364410f80e6 0x494034857b0a8a 0x10411283f5054e) (w 0x1c8c058810f0d2e 0x37401585ff004e 0xbc2015c0730d62 0x8ac14f406982d2)) (q (w 0x1dcc2b9849d07f6 0x142427d876505f6 0x4a4039c9191002 0x1a5c39786c90392) (w 0xbfc14f410f8e96 0x127424f83fb0456 0x13ec3b287730ae6 0x1ec208ac107060e)))) (q (q (q (w 0x426940a38146 0x48600083e6823f 0x204a092c00105a9 0x426341338002) (w 0x50600084ca827b 0x8c2064c0010191 0x415541458002 0x586000847c82bf)) (q (w 0x2a0bfc00106a1 0x41c0400b8002 0x66e0008a428327 0xd620c3c001030d) (w 0x41a341a98002 0x73e0008368838b 0x7020eec00104b1 0x417941c18002))) (q (q (w 0x2ac07683fa8003 0x13ec3b284ed0ae6 0x9b4040859b0236 0x7bc0f540ed8252) (w 0x39402b411b814e 0x31608280c480af 0x4c2072c0dd120d 0xdbc1ea41318762)) (q (w 0x4ce09e813283d3 0x884060413d90be 0x9bc239849c8183 0x141ef819283d7) (w 0x2b405583fb0602 0x5429784ef0aee 0x48c2dc824f060e 0x32c00041938102))))) (q (q (q (q (w 0x41c28c83fb000a 0x13bc26d8577015a 0x1e3a000c0810246 0x2ac1c1807509c6) (w 0x582002c22b0246 0x1c1ef82ff027a 0x41c28c83fb0196 0x13ac27887650af6)) (q (w 0x127c128822b000a 0x42da852f10c6 0xeec09180810326 0x1bdc13985f28003) (w 0x1e04982cc800b 0x18b203ac15b0c85 0x1daa091c69d0252 0x2ba09ec2e30762))) (q (q (w 0x1fc18e40af8142 0x2460a0809082b7 0x79a0c9c1410aad 0xdcc1c741f185da) (w 0x88647e871e840b 0x96a091c1230d4d 0x36407b42318bc2 0x18b206cc5bf06e2)) (q (w 0x1c8a08ec60b023a 0xd941d1407580ea 0x95604b840e8487 0x35426f83ed03d1) (w 0x2e607880b90256 0x16a12cc1191055 0x11fc12a803b0f9a 0xef415b82590452)))) (q (q (q (w 0x13e202dc0b90136 0x16e02d84df094e 0x137c253811d12b5 0x16c06c82308173) (w 0x1ec15a80f880b7 0x7415c80b680f7 0x16fc078805b0232 0x22440e5401d824e)) (q (w 0x35c03d81630022 0x16fc078805b0232 0x1e203dc01d024e 0x440f381630432) (w 0x35c04b80770e7e 0x1ec00f821303b2 0x3c42df8127003a 0x263200ec05b0232))) (q (q (w 0x7602d801d0232 0xea200fc13f1401 0x262202dc3a7073e 0x464096893d139e) (w 0x1ee03f82b680f3 0xc1419281250529 0x21ac24f807100de 0x16b405580ad07f6)) (q (w 0x14bc3f884ef0aee 0x14c00d820b049e 0xf4a037c3bb04e6 0x5a429282530416) (w 0x25e32980a680e3 0x16b42988197049d 0x91405340ab8b6e 0x25e17b8096815b))))))) (q (q (q (q (q (q (w 0x135c2b381eb0731 0x40405340b78ee6 0x3662ea80a681af 0x13bc26d853b030d) (w 0x4063ab870a81f3 0x47617b87670ba9 0x26f2092c3491011 0x5e437b41878116)) (q (w 0x1bfc4b441978692 0x100c08f85848397 0x22c15b800e83d7 0x1994565421980fe) (w 0x6bc2a542318756 0x4542ba82d0848b 0x1a9c11882190552 0x1aa435a8681037e))) (q (q (w 0x12b402082450a96 0x14fc1468146822b 0x8c631482a9020e 0x8642f4800f01ea) (w 0x9bc38a86a5080a 0x45434588350e32 0x1de4020854b048a 0x3d4082812281eb)) (q (w 0x3d408289b1095a 0x51c146891881eb 0xaa408ac53f09f6 0x101421f424584de) (w 0x3d212cc15701ea 0x29a131c349004e 0x12e391804b0526 0x8641548115001d)))) (q (q (q (w 0x12c346881102a2 0x3d44cc82630e4e 0x8c2025c157080a 0x54410c800f075e) (w 0x1bcc12c86871012 0x12c35086f70dd2 0x12e07a8157080a 0xc6c4ae82331269)) (q (w 0x12e02580f5022b 0x12c4da421992b6 0x864023833c8463 0x3d402582310636) (w 0x101421484448097 0x8c6154853e8433 0xfb42df4233828e 0x12c08280b884b3))) (q (q (w 0x96612c847684c7 0x12c08285bf01ea 0xfb423b404b84c6 0x5e40cb874a84c7) (w 0xa06025801a832f 0xc32149c04b138d 0x2b3c02589ad0692 0x12ac49e42958096)) (q (w 0x21c08541238246 0x9160458244852f 0x8ca14dc2c9001d 0x82c03f8307051a) (w 0x5dc1378053056e 0x3c12289bc853f 0xa0407a88d7053e 0x2b3c02582950526))))) (q (q (q (q (w 0x12c08281230096 0x52455e865c8247 0xa7e0d78122852b 0x5941fd852904a1) (w 0xc240f4899307b6 0x9bc3d5807f0cf2 0x19940bb836f0756 0xa7c0258a348557)) (q (w 0x119c2d688ec8567 0x14fc49182cb0fe2 0x1ac402982a90416 0xacc045826f048a) (w 0x48c02582ab001e 0x3d41408293053e 0x16fa091c04b159e 0x3d4140812304b2))) (q (q (w 0x12c05e40f5820a 0x14cc08440f581ea 0xd5c19985cc8247 0x102435888d70422) (w 0x128c25380f50082 0x70c14542458036 0x9d413b82c31436 0xa2e0d789d08503)) (q (w 0x27411b83bf08c9 0x1dc07d81d8813b 0x22ac07f8a970022 0x17b455d8143013a) (w 0x1a040df800106ae 0x15c05f82450516 0x1a94066864b0d52 0x1a02008c7a3018a)))) (q (q (q (w 0x1a8440181af1366 0x2b2c0bc83490ae6 0x3343d18011001e 0x1a9c35283c90796) (w 0x6bc4fc81008023 0xe9a04ec4ad00af 0x16141d5840315aa 0x1d7c3b980c9093e)) (q (w 0x14ec29f807f010e 0x90423581471112 0x91438a8437013a 0x3d43da87a30042) (w 0x12b432a828d0522 0x12642358888813b 0xa3404e80570482 0x4600884ad0522))) (q (q (w 0x544203828311ad 0x5e202bc0bf0d4e 0x6bc570409d8ae6 0x73c41b860a818b) (w 0x23b40a985b706ba 0x10dc353808b075e 0x31434081bf0d62 0x1ad43568057001e)) (q (w 0x2fc008824501ea 0x3160118aae80af 0x22c14d40c981ea 0x11b4304888900fe) (w 0x1d2c18d8752819b 0x51c33940fb938e 0xebc158856d0a8a 0x10bc13785c081ff)))))) (q (q (q (q (q (w 0xebc07f831b0d2a 0xd7400780fb155e 0xfb441b83d703d2 0xa4414680c9019a) (w 0x4402b84ab0186 0x91407a8105017e 0x1ac41458aae8023 0x3c565807280af)) (q (w 0x30e46b8aae80e7 0x17b454380ed0001 0x635a864b0d52 0x167c066c82f03cd) (w 0x3b641a893b007a 0x23c07dc3310a7d 0x3b405381690203 0x3b621b83571576))) (q (q (w 0x1ad4354800100e6 0x30c55786810d4a 0x1ab402b81bf0d62 0x607a82450022) (w 0x243a02bc7cd03cd 0xd245574073842e 0x12b44fc8aae8187 0x50a0a9c1af0287)) (q (w 0x127a0a1c00101ea 0x3b407389fd0156 0x10dc235866f095a 0xa2418340ab8f46) (w 0x2ac55740e78ed2 0x39c24c81530f6a 0x19bc23581430f62 0x3d400084ad02a6)))) (q (q (q (w 0x712000c011048a 0x9ea055c11f075a 0x70431240ed8632 0x50e1b7897e823f) (w 0x50c03f80e71331 0x5dc19a883f04de 0x3b607682128287 0x20fc557827d137d)) (q (w 0x61c08384fb0ace 0x3d419a8143001e 0x91400080c90022 0xf6c1f6811e8287) (w 0x24d439386610e6e 0x1bdc125800f1232 0x17ca08fc6b50d36 0x20424488a701da))) (q (q (w 0x9bc35080e700fe 0x3b61b781770496 0x1a84404818701cd 0x8d44b241538d0e) (w 0x12bc4d781470596 0x192c34081bf0d62 0x14ec27d87730d52 0x5e434641878eca)) (q (w 0x1d942b9893507b6 0x9bc07341c1820e 0x3d408381870382 0x39e22383c5048a) (w 0x48a0c3c7fb02f1 0x1a340c3857b0f9e 0x3c0a980e70116 0x440a1811f01da))))) (q (q (q (q (w 0x39e12280010192 0x82c1378509001d 0x271c0298a3502a2 0x406480e7080e) (w 0x612280f50022 0x4617483bd00ad 0x15e109889d03cd 0x1de2008c01100b5)) (q (w 0x44da405b8002 0x39e02388768193 0x16c00082450192 0x262a000c001017a) (w 0xcf416f891d007a 0x3d4557403d8676 0x1de402dc0010252 0x3b602d89b48193))) (q (q (w 0x3b405c80e70179 0x16c00081050192 0x9ac10082ca8003 0xc6018829680b7) (w 0xe941d3836303e1 0x15ec01285788173 0x7a41ed83fb105a 0x1fc33283ab0cf2)) (q (w 0x2e2064c36f0f56 0xf0411e40b98426 0x1e603c872081db 0x33207ac14f03d5) (w 0x2962066c0250f9a 0x1d7c01e41058692 0xf618d81870ae6 0xb9202ac17d00a9)))) (q (q (q (w 0x21e04580870326 0x94c128822702c1 0x5600a8169005e 0xba4109890500ad) (w 0x239422e805783ce 0x41c00a810a823f 0x127a091c7cf0a62 0x504270414384e6)) (q (w 0xdc43b84037806e 0xc6c45282108283 0x21420a8862829f 0x96a002c5f3000a) (w 0x50c35a415390ee 0x10dc52641438bda 0x5f60d680a682c3 0x29a022c1d70089))) (q (q (w 0xfc05340398072 0x5ce0b980a6807f 0x24fa0c9c207014d 0x25cc05341ad83ae) (w 0x7164b880a68383 0x29a0e7c825014d 0x75c10841d98f5a 0x7ae0eb84bc83d3)) (q (w 0x29a0c1c1d70305 0x240405341f192d6 0x81e4f880a68403 0x29a108c249014d) (w 0x20540534217947a 0x8d60eb84e4844f 0x29a0b8c171014d 0x7e4053423789ce)))))))) (q (q (q (q (q (q (q (w 0x8f63ee80a683f3 0x29a054c0a9014d 0x75c0cc411d823a 0x29e1aa80a68333) (w 0x149a0ebc01d001d 0x16d42bb818704b2 0x18e4125800f11da 0x1e9c31f84370c5e)) (q (w 0x43238643094a 0x9060008639138a 0x46a0a7c409029d 0x53c020411b82ca) (w 0xe44c0414f8482 0x53e0a781568073 0xf6125803d001d 0x27fc54387990285))) (q (q (w 0x7e353801f044e 0x27fc274813f00a9 0x15dc16583fb03de 0x23b42db85b50a8a) (w 0xf400f800f0d46 0x1a9c0a783570b9a 0x10dc12381bf0d3a 0x90401f86ad0d6a)) (q (w 0xf608c80a6803f 0x1a7200fc241003e 0x10dc12381bf0202 0x19d202ac1690d6a) (w 0x1a8c43080a78efa 0x5a402a801d0276 0x1a740df8437003e 0x1a9c35686b10d6a)))) (q (q (q (w 0xcd40a78001048e 0x53c0738778803f 0x3410281ce81cf 0x93a006c4470142) (w 0x1854298813f1196 0xab41448abb0b6e 0x10dc2e0835711da 0x1c541d784ad04de)) (q (w 0x3400788770f6a 0x39c00f814f095a 0xfc0a98241007e 0x36120803d0482) (w 0x1ed401ec4370661 0x406123824b109e 0x61c1d785bb0f69 0x150c2bb8101001e))) (q (q (w 0xac137808f0a7e 0x7c120814f095a 0x96a080c00d01ce 0x1c8c4ce875b0a66) (w 0x39c13782470202 0x2ac433a4101801a 0x4bc21b81690076 0x4ee18d899b0a06)) (q (w 0x11fc21b803b014d 0x91c09d884f0f6a 0xc6c4cd40a784de 0x12b405387b10876) (w 0xb12053c1d7075e 0x108c156858f0a8a 0x7a44cd83fd0c2e 0x1dd40fd825b0636))))) (q (q (q (q (w 0x29c38f8723133a 0x91c137800d0202 0x36073801f0482 0x90401f88770f45) (w 0xd0441440a7801a 0x189421382ad05be 0x7a42c7899b07fa 0x7ec3d184210636)) (q (w 0x1c1a641018e96 0x104c20881390076 0x1d040538a670202 0x7c073800d0e4e) (w 0xb2a003c241048e 0x151429884f70236 0x23b42e085b70512 0x9bc454800f075e))) (q (q (w 0x235c55184370072 0x2a7c1208007136a 0x2154194400d800e 0x7e37d85f9122e) (w 0x904015800d155d 0x273c1f9847e801b 0x46409c834d0126 0x4441f980d08073)) (q (w 0x1dd4171801f0126 0xe438f87230dd2 0x740eb89b504de 0x904003800d0232) (w 0x1482006c0070eaa 0x5a402a87d7051e 0x23c29d879103f6 0x1c0a78aa3003f)))) (q (q (q (w 0x9bc120802b001a 0x1c8a01cc007136a 0x9bc01c871f003e 0x34003814f136a) (w 0x2adc14484f68073 0xb8c2a285310d42 0x5a447686750b6e 0x29e1d7826f086e)) (q (w 0x34628182630f69 0x90406880a70055 0x3401c81d7136a 0x2aa053c14f000e) (w 0x109433a808d005a 0x1dd40fd82e3115e 0x1c7c391899d0dd2 0x9bc05386570e36))) (q (q (w 0x91c01c81d7136a 0x1c3aa800d000e 0x361de8056800f 0x3a2016c1b7025d) (w 0xe621b808f0a8a 0x18b401f88770081 0x55c00384a70096 0x61c18d87c2807f)) (q (w 0x1ad435383490d42 0x2da053c5430aee 0x29c02040ab810a 0x1a740df86b1011e) (w 0x129c003803f048e 0xfc26f84f8807f 0x18402f403f894e 0x29e003803f0096)))))) (q (q (q (q (q (w 0x58c173806b090d 0x101410381f902e6 0x1c025805f014e 0x1ac21e40d1807e) (w 0x1dcc24e848b092a 0x23c053853f1596 0x91c34e81bf0d62 0x1c01f840501a2)) (q (w 0x10140f48778814f 0x1c01f80d1136a 0xe6c16f821c81cf 0xa3c37340e980fe) (w 0x4060fd85210512 0x1274192837f0241 0x14ec2d681790ae2 0x46e29787f10aee))) (q (q (w 0x82c14489a50879 0x1c8c562811b09ee 0x24a40b281010e5e 0x86447181e705f2) (w 0x1840078405078a 0xfc025805f01a2 0x39c13780a7000e 0x1dcc2aa84c08237)) (q (w 0x23c080853f02ca 0x9bc08d87b104b6 0x344030800f01ce 0x1c01f804b00be) (w 0x59418940a7814e 0x1e8c080821911c6 0xfc202874b0d6a 0x40636680d1000e)))) (q (q (q (w 0x4043d181990249 0x344053874b0e4e 0x29e1238007007e 0x67c26081910359) (w 0x63c0b14101880a 0x2ec05a827f0237 0x3a42b58250816b 0x91c0b280b500fe)) (q (w 0x23b440280e88243 0x13040ce84350176 0x4e41d7842b0242 0x4040eb8119080a) (w 0x2d2074c26f048e 0x464025805f0126 0xfc0688101014e 0x2ea090c247000e))) (q (q (w 0x17c090819d0126 0x40405381190096 0x1c01f80d1080a 0x98c12d404b848e) (w 0x344074804b0256 0x1c053801d01da 0x10aa05dc0e7007e 0x2ec39381390096)) (q (w 0x29c00e80ed01ce 0x62a003c007007e 0x1c52e403f88b6 0x46401681368097) (w 0x1d0c0fd838a805b 0xfb403b80fc814f 0x12c03182b680ef 0x73a05dc00700a6))))) (q (q (q (q (w 0x4316806301be 0x1a9c029802111ae 0xca068c0070d5e 0x2ae42e6803381be) (w 0x1fc04288d706ae 0x14fc05d82a9001e 0x18b404786ad0042 0x435a81bf00aa)) (q (w 0x34400386af048e 0x12c353869d0d62 0x1c131812c8043 0x8402586a709f2) (w 0x4c06a80a88043 0x4d42ee85c1055a 0x1e40a8801f06ae 0x2a544ea826f085e))) (q (q (w 0x2b3c54884ab106a 0x1c20380bd138e 0x4e000804b0042 0x1fc55c83570419) (w 0x187c15682330b06 0x842558a9104c6 0x2ec00780530416 0x1c05e826f106a)) (q (w 0xcc12b401f8096 0x1fc04283571572 0xd2429f89ad0552 0x2ec007801f014e) (w 0x20d44ea826f00f2 0x271c5678a910956 0x91c0008013017a 0x1e0258021000e)))) (q (q (q (w 0x18aa009c1af0fb1 0x4c0008007035e 0x245c19c4013800e 0x26e200fc7230e3e) (w 0x2a3a000c0130002 0x1c33940218026 0x8425140078026 0x1e01180068043)) (q (w 0x26b2019c34903d9 0x68c54e404b8026 0x8402584050026 0x12e20281a28027) (w 0xac00383490025 0x1e55780018002 0x96a009c001159d 0x400380130096))) (q (q (w 0x5d40b140018042 0x4e1438000800f 0x102422c831b1369 0x8f2010c00102fa) (w 0xa140108001008e 0x123c24681fe8043 0x1dcc4248537068a 0x1ba406c853f0a82)) (q (w 0x1bcc37b86510dd6 0x1024108845b11ee 0x8e400740558002 0x18e4408811d00f3) (w 0x42df83490d1a 0x116418d802700aa 0x5f420489670b7e 0x9c51980010042))))))) (q (q (q (q (q (q (w 0x5f420484590636 0xc6c23140558002 0x9411e40a78002 0x36429d87650336) (w 0x1a1c31986510c22 0x2a600080a71012 0x190c0e4811d0e09 0x2ee00086970162)) (q (w 0x12bc2df80a90186 0x5f422383c512ce 0x4c00080550042 0x113c4b04021818a) (w 0x151c04183ed106e 0x15600080db057a 0x2041c1ab0001 0x89400040a982fa))) (q (q (w 0x30e0718000817b 0x2062c0db0001 0xa7400040d181c2 0x36614c800081ab) (w 0x2069c0d30001 0xa8c00040db81ba 0x37e150800081bb 0x2070c2bd0001)) (q (w 0x4c0d240e3854a 0x3a610f800081cf 0x207ec2bb0001 0x222c000411d889a) (w 0x4961f880008243 0x2096c50d0001 0x4c4f9412f928a 0x4ee4ed8000826b)))) (q (q (q (w 0x20a1c1c50001 0x120c000414f92ce 0x54e242800082a3 0x20abc0131171) (w 0x764000417394a6 0x5f610d800082eb 0x20c5c3430001 0x2b9c000416f82de)) (q (w 0x66657880008323 0x20cdc1eb0001 0x7c4000419d897e 0x68e1008000833f) (w 0x20d2c01314e1 0x85c00041ab8422 0x6de0e88000835b 0x20d8c1b10001))) (q (q (w 0x8fc00041bf8b2a 0x73e00984ce838b 0x752059c0b30001 0x13fc00041d18026) (w 0x7664f6800083ab 0x20b6c16d0001 0x5c400041e7846a 0x7a611b800082e3)) (q (w 0x20f5c25f0001 0x250c00040198032 0x7c6577800083df 0x20fcc9cd0001) (w 0x1b400040e581ca 0x1f603e800080db 0x202ec05d0001 0x74c00040d781ae))))) (q (q (q (q (w 0x7fe11e800083a7 0x602056c0ad0001 0x30400041818026 0x604b80008183) (w 0x48a00ac0130029 0x840f540138026 0x1d0419786f68043 0xac440783af0c8e)) (q (w 0x2a400d4097801e 0x80601080408247 0x1b22102c0a903d5 0x81409240bb8176) (w 0x35402942078402 0x7da106c2070152 0x81c0208447017a 0x36402941f78042))) (q (q (w 0x83410381f7025a 0x42401281fe81b3 0xa9c0a389a883ef 0x7dc3b2853b035a) (w 0x2ec4e28673017e 0x36410380bb0ea2 0x36449b80210452 0x6c40a140bb955e)) (q (w 0x6dc0b88151066a 0x2ec01080a90402 0xe05d80210006 0x860b180fd02e9) (w 0x3440d584b9033d 0x10400184090036 0xc06d81e88153 0x74419440038152)))) (q (q (q (w 0x2a405e80528177 0x39409a40038006 0x36604f81168153 0x29ac0c080311011) (w 0x94a018c08b0a62 0xdb434b40e58896 0x50e0d18052826b 0x1d2a0a8c0d10081)) (q (w 0x51e34b86c9028e 0x48e0a181230179 0x7040c9832b0085 0x7bc05680030042) (w 0x49400d81430246 0x1db416340218246 0x2b613781ca8087 0x48e02080c30041))) (q (q (w 0x35c01080c30451 0x172010c0030246 0xc102807d03b2 0x36c10281250042) (w 0x3fc37b40038042 0x25a400081951396 0x1f3c228862f0116 0x3c04b856d0a8a)) (q (w 0xc6c1ae83710cee 0x12ec557845307aa 0x16fc15384090972 0x1e2010c00301c2) (w 0xe4436481c90086 0x16fc01086430d2e 0x8600182a701c2 0x15ec26e8105110d)))))) (q (q (q (q (q (w 0x25fc0078aaf032e 0x3dc449812107b6 0xc06f806b00c6 0x10401380210342) (w 0x1f5c10a40218036 0x10e0fd8abd03be 0x1624109854d1075 0x22c28d85ef001e)) (q (w 0x33c443807f0102 0x1b3434189cb02d2 0x176001862f0d8a 0x18e404826f107d) (w 0x10c3c8853b011e 0x1f62048041131e 0x219404bc5a10501 0x1a1c2d281dd11ea))) (q (q (w 0x192434786930d36 0x1044c7844700fa 0x9e203ec1fb0812 0x18ac32382f502d2) (w 0x1740fd807d0c7e 0xc020898f0476 0x51a02ec4090042 0x3743c882a70a76)) (q (w 0x1741c881f503c6 0x840018041131e 0x263c4d5405d8812 0x1f620480210082) (w 0x1d6c52c81691461 0x4b206bc00304de 0x35c5338829054e 0xc0fd8409131e)))) (q (q (q (w 0x20243fb86e881af 0x8e40ed8035001e 0x84020898f01ae 0x1f40fd805d0812) (w 0x19cc557405d8006 0x84020898f00ba 0x5a401c405d8812 0x18fc315864705ea)) (q (w 0x9c001807d00ba 0x38a01cc01b0082 0xe402080f700d6 0x26440ab40218042) (w 0x38403b40398376 0x1c6038839c80bb 0x8601080c30081 0x16c55e803908a1))) (q (q (w 0xa54326403983f6 0x4544dc405b8296 0x1de010801b0082 0x10203ec8c10171) (w 0x8ec05c40d7804e 0xd240d085f90173 0x1fc04080d711ea 0x57206bc0410006)) (q (w 0x1dcc0c6849d0606 0x13ec0fd8471041e 0x42c0a6883d11b6 0x35e001841f01ae) (w 0x684301807f0171 0x7ec47a80ef107a 0x10400180d70e96 0x8ec06a81d48173))))) (q (q (q (q (w 0x50206ac0411182 0x7243d480d50426 0x2e602080030172 0x17cc05f807f00f9) (w 0x202407787850582 0x10400180b90406 0x1f6010801b00ee 0x127424d83b302b9)) (q (w 0x23c238820f0e96 0x1dcc04589c3107a 0x25a43b2853b09f6 0x3c045814d00c6) (w 0x1dc010841f00fa 0x1ba2031c9b50006 0x14fc04580b7075e 0x202411c82cb001e))) (q (q (w 0xd44e582030dee 0x18e001807700c6 0x1de00d81150081 0x1dc4de80630042) (w 0x145407340218042 0x1de07480b280c7 0x53a03ec0030d72 0xd4c099405580aa)) (q (w 0x2ce0cb83e507c6 0x114415380c30331 0xbc059857b0a8a 0x194435c807d0052) (w 0x13400183490dd6 0x1dc35f404d80aa 0x1e4001804d032a 0x26e402080270042)))) (q (q (q (w 0x7e00f8726804f 0x8601081af004d 0x16fc07880c500b9 0x8602080210232) (w 0x7c2013c0450225 0x13c06f404d827e 0x1ac012805d83f2 0xd24572407790ee)) (q (w 0x40c1ed81a50762 0xac0c880650856 0x4440eb8003004e 0x9e02080210232) (w 0x19601d8093026d 0x284057837112fd 0x1dcc00240798042 0x14ec29f86f70d0e))) (q (q (w 0x7ec3e58ac90692 0x644022813a800b 0x1a3405585f8808b 0x2b24002853f0e4e) (w 0xac4da81fb0f96 0x160018021008a 0x1400780790081 0x28447988a8800b)) (q (w 0x11600280410042 0x7e40fe84dd045d 0x1ac012803b0af6 0x6c1308877030e) (w 0x3c00280210006 0x10435f86cd008a 0x6c03b8260808b 0xac0fd80210006))))))))) (q (q (q (q (q (q (q (w 0x11402080210006 0x160108151000a 0x4bc0b980fd000d 0x840748199013e) (w 0x362003c005050a 0xc074805d004a 0x7ec015401b8042 0x1401080030036)) (q (w 0x840a88041000e 0x140a88026800b 0x4641fb40078042 0x6c03280068037) (w 0x840a881110226 0x17ca002c0050232 0x1c2003ca5902b2 0xec016402185c6))) (q (q (w 0x17aa013c1190226 0x236c1dc868d0262 0xb6202816c8057 0xb44da8033155d) (w 0x1405880f10006 0xc42d2810a8077 0xb7c1cd856d0f9e 0x17c216821d02ca)) (q (w 0x3c0028003080a 0x1a5c1c881ca8063 0x7b41a4864303ea 0x3c42e389b5034e) (w 0x3c19189170062 0xc607880030076 0x1fc42d28035000d 0x23c0fd853b107a)))) (q (q (q (w 0x1420280188077 0x68405f819c8033 0x26dc01a88f50f0a 0xc0fd8005036e) (w 0x30401a815a8083 0x104132838703ce 0x140db800303f6 0x1c1409e873c8083)) (q (w 0x190c0fa87230bfe 0x3c44da80410162 0x10600281b70006 0x42403f80bf0389) (w 0x140db80030ca6 0x140db8003006a 0xc400c8040808b 0x212401f84308063))) (q (q (w 0x5240d081bb045a 0x1d841ff87d109fa 0x107c00280350ca6 0x1a1a01fc00303f6) (w 0x13ea020c5f304da 0x1ae436680010552 0x6002805f0d06 0x7ec3a582a90d2d)) (q (w 0xd4329883d09f6 0x23a02ec0050006 0x1bcc34386f70462 0x17c001800100ba) (w 0x842fd4001800a 0x159c26b800304da 0x4c434940218b12 0x13ec010868d0bd6))))) (q (q (q (q (w 0x172010c0030ca6 0x1962e3800500f6 0x1bcc035c0c70411 0x17cc343808100e3) (w 0x172032c00300ca 0x1c4343405d8b8e 0x194191805d0be6 0x26d407880030062)) (q (w 0xec531875a80bb 0xc01a805d0162 0xee07889b50b8e 0x1401d81770451) (w 0x13d4114403b8062 0x1040408a25017e 0xec2f9868714b2 0x3c40018031000a))) (q (q (w 0xaa01dc05d136a 0xd401080090416 0x86191800f0006 0x14bc3f8802901f1) (w 0x1040d980070396 0x19442f9868714b2 0x3c19180210dd6 0xc4001805d0076)) (q (w 0x2c2003c9b501e2 0x860038633136e 0x84191806b0c85 0x26d400385e70c56) (w 0x1e001803101e2 0x784132816502a5 0x1400181fb011e 0x13f43b2851d0a76)))) (q (q (q (w 0x6dc0018045006a 0x71c0034021800a 0x34c0cd40078062 0xae00280030256) (w 0x13a018c0d100d9 0x45c06f80e3004a 0x4e4215403b8006 0x11600280608083)) (q (w 0x1c7c39387750661 0x14001868d133a 0x14fc0228033009f 0xc058801d011e) (w 0xce2e389b5000e 0x17fc15780bb0e95 0x140f683490d2e 0x69c0208003034e))) (q (q (w 0x3c4da80030032 0x1ec03540418066 0x7400285f90d1a 0x21403540458006) (w 0x1862fc868d00bb 0xd242f9805d0d0d 0x1bc310405d80c2 0x23bc3a5872f00aa)) (q (w 0x1a5c39185ff06ee 0xcc007802b00ba 0x26d400380030082 0x640c180028057) (w 0xcc011801e8067 0xac4da80030032 0x6a00fc02b038e 0x1c00f812b01a6)))))) (q (q (q (q (q (w 0x2f40e640078056 0x87200dc005000e 0x10141c482dd05d6 0x1419a81b70006) (w 0x5a43b78710803f 0xd7412883db078e 0x15dc1cc813507f6 0x150c3f888030ee6)) (q (w 0x8e007853b0a7e 0x7e00280bd003d 0x1b14366816902c1 0xae2f786830d92) (w 0xde441e815f0f1d 0x2b043db863f0732 0x93c1288a6702d2 0x200c3b9805b026a))) (q (q (w 0x14ec29f87910fe2 0xac19181fb011e 0x2b2019c00f0b8e 0x1d2c1c880bb0f42) (w 0xcc32186970bfe 0xc00d800f0056 0x7c0028335036e 0x324114401b800e)) (q (w 0xc82019c62f0d7e 0x15dc1fd83db02de 0xcc04780450a86 0xbbc00180b105ae) (w 0x6dc2e386650756 0x6c0028007066a 0xeec2db849e8067 0x1b340408013086e)))) (q (q (q (w 0x17bc34186bf0d8a 0x6dc2e380030c5e 0x1060028007066a 0x1fc41e1807f049d) (w 0x14ec105817706de 0x10404780530452 0xcd40db85c70006 0x101c22e8005000e)) (q (w 0x1400d80b10066 0x1405e80088067 0x3c4019801b001e 0x1c00f81ea8013) (w 0x3c06d806c8037 0x6dc00480030056 0x1c00d8005066a 0x1d6c43787f88057))) (q (q (w 0xce0fd8a6701b6 0x1c441f0804d0c39 0xeec2dd83fb0bb6 0x23c2a185770066) (w 0x5a401e40338006 0x14fc01986030bf6 0xc4051808f155e 0x171c00d80090006)) (q (w 0xac0028335036e 0x140534031800e 0x19a01ec0070067 0x1d2c02680690a52) (w 0x2b2404781fd0e7a 0xac2e380850046 0x69c48b8009007a 0xc400780030036))))) (q (q (q (q (w 0x140038335036e 0x17fc2dd85fa8047 0xc48b80230c06 0xcd40db85c70036) (w 0xc40158005000e 0xcd40db80090fb2 0x66a003c005000e 0x1c0f5401b81a2)) (q (w 0x240f8812a800f 0x2102003c0070232 0x26740ca872303f6 0x2962004c6390d7e) (w 0x8e3fb883d006a 0x1cf44b4878b10e1 0xae32181f5055e 0x100c0dc826712a1))) (q (q (w 0x61406787610ffa 0x1cbc015808b12d2 0x7d432e86f30722 0xc00286430d92) (w 0x9bc53387608057 0x26a40fd80231012 0x3c001808b0012 0x14ec13380388013)) (q (w 0xc61d785ba8047 0x18e431f86430c8e 0x246201cc62f036a 0x1d943f88015802a) (w 0xf604580050006 0x952020c0050095 0xaa022c007000a 0x26f401c800f0012)))) (q (q (q (w 0xc0208045001e 0x62c00280a7088e 0x136c00a4009800a 0xc28d851f09ae) (w 0x26a200ac08b000a 0xae35f86c9003e 0xfa016c0050059 0x22c000880904de)) (q (w 0x3c00f800500be 0x7c01589bd005a 0x72404580008073 0xb400780390d2e) (w 0x6002805f003e 0x163c009807f0021 0x47c0f283fd0846 0x5a421b8007140a))) (q (q (w 0x4600180050d8a 0x15ec4d983c702f1 0x22c1d780130ada 0x1b1435e8011001e) (w 0x1434186bf0d9a 0x4600080030012 0xb653387610ded 0xd43f88a5904a1)) (q (w 0x9bc047883d0a76 0x15a016c1fb005a 0x1f3416f82130486 0x21042c78025084e) (w 0xc3a08a670026 0x15a009c005000e 0x93c10587cd02f6 0x20f429d80250fe2))))))) (q (q (q (q (q (q (w 0xff4009826f011e 0x7ec003802d023e 0x1d6a009c0050006 0x57c031402d820a) (w 0xd140de802d0052 0x13c424805b0086 0x14ec29f85410f22 0x7ec3a9826f011e)) (q (w 0x940b3402d8006 0xb7c21c833f010e 0x162426d84270846 0x1c643eb851b0a3e) (w 0xcd43a0866114ce 0x1e443c681de806b 0xd4137808f0a76 0xff402883170342))) (q (q (w 0x1fc016811f001a 0x111c00380050026 0x440fd80010012 0x5401140138006) (w 0x1c9c42087f7007a 0x1cdc3a0866114ce 0x56045800303f6 0x1c7c38883c902f1)) (q (w 0x1d9401e85771232 0x23c41e853b0a86 0x3c045801504de 0x400484470026) (w 0x4e001801103f6 0x2c41e80970fa1 0x167c02b401583f6 0x70c1be4023800e)))) (q (q (q (w 0xb7c40e80f5005b 0xb3c19f83c902aa 0x3ac13b8275020e 0x8c007880f0b76) (w 0x9401780290f9a 0x7ec2238005002a 0x1a3434786490006 0x5ac04840158d36)) (q (w 0x1e242c780cb0846 0x1c05280030016 0xff402881a1019a 0xe5408f83bd001a) (w 0x1a3c3248007000a 0x512006c07f0d26 0x15ec2db817907ba 0x55416f802c8047))) (q (q (w 0xa40af833f01ea 0x15140058451004a 0x9d41a9834f0046 0x203c04485bb04ee) (w 0x19cc00a800d001e 0x1a2c349869b086e 0x4c324868f0d1a 0x111c002801103f6)) (q (w 0x2e00080030012 0x23c0b4843701f5 0x18ac0da863f0c8e 0x4002800b0c5e) (w 0xf404e400b8006 0x3c08781cb0792 0x1c8c0e4873d0722 0x1a5c3a58ac50e2a))))) (q (q (q (q (w 0xc00286430162 0x600480010016 0x6dc19a80211369 0x6456d89b9000a) (w 0x1400081b7066a 0x1afc023824c8003 0x73c0724009800a 0x9c420085850806)) (q (w 0xde44d9400b84d2 0x1dcc2b384a1028a 0x7841a9834f0a36 0x1324002800b03e6) (w 0xebc0018169086e 0x57c0aa400b8116 0x5a4264826904e2 0x3ca006c08b0006))) (q (q (w 0x4604585991006 0x6f4193835f0fad 0x340f980111436 0x10dc005802f0052) (w 0x26c400183af0116 0x1afc01582210012 0x75c223864d0d82 0x2600080750312)) (q (w 0x2d2005c0050859 0x2994005818f00b2 0x3b408081bf02fa 0x1c0018405003e) (w 0x14000801d0232 0x287419381a88017 0xb8429683ad1092 0x22bc12884c905fa)))) (q (q (q (w 0x2c110899d0eea 0x24094826f0e36 0xb6c09380490116 0x403a818903ae) (w 0x5c01b40098006 0xb8c26e81e10fae 0x132433a85b7011a 0xebc0b4843711da)) (q (w 0x18e431f81b503f6 0x24313862f00be 0x14001818900ea 0x75c16d81270092) (w 0x25400340098002 0x974039811a8017 0x74c041800b023a 0x2400380050446))) (q (q (w 0x60f580010b7e 0xa004c01903d5 0x9a005c0050036 0x644003400d8152) (w 0x2aac00340118002 0x5600889808027 0x26c05e80db0075 0xc200bc007000a)) (q (w 0x176c1ab85e305b2 0x8ac0bf85a68033 0x11d42dd852106f6 0x1dd42ec871f133a) (w 0x1c6c34687271022 0x5c00780050032 0xc00881fd13a6 0x1342007c0010012)))))) (q (q (w 0x1d2c31083e10b26 0x1a5c3918ac50bbe 0x5c019800f0e2a 0x5400881fd13a6) (w 0x3e00080130006 0x289c0868a6f1205 0x7f400589d300a6 0xc000800f0022)) (q (w 0x3400a40038012 0x712001c0010006 0x4001809901b6 0x7000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h40 h59 h61 h73 h95 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1200,Z2511,Z3937⟩,⟨Z518,(R (R Z1443 u96 96) u124 124),Z2958,Z4034⟩,⟨Z722,(R u40 (R u34 Z1812 34) 40),Z3467,Z4118⟩,⟨(R u18 Z971 18),(R u34 Z2135 34),Z3771,(R u18 Z971 18)⟩⟩,⟨⟨Z289,Z1274,(R (R Z2615 u55 55) u59 59),(R Z3957 u120 120)⟩,⟨(R u73 Z551 73),(R (R Z1496 u95 95) u125 125),(R Z3097 u64 64),Z4053⟩,⟨Z783,(R (R Z1903 u69 69) u97 97),Z3543,(R Z4136 u112 112)⟩,⟨Z1023,Z2211,Z3832,Z1023⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u82 Z1328 82),Z2670,Z3976⟩,⟨Z620,(R u126 Z1546 126),(R u126 Z3222 126),(R Z4071 u96 96)⟩,⟨Z808,(R (R Z2010 u111 111) u119 119),Z3617,(R Z4156 u124 124)⟩,⟨(R u18 Z1088 18),(R (R Z2270 u112 112) u124 124),Z3881,(R u18 Z1088 18)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1392 u95 95) u123 123),(R u126 Z2788 126),(R Z4013 u124 124)⟩,⟨Z660,Z1754,Z3384,Z4097⟩,⟨(R u82 Z914 82),(R Z2089 u9 9),Z3691,(R u82 Z914 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2333,Z3915,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1230 u96 96) u120 120),(R (R Z2538 u81 81) u97 97),Z3944⟩,⟨Z530,(R u61 Z1454 61),(R (R Z2964 u123 123) u125 125),Z4039⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1828 98),Z3493,(R Z4122 u124 124)⟩,⟨(R u18 Z983 18),(R u98 Z2151 98),Z3787,(R u18 Z983 18)⟩⟩,⟨⟨Z314,(R u18 Z1293 18),Z2624,Z3963⟩,⟨Z572,Z1501,(R u63 (R u61 Z3138 61) 63),Z4057⟩,⟨Z787,(R u40 (R u34 Z1918 34) 40),Z3572,Z4142⟩,⟨Z1053,(R (R Z2222 u111 111) u123 123),Z3849,Z1053⟩⟩,⟨⟨Z353,Z1349,(R u61 Z2709 61),Z3983⟩,⟨Z632,(R (R Z1630 u31 31) u64 64),Z3318,(R (R Z4075 u96 96) u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2019 40),Z3632,(R Z4162 u120 120)⟩,⟨(R u82 Z1108 82),(R u61 Z2286 61),Z3900,(R u82 Z1108 82)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1398,(R (R Z2881 u55 55) u64 64),Z4020⟩,⟨Z678,Z1777,Z3427,(R Z4105 u112 112)⟩,⟨Z935,Z2096,Z3721,Z935⟩,⟨(R (R Z1179 u95 95) u119 119),(R u126 Z2361 126),Z3922,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z184,Z1248,(R u34 (R u18 Z2557 18) 34),Z3949⟩,⟨(R Z536 u9 9),(R u61 Z1466 61),(R Z2990 u62 62),Z4043⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1850 u104 104),Z3506,Z4127⟩,⟨(R u82 Z999 82),(R u98 Z2160 98),Z3794,(R u82 Z999 82)⟩⟩,⟨⟨Z318,(R u18 Z1303 18),(R (R Z2645 u119 119) u123 123),Z3967⟩,⟨Z610,Z1514,(R u128 (R u126 Z3214 126) 128),(R Z4061 u120 120)⟩,⟨Z792,(R u98 Z1948 98),Z3579,(R Z4146 u120 120)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2230,Z3861,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z1366 u31 31) u59 59),Z2745,Z3993⟩,⟨(R u73 Z645 73),(R u34 (R u1 Z1668 1) 34),Z3325,Z4081⟩,⟨(R u18 Z891 18),(R u40 Z2027 40),Z3639,(R u18 Z891 18)⟩,⟨(R u82 Z1120 82),Z2311,Z3904,(R u82 Z1120 82)⟩⟩,⟨⟨Z472,Z1403,(R u61 Z2919 61),(R Z4025 u112 112)⟩,⟨Z694,(R (R Z1794 u67 67) u97 97),Z3439,Z4109⟩,⟨Z948,(R u73 Z2103 73),Z3756,Z948⟩,⟨Z1184,(R u126 Z2375 126),Z3926,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u73 Z1267 73),(R u98 (R u82 Z2583 82) 98),Z3953⟩,⟨Z544,Z1479,(R (R Z3092 u59 59) u64 64),Z4047⟩,⟨Z777,Z1886,Z3536,(R Z4131 u124 124)⟩,⟨(R u82 Z1009 82),(R (R Z2193 u47 47) u59 59),Z3826,(R u82 Z1009 82)⟩⟩,⟨⟨Z334,(R u82 Z1316 82),Z2653,(R Z3972 u112 112)⟩,⟨Z615,Z1534,(R u128 (R u126 Z3218 126) 128),(R Z4067 u96 96)⟩,⟨Z796,Z1997,Z3613,(R Z4150 u124 124)⟩,⟨(R u18 Z1077 18),Z2240,Z3866,(R u18 Z1077 18)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R Z1388 u95 95),(R (R Z2752 u119 119) u125 125),Z4002⟩,⟨(R u73 Z651 73),(R u98 Z1736 98),Z3335,Z4088⟩,⟨(R u82 Z907 82),(R u40 Z2033 40),Z3647,(R u82 Z907 82)⟩,⟨Z1135,(R (R Z2328 u111 111) u125 125),(R Z3909 u112 112),Z1135⟩⟩,⟨⟨(R u73 Z489 73),Z1413,(R Z2936 u59 59),Z4029⟩,⟨Z718,Z1799,Z3462,Z4114⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z2125 34),Z3763,(R (R Z964 u67 67) u81 81)⟩,⟨Z1190,(R u40 Z2453 40),(R Z3931 u112 112),Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1202,Z2513,(R Z3938 u124 124)⟩,⟨Z519,(R (R Z1445 u96 96) u124 124),(R (R Z2959 u123 123) u125 125),(R Z4035 u96 96)⟩,⟨Z723,(R u34 Z1813 34),Z3488,Z4119⟩,⟨(R u18 Z972 18),(R u34 Z2137 34),Z3773,(R u18 Z972 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u73 Z1277 73),(R (R Z2616 u55 55) u59 59),Z3958⟩,⟨(R u73 Z554 73),(R (R Z1497 u95 95) u125 125),(R u63 (R u61 Z3135 61) 63),Z4054⟩,⟨Z784,Z1905,Z3559,(R (R Z4137 u112 112) u120 120)⟩,⟨Z1025,(R (R Z2217 u111 111) u123 123),Z3833,Z1025⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u82 Z1329 82),Z2671,(R Z3977 u120 120)⟩,⟨Z621,Z1617,(R u126 Z3223 126),(R Z4072 u96 96)⟩,⟨Z814,(R u40 Z2014 40),Z3618,(R Z4158 u120 120)⟩,⟨(R u18 Z1094 18),(R (R Z2275 u112 112) u124 124),Z3895,(R u18 Z1094 18)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1393 u95 95) u123 123),(R u126 Z2799 126),Z4017⟩,⟨(R u73 Z663 73),Z1763,Z3418,(R Z4099 u124 124)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2091,Z3706,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2342,(R Z3916 u124 124),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,(R (R Z2539 u81 81) u97 97),Z3945⟩,⟨Z531,(R u61 Z1456 61),Z2965,Z4040⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1829 98),Z3495,(R Z4124 u112 112)⟩,⟨(R u18 Z985 18),(R u98 Z2154 98),Z3789,(R u18 Z985 18)⟩⟩,⟨⟨Z315,(R u18 Z1297 18),Z2636,Z3964⟩,⟨Z588,Z1502,(R u63 (R u61 Z3139 61) 63),Z4058⟩,⟨Z789,(R u98 Z1936 98),Z3575,Z4143⟩,⟨Z1058,Z2223,Z3854,Z1058⟩⟩,⟨⟨(R u40 Z362 40),Z1355,Z2732,Z3985⟩,⟨Z633,(R (R Z1631 u31 31) u64 64),Z3319,(R Z4076 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2020 40),Z3633,(R (R Z4163 u120 120) u124 124)⟩,⟨(R u82 Z1109 82),(R u61 Z2295 61),Z3901,(R u82 Z1109 82)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1399,Z2912,Z4022⟩,⟨Z681,Z1778,Z3432,Z4106⟩,⟨Z936,(R u73 Z2097 73),Z3722,Z936⟩,⟨(R (R Z1180 u95 95) u119 119),(R u126 Z2363 126),Z3923,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z185,(R Z1260 u9 9),(R u34 (R u18 Z2560 18) 34),Z3950⟩,⟨(R u73 Z539 73),(R u61 Z1467 61),(R u126 Z2997 126),Z4044⟩,⟨(R (R Z774 u95 95) u111 111),Z1852,Z3517,Z4128⟩,⟨(R u82 Z1000 82),(R u98 Z2163 98),Z3800,(R u82 Z1000 82)⟩⟩,⟨⟨Z319,(R u18 Z1305 18),(R (R Z2646 u119 119) u123 123),Z3969⟩,⟨Z612,(R Z1525 u62 62),(R u128 (R u126 Z3215 126) 128),Z4062⟩,⟨Z793,(R Z1955 u104 104),Z3593,Z4147⟩,⟨(R (R Z1074 u69 69) u81 81),Z2231,Z3862,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z1367 u31 31) u59 59),(R (R Z2747 u119 119) u125 125),Z3995⟩,⟨Z647,(R u34 (R u1 Z1669 1) 34),Z3327,Z4083⟩,⟨(R u18 Z894 18),(R u40 Z2028 40),Z3641,(R u18 Z894 18)⟩,⟨(R u82 Z1121 82),(R (R Z2323 u111 111) u125 125),Z3906,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z1404,Z2922,Z4026⟩,⟨Z695,(R (R Z1795 u67 67) u97 97),Z3445,(R Z4110 u120 120)⟩,⟨Z950,(R u73 Z2106 73),Z3758,Z950⟩,⟨Z1186,(R Z2377 u112 112),Z3928,Z1186⟩⟩⟩,⟨⟨⟨Z255,Z1268,(R u98 (R u82 Z2586 82) 98),Z3954⟩,⟨Z545,Z1481,(R (R Z3093 u59 59) u64 64),(R Z4048 u124 124)⟩,⟨Z778,Z1892,Z3539,(R Z4133 u112 112)⟩,⟨(R u82 Z1010 82),(R (R Z2195 u47 47) u59 59),Z3828,(R u82 Z1010 82)⟩⟩,⟨⟨Z335,(R u82 Z1319 82),Z2655,Z3973⟩,⟨Z616,(R u126 Z1535 126),(R u128 (R u126 Z3219 126) 128),(R Z4068 u96 96)⟩,⟨Z797,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3614,Z4153⟩,⟨(R u18 Z1081 18),Z2242,Z3868,(R u18 Z1081 18)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1389 u95 95) u123 123),Z2753,Z4007⟩,⟨Z654,(R u98 Z1739 98),Z3337,Z4091⟩,⟨(R u82 Z909 82),(R u40 Z2034 40),Z3680,(R u82 Z909 82)⟩,⟨Z1141,Z2329,Z3912,Z1141⟩⟩,⟨⟨Z497,Z1423,Z2946,(R Z4030 u120 120)⟩,⟨Z719,(R u40 (R u34 Z1800 34) 40),Z3463,(R Z4115 u112 112)⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z2131 34),Z3764,(R (R Z966 u67 67) u81 81)⟩,⟨Z1191,(R (R Z2458 u47 47) u64 64),Z3934,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1211,Z2525,Z3940⟩,⟨Z522,(R (R Z1446 u96 96) u124 124),(R (R Z2960 u123 123) u125 125),Z4036⟩,⟨Z724,(R u34 Z1815 34),Z3489,(R Z4120 u120 120)⟩,⟨(R u18 Z981 18),(R u98 Z2145 98),Z3774,(R u18 Z981 18)⟩⟩,⟨⟨Z300,(R u73 Z1280 73),(R (R Z2619 u55 55) u59 59),(R Z3959 u124 124)⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),(R u63 (R u61 Z3136 61) 63),Z4055⟩,⟨Z785,(R u40 (R u34 Z1916 34) 40),Z3560,(R Z4138 u112 112)⟩,⟨Z1048,(R (R Z2219 u111 111) u123 123),Z3847,Z1048⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u82 Z1331 82),(R (R Z2699 u120 120) u124 124),Z3978⟩,⟨Z622,(R (R Z1628 u31 31) u64 64),(R u126 (R Z3228 u125 125) 126),(R Z4073 u96 96)⟩,⟨(R (R Z826 u96 96) u112 112),(R u40 Z2016 40),Z3619,Z4159⟩,⟨(R u82 Z1103 82),Z2276,Z3896,(R u82 Z1103 82)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1394,(R Z2802 u120 120),Z4018⟩,⟨Z671,Z1768,Z3420,Z4103⟩,⟨Z917,Z2093,Z3716,Z917⟩,⟨Z1167,Z2344,Z3918,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1236,Z2541,(R Z3946 u96 96)⟩,⟨Z532,(R u61 Z1457 61),Z2968,(R Z4041 u112 112)⟩,⟨Z755,(R u98 Z1839 98),Z3496,Z4125⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),Z3791,(R u82 Z997 82)⟩⟩,⟨⟨Z316,(R u18 Z1299 18),(R (R Z2641 u119 119) u123 123),Z3965⟩,⟨Z590,Z1503,(R u63 (R u61 Z3140 61) 63),Z4059⟩,⟨Z790,(R u98 Z1937 98),Z3577,Z4144⟩,⟨Z1064,Z2226,Z3858,Z1064⟩⟩,⟨⟨Z384,(R (R Z1363 u31 31) u59 59),Z2733,(R Z3987 u96 96)⟩,⟨Z634,(R u34 (R u1 Z1663 1) 34),Z3321,(R (R Z4077 u96 96) u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2021 40),Z3635,(R Z4165 u124 124)⟩,⟨(R u82 Z1113 82),Z2307,Z3902,(R u82 Z1113 82)⟩⟩,⟨⟨(R u73 Z455 73),Z1400,(R u61 Z2917 61),Z4023⟩,⟨Z690,Z1780,Z3434,Z4107⟩,⟨Z940,(R u73 Z2100 73),Z3724,Z940⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 Z2365 126),Z3924,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1262,(R u34 (R u18 Z2561 18) 34),Z3951⟩,⟨(R u73 Z541 73),(R Z1468 u31 31),(R u126 Z2998 126),Z4045⟩,⟨(R (R Z775 u95 95) u111 111),Z1880,Z3524,(R Z4129 u120 120)⟩,⟨(R u82 Z1007 82),Z2170,Z3813,(R u82 Z1007 82)⟩⟩,⟨⟨Z320,(R u18 Z1306 18),Z2647,Z3970⟩,⟨Z613,Z1532,(R u128 (R u126 Z3216 126) 128),(R Z4063 u124 124)⟩,⟨Z794,Z1958,Z3594,Z4148⟩,⟨(R (R Z1075 u69 69) u81 81),Z2233,Z3863,(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨(R Z404 u104 104),Z1370,(R (R Z2748 u119 119) u125 125),Z3997⟩,⟨Z648,(R u34 (R Z1729 u2 2) 34),Z3328,(R Z4085 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 Z2030 40),Z3642,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1126,(R (R Z2325 u111 111) u125 125),Z3907,Z1126⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z1407,(R u61 Z2931 61),Z4027⟩,⟨Z709,(R (R Z1796 u67 67) u97 97),Z3452,Z4111⟩,⟨Z952,(R u73 Z2109 73),Z3760,Z952⟩,⟨Z1187,(R u40 Z2446 40),Z3929,Z1187⟩⟩⟩,⟨⟨⟨Z287,(R u73 Z1271 73),(R u98 (R u82 Z2587 82) 98),Z3955⟩,⟨Z548,Z1490,(R (R Z3094 u59 59) u64 64),(R Z4050 u96 96)⟩,⟨Z780,(R (R Z1900 u69 69) u97 97),Z3540,(R Z4134 u112 112)⟩,⟨(R u82 Z1011 82),(R (R Z2196 u47 47) u59 59),Z3829,(R u82 Z1011 82)⟩⟩,⟨⟨Z336,(R u82 Z1323 82),Z2664,Z3974⟩,⟨Z617,(R u126 Z1536 126),(R u126 Z3220 126),(R Z4069 u96 96)⟩,⟨Z804,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3615,(R Z4154 u120 120)⟩,⟨(R u18 Z1083 18),Z2253,Z3872,(R u18 Z1083 18)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1390 u95 95) u123 123),(R Z2778 u62 62),(R Z4009 u120 120)⟩,⟨(R u73 Z656 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3339,Z4093⟩,⟨(R u82 Z910 82),Z2064,Z3684,(R u82 Z910 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2330,Z3913,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z511 u66 66),Z1428,Z2947,Z4031⟩,⟨Z720,(R u40 (R u34 Z1810 34) 40),Z3464,Z4116⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z2132 34),Z3765,(R (R Z967 u67 67) u81 81)⟩,⟨Z1192,Z2488,Z3935,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1214,(R (R Z2537 u81 81) u97 97),Z3943⟩,⟨Z529,Z1447,(R (R Z2961 u123 123) u125 125),Z4038⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1827 98),Z3491,Z4121⟩,⟨(R u18 Z982 18),(R u98 Z2148 98),Z3784,(R u18 Z982 18)⟩⟩,⟨⟨Z309,(R u18 Z1290 18),(R (R Z2620 u55 55) u59 59),Z3961⟩,⟨Z571,Z1500,(R u63 (R u61 Z3137 61) 63),(R Z4056 u112 112)⟩,⟨Z786,(R u40 (R u34 Z1917 34) 40),Z3561,(R (R Z4139 u112 112) u124 124)⟩,⟨Z1051,(R (R Z2221 u111 111) u123 123),Z3848,Z1051⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1341,Z2700,(R Z3979 u124 124)⟩,⟨Z628,(R (R Z1629 u31 31) u64 64),Z3317,(R Z4074 u96 96)⟩,⟨(R (R Z829 u96 96) u112 112),(R u40 Z2017 40),Z3620,(R Z4160 u124 124)⟩,⟨(R u82 Z1107 82),(R u61 Z2282 61),Z3897,(R u82 Z1107 82)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1395,(R u40 Z2878 40),(R Z4019 u96 96)⟩,⟨Z677,Z1769,Z3424,Z4104⟩,⟨Z922,(R u73 Z2094 73),Z3719,Z922⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2354 u62 62),Z3919,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1239,(R u34 (R u18 Z2551 18) 34),Z3947⟩,⟨(R Z533 u9 9),(R u61 Z1465 61),Z2969,Z4042⟩,⟨(R Z772 u111 111),(R u98 Z1841 98),Z3500,Z4126⟩,⟨(R u82 Z998 82),(R u98 Z2158 98),Z3792,(R u82 Z998 82)⟩⟩,⟨⟨Z317,(R u18 Z1302 18),(R (R Z2642 u119 119) u123 123),(R Z3966 u96 96)⟩,⟨Z604,Z1512,(R (R u61 Z3149 61) u62 62),Z4060⟩,⟨Z791,(R u98 Z1938 98),Z3578,(R Z4145 u120 120)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2229,Z3860,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z1364 u31 31) u59 59),Z2736,Z3989⟩,⟨(R Z643 u9 9),(R u34 (R u1 Z1666 1) 34),Z3324,Z4079⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2025 40),Z3637,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1115 82),Z2309,(R Z3903 u96 96),(R u82 Z1115 82)⟩⟩,⟨⟨Z471,Z1401,(R u61 Z2918 61),Z4024⟩,⟨Z692,Z1789,Z3437,Z4108⟩,⟨Z941,Z2102,Z3745,Z941⟩,⟨Z1182,(R u126 Z2374 126),(R Z3925 u96 96),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1265,(R u98 (R u82 Z2577 82) 98),(R Z3952 u112 112)⟩,⟨(R u73 Z542 73),Z1478,(R Z3015 u124 124),(R Z4046 u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),Z1881,Z3525,Z4130⟩,⟨(R u82 Z1008 82),(R (R Z2191 u47 47) u59 59),Z3823,(R u82 Z1008 82)⟩⟩,⟨⟨Z322,(R u18 Z1308 18),Z2652,Z3971⟩,⟨Z614,(R u126 Z1533 126),(R u128 (R u126 Z3217 126) 128),(R Z4065 u96 96)⟩,⟨Z795,(R (R Z1984 u47 47) u55 55),Z3602,(R Z4149 u124 124)⟩,⟨Z1076,Z2235,Z3864,Z1076⟩⟩,⟨⟨(R Z405 u104 104),Z1375,(R (R Z2750 u119 119) u125 125),(R Z3999 u112 112)⟩,⟨(R u73 Z650 73),(R u98 Z1735 98),Z3333,Z4087⟩,⟨(R u82 Z906 82),(R u40 Z2031 40),Z3644,(R u82 Z906 82)⟩,⟨Z1129,(R (R Z2326 u111 111) u125 125),Z3908,Z1129⟩⟩,⟨⟨(R u73 Z486 73),Z1412,Z2932,Z4028⟩,⟨Z713,(R (R Z1798 u67 67) u97 97),Z3460,(R Z4112 u124 124)⟩,⟨Z961,(R u34 Z2119 34),Z3762,Z961⟩,⟨Z1189,(R u40 Z2450 40),Z3930,Z1189⟩⟩⟩,⟨⟨⟨Z288,(R u73 Z1273 73),Z2594,Z3956⟩,⟨(R u73 Z550 73),(R (R Z1495 u95 95) u125 125),(R (R Z3096 u59 59) u64 64),Z4051⟩,⟨Z781,(R (R Z1901 u69 69) u97 97),Z3542,(R Z4135 u112 112)⟩,⟨(R u82 Z1012 82),Z2198,Z3830,(R u82 Z1012 82)⟩⟩,⟨⟨Z346,(R u82 Z1325 82),Z2665,Z3975⟩,⟨Z618,(R u126 Z1545 126),(R u126 Z3221 126),(R (R Z4070 u96 96) u112 112)⟩,⟨Z805,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3616,Z4155⟩,⟨(R u18 Z1087 18),Z2258,Z3875,(R u18 Z1087 18)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R Z1391 u123 123),(R u126 Z2787 126),Z4011⟩,⟨(R u73 Z657 73),Z1746,Z3341,(R Z4095 u120 120)⟩,⟨(R u82 Z912 82),Z2065,Z3689,(R u82 Z912 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2331,(R Z3914 u120 120),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z512,(R (R Z1442 u96 96) u124 124),Z2948,(R Z4032 u124 124)⟩,⟨Z721,(R u40 (R u34 Z1811 34) 40),Z3465,Z4117⟩,⟨Z970,(R u34 Z2134 34),Z3769,Z970⟩,⟨Z1197,Z2499,(R Z3936 u120 120),Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
