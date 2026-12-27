import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2577737 : Store4 := (node (node (node (node (node (lf 155655) (lf 100617327796375) (lf 860261) (lf 117660227125306)) (node (lf 117108525703317) (lf 12953559217) (lf 66528306159701) (lf 117108525703317)) (node (lf 8043618172539877081226) (lf 114363102478534) (lf 3408159) (lf 8043618172539877081226)) (node (lf 58827831877675) (lf 66526426882073) (lf 3506547) (lf 58827831877675))) (node (node (lf 4764917767) (lf 136901614297269) (lf 136905372803241) (lf 14631329882)) (node (lf 118208171548823) (lf 1679561) (lf 1693419987324829752) (lf 118208171548823)) (node (lf 15101075615) (lf 8265082710607389065360) (lf 3424567) (lf 15101075615)) (node (lf 15906349229) (lf 123709622395033) (lf 85772107743256) (lf 15906349229))) (node (node (lf 11476770955) (lf 1414163272303001626) (lf 132507057627309) (lf 136353804124246)) (node (lf 10330573028832560988180) (lf 5436416009) (lf 1794235) (lf 10330573028832560988180)) (node (lf 1859747) (lf 8929206032956583854226) (lf 3260741) (lf 1859747)) (node (lf 132504104607913) (lf 53332555817037) (lf 100066027552796) (lf 132504104607913))) (node (node (lf 14161191059) (lf 103916399665309) (lf 132507057660081) (lf 16644874360)) (node (lf 87421711769739) (lf 981896882577490058) (lf 3227907) (lf 87421711769739)) (node (lf 100616656707719) (lf 1540279456911474710) (lf 3539291) (lf 100616656707719)) (node (lf 12416622771) (lf 123709890863261) (lf 14631067738) (lf 12416622771)))) (node (node (node (lf 1335431) (lf 100617260679318) (lf 1908965) (lf 12483117114)) (node (lf 47830836387863) (lf 614467) (lf 136905641320629) (lf 47830836387863)) (node (lf 8117414155484147122316) (lf 1712209) (lf 3178789) (lf 8117414155484147122316)) (node (lf 11611234443) (lf 123709622509781) (lf 3424633) (lf 11611234443))) (node (node (lf 13355901063) (lf 136901614297241) (lf 7315742795) (lf 1597542)) (node (lf 100615985488019) (lf 1876173) (lf 136904835801273) (lf 100615985488019)) (node (lf 864778000343957648) (lf 63228026216531) (lf 3391803) (lf 864778000343957648)) (node (lf 1441962) (lf 1794139) (lf 102264782405656) (lf 1441962))) (node (node (lf 13624500363) (lf 12550758555) (lf 925803) (lf 14630600794)) (node (lf 14564139161) (lf 14564270279) (lf 1711436585663037500) (lf 14564139161)) (node (lf 1417385) (lf 6241820693) (lf 3424585) (lf 1417385)) (node (lf 92484965266054652776169490) (lf 68725987057749) (lf 123155772080156) (lf 92484965266054652776169490))) (node (node (lf 12013756563) (lf 139101174472877) (lf 132506990543024) (lf 16241279078)) (node (lf 120407060603019) (lf 7315529805) (lf 3350935) (lf 120407060603019)) (node (lf 3825541159) (lf 119311441748119) (lf 3440993) (lf 3825541159)) (node (lf 12685090997) (lf 1843297) (lf 868387) (lf 12685090997)))) (node (node (node (lf 1597579) (lf 35737953558553) (lf 7047274535) (lf 123158187999296)) (node (lf 30238650327047) (lf 1663171) (lf 136905641074869) (lf 30238650327047)) (node (lf 157232243326990) (lf 123709085573325) (lf 3309863) (lf 157232243326990)) (node (lf 7315234859) (lf 136904298930391) (lf 3375485) (lf 7315234859))) (node (node (lf 1138699) (lf 136902151184553) (lf 7181459531) (lf 16241942642)) (node (lf 118208171532423) (lf 98531217785703672605851654) (lf 1121530463204868280) (lf 118208171532423)) (node (lf 1008911880117485712) (lf 133605092925651) (lf 3350935) (lf 1008911880117485712)) (node (lf 35737416605713) (lf 1558295504352788506) (lf 119856968712216) (lf 35737416605713))) (node (node (lf 9961593089371192508422) (lf 35738222026797) (lf 876623) (lf 136354475212896)) (node (lf 50029859676187) (lf 15638143177) (lf 16980549869) (lf 50029859676187)) (node (lf 1876141) (lf 16443416787) (lf 3408215) (lf 1876141)) (node (lf 100617462112403) (lf 68725987057693) (lf 138548935098396) (lf 100617462112403))) (node (node (lf 1220629) (lf 7084401006900703232156) (lf 64329148424243) (lf 16241279082)) (node (lf 120407194820747) (lf 15906480331) (lf 3244303) (lf 120407194820747)) (node (lf 11879653543) (lf 118761685926038) (lf 3162467) (lf 11879653543)) (node (lf 1499191) (lf 193520556802128) (lf 102266795671606) (lf 1499191)))) (node (node (node (lf 1006706695) (lf 66524816023593) (lf 66527500754985) (lf 136352327729216)) (node (lf 100615582834835) (lf 11953940565911115726914) (lf 2039929) (lf 100615582834835)) (node (lf 12953313437) (lf 132506252353743) (lf 3277107) (lf 12953313437)) (node (lf 12684992683) (lf 136904298930389) (lf 3539325) (lf 12684992683))) (node (node (lf 5033287691) (lf 9150449853405299277976) (lf 68726792478765) (lf 123159664394326)) (node (lf 7895918115861830975622) (lf 963880284776317062) (lf 2072795) (lf 7895918115861830975622)) (node (lf 811043) (lf 120410953375891) (lf 3506497) (lf 811043)) (node (lf 16174686377) (lf 14698504347) (lf 133051108442136) (lf 16174686377))) (node (node (lf 1812111379) (lf 68723839311925) (lf 7584161841) (lf 868453)) (node (lf 50029859659787) (lf 99740291179273090748661770) (lf 139104664527069) (lf 50029859659787)) (node (lf 56628540153895) (lf 14564368533) (lf 3359067) (lf 56628540153895)) (node (lf 8929061900174174208146) (lf 121510733389981) (lf 10604036126) (lf 8929061900174174208146))) (node (node (lf 117108257235091) (lf 175926223011896) (lf 1666395090623021106) (lf 138555109113976)) (node (lf 8043492070650799079562) (lf 15906611405) (lf 3490073) (lf 8043492070650799079562)) (node (lf 15637815465) (lf 53332287348821) (lf 3285391) (lf 15637815465)) (node (lf 1396146674501828630) (lf 63229100089443) (lf 123157516910646) (lf 1396146674501828630))))) (node (node (node (node (lf 9518817198302440800262) (lf 101167352135846) (lf 893029) (lf 119859250413626)) (node (lf 117110136348821) (lf 12953526449) (lf 112434676543674628493180980) (lf 117110136348821)) (node (lf 1286173) (lf 13960339658) (lf 3440927) (lf 1286173)) (node (lf 58827831861259) (lf 66526963769429) (lf 3309941) (lf 58827831861259))) (node (node (lf 4765048839) (lf 106115288719529) (lf 1080992018976014504) (lf 15033983072)) (node (lf 100615582834823) (lf 1745097) (lf 136905641238745) (lf 100615582834823)) (node (lf 12953297049) (lf 8855446076609772716176) (lf 3506487) (lf 12953297049)) (node (lf 15906218125) (lf 136904298930329) (lf 86871619387416) (lf 15906218125))) (node (node (lf 13624254603) (lf 1414163272302936090) (lf 1135039063399366828) (lf 123159932829786)) (node (lf 10330573028832560988168) (lf 7047028745) (lf 138554707230906) (lf 10330573028832560988168)) (node (lf 10773348927599370633250) (lf 8929206034056095482002) (lf 3293509) (lf 10773348927599370633250)) (node (lf 1466419) (lf 68725987057755) (lf 102265050841116) (lf 1466419))) (node (node (lf 10403111059) (lf 106115557138589) (lf 132506789224625) (lf 16913309820)) (node (lf 102814874558611) (lf 5436448843) (lf 3260675) (lf 102814874558611)) (node (lf 12282290311) (lf 1540279456911376406) (lf 3318163) (lf 12282290311)) (node (lf 12685058227) (lf 139103053717661) (lf 15033720928) (lf 12685058227)))) (node (node (node (lf 1597575) (lf 1515577) (lf 1941733) (lf 133053390143546)) (node (lf 47832447000599) (lf 680003) (lf 134706483601589) (lf 47832447000599)) (node (lf 1302559) (lf 53331750395921) (lf 3227941) (lf 1302559)) (node (lf 12550758539) (lf 136903762043093) (lf 3449251) (lf 12550758539))) (node (node (lf 13356032135) (lf 106115288703129) (lf 7315742763) (lf 868419)) (node (lf 118208171532435) (lf 1876181) (lf 136905574121688) (lf 118208171532435)) (node (lf 1008893188419813520) (lf 63228026183699) (lf 3440955) (lf 1008893188419813520)) (node (lf 1441958) (lf 1558296054712647754) (lf 105563317338136) (lf 1441958))) (node (node (lf 918828891648401546) (lf 846779546229620890) (lf 925799) (lf 138553095848026)) (node (lf 7969822186296669536392) (lf 15638012103) (lf 1711436585662906428) (lf 7969822186296669536392)) (node (lf 1482921) (lf 7852433429) (lf 3342667) (lf 1482921)) (node (lf 92487031301390908245950482) (lf 53332555767837) (lf 10469818396) (lf 92487031301390908245950482))) (node (node (lf 14161240211) (lf 139101174472861) (lf 132506722107568) (lf 16643981414)) (node (lf 102815008776339) (lf 5436448781) (lf 3449251) (lf 102815008776339)) (node (lf 7046766631) (lf 119311441649815) (lf 3490145) (lf 7046766631)) (node (lf 12416622741) (lf 1585320401323098192) (lf 1335402) (lf 12416622741)))) (node (node (node (lf 1335443) (lf 66524816023607) (lf 6913024071) (lf 12885737536)) (node (lf 47830836371463) (lf 1728707) (lf 139104664330421) (lf 47830836371463)) (node (lf 10671571094) (lf 132505178595533) (lf 3244331) (lf 10671571094)) (node (lf 7315267629) (lf 136903762043081) (lf 3391869) (lf 7315267629))) (node (node (lf 1006739467) (lf 136902151184537) (lf 7181459499) (lf 13825261646)) (node (lf 118209782210711) (lf 118211393167559) (lf 136904768684216) (lf 118209782210711)) (node (lf 319523) (lf 118211795902611) (lf 3375425) (lf 319523)) (node (lf 35737416572945) (lf 14832853203) (lf 123155503644696) (lf 35737416572945))) (node (node (lf 44533509398543) (lf 35738222026781) (lf 843855) (lf 138553498501216)) (node (lf 50031738724379) (lf 15638012041) (lf 16980549821) (lf 50031738724379)) (node (lf 1876149) (lf 14295916693) (lf 3424599) (lf 1876149)) (node (lf 133602945179827) (lf 123709890978005) (lf 100066161770526) (lf 133602945179827))) (node (node (lf 10182981059645553156114) (lf 9298010295745849426076) (lf 1666395641519816786) (lf 16643981418)) (node (lf 120409073901723) (lf 13758980237) (lf 3178773) (lf 120409073901723)) (node (lf 12416524455) (lf 118761685827734) (lf 3309929) (lf 12416524455)) (node (lf 31339772796951) (lf 193520556769360) (lf 105565330604086) (lf 31339772796951)))) (node (node (node (lf 2617319431) (lf 66524816023577) (lf 66527500509225) (lf 138551351017536)) (node (lf 118207768879251) (lf 1646787) (lf 1693419988130267224) (lf 118207768879251)) (node (lf 15100797085) (lf 132505178595473) (lf 3309875) (lf 15100797085)) (node (lf 15906218155) (lf 123709622493337) (lf 3383707) (lf 15906218155))) (node (node (lf 2885902347) (lf 1531963) (lf 110016382146554406048989228) (lf 15369683030)) (node (lf 7896026202252887867526) (lf 5436416071) (lf 2072763) (lf 7896026202252887867526)) (node (lf 1368227) (lf 133605092909203) (lf 3522881) (lf 1368227)) (node (lf 16174817457) (lf 990912328639266970) (lf 136349643374616) (lf 16174817457))) (node (node (lf 3422724115) (lf 68723839311901) (lf 7583965233) (lf 1876074)) (node (lf 50031738740763) (lf 120410416455883) (lf 1139544861982818492) (lf 50031738740763)) (node (lf 10847144904496058220550) (lf 16443482325) (lf 3391835) (lf 10847144904496058220550)) (node (lf 3825639475) (lf 139103322218709) (lf 10604068894) (lf 3825639475))) (node (node (lf 99516339626131) (lf 175926223011888) (lf 1099011914909499570) (lf 99516339626131)) (node (lf 8043618172539944263826) (lf 1695823) (lf 3522841) (lf 8043618172539944263826)) (node (lf 15637881001) (lf 53332287348809) (lf 3359091) (lf 15637881001)) (node (lf 1396146674501730326) (lf 106993846205060452603936802) (lf 12214648886) (lf 1396146674501730326))))) (node (node (node (node (lf 1138823) (lf 101167352135830) (lf 958565) (lf 123157785346106)) (node (lf 1237015) (lf 106115490054320) (lf 139104933028083) (lf 1237015)) (node (lf 10478164998020038606868) (lf 13960339654) (lf 3490079) (lf 10478164998020038606868)) (node (lf 10994736873683535806474) (lf 66526963769417) (lf 3252619) (lf 10994736873683535806474))) (node (node (lf 11208302727) (lf 136902151184567) (lf 1117020815994978472) (lf 1876163)) (node (lf 118207768879239) (lf 1876169) (lf 136905641238713) (lf 118207768879239)) (node (lf 15100780697) (lf 1728595) (lf 3522871) (lf 15100780697)) (node (lf 11879669927) (lf 136903761928345) (lf 10939990040) (lf 11879669927))) (node (node (lf 11476885643) (lf 1414162721943142426) (lf 1080994217999302828) (lf 15369715802)) (node (lf 14563877015) (lf 99135754527527676485877768) (lf 2072701) (lf 14563877015)) (node (lf 1384611) (lf 1744981) (lf 3342661) (lf 1384611)) (node (lf 63225878470707) (lf 53332555816989) (lf 13087506460) (lf 63225878470707))) (node (node (lf 12013723795) (lf 139101174472885) (lf 132506990739664) (lf 868454)) (node (lf 120407060603027) (lf 7315497035) (lf 3293443) (lf 120407060603027)) (node (lf 819747502366670982) (lf 1540278906820018198) (lf 3375457) (lf 819747502366670982)) (node (lf 12148170901) (lf 139103053652125) (lf 835619) (lf 12148170901)))) (node (node (node (lf 1204363) (lf 35737953558581) (lf 2007269) (lf 138550948364346)) (node (lf 30238650327059) (lf 811075) (lf 139104933028053) (lf 30238650327059)) (node (lf 157232243359766) (lf 62128917192777) (lf 3326245) (lf 157232243359766)) (node (lf 837764100167843978) (lf 119311441764505) (lf 3506553) (lf 837764100167843978))) (node (node (lf 40134926016521) (lf 136902151184565) (lf 59930565173323) (lf 1597546)) (node (lf 118209782145171) (lf 1026937276964864194) (lf 136905574121656) (lf 118209782145171)) (node (lf 1008911880251736208) (lf 102157552558725185994768402) (lf 3506491) (lf 1008911880251736208)) (node (lf 1392806) (lf 1558296054712647706) (lf 13087473688) (lf 1392806))) (node (node (lf 17043571204107) (lf 1548349) (lf 925775) (lf 15033221216)) (node (lf 1269787) (lf 14564335817) (lf 1711436585126035516) (lf 1269787)) (node (lf 1876137) (lf 14564368595) (lf 3162451) (lf 1876137)) (node (lf 92487031319405306755432466) (lf 68725987057741) (lf 10469851164) (lf 92487031319405306755432466))) (node (node (lf 14161436819) (lf 139100905971869) (lf 1085497268139327664) (lf 16912449638)) (node (lf 120407194820755) (lf 14027432139) (lf 3514795) (lf 120407194820755)) (node (lf 3825606697) (lf 118211661586583) (lf 3514795) (lf 3825606697)) (node (lf 16443187381) (lf 1585320401323098192) (lf 16241680498) (lf 16443187381)))) (node (node (node (lf 1597587) (lf 66524279136281) (lf 6913024039) (lf 12885770304)) (node (lf 47832447049751) (lf 1859779) (lf 9298262528114529304756) (lf 47832447049751)) (node (lf 10671595673) (lf 123709085573321) (lf 3326251) (lf 10671595673)) (node (lf 7315365933) (lf 119311441666201) (lf 3416479) (lf 7315365933))) (node (node (lf 1812062219) (lf 7084382990303170461848) (lf 7181262891) (lf 13825294414)) (node (lf 118209782145159) (lf 118211393151111) (lf 1121530463204868280) (lf 118209782145159)) (node (lf 352291) (lf 133605361361107) (lf 3408193) (lf 352291)) (node (lf 12953460909) (lf 121510733439131) (lf 10201382936) (lf 12953460909))) (node (node (lf 14027202705) (lf 68723839311931) (lf 1974385) (lf 835685)) (node (lf 32437673615379) (lf 1663051) (lf 16980484317) (lf 32437673615379)) (node (lf 1026919682631073954) (lf 14832836821) (lf 3490135) (lf 1026919682631073954)) (node (lf 102816619585683) (lf 123709890977997) (lf 105563719991326) (lf 102816619585683))) (node (node (lf 86321931657363) (lf 1581121) (lf 1666395641519816754) (lf 16912449642)) (node (lf 120409073868947) (lf 14832771277) (lf 3277077) (lf 120409073868947)) (node (lf 15637749927) (lf 118211594469526) (lf 3309933) (lf 15637749927)) (node (lf 31339772698647) (lf 15101272273) (lf 117659958689846) (lf 31339772698647)))) (node (node (node (lf 1543626759) (lf 106115288719541) (lf 108807456308923179341512744) (lf 13826023502)) (node (lf 87421443301511) (lf 1679555) (lf 1693419988130267192) (lf 87421443301511)) (node (lf 12953313433) (lf 132506252353741) (lf 3359031) (lf 12953313433)) (node (lf 12685025453) (lf 136903762026649) (lf 9664512016) (lf 12685025453))) (node (node (lf 5033385995) (lf 33539064487979) (lf 139104396091597) (lf 14362132566)) (node (lf 7896026205551422750854) (lf 5973352521) (lf 1990875) (lf 7896026205551422750854)) (node (lf 1400995) (lf 8043744303020015894674) (lf 3547567) (lf 1400995)) (node (lf 16174686353) (lf 1810525) (lf 138548666662936) (lf 16174686353))) (node (node (lf 1812127763) (lf 106115557187765) (lf 132507057856721) (lf 16108003440)) (node (lf 50031738707979) (lf 113813212455051) (lf 3162371) (lf 50031738707979)) (node (lf 12282306727) (lf 1761367) (lf 3440987) (lf 12282306727)) (node (lf 7852171315) (lf 123709890928797) (lf 1597603) (lf 7852171315))) (node (node (lf 117108525670547) (lf 175926222979120) (lf 2007157) (lf 117108525670547)) (node (lf 8043618172539944263818) (lf 5302214727) (lf 3490077) (lf 8043618172539944263818)) (node (lf 15637749897) (lf 66526963769431) (lf 3391859) (lf 15637749897)) (node (lf 1396146124410372118) (lf 125359560868002) (lf 12214681654) (lf 1396146124410372118))))) (node (node (node (node (lf 1204359) (lf 101167352037526) (lf 1876195) (lf 12483084346)) (node (lf 30238650343447) (lf 581699) (lf 136905641320661) (lf 30238650343447)) (node (lf 10478164998020038606860) (lf 13893189830) (lf 3522847) (lf 10478164998020038606860)) (node (lf 12550774955) (lf 66526963769369) (lf 3375481) (lf 12550774955))) (node (node (lf 11208417415) (lf 136901614297257) (lf 7315742819) (lf 835651)) (node (lf 118209782161559) (lf 1745101) (lf 136905641107641) (lf 118209782161559)) (node (lf 12953264273) (lf 63228026200147) (lf 3359035) (lf 12953264273)) (node (lf 11812552870) (lf 9150593986187708924056) (lf 100065759117336) (lf 11812552870))) (node (node (lf 13624369291) (lf 12550824107) (lf 1135037413527748780) (lf 14630568026)) (node (lf 119309428007061) (lf 14027399367) (lf 1711436585663037532) (lf 119309428007061)) (node (lf 1482915) (lf 7852433491) (lf 3342663) (lf 1482915)) (node (lf 63225610002451) (lf 68725718605853) (lf 119857237147676) (lf 63225610002451))) (node (node (lf 14161207443) (lf 106115557073053) (lf 132506990739632) (lf 16107044966)) (node (lf 102814874558603) (lf 6241787981) (lf 3326211) (lf 102814874558603)) (node (lf 3288670247) (lf 119311441748167) (lf 3408225) (lf 3288670247)) (node (lf 16443154611) (lf 8265136760400524181660) (lf 1335398) (lf 16443154611)))) (node (node (node (lf 1335435) (lf 35737953558569) (lf 7047274595) (lf 113262583201856)) (node (lf 47830836371475) (lf 1630403) (lf 139104933028021) (lf 47830836371475)) (node (lf 157232243359758) (lf 53331750363153) (lf 3162407) (lf 157232243359758)) (node (lf 3288703019) (lf 123709622509769) (lf 3187075) (lf 3288703019))) (node (node (lf 900812294115631238) (lf 136901614280857) (lf 59930564976683) (lf 16107724912)) (node (lf 100615985488007) (lf 1630279) (lf 136905573990584) (lf 100615985488007)) (node (lf 1008911880251703440) (lf 120410953392339) (lf 3522875) (lf 1008911880251703440)) (node (lf 1450033) (lf 1558296054712582170) (lf 117657945423896) (lf 1450033))) (node (node (lf 17043571204103) (lf 35738222026805) (lf 876647) (lf 15033253984)) (node (lf 32437673631771) (lf 15638077641) (lf 14020088509751603462204) (lf 32437673631771)) (node (lf 1482925) (lf 14832804051) (lf 3359063) (lf 1482925)) (node (lf 102816619602099) (lf 53332555702301) (lf 136349911810076) (lf 102816619602099))) (node (node (lf 7748434236364146507923) (lf 139100905906333) (lf 1990771) (lf 16107044970)) (node (lf 102815008776331) (lf 14832738507) (lf 3547567) (lf 102815008776331)) (node (lf 7046766601) (lf 118761685926086) (lf 3539297) (lf 7046766601)) (node (lf 16443220149) (lf 193520556802136) (lf 16912769148) (lf 16443220149)))) (node (node (node (lf 873787397950750854) (lf 66524816023605) (lf 1908841) (lf 133053792796736)) (node (lf 87421443301523) (lf 630857) (lf 9298276040562678857908) (lf 87421443301523)) (node (lf 10671595665) (lf 132505178595529) (lf 3162419) (lf 10671595665)) (node (lf 11879686315) (lf 136903762043033) (lf 3441021) (lf 11879686315))) (node (node (lf 2885804043) (lf 9150418326558640242840) (lf 1941613) (lf 131955220676686)) (node (lf 6715326495144419672198) (lf 927851487757353094) (lf 2072819) (lf 6715326495144419672198)) (node (lf 417827) (lf 133604958691475) (lf 3440961) (lf 417827)) (node (lf 16174686381) (lf 14698569931) (lf 10201415704) (lf 16174686381))) (node (node (lf 1543675923) (lf 68723570860061) (lf 7584161873) (lf 1876070)) (node (lf 32437673615371) (lf 58829979607051) (lf 16980484285) (lf 32437673615371)) (node (lf 1368103) (lf 16443449557) (lf 3539287) (lf 1368103)) (node (lf 133602945163411) (lf 121510733455517) (lf 117658348077086) (lf 133602945163411))) (node (node (lf 99516071190675) (lf 35738222010417) (lf 1666395641519685682) (lf 138554706460786)) (node (lf 120409073868939) (lf 15906513101) (lf 3375385) (lf 120409073868939)) (node (lf 12416589993) (lf 1777753) (lf 3342701) (lf 12416589993)) (node (lf 1396146674501828646) (lf 123709823844560) (lf 119858981978166) (lf 1396146674501828646)))) (node (node (node (lf 2617368583) (lf 101717107974297) (lf 136905372803273) (lf 14362894422)) (node (lf 100615985504407) (lf 1745091) (lf 1693419988130136120) (lf 100615985504407)) (node (lf 15100797081) (lf 132506252353737) (lf 3408183) (lf 15100797081)) (node (lf 15906250925) (lf 136904298930377) (lf 9664544784) (lf 15906250925))) (node (node (lf 5033517067) (lf 1414163272303001642) (lf 139104396091565) (lf 14362165334)) (node (lf 1253401) (lf 7047094345) (lf 1990843) (lf 1253401)) (node (lf 1466531) (lf 8929188018558074372242) (lf 3178821) (lf 1466531)) (node (lf 132504104607917) (lf 53332555817045) (lf 10940022812) (lf 132504104607917))) (node (node (lf 3422773267) (lf 106115557187757) (lf 132507057856689) (lf 16242221170)) (node (lf 87421711769747) (lf 120410416439435) (lf 3187075) (lf 87421711769747)) (node (lf 11342766215) (lf 1540279456911474758) (lf 3490139) (lf 11342766215)) (node (lf 7852204085) (lf 139103322218701) (lf 14362632278) (lf 7852204085))) (node (node (lf 99516339658901) (lf 12953559225) (lf 68727597867123) (lf 99516339658901)) (node (lf 8043618171440365453450) (lf 114912858300615) (lf 3359007) (lf 8043618171440365453450)) (node (lf 1400875) (lf 53332287348761) (lf 3424627) (lf 1400875)) (node (lf 101717107859607) (lf 827491) (lf 136351656640566) (lf 101717107859607))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ee225844d0c65 0xc0a33ec2cd0559 0x13fa33fc307058e 0x1a0629984ff8b36) (w 0xe1c2da4683821a 0x1a1e2cd85328d0b 0x14ea344c0db0219 0x1a2e13e853b89de)) (q (w 0x1a1633586850c99 0x141413e84ed0a71 0x1a3e2c585888d1b 0x9f424e86918a6e) (w 0xe561ca82ac8d27 0x162434ac58b0ad1 0x1a5e24f83f30b13 0x1a6632380db0c0d))) (q (q (w 0xfcc34dc4ff0ac9 0x149e2cd85268d3b 0x1a74086469f8aca 0x1a86176867c8d3b) (w 0x15941f946a3860a 0x141e27785068d4b 0x1a22353c2af060d 0xabc18246a9812a)) (q (w 0x1ab604282048d57 0x1abe224844f0ccd 0xc1a358c0db021d 0x163c28b46a38d46) (w 0x50c0e585090a2f 0x1ace05981128397 0x109235ac21303ed 0x7b424b46b78596)))) (q (q (q (w 0xb1c1668372892f 0xadc18982ac8d73 0x21c08846bb858e 0x1afe29385328d7b) (w 0x95413c86c1847e 0x1b1628181108d87 0x187e30f85df002d 0x14e42b5c56d0ad5)) (q (w 0x1482364c3f10d8f 0x1a6c1f844eb89d6 0x164c2ca85348d97 0x1562367c27b0d9b) (w 0x1b462b285598b36 0x1404294c5950a51 0x18842f080168da7 0x18862ac85908bc3))) (q (q (w 0x5a36ac6c904f5 0xab22f1c5e30c46 0xe52311c3df07b6 0x3407d4395871a) (w 0xc4415640fb81fa 0xc462cd851c81fb 0x14ca28ec691093d 0x13b429146d78622)) (q (w 0x1b6e2c585528db3 0x1b7e1b186dd8a06 0x140a370c59b0a9d 0x6240d446e389d6) (w 0x1b9e37085648dcb 0x1412374c5950b25 0xe5c25744ed89da 0x153e343854e8a0b))))) (q (q (q (q (w 0x177e31d85df02a9 0x55231dc53f0531 0x12ec2f7c6630bde 0x50c274850c8cc7) (w 0x121624284ae89d3 0xdc2286c6c704f5 0x4fc10446878672 0x3bc08946eb8276)) (q (w 0xa3c14983748ddb 0x1bc60dd82848ddf 0x156a379c5290a3d 0x15462a886f58b2a) (w 0x1b1237bc43d08d1 0xae2290c5210b16 0x112c31746c5851e 0xae418246f98c52))) (q (q (w 0x95412985d08573 0x181c12985ca8df7 0x1bbc37580168dfb 0x172406886428dd7) (w 0x1c060c581a88dff 0xdc2381c6bb08d5 0xe361c687058666 0x11a423382cf0849)) (q (w 0x113c225866e8e0f 0x102420684ac8e13 0x2640ea82048e17 0xb34168846a8e1b) (w 0x5240a78236859b 0x15fe2c5857e8e1f 0x111a2bdc59b0af5 0x5ec235846705ee)))) (q (q (q (w 0x1b3413c459b829a 0x165428f47118996 0x1c4e18483048a3f 0x1a9a38ac40b088d) (w 0x163c26e46a785aa 0x50c00185090e2f 0x1206240849e8e33 0x15f238dc387093d)) (q (w 0x1374001457d8b2a 0xb1c36244dd89be 0x1c76014830489bf 0xc0a23bc47f08ed) (w 0x63226fc30709be 0x84c2dd4197832e 0x9cc142471f8422 0x7060a4814b0382))) (q (q (w 0x14ba139c3170559 0x85438d44ef89de 0x1c6e04281128a5f 0x6b2390c21304f9) (w 0x7da391c15702fe 0x1b5c0fc46f38de6 0x6740d446d784f2 0x5c40d4419d8332)) (q (w 0x1c960e2824082e3 0x1532230c4610889 0xc641fb454d8b1e 0x1ca60e182048e4f) (w 0x44a30cc2150c31 0xf54156472b804e 0x1cb61aa82ac87ab 0x1cbe17a86b906e2)))))) (q (q (q (q (q (w 0x1092398c2b30601 0x5e6232846902f2 0xab2399c2b506e9 0x147c2ad439f873e) (w 0x1cd61a782ac8a3f 0x12ac25981ed0929 0xf4e1e983d48e6f 0xc0207ec31501f9)) (q (w 0x169400b43d58632 0x1c5c29f45a58b5a 0x5a29fc2990006 0xc7c1564145828a) (w 0xff620383fc863f 0x12ba203c50d07dd 0xfba0bdc4ab02f6 0x16b6086850d8d36))) (q (q (w 0x81234dc0890219 0x1654280471783a2 0x904369810e8e73 0x147c0fc473b84aa) (w 0x147e19481c5075a 0x7e239ec39106e1 0x147413c45218a42 0xbe617c84468a3b)) (q (w 0x111e1b186e707e5 0xab22adc7390ab5 0x11aa1cdc3a10736 0x12841d0c1af082e) (w 0x1cfe10d827d0e73 0xc7a1ccc399073d 0x67c17c431d863a 0x43217cc46b08ca)))) (q (q (q (w 0xf0c1d7431f819e 0x5c60b881ac873f 0xfba3a0c0470605 0x1d161d687438da2) (w 0xb6427385310a95 0x1b642aa42d98006 0x1b6637181f88a97 0x1a541f74747821a)) (q (w 0x1b7c08645538aa6 0x159c1f74695812a 0xa622c9c5930b2a 0x1b3426645458a8a) (w 0x159418483f08b2b 0x117425546cd8606 0x15562b685548dbf 0x14923a4c11f0175))) (q (q (w 0xa41b845258a7a 0xe441fb474b86de 0x1d3e36883f08e9b 0xfda3a8c0950219) (w 0x158c2c147538dbe 0x120e14c84830a86 0x1a922c1c7430755 0x36c1d746a58612)) (q (w 0xfae37383ea8e87 0xdbc1ba80a7074d 0x150e2a18298874f 0x157a3aac39d095d) (w 0x2540fc455f8ada 0x1d6634882788eaf 0xfca3adc24d0509 0x894257475d8612))))) (q (q (q (q (w 0x5060a083fc8ebf 0xcf20ecc13f03b1 0x103424a433d8526 0xd06149834087fb) (w 0xcfa0c6c13d0319 0xa4c1a1433f8526 0x59609d81648687 0xada24ac4090d6d)) (q (w 0x103424b42b7851e 0xb8614882e0892f 0x1a82222c40b0889 0x102421146a18522) (w 0x110e20584428847 0x65a212c4090849 0x4d40c24197827a 0x1076200841c830b))) (q (q (w 0x7220e6c1370399 0x100c21d41c9826e 0xa2e145832c8807 0xac20adc13302b5) (w 0x4e41fd4287850e 0xac604d838c8273 0x1aea196c40b08c1 0x4dc0e5438d851e)) (q (w 0xfee377872e8397 0xae2144c28905b1 0xa3c38142b98022 0x10ee272800285b3) (w 0xa230c4e70005 0x138c00144e189c2 0x138e28481428007 0xa620a1c50b0285)))) (q (q (q (w 0x152416242998a82 0x15b427c42c58b16 0x139e2b684fc89cb 0x15c227cc53d09f5) (w 0x163c28744fb8b1e 0x13862c284e089fb 0xa0a1c5850285 0x15e414c40038af2)) (q (w 0x10ee2b1843a8533 0x1452284c5630a85 0x14c4230450b8a62 0x4ee09d801688c3) (w 0x5a0a3c147002d 0x4fc00b413d827a 0x143e2f38016827f 0x5a28ac5ed002d))) (q (q (w 0x17ac00b45318b7e 0x260048154802f 0x552007c00f02a9 0x17740aa40138026) (w 0xffc146813882ab 0x50614a81408273 0x552146c1750929 0xbdc19641558c4a)) (q (w 0xcb6314850e852b 0x14c21ffc6310a29 0x18b400b44958b8a 0xae600282b8802f) (w 0x11aa287c2af0601 0x1c540cf8149084a 0x4fa298c1790a2b 0x9ea29ec00f0012))))))) (q (q (q (q (q (q (w 0x10bc26745418a76 0x1bd43748243075e 0x10ec28d44cf8a52 0x150e16d83028a37) (w 0x5e22a4c0d10ea1 0x67c38a4563887a 0xeba2b6c46508d6 0xf1c06984cd0c42)) (q (w 0x19c19e457184ae 0x9f434884a08af3 0x11940d784170b0b 0x1c07f458b88d2) (w 0x15840d785408b1f 0x15061d7843708d2 0xeb22dfc20b0eb5 0x10b426345c58ab6))) (q (q (w 0x10b637483ab08e6 0xb822eec6c50609 0x9f22f3c3030572 0x1b3c265454f8a9e) (w 0x17ae23f83c704b6 0x1ab22f6c08b06c1 0x14242ba46218386 0x32a0cac1950806)) (q (w 0x14cc39f4575805e 0x189628184ff0d1e 0x1572318c32506e1 0xf94156455d8afe) (w 0x19c1a043e587c6 0x11922bfc37306de 0x119a163c2cb058e 0x132a356c469059e)))) (q (q (q (w 0x1b1c1f746b78b26 0x94c20346bb84f2 0x1b2e365810c8d9f 0x11b2381c0690409) (w 0xf5c156446d886e 0x144c0c243d787b2 0x7840ec41438286 0x12ba1ecc209040e)) (q (w 0xd34350451386ee 0x1cbe20f82ac8d43 0x1d6e1c9838b0559 0x1d861d2839d0559) (w 0xd561aa82f50cf9 0x19f6151841f0e6d 0x9ea39bc25504f1 0x884256476384aa))) (q (q (w 0x7541044765891e 0x1da611084ae8ecf 0x101a3b5c2270965 0x12243b4476d84aa) (w 0x1dbe043810c8ed3 0x9e23b8c229095d 0x97c142477384b2 0xeac16a850e8eeb)) (q (w 0x143e370855906be 0xa242a38297050d 0x8401e805d08c2 0xd841af83ab075a) (w 0xf601f82448043 0xc1202ec491095d 0xd441564287856a 0x151e1bf85ec852f))))) (q (q (q (q (w 0x15fa010c3290041 0x9f22bfc2a30566 0x11d222cc4a108b2 0x11fc26545ed8e52) (w 0x16262c483ee8e53 0x143a3bbc0950221 0x76c0e5450f8652 0xcec05683708397)) (q (w 0x1de6178846483b7 0x1cc2139c31304e5 0xcec1b84731862e 0x11b623684cc8ef7) (w 0x14523bec2b30609 0x1de42b6451585e2 0x145628a81788ef3 0xa8418282cb0ad9))) (q (q (w 0xbbc39a456d862e 0x1b842ac80208eff 0x722010c3ef0aca 0xabc38941c98a32) (w 0x9540e286d68a33 0x1c4e1a683408daf 0x16023c0c2ed05c1 0xbdc15645818aaa)) (q (w 0x1e1619483608f07 0x14723c3c32906bd 0x15441b2451d88fe 0x1b441f647898756) (w 0x148604385208da3 0x12ca3c5c08b0a3d 0xd5c1fe478d8462 0x12b23c8c4ad0f1f)))) (q (q (q (w 0xf4435b479383de 0x12e179804a8f2b 0x4ea179c0d30759 0xdca3cbc02700ce) (w 0xf0c3b64799856a 0x96c1e884068edb 0x17fe10d85fe8f37 0x1e761e186c90ec5)) (q (w 0x1d8a3cfc17f0351 0x86c35d45958b2a 0x85c3b946bb870e 0x9e40ef84ca842f) (w 0xf7415641df84b2 0xf761fb825987c2 0x17f21f0c3c50d9d 0x95439446cf889e))) (q (q (w 0x1e860de81a88ee7 0x6a23d1c4630355 0xd3419e47a5836e 0x5c40b281ac8f4f) (w 0x1b3e36785fa8f53 0x6b23d5c3190605 0xc0a0cbc1ab032e 0xbc418147ad85de)) (q (w 0x1ebe25d818c85e3 0x1b123d8c1bd0355 0xd342bc47b38052 0xec42a8835e8af3) (w 0x15460ba816486bf 0x1e5e1b7879706e5 0x1ed60a481b70e0d 0x44a3dbc4630351)))))) (q (q (q (q (q (w 0x1c4c1b940ed81da 0x1ee615a87330e27 0x6323ddc065027d 0x65c3d481650292) (w 0x1efe1dc83068f7b 0x1ef63d480450f79 0x1e0618387810609 0x1f060d68045032d)) (q (w 0xc1c18286a106e5 0xada350c2b50e66 0x1cce1ba83710592 0x1f0e09e813b0359) (w 0x1f161478291060d 0x4c23e3c0b10d41 0x1243d447c98376 0x1c623e6c3030f97))) (q (q (w 0x1bcc12044198832 0x1c4e38983748de7 0x7da330c70b0cc1 0xd9c351470b838a) (w 0xb741814367869a 0xb4416583728d47 0x11de0e1847685a3 0x2ea35cc6b90ef9)) (q (w 0x1eea38cc005001a 0x1df61038203015e 0xb823ddc3170d89 0xb2c36247cf85de) (w 0x1f4e16486c48fa3 0x9c2124c2490359 0x241ff42718976 0x69a1ffc65f001e)))) (q (q (q (w 0x3c004813d0276 0xca43a247d582aa 0x1f5600987d48faf 0xed61da834f0681) (w 0x119c23582f70e29 0x16262c4849e8fb3 0x1ed23edc34f0679 0xf142e847dd887e)) (q (w 0xe1c2d045d18786 0xb4421245cf8b9e 0x1f7e23f858885a3 0x17442e383d10c95) (w 0x192e25f87128ba3 0x2da2a9c5530f09 0x176205bc3710e96 0x5cc0d54713889e))) (q (q (w 0xc741fb417782ee 0x1c4e38985da863b 0x136a3f0c48d02f5 0x1a2a3a9c6230ea6) (w 0x11c080468b835e 0xf9413784da8fc7 0x1e2619487888fcb 0x16ca3cbc02b0f2d)) (q (w 0x19423f3c37d0702 0x16ee3f385bb06fe 0x18e631c83870b5d 0xb3e16787b70845) (w 0x108e2dd86390c81 0x16da31cc6eb0c3d 0x762320c64f06fe 0x1ede103820300ca))))) (q (q (q (q (w 0xca43c2858108f1 0x5d60ba81aa8b03 0x1f9e3e882cf0609 0x1fa615082e10cfd) (w 0x1b523f5c4210fb1 0x67c14a46d584a6 0xa561b48578833f 0x12a1dac06b0769)) (q (w 0xa4c3bf404b8086 0x14f6009853c8af3 0x19f23bfc1510fb9 0x143e6467d854a) (w 0xd9e14983668f9b 0x1faa3eec1510fc9 0x55429e47e58292 0x1fae1c9857e8a7b))) (q (q (w 0x1ed2325c4c10c95 0x5c43f347b582a2 0x11160cd84448fcf 0x14627084f100a1) (w 0x13861e280d30fad 0xa12278c0050b1d 0xac2a8458f8e1e 0x87413282848e1f)) (q (w 0x1240cd818c8faf 0x88c10e87d48fdb 0x1fbe1508714843b 0x1eee18187bb060d) (w 0x1fc6204840b08cd 0x11ea3f9c4d708cd 0xdca3fac47d064a 0x1fbc21247f7856e)))) (q (q (q (w 0x1e043f486c48fdf 0x1fee02484de8ff3 0x4ea3fec0450351 0x1f0a3bec77d02c6) (w 0x1c0a3ffc0a9015e 0x1df43ff81130152 0xc2429847038f8a 0x122e245847a8a63)) (q (w 0x4aa07cc06301f1 0x1f52095c31b0632 0x81212ec25f04ba 0x73c29e425f814e) (w 0x2006009813a8efb 0x92a1fac3f50605 0x8120e7c261039e 0x1df601381610efa))) (q (q (w 0xdd437782c90e59 0x39c0e742c986e2 0x1bbe3f787d8839f 0xc0a396c0ad0409) (w 0x1e3c25947ef8092 0x7140fc478f895a 0x3c00480169007 0x4f2402c65b0026)) (q (w 0x181a403c0130012 0x69a404c609089e 0x2409d813d0376 0x1984009880b801e) (w 0x99413481550932 0x134c25642658de2 0x99613286f10842 0x113c19644d384fe)))))))) (q (q (q (q (q (q (q (w 0x203600a862d0cc3 0x1d4c407c00b0022 0x1024252841f0952 0x204e14184669023) (w 0x134e13284d31022 0x12ac24684d90639 0x554205843d0732 0x8b411884d3087e)) (q (w 0x9fc3a9431d84ca 0xe6418e84a5083e 0x102c21f843d02aa 0x994118822d09a6) (w 0x4c0aa880a84ff 0x8c4116840b087e 0x1fc43ea431d84ca 0x994118822d0376))) (q (q (w 0x13660b281aa89a7 0x1e2c31e4753800e 0x34c1a784d90e96 0x17ec1de85cb07ce) (w 0x4419643e78c8e 0x16d41f387dd0016 0x151c2e443e78cd2 0x147c29180d30aaa)) (q (w 0x147e04583291006 0xfb22a3c44f0c7d 0x190c291837f0ad6 0x151c045851f1006) (w 0xdfc36883ac87db 0x17d42fc832901a6 0xfb61f685f70b82 0x34c1d6855d08f1)))) (q (q (q (w 0x16bc19481c507f2 0x16c42d385b70b42 0x113c33843ed87da 0xab41a7874b07da) (w 0xf9c26c800b0fba 0xef418486ad02a2 0x1e121f3c46905ea 0xfae045837f07d6)) (q (w 0x136400587350e95 0x17c430183eb0c02 0xf9c30586050b52 0x12e41de82f50ea6) (w 0x12a418484bb09b6 0x119c3568469094a 0x8c411982250416 0x6fc0a8827f04ca))) (q (q (w 0xc742698269096e 0x25404385ae837f 0x178c1e285e084cb 0x3c0098009092a) (w 0x9fe06d876e84d3 0xc76338844f0cd1 0xf9e2db844f0b69 0x2e002800b0f2d)) (q (w 0xfae002818d0351 0x5dc1f6c1ab02ca 0x876205821d07f3 0x17d224ac0d10b85) (w 0x99613285a70112 0x204c21f82830439 0x24196421d8976 0xa0e32b800f0026))))) (q (q (q (q (w 0x87610e87f30509 0x8721ffc01307fd 0xd5c24b421d8376 0x134e108827886af) (w 0x29604d80a50279 0x12aa289c47d0a25 0x151228fc40d0812 0x56a2a3c3cd0792)) (q (w 0x58c0d5455589fa 0x168616f83028abb 0x18f22d4c0d709b9 0x150a2d7c63f089e) (w 0x33408945c18626 0x200c12085c3810a 0x17c60e283110a4e 0x10be266842f075d))) (q (q (w 0x95413c85f10a65 0x13bc3cf82428be3 0x122411684ae8beb 0x180604884dc8bef) (w 0x15c00e82bd0a7d 0x132c17580330696 0x43c08683ef07e2 0x15ac2c88107020a)) (q (w 0x14b429384e709da 0x95c06783d10482 0x36c1e186ca8067 0x78c0f086f080af) (w 0x78607e83f6820f 0x1cfa15ec3c505e5 0x149c39242eb8612 0x3542d442f38a66)))) (q (q (q (w 0x180604686008b53 0x4e2334c3c30995 0x1234139413989f6 0x175e13285d689f7) (w 0x1c42338c37707ed 0x10bc12146ad84aa 0x11ac220872e885f 0x17c0e5444188d2)) (q (w 0x9020e5c243047e 0x13fc29386890c42 0x188606d827b0a66 0x80a368c0990c3d) (w 0x119a397c1e303d2 0x5743db4735887e 0x1abc38486648e97 0x146e28d81cc8ea7))) (q (q (w 0x1e2e196844f002d 0x6aa3cbc44f0ce5 0x17c28d479f82ae 0x6cc13e405f826e) (w 0x25436c8750826f 0xb4e169802e8a37 0x169a2d6c0d10b59 0x16aa2d3c71f0bfe)) (q (w 0x168a2ffc71f0c32 0x168e1ae82650116 0x201a30cc15d0355 0x12ba38fc155001e) (w 0xf1428647b7845e 0xf142d6450d8a92 0xffe32f83fe8b5b 0x19aa09dc13b0405)))))) (q (q (q (q (q (w 0xf2c2a247978f2e 0x100424d43cb879e 0xba40ca43cf880a 0x12ba0cac4c70996) (w 0x4fc09d4405891a 0x87c0e9825e8277 0x8bc24484ae8fe7 0x119c0d087d8900f)) (q (w 0x19d41e186489017 0x12b624484ac9023 0x204e06c82d70761 0x19ca40ac1230b99) (w 0x205e33a866f037e 0x4c00780090bc1 0xe1c33c45e18c8a 0xdfc2da45bd8b7a))) (q (q (w 0x1e1436e86888c8b 0x1b7607483ba8cf3 0x3c0aa80091001 0x1c5e04c871682ab) (w 0xc7e18f86890b8d 0x171e14882df0275 0x15b2320c6410c7d 0x7c42d14801896e)) (q (w 0x1c1e3f887068b47 0x110216cc7f105b1 0x2a409e444182a2 0x66c38f4819815e) (w 0xb261da82c89037 0x10b637a857d0859 0x20762e580d30c8d 0x18da09fc1d5027d)))) (q (q (q (w 0x18de33d866708a6 0x6a2001c0030391 0x113c33641c98336 0x1bbc38346678cea) (w 0x1bbe1e183ee8cf7 0x1f6433dc1750cf5 0x172c22785cc903f 0x191c22786489043)) (q (w 0x207c0e487b49047 0xe9a0e4c7530376 0x172214fc28f053e 0x52c3a543a78b9e) (w 0x99c0da82848b9f 0x113c2288632836b 0x1d2e229866484cf 0x99e133881f8c6a))) (q (q (w 0x722111c2230b9d 0x12e432348258976 0x12dc11187d4904f 0x6ec3bf87f10fae) (w 0x7260e488250ea6 0xa7a0eac1d50e59 0x1cb2111c29b0526 0x2b4343429b83ae)) (q (w 0x18e60538638853f 0x164e1e185930cd1 0x1a1e104806d07b1 0x1b423ebc7c50f85) (w 0xdc42d746d1814e 0x1692412c37706fa 0x1692368c0630da2 0x1a9418245a58c72))))) (q (q (q (q (w 0xd7c1d882af0ab2 0x18e626f82d506bf 0x15a429d868f08b1 0x115c2c244598ade) (w 0x115e22c83f308b6 0x5140a380bf0471 0xd7411185a50276 0x7401c8418817f)) (q (w 0x1ac434483af0942 0x93c28385590d1e 0x15bc2b2856904a2 0x86c06d83ef0d76) (w 0xab40ed857e803b 0x5161588015072a 0xab42ac82dd0d99 0xc9419882b3075a))) (q (q (w 0x44a0a3c37106e6 0x31c11c40a98152 0x824037815d03d6 0x75c19d829b03b6) (w 0x12dc1ab40c7815a 0x113c30a41eb88f6 0x27c09842398c26 0xfa40c586ed0f42)) (q (w 0xf0c33142b18392 0x73c2ef83ff0aa6 0x1240b881b7010a 0x108c26f87010226) (w 0x1d4c25f82b1022a 0xc84232435787d2 0xa9415484090816 0x73c0b881b7001e)))) (q (q (q (w 0x45c1ab818b0e02 0x45e1f487530562 0x5c40e781b70bc1 0xac408b818b0e02) (w 0x1fda08bc7130ea6 0xaa61a082a3069a 0x45e08b86b30e25 0xac631a844f0c65)) (q (w 0xabc16a82fd060e 0x1b842ac87870756 0xbf619483ef0aca 0x62c190c7a10259) (w 0x42c3a983e90392 0x113c4024117822e 0x5c40db800e86af 0x62c227865b0e02))) (q (q (w 0x5c40db82828833 0x62c0e784190e02 0x199208bc1170ea6 0x10b43c384730826) (w 0x15942b386e10af6 0xf0c23f832907de 0x73e2d78667063a 0x73c209c37d0b5d)) (q (w 0x1f7a20cc4bb039f 0x108e333831d0786 0xb6613e81af05b1 0x19640cac62b0329) (w 0xf0c23f842d07e2 0x1ba42b58667063a 0x8e416c85350a72 0xdc41b983250666))))))) (q (q (q (q (q (q (w 0x108c1bb8383070a 0x75410580ad08aa 0x1d9c0ae82d10976 0x72420c80bf015a) (w 0x12fc08b875307d2 0xaa439941179046 0x176c08a85b68553 0x176408a85b485a3)) (q (w 0xc2439f82d1089e 0x15942c3868907e6 0x155c370853b0a0e 0xd7a168c37d0f0a) (w 0x24c04780db0512 0x114c2f485db0c6a 0x18ca144c031089e 0x176422880db0c72))) (q (q (w 0x21408982890cca 0xf141e0882105a2 0x8e418e82fd0652 0xa262d7837d1012) (w 0xbaa09bc219026d 0x13fc34e868f0a66 0xb4634480db0a06 0x16d216cc5db0b6e)) (q (w 0xb6422785d905a2 0xb4611c8085014e 0x9b404183e30211 0x1db400788210cce) (w 0x6bc0db82ad07c2 0xc0c0d4804305ba 0x1dca16cc0110fde 0x16da175c6751022)))) (q (q (q (w 0xcac1b8801d072a 0x17a406d8745064a 0x76315865b0cb2 0x136c020819f0351) (w 0x2084041826d0212 0x7417ec3bd078a 0xbac3bf800f0926 0x9cc1f985670dd2)) (q (w 0x196c16c83090626 0xbae35c8011089e 0x9541e1847f099d 0xdc41ca812e8657) (w 0x36c1f48745064a 0x3c24982fd0cae 0x159c19586670efe 0xc6c189827307e6))) (q (q (w 0x195c33282d90612 0x57438980db05d6 0xb4415483d90d72 0xa24359800d0022) (w 0x8e408b88090ea6 0x3a16cc31d0392 0xbc0db80cb043e 0x15d2175c7a10352)) (q (w 0x1fbc38f831b043e 0xd4c0ae82eb0312 0x1ae441283d90682 0x16dc31a80a705fb) (w 0x3422784530cb6 0x18ca195c38706ee 0x1a1422880a705fa 0xddc19586570cca))))) (q (q (q (q (w 0xfa40e4828905b2 0xa263a98117001a 0x50a16cc5630559 0x64c0e581350856) (w 0x133410b83cf0432 0x13bc374868f04f2 0x15a43b682550a76 0xfbc11c856f0ace)) (q (w 0x72e33381938786 0x72a10bc1f106fa 0x113c2db41cb8062 0x51a17ec6850433) (w 0x195c2ec863301b6 0xd7e008844f08a2 0x114c06d81470c69 0xd7c332865b0bb6))) (q (q (w 0xfa41e182fd014e 0xe1c1bb86b30022 0x85c2d781cb0cce 0xc40e481f11012) (w 0xa2408b84b708de 0x72e0dc8618828f 0x199c23f82550b25 0xd7e06d86388513)) (q (w 0x114c31a80a90bb6 0x1e2c404837d089e 0x45c2d78329028e 0x2a41af85d88707) (w 0xe0c33284510c66 0x202418e878b0652 0x45c2d7837d028e 0x103c10585ec86bf)))) (q (q (q (w 0x15ec347849b093e 0x11fc1f785650ad2 0x181c305860d0786 0xe0c14482388707) (w 0xa2618e80ad0392 0xe0e153831305b1 0x1bc0b881d10a79 0xf14199882100fa)) (q (w 0x176c1c1801d055a 0x196c31a80a90d72 0xfa4111844f08a6 0x72411c877f015a) (w 0xa0c0bb85ce803b 0xdc41ac806f03a2 0x1ae41c182ad0666 0x195c33284510c66))) (q (q (w 0x634404831d003a 0x1d4c08b82890efe 0x51c05f80ad0446 0x761af81c907d2) (w 0x8e41e1847f0d59 0x1f610581c90cce 0x14d40db86e908d9 0x95410f827907fe)) (q (w 0x19dc2dc838d0786 0x72403e86170cbe 0xddc1b983870ea6 0xa0a03ec20b015a) (w 0xbf410f817786ae 0xa34404807d0efe 0x1b4343872d02ba 0xe1c41283730666)))))) (q (q (q (q (q (w 0x2fc056801d06ee 0x45c1f481c906be 0x137a00ec753028e 0x17542ac874305aa) (w 0x183c1f780a90aca 0x184c30d84530786 0x164c3fa874480fb 0x85c408825501ba)) (q (w 0x88e23781410cce 0x75c03e85af089e 0x45c0a388090f16 0xa260e4801d096e) (w 0x13bc06e81830485 0xfbc2b782170446 0xa2433683c304aa 0x16bc3c581d700fa))) (q (q (w 0x202425b846f0392 0x1f608b8147003a 0x1f2063c0c7017d 0x7406385af06fa) (w 0x761f481c9028e 0x7640f381e309b5 0x7600e882280fb 0xc74333847f0d6d)) (q (w 0x376260801c818f 0x137c181832f04e5 0x196c31a81178526 0x18ca0a3c44f08a6) (w 0x195c3328451022e 0x42208bc3bb028e 0x51e3da81a30342 0x171c03a8717100a)))) (q (q (q (w 0x113c22985b70c6a 0x1c5c0a380128343 0x114431985c700ea 0x68432b86650b6a) (w 0x86c41085cf022e 0x14741de83d10416 0x202418e8255018e 0x1d4c00e80dd0472)) (q (w 0x97a03ac6670392 0x14cc10f857b08ee 0x6dc1528763001e 0xb7c0d482b7035e) (w 0x45a0a3c1cb0092 0xdcc19281470766 0x199c17e80a7104a 0xa7c05f8809063a))) (q (q (w 0xddc1be83870b5e 0xfa40e4823900ea 0x12e406e801d0ea6 0x7600e84bd003a) (w 0x199c11c825b1041 0x72407385d1018e 0x73c4114075803a 0x82c2118822818f)) (q (w 0x1d406380bf03aa 0x16aa03ac3e90392 0x16f42dc83a70bd6 0x104c1b880a70b62) (w 0x11407381a9035e 0xddc00e83e90392 0xdc206ec075070e 0x7406e80c70da2))))) (q (q (q (q (w 0x1d41c3837d06ee 0x199c2f58820818f 0x6bc11c8823063a 0x169402280e70352) (w 0xe1c063806b0686 0x740e4807506fa 0x3dc3c540758986 0xc243a040c781ea)) (q (w 0x8e43cd882081bb 0x3a40d481af0cce 0x1bec3ca40e7808a 0x202411c882108fe) (w 0x1e2c072831d0cce 0xc82063c0c701ce 0xfa402280f101d2 0x16bc14f878b0392))) (q (q (w 0x1d4063837706fa 0x1d600e87530392 0x187a063c69f0485 0x12ec03a40e7817e) (w 0x3c60d781a881d3 0x208c404882107c2 0x72407f80450472 0x1e2a07ac0e9003a)) (q (w 0x3d600e80f501c2 0x3de22784530c69 0x76403e81530591 0x14ec13e820b040a) (w 0x67c16883f30ade 0x1d0426f83090626 0x8e40d481af04ce 0x40402288231012)))) (q (q (q (w 0x740e480f50fc6 0x1f6074875300ea 0xaac1a982eb0261 0xd040ae867f0f42) (w 0xaa4023804501c2 0x2cc073882507b2 0xdf42d7837707d2 0xa0c03f82ea81cf)) (q (w 0x1dfc0e5832b0cae 0x99c17e867f014e 0x3ec3f18101008a 0xdf41c385af01ce) (w 0xfa40e4807d06ee 0x3a403a801d0ea6 0x6343d0813080fb 0x1cb41b8877f0192))) (q (q (w 0x1ac0318069001a 0x1384410407f81be 0x16bc411831d1012 0x1d4c1f480df00fe) (w 0x18c035882500ea 0x724074801d00fa 0x99c194863880ff 0x3342d78823063a)) (q (w 0x1f4031806b104a 0x51409740a7803a 0x11ac205843d037a 0x1a2c2b740c98b16) (w 0x32418483f30352 0x8240c6820b051a 0x1ccc11c877f0e5a 0x209403f80a706ea))))))))) (q (q (q (q (q (q (q (q (w 0x34034806300d6 0x1d4c1f481c900fa 0x360748075003a 0x3203ec04709bd) (w 0x12fc006c0750972 0x1e2c03e826680eb 0xa8c153853080ff 0x103410584970d2e)) (q (w 0x1ac23d820508fa 0x12dc03f806900c6 0x743a985af06fa 0x2022031c141001a) (w 0xc441186670326 0x17bc3f985bc8063 0x99c06e879c80ff 0x1fc41188090472))) (q (q (w 0x6a43d281af0062 0x7c405f80450396 0xfa4031846f003a 0x1d43a9800d096e) (w 0x7ac39640318392 0x1a403581db00eb 0x3400e80630062 0x3600684bd0282)) (q (w 0x13040cb401d8f2e 0x18e16d83988063 0x1ee2034c163032d 0x74c245406b800e) (w 0xa3c148830080ff 0xe241c782d8814f 0x14542048778817f 0xc641c880be8193)))) (q (q (q (w 0x10242058464817f 0x18e148806281bb 0x1dea06fc5a30bad 0x1417040e78156) (w 0x3d636f84da81d3 0x3ee1a7835b08f5 0xc1a07fc18b0f51 0x18bc156410185c2)) (q (w 0x17fc2f941178cba 0x51e06d83ac828b 0x65a0c9c4490cb5 0x1a0a005c0050016) (w 0x1cda0d0c4d3010e 0x1daa0d1c4af0416 0x11f40d141cf8842 0x8a412f41a38996))) (q (q (w 0x7663a7874283ab 0x8120f1c18b0279 0x10843c641e7852a 0x52c21082310f22) (w 0x37c2e941eb837e 0x37403140df84ca 0x11ea031c3190606 0x143e741e783ce)) (q (w 0xfda10bc5dd0606 0x8b43ea422387a6 0x1a2424a42318462 0xb541d5425f821a) (w 0x7b60f6823484cb 0x1c120e8c1d10e59 0x2d43cc40ad815a 0x12bc20f8296816b))))) (q (q (q (q (w 0xe5c09742358966 0xd2402c853e8513 0xa56124811280b3 0xc8a14bc02b0f01) (w 0xca41d8429f80aa 0xaa62ad83b0854b 0x1eba155c7dd0261 0x143fd42b78fde)) (q (w 0x107c2f342c9831a 0xb46234846b087a 0x117c252821709b5 0xc0a10bc2d1083e) (w 0xc143ad87d301d2 0x169c0a240e9814e 0xb460e286f2828b 0xb6623284d10955))) (q (q (w 0x4c00780090f15 0x108406e843f0013 0x37400442eb85b2 0x11a40db82d90842) (w 0x1f340cb42eb85d6 0x108410b828702ca 0x12bc0f484b90442 0x12ec16c82eb091e)) (q (w 0x1934227864e842f 0x14e42b583f105b3 0xc0613c823885d7 0x85c18c830905d6) (w 0x9bc0bb4321849a 0x544202827284df 0x82c407826f04e2 0x2082138c2170642)))) (q (q (q (w 0x2024180823904a6 0x12ec25782eb0416 0xc240a88273091a 0xbae0bb880f0632) (w 0x9cc1f2848d01e9 0xbac28f8301862e 0x9c610b880f04e2 0x9c40a687e104e5)) (q (w 0x180a0a6c217101e 0x9b4096425f84be 0x97a138c31b0632 0x15bc28384bb063e) (w 0x37a12fc30907e2 0x1812175c08507f6 0x1bfc0d082530976 0x18442e485f90b66))) (q (q (w 0x8bc11082eb04be 0x12e407a84af069e 0x1c4c13982710602 0xc640a68153091e) (w 0x13ea0a6c217101e 0x6741344153881a 0x12e40f4817b04de 0x54c07a84af0632)) (q (w 0x53428f83bd101e 0x143c040f5842e 0x6ac2a8870f029b 0x1f140a984ab08c6) (w 0xaac3ea417b8972 0x4060028100845f 0xc5c18c831b045d 0x118c36f81cf0a3e)))))) (q (q (q (q (q (w 0x12bc11482210956 0x54a0bdc80f02f6 0x54e10b817b101e 0x3443b7417b84ce) (w 0x85e18d8468839f 0x12b2117c1e90f25 0x7b4259422d845a 0xa340d541ed8956)) (q (w 0x105c349425f8f02 0x9a62348465035e 0x9be2668429075d 0x1512115c22b0de1) (w 0x1e12138c37906f6 0xa361bf83f30dce 0xaae185830f0c75 0x6b2175c6310759))) (q (q (w 0x152c40143018316 0xb3a187c3630617 0xb2218bc741008a 0xc5c35987e70316) (w 0x52c1108703000a 0x15443d14317829e 0xa5218fc0050fde 0xc143e8818d0156)) (q (w 0x154409e81ab08c6 0x63209ec31f0f8a 0xc1438e870f052a 0xc1c1dc82e08643) (w 0x118c0d5870f0e56 0xc7c09e83210626 0xc7e3878304827b 0xc5c09e81ad059e)))) (q (q (q (w 0x9e209ec14f0296 0x59c0b681f7047a 0x8f60db853c82cf 0x804190c2470359) (w 0xc8e1b586c48403 0x74c24481e70ed1 0x22c1b141d38442 0x13c2195c37f03cf)) (q (w 0x1403e43498232 0x1ff402a874080fb 0xd5e1b587d280ab 0xc121adc6190fa9) (w 0x19a2176c30705da 0x1ba4120814708e2 0x36c28085290dea 0x1b2a0a3c3c30d62))) (q (q (w 0x8940e4435f810a 0xc8c0958304844b 0x107c18b875f018a 0x7bc1318163040a) (w 0x1bc43978107045e 0x1f52062c1c9044a 0x1bc43f880c5033a 0xd6a062c1bb044a)) (q (w 0x1fc4062814b0292 0x3163a982b10376 0xc12083c201040d 0xdf41f7412b84e6) (w 0x41e08382028297 0x41a0cec42108d5 0x54a0b0c161044e 0x102c40d41538eb6))))) (q (q (q (q (w 0x7be0df817a8393 0x1e92101c21f0e2d 0x37417c42058312 0x5e606e8178840f) (w 0xdc20a1c1350285 0xa4c11a406d80da 0x8960148356843f 0x1b2006c4990019)) (q (w 0xa741c1406580ca 0x8d61be858880db 0x98e33f87830605 0x31414ec2fb04cd) (w 0xac61098736818b 0x8f2037c09b00dd 0x9542ca423d8372 0xc5e18c87ee85f3))) (q (q (w 0x672063c0c707e1 0x63c0a1419d8372 0xee120823f0076 0x4a20c7c2b30255) (w 0x95c21741d583aa 0x88e031822284af 0x75c14d84a708f5 0xcec0a0807503b6)) (q (w 0x6aa03ac1db03ae 0x64c08b41db863e 0x1be41ef83db0c46 0x188c26a82c6822f) (w 0x1d4c147831901ba 0xc6418240dd84ce 0xc120c9c0dd04ce 0x18dc06e8117062a)))) (q (q (q (w 0x1c8433940dd8326 0x182208bc6150bfa 0x171408641938976 0x200c2df87248537) (w 0x140c27585010a52 0xc561bb86ee858f 0x1e9218fc46f0cf9 0xac0a6433b830e)) (q (w 0x1620a6c1ad0f52 0x1d0408943578582 0x5f60be82d286d7 0x4962da81250b95) (w 0x1e0401483210411 0x65c260800502c6 0x1eb20b1c163000a 0x1a04344420985ea))) (q (q (w 0x1403442d38e6e 0x3fe00280fe80d3 0x1f6400285510355 0x6ec0d48199031a) (w 0x1b1c39b42f58de2 0xdd6322864c8643 0x44a140c28104b9 0x6a21a4c0b10692)) (q (w 0xcec3ec43838332 0xa0411587d48713 0x97c133422b8fe2 0x13141d483890e02) (w 0x1bc40c3823084bf 0x97c3f282810352 0x19ea12fc4c50fe2 0x15ba0ccc1a90332))))))) (q (q (q (q (q (q (w 0x66440542818bea 0xfb20ccc4c50de2 0x1bc40cc87e50706 0x66612f80c5098a) (w 0xea4387878104cd 0x8c406281a90312 0x6240cb81990fe2 0x97c3f882310352)) (q (w 0x13c2d441998332 0x1b62088c111021a 0xe26043876f042a 0xe360d587b10f91) (w 0x7ea12fc1bb04bd 0x142c2bb438f842a 0x79a0c2c1850806 0xf9426d41e78702))) (q (q (w 0xc1c02487808703 0x137c02487e8872b 0x76c23543a78d8a 0xd8c28c83f283b7) (w 0x140c27f86db0aca 0xf2415583f28753 0x95429c84070ad6 0xb940c242ab8ec6)) (q (w 0xbe41d78191007e 0xfe3b185330ab2 0x5e20c2c45f0351 0x1cda0bcc2a1087a) (w 0x12f418e41918a76 0x15c406985408543 0xc72172c255078e 0x163c3ec42f9897e)))) (q (q (q (w 0xeb606281bb1016 0x3ea0c7c2a3031d 0x9540d140fb8282 0xefc1e0863a8347) (w 0xec625b831c875f 0xeaa1dcc31109ed 0x10f426d43c98d4e 0xf5430e43cf87be)) (q (w 0x432147c28f0522 0xb2c0954291858e 0x16ba095c4250546 0xb1e1bb83910f0a) (w 0x9ba165c7d90ea5 0x902137c6f50dd2 0xea120c0db04aa 0xee0b681c5041a))) (q (q (w 0x5b616f83d70db9 0xff21eac47b0639 0x11bc1a043d988de 0xcc6198831c8683) (w 0xc7219ac3350639 0x11bc19f4337866e 0xd0e2378342867f 0xc721edc46f0985)) (q (w 0x75c18e43df890e 0xf8e23787ea83af 0xed21f6c8010639 0x121418e43b588de) (w 0xffe3f9831c87fb 0x1aa201c46f0b9d 0x1fc18e406b88de 0x39e073831c80ff))))) (q (q (q (q (w 0xc720f5c46f03d5 0x8b418e44058bee 0x1026237878e845b 0xc720e9c1d30639) (w 0x3ec18e407580ea 0xc76403831c81f7 0x1c14a802b0c95 0x5242cd42958162)) (q (w 0xa54077878a881b 0xa5433040eb81d6 0x44a207c295002e 0x103e075840f0156) (w 0x103c0c586b30f51 0x95a075c29501d6 0x44a12bc0d3078e 0x6bc14040e181c2))) (q (q (w 0x1f62140c40707de 0x3140dd81ab0aa2 0x1ec0844295800a 0x20e041810880f7) (w 0xbc21e3c14103a5 0x99c0cd87150626 0x94c1e280c6881f 0xb64410880901a6)) (q (w 0xee406040c78472 0x16dc0fd83870773 0x104e33985fd0c9e 0x16d434283b903f5) (w 0x214209844f0bf6 0xd4c0408371028a 0x4241ad807106b2 0x31c41140838106)))) (q (q (q (w 0x55c26f81530106 0x11740cf821d0356 0x1fbc18b82630612 0x1400880450082) (w 0x135421e818d0fda 0x103c25d84b909ae 0x99c0cd817f0816 0x110c17b82b68083)) (q (w 0x66c1338041088a 0x20e1d1831c8083 0xd52063c21304f1 0x7bc25184db101e) (w 0x11a43bf81510706 0x5160db843f08ce 0x54610987590939 0xe743b082730ded))) (q (q (w 0x84433585b503de 0x66e31486570426 0xe543fe83230225 0x15740d487030972) (w 0xc4c234419f859a 0x224146421d887a 0x191c07485af0612 0x18a43ad83b10972)) (q (w 0x67c2ec821d0cae 0x2241cc864c8113 0x86c335817b043a 0x82c13a86290cae) (w 0xa0a074c19b0bf6 0x89c11084a90e6a 0x19343b085b50112 0x195c314821d0732)))))) (q (q (q (q (q (w 0x66e14688268113 0x12ec30386ab061d 0x17ec045819b0612 0x193407483b10112) (w 0x1d6c1cc85b50c7a 0x18a432b821d0ec2 0x2260f7837704ce 0x17643e387bd0e35)) (q (w 0x195c04580870b5e 0x200c1d840e983e2 0x3a6303826701d2 0x12e412686210c8d) (w 0x4f426d85d90337 0x17ec3b2822108be 0xef425d860701d2 0x14e4188856b07de))) (q (q (w 0x7bc1bb827d0a66 0xa0c24781af04ce 0x184c04481b70372 0x66c26d40e9837e) (w 0x193437e84068337 0x66c1de80dd07ca 0x4f425d85d90c0e 0x17ec3b2845f083e)) (q (w 0x18a432b820b0422 0x6bc13381ef06ee 0x6dc0dc8283091e 0x1d4c0df86130112) (w 0x9b440e82a48337 0x18f41d882d50c0e 0xfd425d83cf0c8e 0x15641cc80630722)))) (q (q (q (w 0x9f407485330c9a 0x7bc31486570336 0xa0c24781af04ce 0x184c04481b70372) (w 0xe02074c753037e 0x191c1f085cb04da 0x193421e85430c0e 0xe943b084bb04e6)) (q (w 0x3a42da839d0746 0x6e40db8283091e 0x184c1bb8089035e 0x18a432b81bf03de) (w 0x52a044c75304ce 0x196a074c0c70d8e 0xd0a0cdc657089e 0x2e20cfc2f90982))) (q (q (w 0xaa205cc06702c6 0xb62131c68901b6 0xc6410f826d803a 0x1240d681ff0ea6) (w 0xa4c18282ed0f86 0x19c1b480b5060e 0x2e605c80b58336 0x19c05c80a30f15)) (q (w 0x190c13186048147 0x2e439387528173 0xb3c0ff84b1003a 0x21415c81ad02e2) (w 0x1e9c3898005064a 0xcf41a882a30fb6 0xb5403380b5033e 0x2d618380a30092))))) (q (q (q (q (w 0x28c05a82df060d 0x2d615186c48147 0x19c01482a1067e 0xcf205cc0a306da) (w 0x19c01480b9016a 0xc1a051c0a306da 0x19c05e8029076e 0xa408040b58146)) (q (w 0xcf415380a3017a 0xc1a05ac067016a 0x2e61db80b506da 0x1ea205ec3950359) (w 0xdb40518027072a 0x2f2051c0b9016a 0x2d405180b906da 0x1f0c3e583068147))) (q (q (w 0xa4c03380b106da 0x9c01840b58146 0x28c08f80bb0e32 0x9e03380b50686) (w 0x2ec38c80290f01 0x9c1988335023e 0xa4c07e80a300ce 0x19c3a440278336)) (q (w 0x9c1b683048063 0x2d438e8030816b 0x1f6a013c0270146 0x2cc03383f70766) (w 0xa82018c0a3004e 0x1e9c1a680b5867e 0x9c05980670062 0x2cc2d740278146)))) (q (q (q (w 0x1b9416440318146 0x9c18c87528173 0x2e605c81a8804f 0xae205ac0b50679) (w 0x2d415182a7053e 0xa4c3e1819f0172 0x2cc057802700ce 0x2bc3eb40b98146)) (q (w 0x74a05dc0670146 0xb7c0a0801d0686 0x2d415186c5060e 0x2bc0e582050012) (w 0x28c05980bb0172 0x137a004c19b00ce 0x7605180b3015e 0xb7c19e82a30571))) (q (q (w 0x242f180b305fe 0x9c05180af00ce 0x1f9c255401d803a 0x86c0c88556816b) (w 0x2d42dd865106c2 0xd441a183b10ca6 0x9cc16f8049069a 0x181400e8305060e)) (q (w 0x18442d985e3033e 0x2cc01880b90012 0x214062809f015e 0x28c03383250526) (w 0xb82004c19b004e 0xb6c19e401d876e 0x1c6400e8027854e 0x1d4a00ec00900ce)))))))) (q (q (q (q (q (q (q (w 0xdb4149830504e6 0xb82018c01d0336 0xc4153809f8f96 0x28c0588009076e) (w 0x27404f401d803a 0x7405080270012 0x1f5a004c0670146 0x19c04e800905be)) (q (w 0x1eca004c0a3003a 0x24183867f06da 0x181c02b866c8013 0x762ec864d0c8e) (w 0x2da013c14107a9 0x82018c19b0eb6 0x192431585e91022 0x15e0cd82ac8043))) (q (q (w 0x3f2033c19b07f5 0x66c1cd409f8336 0x4e0cd80128147 0x1d6a007c19b001d) (w 0x66c1eb40b18336 0x2de0cd8760816b 0x1f1a05cc19b07b9 0x66c1f240bb8336)) (q (w 0x4060cd86a081fb 0x9ca08fc19b06cd 0x66c2bc41718336 0x67e0cd877c8323) (w 0x1c7a0e9c19b04b9 0x66c05f421b8336 0x1b60cd806c817f 0x96210fc19b07a5)))) (q (q (q (w 0x66c11842598336 0x9760cd835a8463 0x54a0aac19b02a9 0x66c11141538336) (w 0x8f60cd823c8447 0x4aa0f0c19b03c1 0x66c0b6412b8336 0x63e0cd818e82db)) (q (w 0x6a20cdc08b071d 0x1f940b242638376 0x1d4a139c0c5037e 0xd5c06142758376) (w 0x41a13cc2e70182 0x67e0a78221033e 0x19a149c30903b5 0x113c315406786be))) (q (q (w 0xc24033429f8c4e 0xc540d14067877a 0x67c0b0821a8547 0x67e346810e82c3) (w 0xa7c1e083bf0905 0xaa61ba863c854b 0x1cda156c37f07e5 0xa9215bc3c30d92)) (q (w 0x127c1f786ef03ba 0x13fc15d868f0aca 0x1a5434e851b0a06 0x10ea152c0950ea2) (w 0xa7c23042cd853e 0xa6614f8298859f 0x18ea16dc29f0a11 0xa7c2a242f7853e))))) (q (q (q (q (w 0xc5614f84dc861f 0xca18bc29f0a8d 0xa7c3004033853e 0xc8e14f85a8863b) (w 0x17a192c29f0795 0xa7c02c405f853e 0x9c614f827080b3 0xa028c29f00a1)) (q (w 0xa7c0884003853e 0xaae14f82aa8223 0x9e219ac29f075d 0x3140bd4279853e) (w 0xa7e075834882f7 0xbd20a9c1bf02a5 0xd7426f42f5818a 0x19a19ec2df000a))) (q (q (w 0x1acc1dd8713019e 0xf4436a81af0ffa 0x8e4333882105b2 0x5c4197816d1012) (w 0x443d583030612 0xcf42d78731018a 0x12e43a984c105be 0x5260a4816480cf)) (q (w 0x19c00280450f51 0x208436a82d8808b 0xeec1de88090472 0x5c414a832f02da) (w 0x3fc18183090cfe 0x1143d481890972 0x1416f80670022 0xeea0b6c753035e)))) (q (q (q (w 0x4410f809f065e 0x4616f83030cfe 0x5b40d5870f0595 0x12e43d481890022) (w 0xb7c1838005008a 0x1426f401180ce 0x19ca002c2df0022 0x17f430a86090562)) (q (w 0x10340e040118cea 0x19e18a82f6808b 0x5b60fc8481038e 0x50a0c4c6c10ec5) (w 0x1c94122824f04a2 0x71408785010a52 0x71e179827a8383 0x16201bc0370285))) (q (q (w 0xfcc16080190782 0x15ac06180c107de 0x1d1c01a852309ca 0xd6043852103f2) (w 0xfcc00c80d904f1 0x30c08686bd07de 0x21c27284ed0ad6 0xf0423887448033)) (q (w 0xc5414c81cd01b2 0x1cc27984f50a2e 0xb0c00d805b0696 0x1660ee80c30182) (w 0xf0415f816d00bd 0xfbc1f980d9003e 0x13fc2b7810d0d7a 0x77402c84f709f2)))))) (q (q (q (q (q (w 0x148c29784a103f6 0x21c01a80190b1a 0xc542714035870e 0x1144147862e80b3) (w 0x5240cb405b8892 0x1c8c122405f831a 0x7141c440738d6a 0x1c9435f80c68183)) (q (w 0xc9c1c28066818f 0xfbc1f882e30072 0x15ac0878743057a 0x19e1e284ed0abe) (w 0x69c105815703ed 0x914126817f050a 0x714291852d0e4a 0x436115812c81b3))) (q (q (w 0x39619c80e50775 0xcc4013c3df004d 0x1d4c17c82f4825b 0x50e119839707fa) (w 0x4320a4c1bf05e9 0x6ec09182f50eea 0x1d4c0f581bf024e 0xfa40a1810d8466)) (q (w 0x97c3244127823a 0x50e25d84c10cea 0x23425c80670c91 0x36414886750122) (w 0x18240e280cf0066 0x6ec09185cd0286 0x17f432c85e90ea6 0x19cc08e85db018a)))) (q (q (q (w 0xcc40a4067824e 0x6a4020870682db 0x6ec17c8123008a 0x19c1d88067024e) (w 0x2052033c6650e12 0x18fc04a86490b5a 0x176c06285fd00ce 0xbe43044127823a)) (q (w 0x1ba42258194834f 0x152406885010d96 0x12bc091847d0b9a 0xdf41bd86730466) (w 0x19d4408837706f2 0x25432c84bb024e 0x3142fe80670c7e 0x1994324811d0bb6))) (q (q (w 0x19cc1198148824f 0x48c2e6850d06fa 0x19c31f81270ea6 0x4742ed80c50bfa) (w 0x49e25c80678c92 0x17a408e816d0bb5 0x17f430481c50cb2 0x49e0938675018a)) (q (w 0x9c41b182bb07e5 0x19a0a4c3cd062e 0x19c15081270982 0xce4055837080cf) (w 0x5c00282668157 0x6ec17f81da824f 0xacc05a875301ca 0x49c19c836f04ce))))) (q (q (q (q (w 0x17a42ed80330b9a 0x12e433a862d0cb2 0x17f41508609038a 0x1904260800b018a) (w 0xce1bb83e900ce 0x6ec02281650719 0x46431a844d0cde 0xcc0558017000a)) (q (w 0x190425c84c10016 0x19c06283e906ee 0x2ae002881e8067 0x148c184856b0559) (w 0x1040fc8469016b 0x6ec17a81a90416 0x18240e2808b0ea6 0x16dc31f84b90982))) (q (q (w 0xa8406285fd00ce 0x12a4005805e81cb 0xbd40d4804108ce 0x6ec26084b9018a) (w 0x2e07280ab0ea6 0x112c33784b90759 0x2ae00580670cca 0x16342b5829307e5)) (q (w 0x99c05584170942 0x199413a844b0cde 0x19c2db8673042a 0xcc00580c50bfa) (w 0x119c0e481a88017 0x6642a9822d0067 0x6fc3f288171022 0x2c32484550376)))) (q (q (q (w 0x17f403385b70116 0x44a055c673018a 0x1e041838719008e 0x176c13f81a681cb) (w 0x1b8419582af01ca 0x842b785650a0e 0x3142fe84c50dde 0x2c32480670b6e)) (q (w 0x18fc31a80ab0e12 0x160409c83348043 0xa340e28553061a 0x19d425d86090762) (w 0x2ac33787090042 0x22c00586490cb2 0x17f403385b70c7e 0x10442aa4021818a))) (q (q (w 0xb0400d816f066a 0x30c0cd814b0942 0x13e429285650b0e 0x79c22385570dc2) (w 0xa9200dc2150116 0xd4291880301b6 0x3942ed850d0032 0x8410a801b055e)) (q (w 0x2c32486590bd2 0x19c2db863f0116 0x1d2c31a80c50bfa 0x5cc13586f08033) (w 0x1c3c1398165075a 0x6ac0d48395056a 0x19c3a980c50376 0x6e31a80190016))))))) (q (q (q (q (q (q (w 0x154406c83b10759 0x9d43a981ab04e6 0xa7c075860901a6 0x15ac28381cf0bb6) (w 0x17341e283ef0ade 0x16dc06285fd0036 0x64005864900ce 0x10140194019853a)) (q (w 0x50c40b83db0332 0x11540dd81bf0fca 0xe1c3a986730c92 0x19c2db801906ee) (w 0xad400b400b8016 0x141b883730672 0x161c39c8116802f 0x6624c800b0a66))) (q (q (w 0x1c2c0b584110839 0xb6c2b984bb0c12 0x11fc15f82e70cea 0x127c250848107e6) (w 0x14e4188868f0ad6 0x115c32c85330a6e 0x6200dc00b0c2a 0x148c188856b0eba)) (q (w 0x6bc3cf870a8033 0x185422b866f0032 0x660c981f10016 0x6440884c10021) (w 0x12640f8801b022e 0x1c9c07b40118016 0x7140fe401981ba 0x8618587848037)))) (q (q (q (w 0x193a019c3210ddd 0xb34288400b8016 0x9dc01d403582b6 0x6e04a801a8077) (w 0x962033c0950cf1 0x95406340ab883e 0x60c0b380588187 0x14a42758533048a)) (q (w 0x67c280850309fe 0x1d1c048808d0d62 0x34e1be806680b3 0x105c3b186910935) (w 0x11fc2348465035e 0x1d8c1d0849a81cb 0x16642cb853b0d1e 0x95407284370992))) (q (q (w 0x13a413840e588fe 0x45e18e811081ef 0x83429684e309da 0x49e0d981b10076) (w 0xe1420082cf062d 0x35c06a81350122 0x1b5c28e81510e22 0xc92061c0c30d86)) (q (w 0x10e407b4135870a 0x15bc1f884cd05d2 0x1a400640f78b32 0xb643678797001b) (w 0x1340d9819e8273 0xcd4187831d09d2 0x167c1e08011070a 0xc0c184831b03b2))))) (q (q (q (q (w 0x1cc40368057068a 0x93c0e282130e8e 0x17a432c80c704a2 0xda008c0db0c5a) (w 0x149c35a824502b2 0x20408440378622 0xb8402b8043008e 0x10e0c7806d01fa)) (q (w 0x30431685b70022 0x4606d80c7049a 0x4dc20d82c50a6d 0xcd42718385005a) (w 0x7642ce804d063a 0xc1c184831b055e 0x18a402c80430606 0x113c2da86550bca))) (q (q (w 0x84c3a380c10022 0x944127824d038a 0x36c06382531042 0xf40e040119046) (w 0x67c28081b30a52 0xb606d81c50d62 0x14cc18e813709c5 0x167c01680370072)) (q (w 0x17a433283030636 0x93c10981c50cb2 0xb5406d80c704a2 0x1442998136805b) (w 0xc7402c852709c6 0xb5c32a85e5048a 0x44016844f086a 0x93c1288091011a)))) (q (q (q (w 0x34c06387470b5e 0x1e5c109882301b6 0x4e40e2826705f6 0x4625c82d91012) (w 0xb6188852700e5 0xbaa008c0110ea5 0x44333403786ee 0x71410980c28023)) (q (w 0x1e5c23f800d0d9e 0xb64404801104aa 0xe610c81248023 0x36c01ec4b91045) (w 0xddc18c86250d36 0xf9c06e82670e4e 0x5e405f80a30b5e 0xbec18c8727051e))) (q (q (w 0x44133880901ba 0x10e3a986670f2e 0x4aa023c67101c9 0x14ec3b181af02ea) (w 0xef410387290b32 0x99c18c80a7008e 0x443cb880904aa 0x8e43a98043098a)) (q (w 0x43a021c3b10023 0x3243d5404789da 0x85a028c3190ada 0x10c3334059837a) (w 0x156404280368087 0x84c29982d30066 0xf0c00686cf0562 0x1e5c41182d901b6)))))) (q (q (q (q (q (w 0x1b3a019c8090086 0xb641e1800d01d2 0xcc2d787971046 0x144404804304aa) (w 0x1d4c02184c504ce 0x3611c80110542 0xc7a008c22103a1 0x89c20140338726)) (q (w 0x10e23e8504806f 0x7f40b481330069 0xd60e2880301aa 0x76a036c3df0ea9) (w 0xd1c14540738376 0x8da040c47908ea 0xcbc0a781b50062 0x5c40c6800702be))) (q (q (w 0x6a40d5805f0626 0x6ec08585af03b6 0x99c0028629018a 0x208409180db1046) (w 0xea43bb4007819e 0x48c2da808704ce 0x76c05a80348063 0xc404380d7009e)) (q (w 0x48c2da800706ea 0x113c41082670b3a 0x1d4c0dd800b019e 0x4d41f84007818a) (w 0xb3c335882107e6 0x13408681230612 0x17942ce85b503b6 0x43c22782670caa)))) (q (q (q (w 0x24404384ed0ad6 0x1c14880d9011a 0x1d4c0dd800b0216 0x1e06286cf018a) (w 0x404091804509b1 0x21c2d785b50762 0x6ec0628085012a 0x11ac02081848063)) (q (w 0x74184804f88d2 0x99c01883b10542 0x6ec005810b089e 0x31436780070ea6) (w 0x7618d81da800f 0x3140dd800704ce 0x1e40482d90ea6 0x1c18c80c500e5))) (q (q (w 0x2a003c2670ea6 0x1c38940318d5e 0x93440e82d0800f 0x17c0ab86f1000a) (w 0xfe41f58263042a 0x20242da81bb071a 0x2c062844f0f2e 0x5140038119023a)) (q (w 0x2e1d88031037e 0xeb4022856d0849 0x1efc27840458376 0x114139872b0056) (w 0x46400581bb071a 0x99c0188007023a 0xfdc20f82068017 0xc618c80630446))))) (q (q (q (w 0x15a003c121000d 0x2c3674045883e 0xb2003c007018a 0xd92005c8030b86) (w 0x159437085590792 0x1aa43698240805b 0x14cc2c882a280e7 0x23629685270ad6)) (q (w 0xddc05b80df0aa5 0x11425940a38b5e 0x72022c0b700da 0x13c4089401d837a) (w 0x2ac0f6406d8e3a 0x1a7c01d40a78252 0x1eda055c6d507e2 0x7c01a40b5816e))) (q (q (w 0x2543bb875101ae 0x22c01040358036 0x16c31640218422 0x22e3e0811280b7) (w 0x1c4a05fc0070471 0x119a060c007001a 0x6ac1f585510082 0x1d4c0a281f10352)) (w 0x187 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,143617366974359995321851920390),(2,14698537099),(3,1581242),(4,14161666199),(5,68627683223074920698328636453655339058),(6,136352328269855),(7,98967590600843),(8,1121514516997644435),(9,98967590600851),(11,8080646800015688384618),(12,1139543211977146471),(13,93695994163116321102151711),(14,132505044172945),(16,284753715345052501919073230873),(19,1121513419297931378),(22,106695340947418739758481430),(24,76171514199761565316145346),(25,9298280541962410467443),(26,767609266796248768371352854559),(27,1121498574078943347),(28,123705258901528),(29,6368961373795884011951493940174897),(30,2072666),(31,20771459326486016481161409988389068826),(32,1941675),(33,1121514517064523893),(34,75264524520495183090098290),(35,235847324745742),(37,111611974123661),(39,16174940336),(40,1135043461714288847),(42,113809856536715),(43,116561924391106),(44,132506990534801),(45,1843395),(46,1121515068766748853),(47,837769597725786246),(49,9187564039927309738191),(50,118761685672083),(51,34759975017706603835482143),(52,12483747975),(53,8043748803866770071667),(54,65894131946879341313622151),(55,64987511238522682488291475),(57,309512516093767536779031101471),(58,118209782112370),(61,66497856869814173953056908),(62,117661636976779),(63,8338887703498350567538),(64,916177787546131378791088799762),(65,1121520014421336178),(68,16980582502),(69,102265722757270),(70,779977484994183502027458879547),(79,1013426478418354370),(81,338957297103581168809677108429736664334427),(82,7932973744041330139274),(83,2776770846807794694621878520554611222594650256),(84,100615985512595),(85,156547503083056991869502323984897394794525),(86,972895731307700371),(88,1121515618656944322),(90,9187577539179641741465),(91,1121515617918664857),(92,8302007725051442905245),(93,118211392823431),(94,119860660584614),(95,1523776),(96,16644522142),(97,139100704604215),(98,1581239),(112,87421711728779),(115,972895727683526770),(117,14429937823),(118,120407194779795),(120,1392689),(122,76473745654660274002067614),(123,4817131121846527992575238000453777203944292386),(124,8043492070650799120522),(125,121510330515570),(127,12550848651),(131,102816686727334),(136,117578587760863920896786449),(139,963203790937091817228520792074),(143,119311441748175),(147,1282437145255753758576651899352900768559669258),(149,9150670556177131651240),(150,1121514519010885746),(157,7158165463545855164550),(158,9187564044324550647967),(159,7158178974346951868550),(160,227),(162,16980517037),(163,309519770017737200168606097422),(164,8276094731445308154166524626264086),(165,1585333595798208599),(166,119860660453546),(169,76473745654659724246352066),(170,98967590600871),(173,1324114368224616454),(176,9187320822454533054599),(177,13893034119),(184,1085484072456282306),(187,12081004712),(188,1139547061341520077),(189,1139547611097399479),(190,128102769434758),(196,37781330209935160542363690),(200,121510196502728),(203,12483608714),(206,136905372598441),(208,2398346975798534291481),(209,940931153109909574209830920251),(227,34759015660898587941142554),(229,16174735529),(233,869298644482130088),(234,616559126411297644121320292496),(235,100617327632498),(237,1085481873298604208),(239,14020966716625669070901),(240,8302025743848804311234),(241,873801143523885190),(247,139104932995288),(256,102816619585687),(257,100617461899411),(258,16174653579),(260,14832754893),(269,98967590625448),(270,1139543210769096880),(273,616566985646772394158334738626),(274,14564253847),(279,136904768463029),(280,1121502422503915692),(282,4464634536726975143992),(284,1572928),(286,132503232209073),(288,94905288935630121780789279),(292,12550717595),(299,940939013525403961419945697309),(302,100617394978988),(303,1085473625618751579),(305,16174817450),(306,1558357077675171922),(307,206),(308,72846488431799449416114232),(310,136354475729030),(311,126035128862779262621941786),(320,29319845722916825407643674),(321,98967590600806),(323,118211460325511),(324,75263897389755017530163344),(327,132506252238926),(331,981898529428553863),(333,3394610782210705539094),(336,1794162),(340,1008923974476546137),(341,7869884441453394024628792597020689),(344,11806479223652350386231),(347,37782510941179012280967224),(348,963884683359748235),(355,103372345069028722682322966),(356,963884132194418859),(364,1835104),(368,119860459298954),(370,596749967690269139898234003485),(374,13893214406),(376,130306088231117),(380,1532018),(382,1117015863091470360),(384,12550717579),(392,3383607),(398,14351814606019314769930),(399,9298280541962477576307),(401,14351832620417824284678),(406,80273610948710),(411,117112149532786),(413,16174768301),(416,981901281160478835),(437,936862532618076299),(458,119860660584619),(463,12765709902292852490266),(467,8043744300270431330438),(472,2072690),(474,121510196109427),(483,1121516166265086066),(492,1135041810500321395),(493,138553096355955),(497,9187460451637516640371),(499,1245208),(502,132505044328562),(511,968374537346556018),(516,9298280537012527595635),(544,75264524556531677361733805),(620,100067370664070),(623,117661637361798),(625,14315123789751604543522),(627,3514653),(628,15089887040847405711394),(629,3449143),(630,3514655),(638,3186983),(639,3383583),(643,3547423),(647,1022601344229814078840305811543),(649,136901546647641),(659,3383611),(669,3547457),(678,3187027),(679,188570606698544),(684,3383643),(693,3514721),(694,138554640031945),(701,3383667),(702,3416435),(705,3579082731499056414794),(708,4464634536726975152184),(720,120410483581067),(727,1753174),(736,132505849684173),(760,48059413533649632317866039),(800,1008923974476578905),(819,2064508),(834,1117015863091576921),(836,1288079525166702614),(844,981886980193509403),(849,114363102503051),(856,1288079525166702606),(857,118209782210714),(865,4611978784842518511658),(866,117661167575174),(871,1490998),(877,3449175),(881,2547999),(882,11812577419),(884,3416445),(885,7932924192900087103622),(887,1585335794821455960),(888,132504104698040),(901,11437499272096421175334),(902,842274297670213779),(903,128106460790951),(905,1294366),(913,352295),(914,11585073225236054728730),(915,1085491220020134095),(923,1441220604597854264),(925,37781330205426611837419534),(926,1121520016703504534),(934,1121520017039089872),(937,240),(939,11437373169657520209951),(945,1441220604597854256),(946,1139547610493149365),(952,1121530462130856089),(956,1135039612819472587),(960,119860660584586),(964,34760011924705551143452694),(965,9799024774),(971,2031736),(978,16174653610),(980,12215206022),(981,132506252337354),(989,1085485171833651334),(990,102266796466310),(993,106662426919046),(994,1695939),(998,114363102314635),(1001,119311374540934),(1010,1135044011469701289),(1011,1049456374814425222),(1020,981902380403605638),(1023,873798943695364234),(1025,11437499272096421175318),(1026,98967590600810),(1028,1523770),(1030,13087359110),(1031,195),(1032,1135026959979126877),(1033,12765628834200420605963),(1036,7158160953350030549130),(1040,1277980),(1041,1785946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577737,get4 s2577737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x84c0e283110015 0x9f40d780c28017 0x1e5c109800b0a66 0xec40608809017e) (w 0x16bc1cb85b68017 0x7144018757010e 0x14c358803c810f 0x15ac29983f304fa)) (q (w 0x21c291831109da 0x167c40480070472 0x7bc1bb8267003a 0x2c044844f0762) (w 0x22a01ec1f10ea6 0x1c2c4018157010a 0xc240d781da80a7 0x15ac29983f304fa))) (q (q (w 0x1c4c02985230622 0x20240038239007a 0xec40f7837704ce 0xf60f887530016) (w 0x2014033813d0e25 0x12e40dc84650c92 0x16bc21e821d0626 0x8442db8397016e)) (q (w 0x18b41bb83b1007a 0x2024133844f03de 0x1c11c808905b2 0xf60058753028a) (w 0x208c2d780210b6d 0xddc03183910746 0x2024133844f0032 0x1d4c00382390112)))) (q (q (q (w 0x2e1d8803d0016 0x1e5c38982130be1 0x8e40058667001a 0x1c2a00cc809000e) (w 0x14cc18886c30e46 0x8e400586670e6e 0x8640481c5000e 0x16bc0428377002d)) (q (w 0x208c00d81fd0556 0x36c27f8311022e 0x1d8c0e3853301ae 0x19640e2825504ce) (w 0x13402340178bd2 0xec093852d01ae 0x11d428982aa8037 0x105427f857b022e))) (q (q (w 0x71c00b853301ae 0x19942cf801b0ec6 0x71412a86590bd2 0x10c2d740178416) (w 0x13ac2c880350992 0x14b4295852709da 0x7142138433047e 0x3dc1b1401b889e)) (q (w 0x15940a380810292 0x7c011857d0db6 0x140c27f85070002 0x1534088815b0a02) (w 0x627184e909fa 0x9540c081b10311 0x7140fa8000803f 0xc8c026873a8003))))) (q (q (q (q (w 0x442011c091063a 0x401181fd0dc6 0x167400d801f09c6 0x113c2f286550b6a) (w 0x82c0e28255002e 0x61078211041a 0xb940cb85a11045 0xc1416a87790e1e)) (q (w 0xf4405583090606 0x19642db81151042 0x8400087130422 0x643a981f1003a) (w 0x199c00382391012 0xb2200bc2670016 0x65c0d680a1040a 0x41200dc7530116))) (q (q (w 0x14b406584e700e2 0xa04392802506ee 0x7c408980cd0f7a 0x124196401b8036) (w 0x27404b87bb0f52 0x20841e8801b0142 0x5c22785b5022a 0x82c10880010e26)) (q (w 0x95400c801d0042 0xb6411c880904ce 0x1d4c0f880070cce 0xef40d140018016) (w 0x14cc2c883910e9a 0x90403985270b5e 0x1b4024805e802f 0x1c4c08d8303029a)))) (q (q (q (w 0x640188823002e 0x16c005866703e2 0x20240e280070472 0x1d4c00082670632) (w 0x660db84408003 0x11418982f108d1 0x7e00082a08037 0x39c3e680bb0f15)) (q (w 0x52c1bb83090b5e 0x208c40886ef056e 0xb641098001003e 0x14e42b5875300a2) (w 0x99c00687130562 0x8e4005866703e2 0x863cb8809000e 0x95c34281151041))) (q (q (w 0x113c00f88230dde 0x1564374856b0042 0x14cc29a85390a4e 0x1c4c02882d90562) (w 0x199c3a9800d0f2e 0x202400382390016 0x3c401f400d84ce 0x23406d824302fe)) (q (w 0x115400f88231022 0x2024005866704aa 0x1d4c00680070472 0x1cdc0f986888043) (w 0x23429a85010482 0x208c34c83c304de 0x954010844f003e 0x8e4404800b0cce)))))) (q (q (q (q (q (w 0x110200fc00d000e 0x861fb81b701f6 0x16dc04183a3100a 0x841414023833a) (w 0x113c2da80830746 0x5c0d081c30046 0xc40ce882301b6 0x7c16c805b0632)) (q (w 0x2c333825504ce 0x1d4c00382391012 0x1f3200bc001001a 0xe9c02f812d02e2) (w 0x3340e181130052 0x199c12a8243047e 0x1c11c88090016 0x5341ca817f0f8a))) (q (q (w 0x1d4c150826703e2 0xf9a00fc001001a 0x82c10881af0036 0x149c29987370ec6) (w 0x5c38987c5003e 0x199c13380010ea6 0x1c11c88090016 0x3b43e14001801a)) (q (w 0x2e3e280050ffe 0x2f2006c6e504b9 0x1b3a00bc197000a 0x17402b40018002) (w 0x15a00dc0330162 0x7e01980b1015a 0xf640be80790195 0x1dc410180990812)))) (q (q (q (w 0x552010c229016e 0x5c3d287e70eca 0x137c3fc87d30092 0x5e3a984b900d2) (w 0x5dc16e80110dd5 0xbb400c8303044a 0x5c0a9838b0626 0xdc00bc0690ea6)) (q (w 0x1d4c00380f50002 0x4ba011c80f0182 0x1b14182831b0042 0x1f0c2b68007003e) (w 0x30401183db000a 0x170400080690ea6 0x20343a9802307b6 0x8c1ed800500d2))) (q (q (w 0xa3c01840058002 0x30401183db000a 0x9b2002c75305f6 0x1354393402180d2) (w 0xdac095822508ca 0xc140bc82e10396 0x2c01083190f56 0x1f14000875300d2)) (q (w 0x2c1ed4021800a 0x14000802100d2 0xf6c00b81ee8043 0x840b180370016) (w 0x43a980050f8a 0x3c0db800c800b 0x1f0a006c7530396 0x3e3e287f900ea))))) (q (q (q (q (w 0x4a00bc337004d 0x5c0b88019033a 0xa841e3801503ae 0xa841e3800d0f16) (w 0x14060801582c6 0x4c200bc0010ea6 0x1acc1ff80e100aa 0x1fc02b40218166)) (q (w 0x44c16e83ed0012 0x34010807d09be 0x504028800b001e 0x1d4c1d8800700d2) (w 0x1400b80150f8a 0xc7a000c0010ea6 0xc64031822302f6 0x60008266800b))) (q (q (w 0x12ec00040078476 0x2e26080008013 0x2006c2610001 0x3bc000400f81e6) (w 0x5e0718000802b 0x2010c24b0001 0x61c000402385f2 0x9e0c58000804b)) (q (w 0x2018c2470001 0x92400040338e1a 0xde0e98000806b 0x201dc3010001) (w 0x804000403d820e 0x10e12f8000807f 0xa022c0ff0001 0x78c0004003800e)))) (q (q (q (w 0x11e19d8000800f 0x2024c0eb0001 0x584000404d827e 0x89c0ae803c8003) (w 0x14e14b81aa807b 0x5c202ac2b50f15 0xdc413480070666 0x11fc052804100d6)) (q (w 0x9a202bc7970cce 0x131c1f884370612 0x14d429c86e90ad6 0x15c0d481af04fa) (w 0x16bc1bb838705fa 0x8e410982350b12 0x199c021847f0786 0x1d4c02287971046))) (q (q (w 0x8c367800b0012 0x8c401b86f08087 0x8201bc1bb0fca 0x14c26c4017802e) (w 0x152029c0450fca 0x20842d7800d00f6 0xbbc06680d10652 0xb84025839f0756)) (q (w 0x86c3c0830305aa 0x1ea2006c8230786 0xc0a02ac5af050e 0x8c02a832904ca) (w 0x5a02ac3090786 0x5e143878b00ca 0xfc4184800d00a9 0x14cc29c85590ad6))))))) (q (q (q (q (q (q (w 0x14c0d781b904fa 0x8e4011801d008a 0x199c1e18047006e 0x124425a40579046) (w 0x86c006817108c6 0xb202dc1b90046 0x5c2d780950652 0x208402d84b308c6)) (q (w 0x156413d824d04b6 0x1142b785650a76 0x1b3c0118047003a 0x16e0d788230786) (w 0xad401a807b0f15 0x16bc04a878880bb 0x93412d882100ba 0x12c29d82ef04f6))) (q (q (w 0x158415782d505c2 0x69400687810606 0xf0c36780450436 0x152006c1af1046) (w 0x15613d85330ab2 0x8408481e50479 0x12c14d82ef019a 0xc0c04a832905c2)) (q (w 0x96c41080170b5e 0xc240068055049a 0x6bc0dc805b07e2 0xddc02b820b00a6) (w 0x1b3c011801d008a 0xf0c02380370472 0x28a006c8230cce 0xa242d740178162)))) (q (q (q (w 0x16c00b83130a1e 0x14c0d7827d0416 0x1bbc2b785650a76 0x199c11c83c3001a) (w 0xdc01187131046 0x1d4c023801d0086 0x99c16c800b0012 0x5e0b1826c801b)) (q (w 0x6a2021c267001a 0x1060de80590082 0x6615383130031 0xf4008801f100a) (w 0xc4c351404b8012 0x1e940aa82210036 0x6e004803d035a 0x12c029c78b000e))) (q (q (w 0x2d4320404b82c6 0x5c42c181550922 0xb5416e81ad0f4a 0x137c2b680270572) (w 0x1d4c0b1803d0ff2 0x18fc19480091022 0x2c00680430c92 0x3402187530096)) (q (w 0x14e0b180528097 0x4400f80190505 0x2401e844f00a6 0x10c423c40198ea6) (w 0x77c40983ab0006 0x15ec374808f0126 0x159c016853b0ab2 0xe194856f0aca))))) (q (q (q (q (w 0x8a415c80330275 0xddc1548309063e 0x179400186ef07e2 0x8e422785af0786) (w 0x6438988230cce 0x58c06281f10096 0x3402187530012 0x1a001c2d90016)) (q (w 0x99a000c0250002 0x44a001c0230006 0x1fe40158029006a 0x2c006c0450f02) (w 0x6613380030092 0x99a00fc0af0225 0x102200bc019002e 0x1f9c01081ff045e))) (q (q (w 0x1ffc000803f0076 0x58c05481130012 0x12400c80170046 0x206408940018006) (w 0x41334017804e 0xa60b187f88003 0x54133802b8092 0xc00c800b0002)) (q (w 0x7840c883028003 0xe199811f013e 0x2400080510ea5 0xdc3a9401984ce) (w 0xb600c80250012 0xb601682630ea5 0xc403b800300dd 0x32a001c21b000e)))) (q (q (q (w 0x4c030802103d2 0xdc41a7834100ca 0x4c04d878a8027 0xe02280010006) (w 0xc1da80f90e79 0xa1c05380b9005e 0xb41c883e30e9a 0x7402280470016)) (q (w 0x640008319033a 0x82417040038ea6 0x4e18c87270606 0xe416382110a9d) (w 0x16bc04a88230472 0x4a408187130746 0x6bc00986cf0746 0x114005802d009e))) (q (q (w 0x418c8019003a 0x8c13380030ea6 0x99c024800c8007 0x142001c0030016) (w 0x1fe2005c0010012 0x9c003821b0022 0xc01e8163004a 0x2e402681d4800f)) (q (w 0x3141c883e30036 0x1c020831902c6 0xc0118001000a 0x40028028800f) (w 0xae2002c0030046 0x2400380050ada 0x43a983190016 0x3c015400584ce)))))) (q (w 0x1de2003c267002a 0x1243dd83190fce 0x5c004875304ce 0x40018005003e) (w 0x203c0018005000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h71 h80 h87 h115 h117 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577737 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1381,(R u34 (R u18 Z2557 18) 34),Z4054⟩,⟨Z498,(R u80 Z1646 80),Z2968,Z498⟩,⟨Z670,(R (R Z2005 u111 111) u119 119),Z3462,Z670⟩,⟨Z1032,Z2233,Z3840,Z1032⟩⟩,⟨⟨(R u1 Z103 1),Z1424,Z2691,Z4084⟩,⟨Z545,(R u98 Z1735 98),(R (R Z3096 u59 59) u64 64),Z545⟩,⟨(R u80 Z813 80),Z2059,Z3575,(R u80 Z813 80)⟩,⟨(R u82 Z1120 82),Z2267,Z3918,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1470 u31 31) u61 61),Z2795,Z4122⟩,⟨(R Z588 u16 16),(R u34 Z1812 34),(R u127 (R u125 Z3166 125) 127),(R Z588 u16 16)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2115,Z3637,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1226,Z2331,Z3944,Z1226⟩⟩,⟨⟨(R u65 Z441 65),Z1532,Z2901,Z4150⟩,⟨Z646,(R Z1903 u117 117),Z3321,Z646⟩,⟨Z951,(R (R Z2193 u47 47) u59 59),Z3741,Z951⟩,⟨(R u82 Z1316 82),Z2370,Z3998,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),(R Z4060 u117 117)⟩,⟨Z519,(R u34 (R u1 Z1666 1) 34),Z2995,Z519⟩,⟨Z722,Z2011,Z3488,Z722⟩,⟨(R u87 Z1052 87),Z2250,Z3860,(R u87 Z1052 87)⟩⟩,⟨⟨(R u65 Z129 65),Z1430,(R u55 Z2703 55),(R Z4092 u115 115)⟩,⟨Z550,(R u98 Z1740 98),Z3117,Z550⟩,⟨(R u80 Z824 80),Z2076,Z3591,(R u80 Z824 80)⟩,⟨(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),Z2276,Z3924,(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R u125 Z1493 125),(R u63 (R u55 Z2808 55) 63),(R Z4128 u117 117)⟩,⟨(R u80 Z610 80),(R u98 Z1827 98),(R (R Z3199 u61 61) u64 64),(R u80 Z610 80)⟩,⟨(R u82 Z906 82),(R u34 Z2135 34),Z3654,(R u82 Z906 82)⟩,⟨Z1256,Z2341,Z3952,Z1256⟩⟩,⟨⟨(R u65 Z449 65),Z1541,(R (R Z2909 u119 119) u128 128),(R Z4155 u115 115)⟩,⟨Z653,(R u34 Z1917 34),Z3328,Z653⟩,⟨(R u18 Z972 18),Z2200,Z3760,(R u18 Z972 18)⟩,⟨(R u82 Z1325 82),Z2435,(R Z4007 u117 117),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1400,(R u55 Z2601 55),Z4070⟩,⟨Z529,(R u98 (R u65 Z1692 65) 98),Z3007,Z529⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2039,Z3505,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1083 18),Z2255,Z3873,(R u18 Z1083 18)⟩⟩,⟨⟨Z194,Z1438,(R u55 Z2712 55),Z4098⟩,⟨Z556,Z1769,(R Z3121 u123 123),Z556⟩,⟨(R u80 Z829 80),Z2093,Z3613,(R u80 Z829 80)⟩,⟨Z1196,(R (R Z2302 u47 47) u61 61),Z3930,Z1196⟩⟩,⟨⟨(R Z323 u23 23),Z1502,(R u63 (R u55 Z2820 55) 63),Z4139⟩,⟨Z622,(R u98 Z1839 98),(R u125 Z3208 125),Z622⟩,⟨(R u82 Z912 82),(R u98 Z2151 98),Z3718,(R u82 Z912 82)⟩,⟨Z1264,Z2345,Z3960,Z1264⟩⟩,⟨⟨Z459,Z1547,Z2922,(R Z4159 u117 117)⟩,⟨Z659,(R u98 Z1937 98),Z3385,Z659⟩,⟨(R u82 Z997 82),(R (R Z2219 u111 111) u123 123),Z3765,(R u82 Z997 82)⟩,⟨Z1341,(R (R (R Z2459 u16 16) u47 47) u64 64),Z4034,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1412,Z2656,Z4077⟩,⟨Z541,(R u34 (R Z1729 u2 2) 34),Z3071,Z541⟩,⟨(R u80 Z806 80),Z2045,Z3559,(R u80 Z806 80)⟩,⟨(R u82 Z1107 82),Z2261,Z3879,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1446,Z2762,Z4115⟩,⟨Z560,(R Z1796 u115 115),(R u127 (R u125 Z3153 125) 127),Z560⟩,⟨(R u18 (R u1 Z840 1) 18),Z2103,Z3618,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u87 Z1215 87),(R u125 Z2322 125),Z3937,(R u87 Z1215 87)⟩⟩,⟨⟨(R u1 Z411 1),Z1513,(R u55 Z2866 55),(R Z4143 u117 117)⟩,⟨Z633,Z1875,Z3220,Z633⟩,⟨Z926,(R u98 Z2158 98),Z3733,Z926⟩,⟨Z1286,Z2364,(R Z3975 u115 115),Z1286⟩⟩,⟨⟨Z489,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2938 u59 59) u61 61),Z4167⟩,⟨Z666,(R u98 Z1948 98),Z3437,Z666⟩,⟨(R u82 Z1009 82),Z2224,Z3823,(R u82 Z1009 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2499,Z4041,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z4055⟩,⟨Z504,(R u80 Z1649 80),Z2990,Z504⟩,⟨Z671,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3463,Z671⟩,⟨Z1043,Z2235,Z3848,Z1043⟩⟩,⟨⟨(R u1 Z104 1),Z1425,(R Z2696 u115 115),Z4086⟩,⟨Z546,(R u98 Z1736 98),Z3111,Z546⟩,⟨(R u80 Z815 80),Z2063,Z3578,(R u80 Z815 80)⟩,⟨(R u82 Z1121 82),Z2268,Z3919,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1471 u31 31) u61 61),(R Z2801 u117 117),Z4124⟩,⟨(R Z590 u16 16),(R u34 Z1815 34),(R u125 (R Z3175 u117 117) 125),(R Z590 u16 16)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2116,Z3639,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1235,Z2332,Z3945,Z1235⟩⟩,⟨⟨(R u65 Z443 65),Z1538,Z2904,Z4152⟩,⟨Z650,(R u34 Z1906 34),Z3323,Z650⟩,⟨(R u87 Z960 87),(R (R Z2195 u47 47) u59 59),Z3756,(R u87 Z960 87)⟩,⟨(R u82 Z1319 82),Z2374,Z4000,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1394,(R u98 (R u82 Z2586 82) 98),Z4062⟩,⟨Z522,(R u34 (R u1 Z1668 1) 34),Z3001,Z522⟩,⟨Z724,Z2026,Z3491,Z724⟩,⟨(R u87 Z1063 87),Z2252,Z3861,(R u87 Z1063 87)⟩⟩,⟨⟨(R u65 Z130 65),Z1432,(R u55 Z2704 55),(R Z4093 u117 117)⟩,⟨Z551,(R u98 Z1742 98),(R (R Z3118 u123 123) u128 128),Z551⟩,⟨(R u80 Z825 80),Z2083,Z3593,(R u80 Z825 80)⟩,⟨(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3925,(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1494 u95 95),(R u63 (R u55 Z2811 55) 63),Z4132⟩,⟨Z615,(R u98 Z1828 98),(R (R Z3200 u61 61) u64 64),Z615⟩,⟨(R u82 Z907 82),(R u34 Z2137 34),Z3670,(R u82 Z907 82)⟩,⟨Z1259,Z2342,(R Z3955 u115 115),Z1259⟩⟩,⟨⟨(R u65 Z450 65),Z1542,(R (R Z2910 u119 119) u128 128),(R Z4156 u115 115)⟩,⟨Z656,(R u34 Z1918 34),Z3333,Z656⟩,⟨(R u18 Z974 18),Z2205,Z3762,(R u18 Z974 18)⟩,⟨(R u82 Z1328 82),(R (R Z2456 u47 47) u64 64),(R Z4008 u117 117),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1401,(R u55 Z2606 55),(R Z4073 u115 115)⟩,⟨Z530,(R u98 (R u65 Z1694 65) 98),Z3010,Z530⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z2040,Z3521,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u18 Z1089 18),Z2257,Z3874,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z195 1),Z1439,(R u55 Z2713 55),(R Z4108 u115 115)⟩,⟨Z557,Z1777,(R (R Z3122 u123 123) u128 128),Z557⟩,⟨(R u18 (R u1 Z833 1) 18),Z2094,Z3614,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1199,(R u125 Z2308 125),Z3931,Z1199⟩⟩,⟨⟨Z363,Z1503,(R u63 (R u55 Z2823 55) 63),Z4140⟩,⟨Z628,(R u98 Z1841 98),(R u125 Z3210 125),Z628⟩,⟨(R u82 Z914 82),(R u98 Z2152 98),Z3719,(R u82 Z914 82)⟩,⟨Z1265,Z2356,Z3964,Z1265⟩⟩,⟨⟨(R Z484 u2 2),Z1551,(R (R Z2933 u59 59) u61 61),(R Z4160 u117 117)⟩,⟨Z660,(R u98 Z1938 98),Z3412,Z660⟩,⟨(R u82 Z998 82),(R (R Z2221 u111 111) u123 123),Z3799,(R u82 Z998 82)⟩,⟨Z1344,(R (R (R Z2460 u16 16) u47 47) u64 64),Z4035,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1413,Z2667,Z4078⟩,⟨Z542,(R u98 Z1730 98),(R (R Z3092 u59 59) u64 64),Z542⟩,⟨(R u80 Z807 80),Z2047,Z3560,(R u80 Z807 80)⟩,⟨(R u82 Z1109 82),Z2262,Z3881,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1447,Z2776,Z4117⟩,⟨Z562,(R u34 Z1800 34),(R u127 (R u125 Z3154 125) 127),Z562⟩,⟨(R u82 (R u65 Z859 65) 82),Z2106,Z3619,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u87 Z1217 87),(R Z2324 u111 111),Z3938,(R u87 Z1217 87)⟩⟩,⟨⟨(R u1 Z414 1),Z1516,(R u55 Z2869 55),(R Z4144 u117 117)⟩,⟨Z634,Z1880,(R Z3229 u128 128),Z634⟩,⟨(R Z940 u23 23),(R u98 Z2160 98),Z3735,(R Z940 u23 23)⟩,⟨(R u18 Z1290 18),Z2367,(R Z3976 u117 117),(R u18 Z1290 18)⟩⟩,⟨⟨Z491,(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2962 u123 123),Z491⟩,⟨Z667,Z1958,Z3439,Z667⟩,⟨(R u82 Z1011 82),Z2228,Z3833,(R u82 Z1011 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2511,(R Z4044 u115 115),(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z4056⟩,⟨Z512,(R (R Z1654 u95 95) u128 128),Z2992,Z512⟩,⟨(R Z694 u16 16),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3465,(R Z694 u16 16)⟩,⟨(R Z1046 u23 23),Z2240,Z3854,(R Z1046 u23 23)⟩⟩,⟨⟨(R u65 Z117 65),Z1427,(R Z2697 u115 115),Z4090⟩,⟨Z547,(R u98 Z1737 98),Z3112,Z547⟩,⟨(R u80 Z816 80),Z2064,Z3579,(R u80 Z816 80)⟩,⟨(R u87 Z1156 87),Z2269,Z3921,(R u87 Z1156 87)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1473 u31 31) u61 61),(R Z2802 u117 117),Z4126⟩,⟨(R u80 Z598 80),Z1824,Z3177,(R u80 Z598 80)⟩,⟨(R u82 Z901 82),Z2117,Z3641,(R u82 Z901 82)⟩,⟨Z1248,Z2333,Z3948,Z1248⟩⟩,⟨⟨(R u65 Z446 65),Z1539,(R (R Z2906 u119 119) u128 128),(R (R Z4153 u115 115) u117 117)⟩,⟨Z651,(R u34 Z1911 34),Z3325,Z651⟩,⟨(R Z967 u115 115),(R (R Z2196 u47 47) u59 59),Z3758,(R Z967 u115 115)⟩,⟨(R u82 Z1322 82),Z2375,(R Z4005 u115 115),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1395,(R u98 (R u82 Z2587 82) 98),Z4064⟩,⟨Z524,(R u34 (R u1 Z1669 1) 34),Z3003,Z524⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2028,Z3496,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R Z1074 u117 117),Z2253,Z3863,(R Z1074 u117 117)⟩⟩,⟨⟨Z160,Z1433,Z2706,(R Z4094 u117 117)⟩,⟨Z554,(R u98 (R Z1745 u66 66) 98),(R (R Z3119 u123 123) u128 128),Z554⟩,⟨(R u80 Z827 80),Z2086,Z3595,(R u80 Z827 80)⟩,⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3927,(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119)⟩⟩,⟨⟨Z302,Z1500,(R u63 (R u55 Z2814 55) 63),(R Z4135 u115 115)⟩,⟨Z618,(R u98 Z1836 98),(R (R Z3201 u61 61) u64 64),Z618⟩,⟨(R u82 Z909 82),(R u98 Z2145 98),Z3697,(R u82 Z909 82)⟩,⟨Z1260,Z2343,(R Z3956 u117 117),Z1260⟩⟩,⟨⟨(R u65 Z452 65),Z1545,(R Z2911 u128 128),(R Z4157 u115 115)⟩,⟨Z657,(R u98 Z1932 98),Z3337,Z657⟩,⟨(R u18 Z981 18),Z2211,Z3763,(R u18 Z981 18)⟩,⟨(R u82 Z1329 82),(R (R Z2457 u16 16) u47 47),Z4012,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1404,(R u55 Z2607 55),(R Z4074 u117 117)⟩,⟨Z531,(R u98 (R u65 Z1695 65) 98),Z3016,Z531⟩,⟨(R u80 Z804 80),Z2042,Z3525,(R u80 Z804 80)⟩,⟨(R u18 Z1094 18),Z2258,Z3875,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1441,(R u55 Z2716 55),(R Z4109 u117 117)⟩,⟨Z558,Z1790,(R Z3123 u128 128),Z558⟩,⟨(R u18 (R u1 Z836 1) 18),Z2096,Z3615,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u87 Z1210 87),Z2309,(R Z3934 u115 115),(R u87 Z1210 87)⟩⟩,⟨⟨(R u80 Z399 80),Z1504,Z2859,(R Z4141 u115 115)⟩,⟨Z630,Z1852,(R u125 Z3211 125),Z630⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2154 98),Z3722,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1273,Z2357,Z3966,Z1273⟩⟩,⟨⟨Z486,Z1606,(R (R Z2934 u59 59) u61 61),(R Z4161 u117 117)⟩,⟨Z663,(R u98 Z1942 98),Z3417,Z663⟩,⟨(R u82 Z1000 82),(R (R Z2222 u111 111) u123 123),Z3816,(R u82 Z1000 82)⟩,⟨Z1349,(R u80 Z2479 80),Z4039,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1421,Z2670,Z4080⟩,⟨Z543,(R u98 Z1731 98),(R (R Z3093 u59 59) u64 64),Z543⟩,⟨(R u80 Z809 80),Z2051,Z3572,(R u80 Z809 80)⟩,⟨(R u82 Z1113 82),Z2265,(R Z3912 u115 115),(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1452,Z2793,(R Z4118 u115 115)⟩,⟨Z564,(R u34 Z1810 34),(R u127 (R u125 Z3162 125) 127),Z564⟩,⟨(R u82 (R u65 Z862 65) 82),Z2112,Z3620,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u87 Z1218 87),Z2329,Z3939,(R u87 Z1218 87)⟩⟩,⟨⟨(R u1 Z417 1),Z1527,Z2897,Z4146⟩,⟨Z638,Z1882,Z3317,Z638⟩,⟨(R u87 Z948 87),Z2170,Z3737,(R u87 Z948 87)⟩,⟨(R u18 Z1297 18),Z2368,Z3992,(R u18 Z1297 18)⟩⟩,⟨⟨Z492,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2965,Z492⟩,⟨Z668,(R u55 Z1970 55),Z3456,Z668⟩,⟨(R u82 Z1012 82),Z2229,Z3835,(R u82 Z1012 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2537 u115 115) u117 117),(R Z4045 u117 117),(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),(R Z4059 u115 115)⟩,⟨Z518,(R u34 (R u1 Z1663 1) 34),Z2994,Z518⟩,⟨(R Z695 u16 16),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3467,(R Z695 u16 16)⟩,⟨(R u87 Z1051 87),Z2242,Z3858,(R u87 Z1051 87)⟩⟩,⟨⟨(R u65 Z128 65),Z1429,(R u55 Z2701 55),(R Z4091 u115 115)⟩,⟨Z548,(R u98 Z1739 98),Z3113,Z548⟩,⟨(R u80 Z820 80),Z2070,Z3589,(R u80 Z820 80)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2275,Z3923,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R u125 Z1491 125),(R Z2804 u117 117),(R Z4127 u115 115)⟩,⟨Z607,(R u98 Z1826 98),(R (R Z3198 u61 61) u64 64),Z607⟩,⟨(R u82 Z903 82),(R u34 Z2125 34),Z3651,(R u82 Z903 82)⟩,⟨Z1251,Z2339,Z3951,Z1251⟩⟩,⟨⟨(R u65 Z447 65),Z1540,(R (R Z2907 u119 119) u128 128),(R Z4154 u115 115)⟩,⟨Z652,(R u34 Z1916 34),Z3327,Z652⟩,⟨(R u18 Z971 18),Z2198,Z3759,(R u18 Z971 18)⟩,⟨(R u82 Z1323 82),Z2377,(R Z4006 u115 115),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1399,(R u55 Z2595 55),Z4067⟩,⟨Z525,(R u98 (R u65 Z1689 65) 98),Z3004,Z525⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2029,Z3498,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1077 18),Z2254,Z3866,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1436,Z2710,Z4096⟩,⟨Z555,Z1746,(R (R Z3120 u123 123) u128 128),Z555⟩,⟨(R u80 Z828 80),Z2091,Z3596,(R u80 Z828 80)⟩,⟨Z1182,(R (R Z2300 u47 47) u61 61),Z3929,Z1182⟩⟩,⟨⟨Z305,Z1501,(R u63 (R u55 Z2817 55) 63),(R Z4136 u117 117)⟩,⟨Z621,(R u98 Z1837 98),(R Z3202 u61 61),Z621⟩,⟨(R u82 Z910 82),(R u98 Z2148 98),Z3716,(R u82 Z910 82)⟩,⟨Z1262,Z2344,Z3959,Z1262⟩⟩,⟨⟨Z455,Z1546,Z2912,(R Z4158 u117 117)⟩,⟨Z658,(R u98 Z1936 98),Z3339,Z658⟩,⟨(R u18 Z986 18),(R (R Z2217 u111 111) u123 123),Z3764,(R u18 Z986 18)⟩,⟨(R u82 Z1332 82),(R (R (R Z2458 u16 16) u47 47) u64 64),Z4016,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1407,Z2647,Z4076⟩,⟨Z539,(R u34 Z1719 34),Z3017,Z539⟩,⟨(R u80 Z805 80),Z2043,Z3553,(R u80 Z805 80)⟩,⟨(R u82 Z1103 82),Z2259,Z3876,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1444,Z2753,Z4110⟩,⟨Z559,(R Z1795 u115 115),(R u127 (R u125 Z3151 125) 127),Z559⟩,⟨(R u18 (R u1 Z838 1) 18),Z2100,Z3616,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u87 Z1212 87),(R u125 Z2319 125),(R Z3935 u117 117),(R u87 Z1212 87)⟩⟩,⟨⟨(R u1 Z408 1),Z1510,(R u55 Z2865 55),(R Z4142 u115 115)⟩,⟨Z632,Z1872,(R u125 Z3212 125),Z632⟩,⟨Z917,(R u98 Z2157 98),Z3724,Z917⟩,⟨Z1277,Z2362,Z3970,Z1277⟩⟩,⟨⟨Z488,Z1617,(R (R Z2935 u59 59) u61 61),Z4166⟩,⟨Z664,(R u98 Z1943 98),Z3432,Z664⟩,⟨(R u82 Z1007 82),Z2223,Z3817,(R u82 Z1007 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2482 u111 111) u128 128),Z4040,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1423,Z2690,Z4082⟩,⟨Z544,(R u98 Z1732 98),(R (R Z3094 u59 59) u64 64),Z544⟩,⟨(R u80 Z810 80),Z2054,Z3574,(R u80 Z810 80)⟩,⟨(R u82 Z1115 82),Z2266,(R Z3913 u117 117),(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1469 u31 31) u61 61),Z2794,(R Z4119 u117 117)⟩,⟨Z565,(R u34 Z1811 34),(R u127 (R u125 Z3163 125) 127),Z565⟩,⟨(R u82 (R u65 Z864 65) 82),Z2114,Z3632,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1223,Z2330,Z3942,Z1223⟩⟩,⟨⟨(R u1 Z423 1),Z1528,Z2898,Z4148⟩,⟨Z645,Z1893,Z3318,Z645⟩,⟨(R u87 Z949 87),(R (R Z2191 u47 47) u59 59),Z3739,(R u87 Z949 87)⟩,⟨(R u18 Z1303 18),Z2369,Z3996,(R u18 Z1303 18)⟩⟩,⟨⟨Z497,(R u80 Z1644 80),Z2966,Z497⟩,⟨Z669,Z1985,Z3460,Z669⟩,⟨Z1023,Z2230,Z3837,Z1023⟩,⟨Z1375,(R u34 (R u18 Z2551 18) 34),Z4048,Z1375⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
