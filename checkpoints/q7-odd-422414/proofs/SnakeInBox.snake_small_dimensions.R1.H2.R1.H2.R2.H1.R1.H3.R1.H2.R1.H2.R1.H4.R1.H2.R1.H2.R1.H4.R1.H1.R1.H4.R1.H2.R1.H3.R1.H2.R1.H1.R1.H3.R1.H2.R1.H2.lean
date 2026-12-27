import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2049199 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119860592590926) (lf 155655) (lf 155655)) (lf 129205167022219) (lf 16443416787) (lf 3277077)) (node (lf 43432789794827) (lf 7852236853) (lf 68725987057749) (lf 3457359)) (node (lf 118209782210711) (lf 106115288670369) (lf 136905372803273) (lf 113259361976336)) (node (lf 10805829775) (lf 15906513101) (lf 138555110105330) (lf 835619))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 1360113478899384334) (lf 14564384979) (lf 3178789)) (node (lf 7600842271574581174410) (lf 35737953542169) (lf 9298167940976811344028) (lf 3375457)) (node (lf 50031738724379) (lf 1630279) (lf 68727060930667) (lf 13825064984)) (node (lf 53328528777233) (lf 44535523155985) (lf 8121131097) (lf 133052584837166))) (node (node (node (lf 1812062219) (lf 138553498501216) (lf 1812062219) (lf 1812062219)) (lf 62126769446929) (lf 136903762043093) (lf 3162419)) (node (lf 1812111379) (lf 102816351084699) (lf 1585320401323098144) (lf 3244397)) (node (lf 120409073868947) (lf 14564335817) (lf 62129722695729) (lf 117658213859356)) (node (lf 1008911880453079184) (lf 132506252353741) (lf 1711436585663037500) (lf 12482797626))) (node (node (node (lf 1207006482650996746) (lf 136355548954736) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 63225475784723) (lf 14832853195) (lf 3506497)) (node (lf 15944596496403) (lf 106115557187741) (lf 1982691) (lf 3449251)) (node (lf 6936696433977169445004) (lf 129207314800843) (lf 63228563054643) (lf 117658348077086)) (node (lf 3288670247) (lf 133605092925651) (lf 3260675) (lf 123158187999296)))) (node (node (node (node (lf 1138823) (lf 128656685744206) (lf 1138823) (lf 1138823)) (lf 1941675) (lf 14564368533) (lf 3244315)) (node (lf 96216999387275) (lf 3691307031) (lf 68725987057693) (lf 3162451)) (node (lf 48929945346069) (lf 106115221553312) (lf 1925227) (lf 9664512016)) (node (lf 18144022470673) (lf 8707854109071898132620) (lf 991347) (lf 16643981347))) (node (node (node (lf 13355901063) (lf 14630568026) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 14430134423) (lf 3309861)) (node (lf 44533509398541) (lf 136902151184567) (lf 1843407) (lf 3490145)) (node (lf 50029859659787) (lf 56630151012359) (lf 139104396091627) (lf 835608)) (node (lf 53330676293657) (lf 53331750412305) (lf 13872496542763149099064) (lf 105565330604086))) (node (node (node (lf 5033517067) (lf 16643981413) (lf 5033517067) (lf 5033517067)) (lf 16174686383) (lf 136904298930389) (lf 3211577)) (node (lf 5570224147) (lf 103366643761306) (lf 15101305049) (lf 3408241)) (node (lf 8043618172539944263818) (lf 15638012041) (lf 1657386792527724592) (lf 128653330300956)) (node (lf 811043) (lf 132506252353681) (lf 139104664527069) (lf 123157785346106))) (node (node (node (lf 10537246859) (lf 138555109113976) (lf 10537246859) (lf 10537246859)) (lf 133602945163411) (lf 14698569931) (lf 3195205)) (node (lf 10470203538) (lf 139100906021021) (lf 893029) (lf 3391869)) (node (lf 8117414155484147122316) (lf 1679437) (lf 133605898215603) (lf 10604036126)) (node (lf 1400875) (lf 133605361344659) (lf 3482023) (lf 131954281152576)))) (node (node (node (node (lf 1105927) (lf 138552290541646) (lf 1105927) (lf 1105927)) (lf 1548429) (lf 9003002018649834406036) (lf 3490077)) (node (lf 113811198713999) (lf 101167352135846) (lf 139103053766813) (lf 3424599)) (node (lf 84628054144109948558278664) (lf 811075) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 35736342749209) (lf 1504246261309030414) (lf 942183) (lf 105564793733166))) (node (node (node (lf 9740205152083120300038) (lf 136354072559706) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1450033) (lf 66526963769431) (lf 3244331)) (node (lf 6493974569610265067656) (lf 1531963) (lf 1794207) (lf 3342691)) (node (lf 102815008792731) (lf 117661570228358) (lf 16980484331) (lf 16643981336)) (node (lf 123705863954577) (lf 62128917192777) (lf 136904835801273) (lf 123157516910646))) (node (node (node (lf 10403045515) (lf 16241279078) (lf 10403045515) (lf 10403045515)) (lf 12953460881) (lf 1794139) (lf 3506491)) (node (lf 82814444134824463330082835) (lf 35738222026781) (lf 15101272225) (lf 3539313)) (node (lf 85835946946058649289785356) (lf 58829979639883) (lf 132506990739632) (lf 138548935098396)) (node (lf 56628003282983) (lf 8855446076609906933904) (lf 139104597409980) (lf 131953878499386))) (node (node (lf 13758603405) (lf 133053390676114) (lf 1810525) (lf 3342661)) (node (lf 17044108140551) (lf 16980091037) (lf 7047274535) (lf 3383707)) (node (lf 17044242358287) (lf 5436448781) (lf 1099011914909499570) (lf 136350046027806)) (node (lf 11745452171) (lf 5973385299) (lf 3178761) (lf 13825065027)))) (node (node (node (node (lf 4764917767) (lf 14362132566) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 5973401623) (lf 3440927)) (node (lf 113811198697607) (lf 1515577) (lf 139103053717661) (lf 3473755)) (node (lf 17044376608779) (lf 1679561) (lf 129758144315562) (lf 11677319192)) (node (lf 53330676293663) (lf 13893197967) (lf 843831) (lf 123156980039726))) (node (node (node (lf 13422952585) (lf 128657893703776) (lf 13422952585) (lf 13422952585)) (lf 62125695688721) (lf 53332287332377) (lf 3457327)) (node (lf 7674638256168252850312) (lf 1414163272302936090) (lf 1008926177661403294) (lf 3391851)) (node (lf 120409073885339) (lf 7047159881) (lf 16175177933) (lf 100066027552796)) (node (lf 123708011454621) (lf 132505178595533) (lf 136904768684216) (lf 133053121708086))) (node (node (node (lf 13624369291) (lf 133056611369066) (lf 13624369291) (lf 13624369291)) (lf 1080969475564880016) (lf 1558296054712647706) (lf 3350935)) (node (lf 14161207443) (lf 68723839311925) (lf 1013430876934635680) (lf 3252619)) (node (lf 85837127663781805736230924) (lf 99740291233316286277107722) (lf 1990771) (lf 102265185058846)) (node (lf 100617059360903) (lf 63228026216531) (lf 3162371) (lf 12885450816))) (node (node (lf 25840603766799) (lf 4094107701) (lf 53332555816989) (lf 3162443)) (node (lf 84023517546404981246148614) (lf 1441187618913452080) (lf 66528037642343) (lf 95667175669776)) (node (lf 1288047087694561294) (lf 14832738507) (lf 139104933028083) (lf 13825064995)) (node (lf 15771984011) (lf 5973385237) (lf 3293453) (lf 16107044931))))) (node (node (node (node (node (lf 286727) (lf 123159127523406) (lf 286727) (lf 286727)) (lf 1450155) (lf 14295916693) (lf 3277079)) (node (lf 25840603750407) (lf 1499191) (lf 53332555767837) (lf 3490127)) (node (lf 118209782145159) (lf 106115490054320) (lf 16644964585) (lf 117657408552976)) (node (lf 10671579287) (lf 15906611405) (lf 136355885498580) (lf 15704342563))) (node (node (node (lf 11208351879) (lf 138552827412566) (lf 11208351879) (lf 11208351879)) (lf 1360112928808026126) (lf 14564384967) (lf 3195173)) (node (lf 7600842271574581174406) (lf 35737953443865) (lf 9298167940976811278492) (lf 3408225)) (node (lf 32437673615379) (lf 47834058006599) (lf 68726792478797) (lf 14362001432)) (node (lf 53330676293661) (lf 53331750412361) (lf 8121131065) (lf 136351119769646))) (node (node (node (lf 5033287691) (lf 835685) (lf 5033287691) (lf 5033287691)) (lf 11216124826914795094032) (lf 123709622509769) (lf 3195187)) (node (lf 5570207763) (lf 846779546229620890) (lf 1585320401323032608) (lf 3309933)) (node (lf 120409073868939) (lf 15638077641) (lf 62129722499121) (lf 119857237147676)) (node (lf 319523) (lf 132505178579089) (lf 1711436585662906428) (lf 113262180548666))) (node (node (node (lf 1207006483456303114) (lf 138554572243056) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 92487031301390908245950482) (lf 14832853147) (lf 3522881)) (node (lf 29138736029715) (lf 139101174472891) (lf 16242262243) (lf 3187075)) (node (lf 8117288054694580748428) (lf 981897982156300426) (lf 134706483716307) (lf 119857371365406)) (node (lf 3825541159) (lf 133605361361107) (lf 3293443) (lf 12885729344)))) (node (node (node (node (lf 1204359) (lf 131955220676686) (lf 1204359) (lf 1204359)) (lf 1548465) (lf 16443482325) (lf 3277083)) (node (lf 113809185431691) (lf 101717107957927) (lf 139103322218715) (lf 3277139)) (node (lf 48932092846103) (lf 581699) (lf 59930564976683) (lf 128652524994576)) (node (lf 35736342749213) (lf 1695823) (lf 991335) (lf 16912449571))) (node (node (node (lf 13356032135) (lf 128657491050586) (lf 13356032135) (lf 13356032135)) (lf 96768768688270) (lf 14430036119) (lf 3326245)) (node (lf 82209907356971112272592904) (lf 12886417590) (lf 1843359) (lf 3514795)) (node (lf 50031738740763) (lf 98531217821732469624815622) (lf 132507057873101) (lf 15704342552)) (node (lf 53330676293649) (lf 62127843434513) (lf 136905641238745) (lf 113261912113206))) (node (node (node (lf 9597722763) (lf 16912449637) (lf 9597722763) (lf 9597722763)) (lf 106114751783057) (lf 136904298930377) (lf 3359035)) (node (lf 3422773267) (lf 102816283967642) (lf 15101305041) (lf 3457393)) (node (lf 8043618172539877081226) (lf 8560262142083443769480) (lf 1657386792259289136) (lf 131951865233436)) (node (lf 434211) (lf 8855446076609906966728) (lf 139104664527037) (lf 12483076154))) (node (node (lf 13758472331) (lf 133603213598867) (lf 14698569883) (lf 3227973)) (node (lf 14228299922) (lf 12953559197) (lf 958565) (lf 3416479)) (node (lf 8117414157133615890572) (lf 7315497035) (lf 134156727894226) (lf 128653464518686)) (node (lf 58827831894059) (lf 981902380739747986) (lf 3514795) (lf 133053792796736)))) (node (node (node (node (lf 1543626759) (lf 119861129461846) (lf 1543626759) (lf 1543626759)) (lf 1941693) (lf 1761367) (lf 3522845)) (node (lf 96217938911371) (lf 101167352135830) (lf 139103322218709) (lf 3211609)) (node (lf 84628054252200188107210772) (lf 630857) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 53328528793625) (lf 1504245711217672206) (lf 942167) (lf 113261375242286))) (node (node (node (lf 110510650499207) (lf 138553095848026) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622121) (lf 53332287348761) (lf 3309867)) (node (lf 7674566190327676371080) (lf 33539064422427) (lf 1761487) (lf 3211625)) (node (lf 102814874558611) (lf 1646665) (lf 15906726093) (lf 16912449560)) (node (lf 123708011454623) (lf 53331750363153) (lf 136905574121688) (lf 12214648886))) (node (node (node (lf 11476787339) (lf 16643981414) (lf 11476787339) (lf 11476787339)) (lf 16174817457) (lf 51133398278171) (lf 3522875)) (node (lf 12013707411) (lf 68723839311931) (lf 15101206689) (lf 3178869)) (node (lf 85837127537679366701088780) (lf 50033081278475) (lf 132506990543024) (lf 10603487262)) (node (lf 56628540203047) (lf 1728595) (lf 139104597278908) (lf 133053390143546))) (node (node (lf 1171471) (lf 3825639475) (lf 53332555817045) (lf 3162439)) (node (lf 30238650343447) (lf 1135012671898730652) (lf 6913024071) (lf 9663873040)) (node (lf 10551681742394114621454) (lf 7315628109) (lf 133605831098546) (lf 138549069316126)) (node (lf 15772016811) (lf 7852433491) (lf 3293449) (lf 14362001475)))) (node (node (node (node (lf 9597689991) (lf 128657222615126) (lf 9597689991) (lf 9597689991)) (lf 26941189349391) (lf 5839151127) (lf 3473695)) (node (lf 113811198828687) (lf 35737953558553) (lf 139103053652125) (lf 3490139)) (node (lf 32437673631771) (lf 1745097) (lf 1062978719843958954) (lf 12214255640)) (node (lf 35736342732825) (lf 936862535504150670) (lf 712759) (lf 11677777966))) (node (node (node (lf 1138699) (lf 131956428636256) (lf 1138699) (lf 1138699)) (lf 35737416572945) (lf 53332287234073) (lf 3506479)) (node (lf 7674638256168252833928) (lf 1414162721943142426) (lf 1843297) (lf 3457387)) (node (lf 102815008776339) (lf 14027399367) (lf 16980484301) (lf 102265050841116)) (node (lf 123708011454609) (lf 132505178595529) (lf 2072701) (lf 136351656640566))) (node (node (node (lf 13624500363) (lf 136355146301546) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 1558296054712582170) (lf 3375425)) (node (lf 12013756563) (lf 68723839311901) (lf 1859683) (lf 3277175)) (node (lf 121506840682651) (lf 129206509478091) (lf 7852679251) (lf 105563719991326)) (node (lf 12215238823) (lf 50033618214931) (lf 3187075) (lf 113262583201856))) (node (node (lf 43432789811215) (lf 3825639445) (lf 68725718605909) (lf 3342667)) (node (lf 100615985488019) (lf 1441187618913452064) (lf 62129454243913) (lf 100065222246416)) (node (lf 1288046537603203086) (lf 15906480331) (lf 136905641320661) (lf 14362001443)) (node (lf 102816082649227) (lf 7852433429) (lf 3457297) (lf 16241279043))))) (node (node (node (node (node (lf 155659) (lf 13825253454) (lf 155659) (lf 155659)) (lf 1548459) (lf 14832836821) (lf 3424537)) (node (lf 43432789794823) (lf 3825655859) (lf 68725987057741) (lf 3539279)) (node (lf 819742003734659206) (lf 106115490054304) (lf 16108036296) (lf 119856431841296)) (node (lf 1318945) (lf 14832738445) (lf 138554908754132) (lf 16107044899))) (node (node (node (lf 13355835527) (lf 123159932829786) (lf 13355835527) (lf 13355835527)) (lf 97318524510375) (lf 14564384919) (lf 3227941)) (node (lf 7600842271574514024582) (lf 66524816023577) (lf 1843419) (lf 3440993)) (node (lf 50029859659795) (lf 56630151028807) (lf 13429734148749317144652) (lf 14630469656)) (node (lf 35736342700049) (lf 44535523123217) (lf 8121032761) (lf 138550143057966))) (node (node (node (lf 2885902347) (lf 16107044965) (lf 2885902347) (lf 2885902347)) (lf 12953460911) (lf 136904298930391) (lf 3309875)) (node (lf 1812127763) (lf 103366643826858) (lf 1585320401054597152) (lf 3285391)) (node (lf 8043492070650799079562) (lf 14027399305) (lf 1657386792527921232) (lf 123155772080156)) (node (lf 352291) (lf 132506252353737) (lf 1711436585126035516) (lf 117660227125306))) (node (node (node (lf 86321394720907) (lf 136355683172466) (lf 86321394720907) (lf 86321394720907)) (lf 102816619585683) (lf 121510733439131) (lf 3547567)) (node (lf 46731190542357) (lf 12685107357) (lf 827491) (lf 3219847)) (node (lf 8117414157133615939732) (lf 1053962173263995018) (lf 134706483716275) (lf 123155906297886)) (node (lf 3825606697) (lf 133605361377491) (lf 3326211) (lf 12885737536)))) (node (node (node (node (lf 1204363) (lf 133054732320846) (lf 1204363) (lf 1204363)) (lf 1450125) (lf 14832803989) (lf 3375389)) (node (lf 96216999387271) (lf 101717107957911) (lf 139103053766869) (lf 3293523)) (node (lf 48932092846101) (lf 614467) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 53328528793629) (lf 1504246261309063238) (lf 991319) (lf 100067235512366))) (node (node (node (lf 7305658333200028598407) (lf 131956025983066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96768768655502) (lf 972895731106496662) (lf 3162407)) (node (lf 82209907429036952849072136) (lf 16644513974) (lf 1794263) (lf 3539297)) (node (lf 85231410240267290920763402) (lf 118210990497927) (lf 16175177963) (lf 16107044888)) (node (lf 106113677910173) (lf 62128917192781) (lf 136905641238713) (lf 117659958689846))) (node (node (node (lf 10403029131) (lf 15704342630) (lf 10403029131) (lf 10403029131)) (lf 132504104607919) (lf 1008925627905638600) (lf 3391803)) (node (lf 5570256915) (lf 1548349) (lf 15101304993) (lf 3482023)) (node (lf 1286173) (lf 1663051) (lf 132507057856721) (lf 133051376877596)) (node (lf 1315106070263562274) (lf 8265082710607389065360) (lf 139104664395965) (lf 12483084346))) (node (node (lf 10537279629) (lf 102266796662930) (lf 14698504347) (lf 3260741)) (node (lf 1237015) (lf 16980123837) (lf 7047274595) (lf 3506557)) (node (lf 1302559) (lf 6241787981) (lf 134156727894194) (lf 131951999451166)) (node (lf 10994736874783047434250) (lf 1089990970819895442) (lf 3547567) (lf 136352327729216)))) (node (node (node (node (lf 4764852231) (lf 123159664394326) (lf 4764852231) (lf 4764852231)) (lf 1941645) (lf 5973401683) (lf 3359007)) (node (lf 113811198697611) (lf 101167352037526) (lf 139103322218701) (lf 3359067)) (node (lf 84628054252200188107194376) (lf 696397) (lf 129758144512202) (lf 10469212184)) (node (lf 35736342749201) (lf 14027448523) (lf 942135) (lf 117659421818926))) (node (node (node (lf 9664798854) (lf 15033213024) (lf 9664798854) (lf 9664798854)) (lf 35737416622097) (lf 48934106505241) (lf 3359023)) (node (lf 7674638247921714299016) (lf 1414163272303001642) (lf 1761439) (lf 3342697)) (node (lf 102814874558603) (lf 4899528713) (lf 139104396091597) (lf 86871887822876)) (node (lf 106113677893777) (lf 62128917192721) (lf 136905574121656) (lf 128655075131446))) (node (node (node (lf 13624270987) (lf 16912449638) (lf 13624270987) (lf 13624270987)) (lf 16174686353) (lf 51133398212635) (lf 3277117)) (node (lf 10403111059) (lf 68723570860085) (lf 123709890961569) (lf 3309941)) (node (lf 85837127663781805736280084) (lf 99739700883462732043010058) (lf 132506722107568) (lf 95668115193886)) (node (lf 56628003266567) (lf 50033618231379) (lf 139104060407996) (lf 136351925076026))) (node (node (lf 17043571204107) (lf 4094074931) (lf 53332555817037) (lf 3211591)) (node (lf 47830836387863) (lf 1581121) (lf 6912794663) (lf 85771570872336)) (node (lf 1288047087694594070) (lf 7315496973) (lf 2007157) (lf 12482723875)) (node (lf 12550758539) (lf 5704933397) (lf 3178765) (lf 14630469699)))) (node (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 1360113478899417126) (lf 5839052823) (lf 3490079)) (node (lf 6420178585566483398790) (lf 66524816023607) (lf 9298167940976811344076) (lf 3539291)) (node (lf 50029859676187) (lf 1745101) (lf 129207784521898) (lf 12482723864)) (node (lf 53328528777241) (lf 1712209) (lf 13798705061769037660214) (lf 128654538260526))) (node (node (node (lf 1006739467) (lf 133055940280416) (lf 1006739467) (lf 1006739467)) (lf 62126769446953) (lf 66526963769369) (lf 3522863)) (node (lf 1204243) (lf 103916399648939) (lf 53332555800657) (lf 3539307)) (node (lf 102815008776331) (lf 15638012103) (lf 1135039063399416012) (lf 105563585773596)) (node (lf 1008894837821505680) (lf 132506252353743) (lf 68726792364093) (lf 138550679928886))) (node (node (node (lf 7453250302387237781643) (lf 138554169589866) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284441139) (lf 1558295504352788506) (lf 3408193)) (node (lf 14161240211) (lf 11658900734477227950108) (lf 106994141352965631956762658) (lf 3342711)) (node (lf 121508719730843) (lf 129207314784459) (lf 64329148424243) (lf 10603749406)) (node (lf 11678310534) (lf 63228026183699) (lf 3195139) (lf 117660629778496))) (node (node (lf 43433863553039) (lf 7852204085) (lf 68725718605901) (lf 3359055)) (node (lf 118209782145171) (lf 1441187618913386528) (lf 66528037642281) (lf 102264245534736)) (node (lf 10805829787) (lf 13758980237) (lf 139104664576213) (lf 14630469667)) (node (lf 129205167055019) (lf 14564368595) (lf 3522833) (lf 16643981379))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825261646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400973) (lf 16443449557) (lf 3522841)) (node (lf 43433863667727) (lf 3691405335) (lf 53332555702301) (lf 3211601)) (node (lf 963857191810515078) (lf 106115489988768) (lf 16644907208) (lf 123154966773776)) (node (lf 18144022470681) (lf 15906480269) (lf 138555110105300) (lf 16241279011))) (node (node (node (lf 11208417415) (lf 14630559834) (lf 11208417415) (lf 11208417415)) (lf 96218744414351) (lf 14430134471) (lf 3260709)) (node (lf 1187857) (lf 94300641405253634983526424) (lf 1843415) (lf 3473761)) (node (lf 32437673615371) (lf 56630687948871) (lf 13429788191944845590604) (lf 15033171992)) (node (lf 53328528744465) (lf 62128917192783) (lf 8120901689) (lf 102266795671606))) (node (node (node (lf 5033385995) (lf 16241279077) (lf 5033385995) (lf 5033385995)) (lf 11879702673) (lf 136903762043081) (lf 3326259)) (node (lf 3422740499) (lf 103366643826842) (lf 12986944727638820388896) (lf 3375473)) (node (lf 8043618172539944263826) (lf 15638143177) (lf 1657386792527921200) (lf 10469818396)) (node (lf 417827) (lf 132505178546321) (lf 14020088509751603462204) (lf 119859250413626))) (node (node (node (lf 9731940491) (lf 138554706460786) (lf 9731940491) (lf 9731940491)) (lf 133603213631667) (lf 121510733373595) (lf 3178821)) (node (lf 10182981059645284720658) (lf 16980091067) (lf 860261) (lf 3375485)) (node (lf 8117414157133615939724) (lf 1053962173398212746) (lf 134706483585203) (lf 10604027934)) (node (lf 7046897705) (lf 133605092909203) (lf 3350935) (lf 128655746220096)))) (node (node (node (node (lf 9799024774) (lf 136353267253326) (lf 9799024774) (lf 9799024774)) (lf 1941681) (lf 16443416725) (lf 3391773)) (node (lf 96217938927759) (lf 100617327796375) (lf 139103053766861) (lf 3342675)) (node (lf 48932092846089) (lf 680003) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 18144022437905) (lf 1504246261309063182) (lf 991287) (lf 102266258800686))) (node (node (node (lf 40133852274697) (lf 133055537627226) (lf 40133852274697) (lf 40133852274697)) (lf 96218677297294) (lf 1777753) (lf 3211559)) (node (lf 114909770817679) (lf 16644571321) (lf 1794255) (lf 3309923)) (node (lf 85232590957988797898440714) (lf 113263121064070) (lf 139104127639757) (lf 16241279000)) (node (lf 106113677910161) (lf 53331750395921) (lf 136905641107641) (lf 119858981978166))) (node (node (node (lf 13624254603) (lf 16107044966) (lf 13624254603) (lf 13624254603)) (lf 132503030849681) (lf 1117015867454554312) (lf 3473723)) (node (lf 5570453523) (lf 35738222026805) (lf 15101272273) (lf 3506545)) (node (lf 51131384569883) (lf 50033081294923) (lf 132506990739664) (lf 136349911810076)) (node (lf 1368103) (lf 8855446076609906966672) (lf 139104597410012) (lf 128655343566906))) (node (node (lf 112710479126669) (lf 133053122240658) (lf 990912328639266970) (lf 3293509)) (node (lf 17044108140563) (lf 139101174472861) (lf 7047274567) (lf 3539325)) (node (lf 18144022454287) (lf 7315529805) (lf 134156727763122) (lf 133051511095326)) (node (lf 12550791339) (lf 1744981) (lf 3383707) (lf 138551351017536)))) (node (node (node (node (lf 2617434119) (lf 14362124374) (lf 2617434119) (lf 2617434119)) (lf 1062952877965000844) (lf 5973401671) (lf 3408159)) (node (lf 96217938911367) (lf 100617260679318) (lf 139103322218653) (lf 3391835)) (node (lf 1269787) (lf 11953940565911115726914) (lf 129758144512170) (lf 10603446296)) (node (lf 53328528793617) (lf 14027448463) (lf 843863) (lf 119858445107246))) (node (node (node (lf 13422895238) (lf 15033221216) (lf 13422895238) (lf 13422895238)) (lf 62126769446959) (lf 66526426882073) (lf 3408175)) (node (lf 7674638256168252850316) (lf 1414163272303001626) (lf 1695903) (lf 3359083)) (node (lf 120407060603019) (lf 5973352521) (lf 16980517101) (lf 95667980976156)) (node (lf 123705863938193) (lf 101553901283135817486237712) (lf 136905573990584) (lf 131953610063926))) (node (node (node (lf 11476885643) (lf 131957099724906) (lf 11476885643) (lf 11476885643)) (lf 132504104607889) (lf 1558296054712647754) (lf 3326269)) (node (lf 12013723795) (lf 68723570860061) (lf 123709622460577) (lf 3342709)) (node (lf 85837127663781805736280076) (lf 99740291179273090748661770) (lf 1085497268139327664) (lf 100066161770526)) (node (lf 88859811120682653817520134) (lf 63228026200147) (lf 1139544861982818492) (lf 138550948364346))) (node (node (lf 43431850270727) (lf 7852171315) (lf 68725987057755) (lf 3342663)) (node (lf 47830836371475) (lf 35738222010417) (lf 1908841) (lf 86871082516496)) (node (lf 1288047087694594062) (lf 14027432139) (lf 112434528969722038816768052) (lf 12885426211)) (node (lf 15772115115) (lf 7852466261) (lf 3244301) (lf 835651)))) (node (node (node (node (lf 13355786375) (lf 133055269191766) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417102) (lf 12617969311018801217558) (lf 3522847)) (node (lf 7600770206283894702214) (lf 66524279136281) (lf 8265136760400524181660) (lf 3318163)) (node (lf 50029725442067) (lf 14228750536) (lf 1941613) (lf 12885426200)) (node (lf 35736342732817) (lf 53331750412365) (lf 2039929) (lf 131953073193006))) (node (node (node (lf 2885787659) (lf 136354475212896) (lf 2885787659) (lf 2885787659)) (lf 62125695639569) (lf 103972048106303450790821912) (lf 3244337)) (node (lf 1543675923) (lf 103916399648923) (lf 1585320401323098192) (lf 3178861)) (node (lf 120409073901723) (lf 13490512009) (lf 1974385) (lf 113260167282716)) (node (lf 1008911880453079196) (lf 132505178595473) (lf 1711436585663037532) (lf 105565599039546))) (node (node (node (lf 1155085) (lf 133057014022256) (lf 1155085) (lf 1155085)) (lf 32439150206995) (lf 14832853203) (lf 3473729)) (node (lf 14161436819) (lf 12953559227) (lf 1917155) (lf 3424633)) (node (lf 121508719763613) (lf 129206375243915) (lf 7718199347) (lf 113260301500446)) (node (lf 12215181446) (lf 102158438002440724053245970) (lf 3227907) (lf 119859653066816))) (node (node (lf 25840603750411) (lf 4094074901) (lf 68725718605853) (lf 3408207)) (node (lf 100615985488007) (lf 1441187618644951072) (lf 108807751456828358694338600) (lf 105562780467216)) (node (lf 10805829783) (lf 14832771277) (lf 139104933028053) (lf 15033172003)) (node (lf 129204361715851) (lf 14832804051) (lf 3424531) (lf 117661569302606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ae38382390f31 0x21b611c82410f21 0x21b437c82370dfd 0x21be1d3838c90db) (w 0x2082438c341063d 0x16643dd48738b2e 0x21de03c821e90eb 0x196c43cc6f10c29)) (q (w 0x1ca243ec17510f7 0x1bc432d487f887a 0x20ec21e872c9103 0x4ac0ba488390c2) (w 0x221e2c58728910b 0x222641b858b107d 0x20da331c5ed0cc5 0x1982445c85310fe))) (q (q (w 0x223630e82ff0bd6 0x1b7a447c117058d 0x1bc431a46df8dc2 0x21842c5884e9123) (w 0x22560cc84c49127 0x5e444bc8790d41 0x21d62c588749133 0x1eca44dc58b0ee1)) (q (w 0x21d643a88530b1e 0x1a8444ec6f10c95 0x213c1da8708913f 0x228e44086349143) (w 0xa4a452c43d0e45 0xddc43848a78532 0x22ae2c5884c9153 0x1caa456c389063d)))) (q (q (q (w 0x17b430f48af854a 0x19ac36c86c08c3f 0x1b1a293c3170a4e 0x10dc393466b9122) (w 0x1b0611b82fe886f 0x22c641684790e95 0x22ce31c86cd0c35 0x22d63e6858b0fa9)) (q (w 0x20fa45bc58d10c1 0x3b414948b98b1a 0x22f60e782969177 0x131245fc5970f99) (w 0x2062460c3b5034e 0x214a461c58b0b1a 0x5da439c8c310e6 0x231e0cc88c58256))) (q (q (w 0x23262c6859b0f75 0x2324410858f0f59 0x232e0f5821e9193 0x1c1a466c7550eb2) (w 0x3a467c199032a 0x162c41448d184d6 0x1884371864091a7 0xda320c1cd04c6)) (q (w 0xee418f48d5803a 0x146246bc33b065e 0x14b446cc22b00aa 0x5da46dc1f30492) (w 0xb3444748dd9166 0x196c30d82fb02ee 0x18d431c85ef0bd2 0x64c07981788c6b))))) (q (q (q (q (w 0x81410485d091bf 0x238e44e865a91c3 0xb4c472c2fb056a 0x14a42a748e78332) (w 0x17a431c822091d3 0x23b60bc861b11d7 0x1452477c5790add 0x21ec0bc48f18a52)) (q (w 0xb843eb48f385fa 0xba43df48f58fde 0x1a8a47ac8f505de 0x130c47bc6e90dd6) (w 0x23ee2f786e691f3 0x23f6398858d0e45 0x198447fc6ab0d51 0xbf4481c4c31203))) (q (q (w 0x1a063668680920b 0x1a0e31d86ab0d05 0x130a30ac8fb0c29 0x5ce0b98907912e) (w 0x242637486eb0cb9 0x1a84485c6f10d29 0x243e2f58650921b 0x185c488c6eb0c99)) (q (w 0x243e487869a9227 0x189a48ac90b0dcd 0x39c0e686010d8a 0xc5c2f3867081cf) (w 0x124c18f46018c56 0x83c1834917892a 0xbf248cc2ed0baa 0x17a431c491b9202)))) (q (q (q (w 0x23ae475865e8c73 0x51e0a4800d028d 0x1a420a4c25b056d 0x163443446918dc2) (w 0x17b431e491d9046 0x247e0f8822a8c7b 0xbb4490c245060d 0x123e247831e9247)) (q (w 0x1872374c6eb0dd1 0x24143b245eb8bd6 0x22e440a461d8eb6 0x241633383169173) (w 0x24963e2858d0fa9 0x249e3b0858d0ee1 0x24a63ab858f0ee1 0x179e0e685e70c55))) (q (q (w 0x3c315c051045d 0xb2416280db0516 0x15e42db492b83de 0xc0c10182c4925b) (w 0x15c162492f85be 0x164c3f54931858e 0x24d62cd87b09267 0x15b249bc24d0605)) (q (w 0x23ec33e49398af2 0x24ee2a5872c91f7 0x19f249ec8eb05f9 0x24fe350867d8de2) (w 0x250e26189418722 0x186a4a2c6eb0d2d 0x25261c889478d02 0x5e24a5c253060d)))))) (q (q (q (q (q (w 0xb443a8494d9292 0xb443a3494f85a6 0xb443e949518f9a 0x22340bc49538e9a) (w 0x7ec31582c8911b 0x255634083908c57 0x255e3a2811d1049 0x141a4acc1fb0455)) (q (w 0x256e2a985510686 0x25762cb8591103d 0x1f343b4811b0e8d 0xd041a3855492bf) (w 0x258e2f486ca92c3 0x138e02c851909c5 0x1d14420847f1049 0x814109851892cb))) (q (q (w 0x25a637886b692cf 0x25ae16b81eb0571 0xbea4b6c23505fd 0x74c414496f9212) (w 0x154c45049718f5e 0x25ce47182b69143 0x6a4391497585f6 0x25e637185d892ef)) (q (w 0x25ee0e680070c42 0xbf24bec2310aa5 0xb4c4bfc21f1146 0x17640034981846a) (w 0x1adc28845d98bb6 0x1bac31b45db8bde 0xa7439845ef8c9a 0x238c15c429d8536)))) (q (q (q (w 0x1ade1dd831e8c9b 0x17122f6c5ed0ca5 0x227437346538a3e 0x14724c2c2b71307) (w 0xf324c3c05700b2 0x26262a885530686 0x262e02980550a39 0x197a4c6c5290a2d)) (q (w 0x1c9a2f4c6cb0bd2 0x123424746cb8536 0x123e36686ba891b 0x263e102820b0455) (w 0x1ae24c8c1eb0a21 0x17b415a46b98dd6 0x19ae335821e9327 0x1a224cac40b0ba9))) (q (q (w 0x19e2344c6670dc6 0xd5433386798dc6 0xb8c2e94355862e 0x1e7c11a870c932f) (w 0x17124ccc219046e 0xa7c3f6499b8a42 0x26762908548853f 0x153a4cfc405063d)) (q (w 0x112c18f49a18a0e 0x25f628f897c8897 0xc7a28dc4e10a35 0x16142d949a387fe) (w 0x13dc2ba85b2934b 0x26a627b85b8934f 0xa5a4d5c5050b65 0x25e433349ad83ba))))) (q (q (q (q (w 0x161a333c317000e 0xab418249798b9a 0xf161e2831e935f 0xb2a4d8c267052d) (w 0xb7c16449b384ce 0x180630081cc936b 0x1d024dbc4070b9d 0x13024dcc8130242)) (q (w 0xc74251491b9236 0xed426244a18942 0x26ee35586ce8947 0xbf24dec40b0ad5) (w 0x92c115497392e6 0x3f4081800e937f 0x270e44b84c09383 0x3d40ba49c582ea))) (q (q (w 0x27261338572938f 0x5da4e5c6eb0c2d 0x65415b89cd9226 0xd4c33349cf85a6) (w 0x244c15c4353869e 0xbea4e8c11b138e 0x159c2c149d385b6 0x275e290850c93ab)) (q (w 0xcfe00f833f006d 0x22144e5c9cb0d2d 0x112a4ecc12b08b6 0xf041e2444b8892) (w 0xd4408e845a878b 0x1554107854e93b7 0x1aec366869893bb 0xd4428984570d77)))) (q (q (q (w 0x278629c831e93bf 0x13124f1c9610aa2 0x279e0bb89e5912e 0x5d24f4c07b0752) (w 0x6c01b49eb8236 0x116a00dc0bb016e 0x243426049ed88ee 0x1aa24f8c45913df)) (q (w 0x99c2b646a99376 0x27ce0c987189377 0x26aa4fac4410859 0x16643cd49f78a5a) (w 0x27ee4f2817493f3 0x27da4fcc9f90f19 0x15124fbc57b0882 0x8044d949fd874e))) (q (q (w 0x1e8c2c5879a93ff 0x280e21e84c09403 0x1e8a502c5970f29 0x1a8c26047a38b16) (w 0x2826197842c940f 0x28362598a0b9382 0x27de3cd89f71409 0x1e8a338c671062d)) (q (w 0x17124fbc79b13ee 0xb4c0d482fb1212 0x28461ce84c2941f 0x16fa509c54d0b65) (w 0x165c3cd4a1591ee 0x234610088d0942f 0x5d250cc39d0719 0x198c4e94a1b912e))))))) (q (q (q (q (q (q (w 0x6643c84a1d8d5a 0x287650e84c0943f 0x1e52510c2d7056d 0x1aa425f4a17942e) (w 0xb143c74a238a8a 0xac0148294944b 0x289e1d385488053 0xc7a514c4b31409)) (q (w 0x7724fbc9f70a66 0x28ae1488293004e 0x2812516c4a71409 0x130a517c797095a) (w 0xb4c5124a31921a 0xc1c3c84a25859a 0xa4a519c1850332 0x4ac3c74a3581b2))) (q (q (w 0x28e62bc85ce946f 0x28ee0f4834d0a31 0x28f62b785af0525 0x1e3c51fc12b0575) (w 0x10b451e825b11a2 0x12d43aa84b3065e 0x16643c684ad0f2e 0x10b2468c1e90f36)) (q (w 0x99c4d88a3d0056 0xa4c15487909483 0xaec15c825b05a6 0x2344520878f0256) (w 0x12b43cb84b50eaa 0x7a43cd85990f1a 0x27ce4f984c291a3 0x234432586f10d42)))) (q (q (q (w 0x1e6423b84b50eaa 0x192e2568797094e 0x192c468c1f91381 0x1e4c1d389f70a32) (w 0x1e7c25387990966 0x290e3cd85990f1a 0x283400782691479 0xc842164a0d9382)) (q (w 0x19fc25f886f085e 0x1a5c37886eb0d42 0x1e3c095845b0d2a 0xd7c4e08a0d1482) (w 0x1d5423b8a43069a 0xe9c2568797096a 0x129c3cc84b30f26 0x1e6c2cc878d0f3e))) (q (q (w 0x7a444f82b486bf 0x10bc28c878f097e 0xde4166825b04ce 0x17442b789ab08e2) (w 0xd7c3d285791472 0x1e6c4fb85990f1a 0x1e642598793074e 0x281418f879f094e)) (q (w 0x15d42e1435f8f36 0x1bc6095845a8d2f 0x15aa337c66f062d 0xd7c3d1489f8b0e) (w 0xf0c2a9435f8f36 0x28f61bc8966941b 0x29062bc8a390ba2 0x130a514ca290f35))))) (q (q (q (q (w 0x65c03d838f127e 0x1be41a68a438752 0x154c10182550a32 0x5cc1008a36948b) (w 0x65c03d80ed1382 0xf0c28c86f90c96 0x1e34522839d06ee 0x29043d284770b32)) (q (w 0x1e4c4fb831f06be 0x12d43aa879b1452 0x28b43cd8799140a 0x5ce3cd87a30f36) (w 0x28ba1afc689062d 0x13120b9c79b02e6 0x95c37c46899282 0x25060cc81970f22))) (q (q (w 0xd8a34dc6ab0d35 0x192c19785190012 0x16643c6828d13ea 0x27dc23b8a45073a) (w 0x1e644d58451063a 0x16dc25a8755094e 0x5cc2bd856f0882 0x192e3cd84b30f26)) (q (w 0x24076832f13e9 0xd8c3c881a313b2 0xbb439b878f069a 0x11c424c82e712ce) (w 0xc744fb8a390ba2 0x129c3cc84b308a2 0x5cc2bd84b50eaa 0x5cc32587a482e7)))) (q (q (q (w 0x1a520b9c79b140a 0x28ba325c2fb1102 0xd8a0b9c79b02e6 0x16e28b851500b6) (w 0x15f434ac4930b9d 0x11dc2e787a49103 0x5cc3d149f588e2 0x96c15a41738f36)) (q (w 0x28be48b85ce8f47 0x5da51bc9830b85 0x9c1484a4180f6 0x25240bb4a458526) (w 0x22f2523c07b1293 0x1641b148bd81da 0x292e15485b69493 0x7b24bcc40b12f1))) (q (q (w 0xc2c19541ed838a 0xd6618683588657 0x13fa1abc30d06ad 0x13ac2bb44ff89ce) (w 0x98e0e382628aef 0xf7a292c4e90a49 0x70c0eb43df861e 0x7260e484dc83af)) (q (w 0xd4a26ec1c70c81 0x178c0034353861a 0x17962f280068bc7 0x1a2eec5dd000d) (w 0x178400345df8bbe 0x3462ff80d0800f 0x7322f0c6210399 0x18940e645ff8c46)))))) (q (q (q (q (q (w 0x188e31381cc8c43 0xc5a0e6c6290399 0x19b418b46258cd2 0x189e36d859c862f) (w 0x183a2cec6dd0b39 0x1b84302460f8dd6 0x34637080d08c0b 0x18422fdc6cd0bf5)) (q (w 0x19942fe46118d56 0x181e33286068bfb 0x19ca309c6650c25 0x1b8c31646298dc6) (w 0x190637286428c5b 0x17fa2eec6e50bb9 0x1b9431245ff8dca 0x177e36c85de8c4b))) (q (q (w 0x1a310c6d90c41 0x1b1431140078d8a 0xc5e36283168c47 0x17e22f9c69f0be5) (w 0x1a7c34645f98d3e 0x178e34f85e28c87 0x191a332c69f0cdd 0x196432b46478cb2)) (q (w 0x179632c85e48caf 0x72627283110391 0x138a188c40113a9 0x61c4e844e380ae) (w 0x19a60cb89e88cb3 0x1552336c9450cfd 0x141e4d0820f0a0e 0x9b2337c1211441)))) (q (q (q (w 0x740ee4673851a 0x1a3609589c68cff 0x1cda34fc2d105f5 0xe0c2a946ab8242) (w 0x2c06c89ac8d8b 0xb1c02b81448d9b 0xb2c10282c68db3 0x144236ec0dd0db7)) (q (w 0x142c2e342b38566 0x251437482b908b6 0x272c0bb45c79222 0x1b8e0e782948dc3) (w 0x15ca372c3ff1379 0x5da375c56d0802 0x27461c989bd928e 0x11724eaca2d0f35))) (q (q (w 0x84c2e949e99396 0x171448a845a9443 0x28b616b847f0242 0x276a526c2eb060d) (w 0x37c1f54a4f88fe 0x27364e682b894a3 0x96c529c3d30add 0x26f64de838e94ab)) (q (w 0xeac4de4a5780f6 0x296e0c78a5980f6 0x297613480fb0525 0xe42453c25b114d) (w 0xd4a52fc0770652 0x198c17d4a6187ba 0x185630a85be94c7 0xd442df88fb0719))))) (q (q (q (q (w 0x272c22c48fb8a42 0x299e28f855294cb 0x29a63d085910f35 0x170c337855d08b1) (w 0x5d443d82fa94d7 0x29be28f851494db 0x1b0a538c023001d 0xc12361c5250cca)) (q (w 0xc1a539c3090416 0x151253ac25305be 0x28dc3374a778a42 0x28de23f855f0ab6) (w 0x15fc53cca210b9d 0x29f62bf85ce94f7 0x29fe14c85750b6d 0x29ae23f812114d5))) (q (q (w 0x2a0617f85e90a95 0x2a0e08e847f08b1 0x1d52366c0df0d99 0xde428a4a85896a) (w 0x68c48d4a8780b6 0xd7e1af83de9513 0x12fa545c4df0ad5 0x126c18f4a8d91fe)) (q (w 0x10144db4a8f8932 0x2a460d482fa936f 0xc1a549c5210b7d 0x1be439b82ef04ae) (w 0x6a40d3819d0f22 0xcec2a74a95830a 0xd0c2a84a97867a 0x190c3574a998aa6)))) (q (q (q (w 0x143406681c907be 0x242c4b489ed08ae 0x1552321c5bf0dce 0xf842b546af84ae) (w 0x6d41834a9b8afa 0x2a7e5198754953b 0x2a86295835d0a29 0xe441c6804306b1)) (q (w 0x1ad62f386b48087 0x170c551c8f70981 0xbec48084c0954b 0x2a9e53186ac9203) (w 0xd341c74aa985a6 0xb22556c0731557 0x241c0ba4aaf85c6 0xd041a388e89563))) (q (q (w 0x16c2b185d09567 0x1b7606f86dc8ac7 0xb7c55ac1f70591 0x185c4a28a82956f) (w 0x2aee13382909573 0x1b5a532ca6502e9 0x82428e4abd8bce 0x15d42da4abf8a2a)) (q (w 0x188431881ec9583 0x10c33c89049587 0x2b1e1548302958b 0xa5a564c2570aa5) (w 0x10bc2db4acb84e2 0x2b3e280831e959b 0x2b462238441063d 0x21c6202837f10e1)))))))) (q (q (q (q (q (q (q (w 0x1752569c5850b6d 0xbea56ac53112ce 0xb4c17e4ad785a6 0x14c417385d495b3) (w 0xb2406d826e95b7 0xd0c4d2426f858a 0xd3453749a58636 0x16fc4d3854494df)) (q (w 0x1a8c37486a712c6 0x2b7617885d4934f 0xf144744adf8a62 0x2b864b489d691d3) (w 0x246a1ebc3d714c1 0x2b7c39b4a6185a6 0x116a571c47108f2 0x10843ca4ae5921a))) (q (q (w 0xd1c0b9879b0b2e 0x111c210817295cf 0x28043cd85970f2a 0xcf42164ae994d2) (w 0x7dc3c74aeb82e6 0x2bac1e984590256 0x2bb625a875511a2 0x2702577c39d0aa5)) (q (w 0x4ac575878f13fe 0x115c22d83d3022e 0x251435189f293ff 0xe9c25a875513fe) (w 0x250450686f893e7 0x25061c784c300f6 0xa4c26182a9143d 0x2bac4a285690d46)))) (q (q (q (w 0x12d44688aed0eaa 0x27cc1a685150a32 0x95437c48d1874e 0x1be61ce83a90aa6) (w 0x251434086a31281 0x27ce22b89418d32 0x80c5768a331461 0x27cc1a6851912ce)) (q (w 0xc7c37c84b50eaa 0x14040b983d307c2 0x2a7a468c8d10f3e 0xe9c4d384c3096a) (w 0x14043cf820f0426 0x11dc468851f13ee 0x1e6c2cc878d0f4a 0x28145008a6915d2))) (q (q (w 0x25bc2e149f78f36 0x99c0fb82c492df 0xb34169878f13ff 0x1e4438c81a912de) (w 0x15d44fc82990552 0x11dc4fb85b30b72 0x1e945748a691402 0x28162568a1693ef)) (q (w 0x1e5a1f4c3e90ae5 0x1e644fb8a05940a 0x1e3c35589f093ef 0xf4c17381a90936) (w 0x1e4451c85d113ea 0xaa429781730e32 0x1e543c68ad1088e 0x16d43cd85970b32))))) (q (q (q (q (w 0x5ce2bc842f15ce 0x16cc2988ae311a1 0x1e342bc879902e6 0x1e6c2cb85990f2a) (w 0x280453489f7140a 0xe9c2908a2282e7 0x137c210856a8d57 0x28042d58a6911a3)) (q (w 0x2b8435049f5942e 0xe9c35584bf09da 0x1e440d48a6089db 0x10bc4f182530462) (w 0x29a421089c90f1e 0x1e7c2cc878d0882 0x280438c879b09da 0x13b61a8842f08ee))) (q (q (w 0x1e3c0d482d30c95 0x155a325c79108ae 0x137c27646ab84aa 0x1e9450b89f50f3a) (w 0x1cda276c79902e6 0x11c423c85d305e2 0x23462bc88d08e6f 0x13b450b8a691402)) (q (w 0x192c38c44ed82e6 0xa6415483d304ce 0x29a42db856b0ada 0x2a12325c4771402) (w 0x242c1c7845b02de 0x151426186c70cfa 0xd441d38521134e 0x25044f6416f88ee)))) (q (q (q (w 0x12d43c787550256 0x2a124a0c4771392 0x1be44a083d313e6 0x1e6c2cc878d08ee) (w 0x192c2bd831f0a72 0x1e6c26f85990f1a 0x29a40b7879f0a02 0x13dc3ce83511402)) (q (w 0x242c1f884568c97 0x13bc25f86e70c86 0x5bc47d89a70b7e 0x11dc1a883a70a42) (w 0x13cc50c416f8826 0x1a644ef85570d02 0x115c0f482090406 0x272413383d3144a))) (q (q (w 0x6a44b782d30f1e 0x1e3415487190f22 0x1e7c3cd859909be 0x16e42ba829902de) (w 0x280453485590b66 0x192c23b879d06a2 0x99c447416f8f4a 0x5be0b78a168c87)) (q (w 0x1514166851f0ba1 0x1a9c331896305f6 0x1e440d484c30d5a 0x27e414c82a90e32) (w 0x16cc27b85b7074e 0x192e5008a690af2 0x1a7454a82cd14c5 0x115c38c87910ba2)))))) (q (q (q (q (q (w 0xc7c1e982a90a6a 0x166454d856b0f1a 0x1e7c280879b09be 0x16cc3ce83510c96) (w 0x5bc2bc85b70532 0x1cdc50b8a0114d2 0x29a4276816f0af2 0x5be0b987991402)) (q (w 0x28120b9c5ab1515 0x3ac0b4416f82de 0x192e13382c689db 0x127a37cc3a714ed) (w 0x15e451c85d105d2 0x1cde29b85d08e33 0x123418f85351471 0x29442b6478d87c6))) (q (q (w 0x27540b7478f8ad6 0x1e4616f830282df 0x29aa3ccc2671455 0x15fc4d5479b85ae) (w 0x14c42e8479d8636 0x1e9612a85528f3f 0x29ec18f488f8a5a 0x123453e831e91f7)) (q (w 0x275635485489283 0x179a4efc31b093d 0x45c0bb49f3847a 0x27de13984dc93eb) (w 0xc0c27b82310a8d 0xaa418249f98b6a 0x199436a85769403 0x267e1bc899e8dab)))) (q (q (q (w 0x1b52502cabd0aed 0x15aa140c28107ee 0x28661f08a178af6 0xa062e282810b7d) (w 0x1ada50fc1dd1361 0x26dc18f46b78772 0x154a4dbc5291566 0x6b41834a2384a6)) (q (w 0x116c4e5817a944b 0xde44d14a338256 0x5bc51487929347 0x1e4e12d856c82df) (w 0x28a62a286a90989 0xfb2528c4310989 0x1aa42a54a6387fa 0x243e48782b894d3))) (q (q (w 0xa42535c0f502f1 0x3cc4ec4a7784b6 0x173c43885b294f7 0x2a1629785ce94fb) (w 0x153a370c6e1149d 0x14d629a85cf0b56 0xc0a527c20f0ba1 0x101c2c24a8b8462)) (q (w 0x128a54fc5b5152b 0x41a4eac3b513aa 0x48422c4ab381aa 0x2b8627b854a957b) (w 0x36601380d9001d 0xb22530c47714c1 0x30c0734ae383f6 0x79408683f904f6))))) (q (q (q (q (w 0xbec17e815508b2 0x1a8433186131216 0x1312073c2d10d5a 0x28721fcc391082e) (w 0xa943dd4a1d8912 0x2b9e2c887b28f77 0x240e23b890315b1 0x1712574c19d0e35)) (q (w 0x7a41154aeb85ae 0x2bc62cb87b295db 0x2402579c2010595 0x87a57ac43d054a) (w 0x49c2f248a39146 0x9f42e14af78246 0x178257cc2d905f6 0x193456c4afb8466))) (q (q (w 0x4a42f1464d85a6 0xa8417d4afd824a 0x8cc0e64aff859e 0x2c0e23c89f09603) (w 0x2c1620383fd0ad5 0x12fa583c24f0455 0x8aa572c12b15ca 0x33c26e4b098492)) (q (w 0x8b4101822e9617 0x131447b85c0961b 0x2c461a68392961f 0x2c4e260890d08ad) (w 0x147428b837b06c5 0x2c5e49f838e962b 0x9445264b198982 0x2ec1a4801a949b)))) (q (q (q (w 0x2c760d783089637 0x2c7e16480db0589 0x592590c20b0aa5 0x5da591c1630422) (w 0x68439a4b25823a 0x171412d8984964f 0x25ac4c1899a930b 0x73c110496b85ae)) (q (w 0x17c28f83889307 0x2ca6124895a80bf 0x19ae4ce81eb0cd5 0x3a595c3770799) (w 0x9b42b94b2d81ae 0x2cc61048550965f 0xbf2599c5ef0571 0x1ec20cfc2d1033e))) (q (q (w 0x17bc15a46cb8d96 0x2cde0ee8aca966b 0x7460ea81d112f5 0x7564ce86a9098d) (w 0x174c2e88383093d 0x2ce621785b2898f 0x18259dc2530f21 0x2b2a59ec5df0bee)) (q (w 0x88a59fcb370046 0xb344bf4b35966a 0x2d0e11a8ad89683 0x2d1607f80fb001d) (w 0x2cb253bc1cf14ed 0x2d1e14a829101fe 0xa4c14880ff03b9 0x2d2e29d85d49693))))))) (q (q (q (q (q (q (w 0x1a562bc86950f1d 0x2d362ee862f03ad 0x38608f80e102a9 0x153a08fc5791375) (w 0xdec28e4b4f8a02 0x10843c74b518a2e 0x2d562cb87e496a7 0x21c37b4b578fba)) (q (w 0x1e43804b5980fa 0x1ea25adcb590ebe 0x201a5aec7e50b32 0x20da5afc7ab0b32) (w 0xe425b0c7b10b32 0xeac2a54b63864e 0x1edc2cc884e96cb 0x28a61d38a2896cf))) (q (q (w 0xe9c58bcb170989 0x2dae16d874496d3 0x1f843ad81970dfd 0x165c2cc87ac96db) (w 0x20642cd87b296df 0x15ac1f28b6f96de 0x2d4e582856b16a6 0x1f0c3af811b0e7d)) (q (w 0x2dce24484c096e3 0x26ac5bac52d0a2d 0x15b406f826d03ee 0x2db25a9c56b16a6) (w 0x2dde0c280bb119e 0x1e3a5bcc597109d 0x29225bdc56b08d2 0x2dec1f282c90966)))) (q (q (q (w 0x145c1098b530636 0x9b40fb8b510a3a 0xf962b6856b01be 0x292642a85990f79) (w 0x2d4e3ab85990ed1 0x1f6a5bdc3a7071d 0x15142a383a7046e 0x2de65bc881c96fb)) (q (w 0x2dfe28b82130591 0x2e063ed80870eb5 0xb2a5c1c4330e2d 0x19b41c7413f827e) (w 0x29c25c3c45b170b 0x29c6115822900a2 0x7bc5c4c2c9163e 0x174420585829717))) (q (q (w 0x2e3e1248a70971b 0x2e462b686eb0b0d 0xc9e3f283270fb9 0xb9c2988b8d15b5) (w 0x9be173826e971b 0x2ca22c1c9950b05 0x19f455549958a6e 0x16062c185809653)) (q (w 0x160e1d483b51015 0x2e4e23b84790ea1 0x2e563a7843d0e29 0x2e5e418843d0e49) (w 0x2e663e484790e75 0xe325cdc67d071d 0xd441c74b9d86a2 0x25c049800e973f))))) (q (q (q (q (w 0x2e8e0ec82969743 0x20ca5d2c3a90989 0x2e9e5c987430912 0x194a5d4c5790ba1) (w 0x7f458a46538dd2 0x2eb60fe851c9757 0x2592529c57514a5 0x14843b54965974e)) (q (w 0x164c51c876e975f 0xf2a5d8c761124e 0xe061c083430a9a 0x2cb401080270459) (w 0x127a5d9c2950522 0x2a3c1bf8917091a 0x7cc5ba4bb58816 0x2ee613484e1176f))) (q (q (w 0x16dc5ddc3470a09 0x14142dc4bbd8b6a 0x2ef42c284070636 0x2efe5c18760880f) (w 0xf3e1e7831907a1 0x8a21e8c31d0799 0x130a5e0c209041e 0x2ea43b84bc3874e)) (q (w 0x2f162c8858b0ede 0xc0a5e3c56509c1 0x164c3b74bc985c6 0x82c28085569797) (w 0x1da42c58bc50ee2 0x15e453e4bcd8a6e 0x162c2c887710ede 0x14dc5e683430ed2)))) (q (q (q (w 0x2f361bf849e94fb 0x2ed62e88bb50ba9 0x30c142855f09b9 0x55415b81e504f6) (w 0x184c2f689f105f6 0x187435680e70cc6 0x1d4c23c81210986 0x1d6c3b281a30ece)) (q (w 0x39e2c887688187 0xf14061c0c30ec5 0x17345d8857d095a 0x9ee5da82cd073a) (w 0x173c517848d0185 0x1cd4073876f04f6 0xb9c17882ed0eb2 0x14dc1ce8bb5059a))) (q (q (w 0x9ee29b8b208187 0x2f143b440c38186 0x30e53e85370186 0x1c5a2e6c0730455) (w 0x39c3b7461d8352 0x2c861df81bc94fb 0xc7a5d8c35108b5 0xef45904bc5878e)) (q (w 0x10415c4b218aa6 0x7ac448889d043e 0x2f460f5850e979f 0x1c5a5e9c4770ec5) (w 0x17525eac735033a 0x23e42e14bd788e2 0x1e425ecc48911f3 0xbc42eb4bdb8552)))))) (q (q (q (q (q (w 0xaa41484bdd951e 0x2f8615485b897bf 0x20fa21bc431086d 0x10de21b87310866) (w 0x9c2452c8a51029 0x20825f1c56701be 0x2172452c437114a 0x10cc3ff4be586a2)) (q (w 0x2f8c1494be78e42 0x1cbc219883c97d3 0x914176830297d7 0x2fbe029822897db) (w 0xa5414880d704e1 0x2fb45ec877297e3 0x23625ecc575059a 0x2fbc11648d983fe))) (q (q (w 0xe3c51d876a97df 0x2d6c1d488cd043e 0x1d563aa86f70ebe 0x2292466c1ab1301) (w 0x1d924c0c42f0b72 0x233e46786f70356 0x131251dc3a713cd 0x233c5b64bf3874e)) (q (w 0x2db61dd8b4e919f 0x2e8a5fac1f31611 0xc3c1af4ba38206 0xd7e27586d4861f) (w 0x74236ac16d16ed 0x2405141d18386 0xb5c51b40a18142 0x28de0d48af48147)))) (q (q (q (w 0x25ba57ac8bf0f89 0xab41814b7785b6 0x2fe647f84c097ef 0x2fee40883a90e25) (w 0x2ff637a83a90e7d 0x28b25ffc2090451 0xddc1b14c0186a2 0x9c400581dc9807)) (q (w 0x301e0108294980b 0x29c2604c0af0379 0x3943004c0b80ae 0x1ad635a84fe81cb) (w 0x3a606c40f01d5 0x200a5a3cb4703b2 0x1c5a607c7070756 0xd4422e4c11834e))) (q (q (w 0x30561a885129827 0x51260bc0910379 0x7cc1144c1981aa 0x30761a480369837) (w 0xb1a5edc25317b5 0x15f45e64c1f81aa 0x7d40a24bcd8aa6 0x1b7616382c50dba)) (q (w 0x144a610c2671721 0x1b742b745138d76 0x14dc2ea46bb84ce 0x14dc2c087368dbb) (w 0x309610482c49847 0x20c2613c2450f21 0x1952614c74f08fe 0x1640a246558c46))))) (q (q (q (q (w 0x1792615cb1f0592 0xb941644c2d81e2 0x30c613382c4985f 0xa4a161c1330585) (w 0x30ce1338abb004e 0x174261ac9f30ce1 0x30c45c64c378b02 0xfaa5c6c2df03ee)) (q (w 0x119c6154c3988ca 0x301e0118c0688cf 0x30ee1a183410b71 0x263a61ec2670b09) (w 0x30fe16282cb00a2 0xa4a620c20b17dd 0x147c2a34c4381aa 0x311e1078c36988b))) (q (q (w 0x1bda624c20f0a2d 0x3f41494c4b8472 0x313e2128106989b 0x170a44dc89b0ed1) (w 0x2f82529c45914a6 0x40c14a4a9f953e 0x314e1338a7c98a3 0x2a562da8a950b71)) (q (w 0x5e262ac2ab0b6d 0x13bc5b2441d883a 0x4ac30d8a4712c6 0x315e03d83ab118a) (w 0x200262cc1ef163d 0x2c6262dc4ad0966 0x1ee258cc07d06a2 0x46c3a14ae795ce)))) (q (q (q (w 0x317e0bb88c518bb 0x2b02630c2530605 0xbb46304ac189ee 0x31962bc85b498c7) (w 0x1bf43e184791631 0x1f3c39d87c90f8e 0x200c1a888249633 0x31a627a839098cf)) (q (w 0x31ae42c85911099 0x276262ec12b18b9 0xb8c1624c6d86a2 0x31c617185d098df) (w 0x31ce2c9859710a1 0x31d62ca859910a1 0x2ea463182a915ce 0x2062573c53705da))) (q (q (w 0x16643944c778b32 0x31ee2cc882898f3 0x31f62c885950f65 0x31fe0d0819d0de5) (w 0x320641e8589107d 0x320e090812b0e69 0x321641785891061 0x1f12643c11d0e75)) (q (w 0x322638e875901ea 0x322e3da8b9f0f55 0x32360c781930e0d 0x323e10f88b31189) (w 0x3cc03c81d311d9 0x1c7437e87cd0eb2 0x87c341838e83a7 0x23b603c8c8e8d07))))))))) (q (q (q (q (q (q (q (q (w 0x2c62647c5890e99 0x68425d87c30752 0x23b20d0c73b0dfa 0x226258cc1eb032e) (w 0xe4a648cbc3010e 0x6bc1834c93810e 0x325e11b82fc992b 0xbea64cc1910e4d)) (q (w 0x7b264dc29b0322 0x327615a82b7008a 0x8c4112821d02dd 0x1b5a112c1cf03d2) (w 0x9dc13185770c8e 0x13042ba8acc8c8f 0x21b43f44c9f8b86 0x6443b4486d9332))) (q (q (w 0x92c18349998e52 0x328e14582289943 0x99c2b74ca5858a 0x32a60478b06994f) (w 0x2b22655c251060d 0x243c22d4cad8a52 0x85410780b6921f 0x32c603c8176995f)) (q (w 0x7ac4764cb38256 0x32d61528a9091db 0x144265bc2d90bcd 0x27cc36b4cb983d2) (w 0x1214240867093e7 0x9f44f985769977 0x1ba426185c10902 0x151436786c911fe)))) (q (q (q (w 0x1b3e2ba87928d93 0xec42a283390989 0x12041d383548763 0x30fa1aac477090a) (w 0xec41aa479383f6 0x258c47f899b133a 0x197432f86610dd2 0x3a1aac52105fa)) (q (w 0x64439143b18266 0x30fe4bb881493e7 0x8aa293c3730a4d 0x15042874cbd83fe) (w 0x32fe23b84c28a83 0xcaa660c5e51975 0x2dea661c5e50cee 0x1d02537c9fd14de))) (q (q (w 0x4ac3b04cc58912 0x21c0bb4cc79026 0x2fe2665c7611993 0x170c4b786ed0b4e) (w 0x168c2d089008b4f 0x31dc3d645a18b4e 0x169e09385d88b47 0xbf23d6c11b0e81)) (q (w 0x154a480c5c512fa 0x18c464e497d8d6e 0x9045b24bf98c42 0x15cc37583ea98ef) (w 0x333e118822a999b 0x33462e2850b08b5 0xd7a4dfc1e9137d 0x294a669c3f1066e))))) (q (q (q (q (w 0x2bb2529c6e9128a 0x2bb60bb82b900e6 0x5ea66ac61f0bda 0x63c3914cd79226) (w 0x32fe1da8cbe99b3 0x2fc00983370ccd 0x170c1b8803d07f6 0x5dc0ba84c10986)) (q (w 0x23fc373815702aa 0x194444e86110bd6 0xb5c08d8489056e 0xf61258a9c8027) (w 0x2fe09584771561 0x18463a081870e45 0x199e38181a70e45 0x2a7643c889d15d9))) (q (q (w 0x14dc2ea8a99151d 0x130c28f8bd699b7 0x19844b188ff0a92 0x15e44644bd78cbe) (w 0x8340b04cdd8ba6 0x33864e589da99bf 0x2a642464ce39482 0x339622f856e891b)) (q (w 0x174a673c4791579 0x28442a94ce98af2 0x33b625b87fe99d7 0x154c4b08383063d) (w 0x33c658d855699df 0x170a2d3c1230b4d 0x196c17c4cf388ee 0x33d62bf86b685f3)))) (q (q (q (w 0xd341b08b7b0ffd 0xc7437288fa99ef 0x37c13648fb8636 0x33ee294855299f3) (w 0x1d02677c40519dd 0xb341688ce9092e 0x33fe459821e99fb 0x340623b812b14a5)) (q (w 0x5d40bc808515ed 0x207c2c488209a07 0x4ac0a48d009a0b 0x1ba466882b89a03) (w 0x196c32e889d1216 0x197444e8d0099a3 0xdac6694d078cb6 0x130c2e185c515f2))) (q (q (w 0x1bbc37884590982 0x8c466a869d0d5a 0x11dc0958d0715b2 0xb4c3f984af1026) (w 0x21cc2cf87c51046 0xdae40a81990ab2 0x2ce2669c3510de1 0x27f4262857509ee)) (q (w 0x1ba44b188ff0b82 0xe9c32e865f0cc2 0x342612785529673 0xe741d4851f0e06) (w 0x2f0c26185c5103a 0x198447f865d0dd2 0x14641ce8aac9a17 0x14b40f985530456)))))) (q (q (q (q (q (w 0x196c33e8aad8492 0x13ec2778ac49a1b 0x14640398cf6958b 0x189a687c1f30456) (w 0x152c19c8ac5062e 0x131428f8d0f0462 0x343440e83a71672 0xa0c40b87f30a12)) (q (w 0x19f422885590b3e 0x23fc32f89630cb6 0x342c24084850cc2 0x2bdc0788722862f) (w 0x1fcc1d18cbb1a06 0x2bda313c77b102e 0x10ec65d8d0301e2 0x189c2628723158b))) (q (q (w 0x205c3f9824915da 0x196c44e88790ef6 0x1f14685866111fe 0x20742908b388c4f) (w 0xc5e18b881b0c4e 0x1f1441182d305f6 0x20540cc85a310e6 0x168a313c36b0ffe)) (q (w 0x14b42a94317862e 0x340e0f9851895db 0x15ec2a6831f06ba 0x344661d85b70b72) (w 0xb4c57c84dd17f1 0x10e33c804297f3 0x149436186bf064a 0xc9402186d28a4b)))) (q (q (q (w 0x170413e835f0aee 0x2fe424284810a4a 0x335433e86e90246 0x1ab435086a30bda) (w 0xe74688842f098a 0x205c3f9850915da 0x15642cf82830ef6 0x79422885a30432)) (q (w 0x189c14c853f1032 0x1ffc18b8ad90462 0x66441182d306d6 0x10e43987c5102a) (w 0x14962db857b13c1 0x14042928b0513c1 0x273a292c5530aaa 0x32ec2f38af704e6))) (q (q (w 0x1ec52f8391064a 0x3b45f4846e8cf3 0x187c66a8179022e 0x1c0c03d86790d0a) (w 0x15ec18f83770786 0x1314238842f0b6e 0x1dec40b87f30986 0x149461d839d03ca)) (q (w 0x8c4021881909be 0xdac3ff831715b2 0x20540cc882305a6 0x189c14c85a30f8a) (w 0x297c12146bf90e6 0x73431085e30c7e 0x2c142db424395f2 0xf0c18f86218af6))))) (q (q (q (q (w 0x48c12186790e06 0x335433e86e9024e 0x1afc35686a10d46 0x137c292839d1876) (w 0x1fcc29f88190086 0xa6410c877b102e 0xc5c56c81e50462 0xb4c439836b0ffe)) (q (w 0x1f1440a81991046 0x1a4c21f40438c4e 0x33541998ac50c4a 0x343c34285050c3e) (w 0x16e427b86c90a3e 0x13142428481085e 0x1dec40b87f30986 0x189c14c85590b3e))) (q (q (w 0x21cc18b8ad90462 0x1f140cc882305a6 0x2054021881d074e 0x1702121c36b0ffe) (w 0x147c4fe843f9582 0x19f44b186e91a1e 0x90c35086a70d46 0x1ffc18b8ad90462)) (q (w 0x66441182d306d6 0x10c40e87c5102a 0x90e313829910e6 0x16d42178575161d) (w 0x148436484f70b72 0x20741d382431036 0xa6418b8ad90086 0xdac3ff84b90c4e)))) (q (q (q (w 0x208c169877b102e 0x1564439859f0f8a 0x10e40a87610332 0x90e101820f0a31) (w 0x14845e783550a21 0xbf432d896903d6 0x28aa18bc2d3046e 0xefc2a9851f130a)) (q (w 0x8c411b8703103a 0xbec56c8b430532 0x204c23b812b1a0e 0x1f1441182d3095e) (w 0x20543b081990b46 0x191a1aac0430f2a 0x11642e183f3019e 0x24444a286e9056e))) (q (q (w 0x11dc09588c50c2e 0x155429c8ace86d7 0xf0c5e245258aa6 0x188431fc5250c4f) (w 0x22f4111462189be 0x96c43c889102f2 0xb4c17d88e70cb6 0x13d458846798332)) (q (w 0x5c57b859d0486 0x19f440d81770442 0x196c0f588791122 0x8c417e897f11e6) (w 0x1ffc043877b0fe6 0x664021879506aa 0x21cc2cf85590ec2 0xa0c40a882305a6))))))) (q (q (q (q (q (q (w 0x14622cec7c50b46 0x14b432d81e91652 0xb4c14c82fb0cf2 0x6642d187c51046) (w 0xa52349c087102a 0x3b444886bf9306 0x1b2617e88f30cb6 0x49c09180f10bc5)) (q (w 0x2bfc0bb8179039a 0x1c8c35686630c3e 0x15ec2db842f098a 0x8cc38183c3063e) (w 0x1a4c61d86c9046a 0x205c3f98aed073a 0xd543ff80870ef6 0x1d840cc80430f2a))) (q (q (w 0x205441182d310e6 0x1a4e2ce87c50b46 0x19e438182990c41 0x1a4c40d81eb119a) (w 0x1e541aa87ff010e 0x208c43987610086 0x16743e285a3102a 0x147c67b85188b3b)) (q (w 0x2ce40f4881b0cfa 0xbf44bf866b0cb6 0x167440e8237074e 0x1ffc043836b1026) (w 0x664021879506aa 0xb4c40a82830ec2 0x21cc2cf87c51046 0x33aa021c5590b46)))) (q (q (q (w 0x283c47f83558a3e 0xbec39182490cc2 0x208c16988150532 0x92448f436b8f8a) (w 0x29745a3859d8126 0x12c4409847706d6 0x208c40a85a30086 0x18860f582b486d7)) (q (w 0xfdc1af82770d86 0x1ba42e285c306de 0x196c32e8337113a 0xb4c17e890314c2) (w 0xd542e2427788ee 0x197433086e911fe 0x170c57c8a0486ab 0xc7c35183ef0dd2))) (q (q (w 0xe741e183c70986 0x1bbc12d89928cf3 0x206c2e28a2b03d6 0xa642a98aed0a3e) (w 0x1c0c1aa82fb0cf2 0x9dc11882350466 0x204c23b836b0f2a 0x1dec40b87f30962)) (q (w 0x1f1441182d3102a 0x10c2ac88730b3e 0x27da1aac53f0b46 0x32e15c82b50196) (w 0xd5640a897706a9 0x247a1b5cd0b19d9 0x8c452e8b471742 0xdac17d8ad90532))))) (q (q (q (q (w 0x204c23b87c505a6 0x20542d180430962 0xe9c676436b9046 0xdac3ca82371206) (w 0x20543e284b11026 0xd5440e80431046 0x2062021c81512ee 0x10c1aac81f0b22)) (q (w 0xc941d1838c8087 0xdae33d867106b2 0x2a6428c809b1655 0x14b4654822b0aa6) (w 0x3b4442409b83e6 0x10e02187dc8cf3 0x2eca349c8c31041 0x2a645da46c997de))) (q (q (w 0x130c2388a788da7 0xb4417d866111fe 0x16b41ce8bdd0e82 0x14dc2a885531532) (w 0x22f63e282990492 0x204c2708aa11281 0x2ac42178479125a 0x46c14980ed13f6)) (q (w 0xbc400787411772 0xe745d98bb503b2 0x92467d88d91532 0x22f42d187c50a52) (w 0x239e124881c919b 0x9a44b0878d07d5 0x15b4496856b160a 0x137c4ae878d8af2)))) (q (q (q (w 0x239e47385a31032 0x233640e88bd119a 0x1d8447382490135 0x207434988bd119a) (w 0x26e02187dd102a 0xde446c839906c5 0x28e4105898f08c2 0x14c40f985191752)) (q (w 0x7cc28b84e10d27 0x2eec63248bd8a62 0x14fc4ae88cd925a 0x7cc11548e79032) (w 0x260e5d4895c92c3 0x328a4c2c20f0416 0x25742bc893911c2 0x206426f85a3130a))) (q (q (w 0x26c43988bd11ce 0x33ea04dc0430f2a 0x23fc261839d0416 0xb3423882fd0cc2) (w 0x25742948ba91472 0xa6455348bd9032 0x1d0423c85b70986 0xbc416688130afe)) (q (w 0x2ed44db8941063e 0x2a64381839d0786 0x22f4118823519f6 0x1e8c49c48bd8a52) (w 0xbf432d895d113a 0x239e2bc87368f47 0x1e8c4c2c2cd12ba 0x23924dbc7c503d6)))))) (q (q (q (q (q (w 0x24e43c6825b0532 0x7ac4ae85a30f8a 0x26144db82310f8a 0x206445e881b09be) (w 0x1e7424f478d902a 0x13043ff842f06c2 0x28e41bc84711786 0x207c178853112ce)) (q (w 0x23fc40e88190b22 0x205416682fd0cc2 0x21cc3c6881d046e 0xd86021809b0fba) (w 0xd8440c85311305 0x1e8a1b0c04310e6 0xb343cec81909be 0x1f1440d81eb046e))) (q (q (w 0x33a4248878e8f47 0x1d044ae857911f6 0x206426f879d05a2 0x206c0f5881d046e) (w 0x1e3440e83610f46 0x1f743e2809b10e6 0x1f7440a89770086 0x12ac2528cc68137)) (q (w 0x1f146868ad886c3 0x33543428aac8f1b 0x208c169878d0462 0x1ffc3e283610fba) (w 0x26c25587610952 0x1c0c1238a9c8f1b 0xb4c56c8c570cb6 0x2aac28c479d8f8a)))) (q (q (q (w 0x8ac28f854300e6 0x2ef42ba81f30b82 0x1bbc32d82fb0532 0x8c466a8a9d0d0a) (w 0x150e40e87c505a6 0x20742a1879d1031 0x1ffc3b088130f1a 0x12a425584a506c2)) (q (w 0x1f743e288230136 0x21c462454390e6 0x1c0c1e48aec8f1b 0x196c56c8b430462) (w 0x1ffc04388c510f2 0x129425487611026 0x1f14411809b0956 0x1e762a187950fba))) (q (q (w 0x12ac1b08ccb0ffd 0x196c43c87c50952 0x207404d823715b2 0x208c2a187950f3a) (w 0x294a2a1c7c50fba 0x148440e479d88fe 0x31c32385c10492 0x1ba423d8885056e)) (q (w 0x334443c889d153a 0xb4c141865b0cba 0x1f1409585a30b3e 0xadc1398b0a8f47) (w 0x23140f885cc917b 0x194413485eb001e 0x11741e988bd0ae6 0x3354364869d03b2))))) (q (q (q (q (w 0x8c414c81e509be 0x15643d18ad905f6 0xb4c2d18283102e 0x17361aa881b0f8a) (w 0x1e540f580871399 0x204c3ff83510b9a 0x129425483610ec2 0x208c169809b0956)) (q (w 0x206c43987dd0f8a 0x137c34a45438a86 0x1a561a889908b9b 0x22042e6850111d1) (w 0x1e8e1aa8579145e 0x1732349c69306a9 0x150c3498355094a 0x150a1aac8730136))) (q (q (w 0x1e3a1aac3550a62 0x137c4ae857911f6 0x12942a183551032 0x1e8a1aac8730136) (w 0x73c5f845cd894a 0xbf4110829919fa 0x173440e82370d82 0x186c31c87dd0b46)) (q (w 0x21c0bb88790cb6 0x12ac3b084a90ffe 0x21cc3e2809b06c2 0x17361aa87950a86) (w 0x151c14c844b1351 0x206c11b86c10a5e 0x147c29b8695103a 0x1ae44b1865b0b9a)))) (q (q (q (w 0x5dc30b861b10f2 0x21cc1aa8795010e 0xd843b088130ffe 0x1f1425584a50952) (w 0xd562a1809b0fba 0x5e40e780ed0529 0x7ac59988ca86c3 0x12ac4f987608a87)) (q (w 0xd5404d85cd8fba 0xdd401f8b3c8137 0xae42e280ef01e2 0x17b437489eb02ae) (w 0x1ab4351861f0c26 0x26a01fc11b05ae 0xbac1824355949a 0x1a4e176830486eb))) (q (q (w 0x21923cac07d043d 0x13123d1c58d0b26 0x76436448179132 0x10c41d4880e8d93) (w 0x4ba440c4c10986 0x88a44cc5df0c12 0xb22459c1791166 0x239610988bd8412)) (q (w 0x1a8430b86e9193d 0x12bc38248e990f2 0x286a47dc07916b6 0x24e64f884c10836) (w 0x24e420a841914c9 0x19f420e83909273 0x25de35686a10c3e 0x131420c84171299)))))))) (q (q (q (q (q (q (q (w 0x195416e441992ee 0x253603c88f28cab 0x1cfa299c5330a31 0x21444c498385b6) (w 0x12c43a149858102 0x2e4c24489918e6a 0x26de0fb85329353 0x25324e6c099045d)) (q (w 0x10c4388494d846a 0x2942218c8810982 0x2942440c74f17fa 0x2204244886917f6) (w 0xe9c38644318862 0x26d22c1c5830e02 0x2712440c7910406 0x99c5e549c5823a))) (q (q (w 0x57c0ad82c6939f 0x27ce2cd8af093c3 0x131423b83a91001 0xd1c22649f78982) (w 0x283e2db85b5080a 0x7bc50dc2470455 0xa743dd871a945f 0xa7414f871e8f77)) (q (w 0xa7e0438178853b 0x164c4284a5181ea 0x27cc1338c7294bf 0x2a762bc878e94cb) (w 0x7dc2988c2b0a31 0x154a550c4b7095e 0x14a442d4aa78a6e 0x2bf45804aad90c2)))) (q (q (q (w 0x2b161738c249583 0x2712550c2e71541 0x118c16449c588f2 0x2b3e173820914f2) (w 0x118e2ea8463058d 0x2bc62bc8ce51471 0x22f255ac2e71569 0x1f44bf48bd85ce)) (q (w 0x1b4c2924b0b846a 0xb2439b82030afe 0x1b72587c2e7117a 0x22f42ea4b1185ce) (w 0x124417481391653 0x289e11b8a269667 0xb1c13388bd186d 0x2f0a59cc2e7117b))) (q (q (w 0x2f0a354ca270d52 0x27b2513c3a714d2 0x11dc41649ed86a2 0x11dc3824a6990c6) (w 0x2f4c3b94b3d8e26 0x1d2c16d88629743 0x2d402881449767 0x1d2c08e882c9773)) (q (w 0x5dc23c8ce09777 0x2eec4168857010e 0x127a5e2c74b0eda 0x2c925e5c5530786) (w 0x12342ea4bcf99c2 0x121c2418670891b 0x2c442058bca8907 0x121e12a87370a6e))))) (q (q (q (q (w 0x2c925e5c4710985 0x4ac49c4bd38c3e 0x96c45d89ea97f3 0x17bc15b4c2591d2) (w 0xa6414a45ef8442 0x30de11082ff039e 0xdbe2df836f0d85 0x10bc25e8ae10b71)) (q (w 0x3a570c6d10d87 0x7d41644c579866 0x328e09a83b0993f 0x512654c06d02cd) (w 0x2eca663c0090016 0x145a665c2fb0d82 0x3a668c8e503ee 0x5820a0c1430282))) (q (q (w 0x335617282c9040e 0x52a64fc2e5193d 0x16da670c0090016 0xbc46544ce58afe) (w 0xbc424d8b4a9953 0x33de23b8bf899db 0xcba67ec83110d2 0x342e1b1842d0012)) (q (w 0x2032686c8e50aa5 0xbc45d44d0f8b12 0xc344e84d118a62 0x2914007430b8616) (w 0x9f42e04d139262 0xad453b822284fb 0x345661e85b694ef 0x345e25784b70ec5)))) (q (q (q (w 0x345c3af84b11001 0x177c304812c9a33 0x1e8c68240cd819a 0x116c1eb8458825b) (w 0x18262958a0c87af 0x202a3d1c47710a9 0x2062506c8090a42 0x2ef252fc95d14be)) (q (w 0x11dc4154d05978e 0x81428b4d1b90ba 0x15ac67c856c9a3b 0x347e5d48a5e99f3) (w 0x1cf2690c2130a2d 0x95437f48f591ea 0x348e1ce83a90aa6 0x1cf2692c4610ba9))) (q (q (w 0x7ac51f4d27831a 0x34a623c873c947f 0xe9c3f485371a45 0x34b623c89da9a57) (w 0x144e0f585130de1 0x16fa697c269001d 0x2d8c3b44d31922a 0x12b440a4d338ebe)) (q (w 0x34de16f82c69a6b 0x63469cc11b02ed 0x6345e9869c9a77 0x47452c4bd39a5a) (w 0x32cc3804d3d86a2 0x21c69d4d3f8ebe 0x1f3c404876b0e92 0x21c0c68c5e9a77)))))) (q (q (q (q (q (w 0x1f1c40087630e86 0x11e44838b249a83 0x1c362a5870c9a87 0x35160c681970de9) (w 0x1db2231cac508c5 0x2c946a04c4b9896 0x1f0c46588089a8f 0x1f5c46287729a93)) (q (w 0x1ab40f589929a97 0x2f2e5e585d49327 0x2c9e6a28b270ded 0x35163e180870eb1) (w 0x1d643b9866b0ed9 0x24440f58a768cd7 0x29de30d86390c2e 0x20a259ac1eb1669))) (q (q (w 0x8e43804d4d895a 0x2a2c4654d4f9016 0x186c53b8639059a 0x2a2e0c689ea94ef) (w 0x1cea329c6530aa5 0x354662f8d479a8e 0x1d126a9c4891785 0x16344074d558312)) (q (w 0x1eb63d687c49aaf 0x24e26acc2df1955 0x249a49ccbf9190e 0x30926adc4b3096e) (w 0x1f44612c01305ae 0x1e1442287f90e96 0x1fd461247f990c6 0x1d0c41988270efa)))) (q (q (q (w 0x64c38f4c258f8e 0x66430e4d5d8332 0x1c743c687168c3b 0x1c6a6afc7210e4a) (w 0x283c6744c7998f2 0x288451c4d618af2 0x12cc5ab4a218af2 0x131436184c29ac7)) (q (w 0x12ec6b08a5e9acb 0x359e17782a90966 0x2182655c1b51955 0x130446084710dba) (w 0x1e40bc861f0d5a 0x3d42c68cab0e22 0xbbc6554d6985de 0x35b636e881c9ad7))) (q (q (w 0x230626088c108e2 0x23140bb86430f89 0x1e446086ad0c3e 0x35a44098d6b0e06) (w 0x12ec45282ef025a 0x12cc2578d6711fa 0xaa46b0876e8c87 0x23063b089270b26)) (q (w 0xbbc25984bb0c86 0x64c12886f28c87 0xc1c46088fd832e 0x12ec1778643030a) (w 0x165c4af46438966 0x359e12881bc9183 0xbb45638d69860a 0x35be25d8d6b8552))))) (q (q (q (q (w 0x35c62c680f50e61 0xc541fa806102a5 0x1c2fb868b07be 0x21ca0a9c07f0bbe) (w 0x35a418143159ade 0x190c259831487eb 0x17de2cb8768862b 0x63438a46438ec2)) (q (w 0x336a5eacbd50326 0xc546b14d6984a6 0x29441d389e4862b 0x22de45b8d571ac7) (w 0x21c1d3811b13cd 0x1c5439687210e3a 0x332245bc8b71adf 0x29dc5284cc98f5a))) (q (q (w 0x35ce128830294ef 0x35d625d82ed07e9 0x10641ce8253154d 0x106645b8d57010e) (w 0x22de23182670259 0x12ec45284b90832 0x10666ba82a905da 0x131423883a71ad9)) (q (w 0x5dc43c86a10982 0x1ffc04388b70f5a 0xaa445282ed0832 0x106625d84b91aea) (w 0x136c2d485410439 0x73c31e89690dbe 0xf4c2b981e90aea 0x26c435686a10d4a)))) (q (q (q (w 0x27c41338c310d76 0x11e440680ed0982 0x202462d8589138a 0x12b4405873f101e) (w 0x21c51d8bc48a83 0x6f22a0c4ad0a82 0x203a243ca75090e 0x2e5a2d4c721087a)) (q (w 0x16a404383a71a86 0x121c2a08b951106 0x12b445e8b8d022e 0x121e14c84bb0832) (w 0x184c5928cb302a5 0x13044f886ad0c3e 0x11e42c480ef01e2 0x203c5b88c5b138a))) (q (q (w 0x1f0c3bc87f10e7e 0xe9c45841538826 0x21e435084c1098a 0x35bc0a980871aa2) (w 0x54c3904541895a 0x130423886dc82a7 0x21c6a888790d42 0x1506256854102a6)) (q (w 0x1bca352caad1445 0x1a9421e872b195a 0x2f0c1ce83a91106 0x2e5c23c8d2d1a86) (w 0x185c43c89450d42 0x2e542d480871aa2 0x12b425d84870a82 0xfd220cc2ed0832))))))) (q (q (q (q (q (q (w 0x201a20cc4190976 0x1062243c80f0b16 0x1644406441985da 0x1062352c8070a83) (w 0x226a20cc4bb1ad6 0x16243b746bb8552 0x106435d8d748dbb 0x16343ff441997aa)) (q (w 0x8e42a446df901e 0x16344b1881d0e06 0x22c62c184c50d4e 0x22c40da858d06a9) (w 0x22c617785d50a3e 0x1cc44108d6310c1 0x229445884bb114a 0x175429b86df0976))) (q (q (w 0x12ec25c84911666 0x6d42c148b185de 0x11c458888b79232 0x21e435084c1098a) (w 0x45c243808702ee 0x10b248cc2ef117a 0x174c562828d0622 0xe4423883210baa)) (q (w 0x29d2188c3a71786 0xc444418b1102b6 0x186c43c86810d42 0x10bc2d4808702ee) (w 0x12ec45e81171232 0x22da188c2a905de 0x22de26084c508e2 0x5dc43c86a11ad2)))) (q (q (q (w 0x316c0958cab16b6 0x1c1245ec2ef0f86 0x2d3248cc6fd0f1a 0x152c11084fd0386) (w 0x1e3441641c38472 0x162c0e144fd8fa2 0x20c409587d48387 0xc3448c84fd0386)) (q (w 0xe3c07780f1008e 0x258c6af817902ee 0x1a9c31e861f0cfa 0x22dc2c186ad0d42) (w 0x12b404382ef1956 0x26220e1c8b1117a 0x33b4655853704a6 0x12ec0e1830d85de))) (q (q (w 0x13f621e87d48387 0x2e5c2d48d5f0f1a 0x1cac21e885a916f 0xd341a8847115aa) (w 0x160c441838f1786 0xbbc25d8cab061a 0x21e434086a10b52 0x2e5c04388b70c36)) (q (w 0x12b418881c30b52 0x106414182a91162 0xc460ad85d48387 0xc0c182820f1102) (w 0xd8411048b185de 0x2f2a1b0c63d0c3e 0xc3445ec20f0b06 0x1bca186c2ef0976))))) (q (q (q (q (w 0x16a41d48711087a 0xc324c4c4c10986 0xc0c18281b50d5a 0x8c45ad836105de) (w 0x70c1828303036a 0xc1a0e1c41905de 0xbbc0e1818511fa 0x1aee35d81c38832)) (q (w 0x1a8431e867d0ea9 0x22c4107830d0d5a 0xc0c1188305036a 0x86420c86bb05de) (w 0x94437b46bb8386 0x22c60c281a7060e 0xbbc0e187170d76 0x2ad43f341c38832))) (q (q (w 0x1f7c46283510f7e 0xe3c3ee8117095a 0x187c33e8a5102ee 0x1f9220cc6ad0d42) (w 0x288e3f586bb8b22 0x288a51dc4ad0fb9 0x10f42e987ed0af2 0x106426184c508e2)) (q (w 0x1c7c3ed8d2b05e2 0x70c3ad8d5d1702 0x162c3f64a23862a 0x16443f54aad8fca) (w 0x1f7c2198a3a9667 0x34ac6a18419098a 0x288c39e8d5d0e3e 0x70c3ad87db1702)))) (q (q (q (w 0x12d443941c3862a 0x308c5e685d4862b 0xbb429b873704a6 0x204c2c688308833) (w 0x28ee15483149447 0x1afa5a6c2511929 0xc14181817f0462 0x18f41768a3b0d7f)) (q (w 0x16343884b8d8d5a 0x35842c9870e978b 0x1f43818bc50552 0x12ec1768b8d169a) (w 0xc341834b8d896a 0xbb45a684b7035a 0x10642c184c4861b 0x2b1a20cc4bb114a))) (q (q (w 0x10641548c63117a 0x12c41768b4d061a 0xc365c684b7096a 0xaa46b085931019) (w 0xc343ff82ed1aae 0xc3625b84b50976 0x10663e289b9056d 0x31fc38a81a70de9)) (q (w 0x22f61768b4c8deb 0xc340c28a3b0d25 0x1a4e25a8b56861b 0x2aa0e1c1c3061a) (w 0x19dc031832b005e 0x17642f286fd0bea 0x4a4655858b069e 0xe3c1c880ef01e2)))))) (q (q (q (q (q (w 0x5dc3ba87c10faa 0x226c3c6808702f2 0x1ab42fe861f029a 0x1bda186c6a10cfa) (w 0x32ac48c49b99956 0x187c18683a91372 0x2cf2186c4510d5a 0x131426083a91956)) (q (w 0x187c6af49b988a2 0x26e4186c6ad061a 0x1c0a51dc4510716 0x12cc6ad8b4d9966) (w 0x12cc3e14b8d9a7e 0x208a5e5c925178b 0x130423b88110966 0x32ac5c688790d42))) (q (q (w 0x1f1251dca3b1796 0x33f44924bc5978a 0x1bf25e5c4130b1a 0x356a5e6c17900f2) (w 0x31fe20984b91796 0x28ee22884bb1476 0x21a2186c4510619 0x2622656c733087a)) (q (w 0x32b423b8cab061a 0x229421b84b30b52 0xc3615484bb1476 0x1ab430f878d1135) (w 0x1d646a28d469477 0x28ec0a9875e99db 0x114425d84b919da 0x54e26086ad0c3e)))) (q (q (q (w 0x1fcc3a08cb3007d 0x2f1439188230ef6 0x25941c584b31ab6 0x1ab430f84510976) (w 0x12ec4b284c102a6 0x187c676415388a2 0x28ee22886ad1476 0x1bbc30f88b71135)) (q (w 0x2e5422882d70b8a 0x13f627e871c916f 0x147c1ce8ac91105 0x22dc4c484c31786) (w 0x229425985a91476 0x259465684bb09fa 0x356a27ec4510976 0x54c20984b91272))) (q (q (w 0x1144186896509fa 0x2aa186c2a90976 0xcac189802f00c6 0x17641c886770bea) (w 0x49c07883a915ee 0x5e448c802f8246 0x21c655858b02ee 0x1df439287f51062)) (q (w 0x17f430f814d0ec6 0x18e350867d0d5a 0x5dc0bc802f0e05 0x20840438cab0b16) (w 0x1d84391877b0fe6 0x187c0a68063095a 0x1a8433e86ad0bfa 0x18e62d87fe805f))))) (q (q (q (q (w 0x1c0a055ccab0e09 0x2ae05584ad1956 0xbc49284ad0f8d 0x18c05583a9098a) (w 0x249c5288730805f 0x1dca055c4130b1a 0x2aa189c73314a2 0x5e2055c6ad0c3e)) (q (w 0x1c8407a8cab16b6 0x1ab430f80ab1a32 0x163465587108beb 0x17d426285fd8752) (w 0x355c154830d005e 0xbe18682a9005e 0x12cc6ad8bcb1025 0xc34154802f095e))) (q (q (w 0x22942568b96805f 0x33243b045f58976 0x19de0318d41095a 0x25942568cc51045) (w 0x12cc40948b78976 0x187c33bc677095e 0x246645b84c10d5a 0x28ee3908b71138d)) (q (w 0x1f1c3a180f51515 0x346451d84af0e4a 0x2464356861f0156 0x294438a40ab8bea) (w 0xc4e18984891352 0x163448e84890e9d 0x223c4314ac98826 0x12244084bcb90ba)))) (q (q (q (w 0x2b242604cc58e7e 0xbc48c80ab1993 0xbe154830d0bea 0xc1c47e88b10e2d) (w 0xbe017830d830a 0x1ab45ac83611135 0x22c45c68bc49163 0x2fea458c6ad0c3e)) (q (w 0x130423b88230966 0x1bca47ec8b1098a 0x2d660958cb3138e 0x104c5ac8c891799) (w 0x12ec63f88fc96b3 0x11dc4c448fd88a2 0x10dc65684b31162 0x10de25d88fd114a))) (q (q (w 0x2d6c1b0820f0ea9 0x1ab431e82310432 0x1d823aac6a10cfa 0x17da458cbc5169a) (w 0xe2c25988b116b2 0x1d56356861f0eaa 0x1314260847717f5 0x218c1b08ae09163)) (q (w 0x160c26184771742 0x8c45ad88b104a6 0x94c40e48fd88a2 0x2b864118703197e) (w 0x2cf4251825310c5 0x2d3622884c108ee 0x1cb43998cbf0de5 0x2b845a6843304a6)))))))))) (q (w 0x10dc3aa88fd0966 0x12b43b144378462 0x2b861b087558ec2 0x1c9440988fb14d5) (w 0x11f7 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(9,20771215915279992755492794126762762269),(13,7674746351356409421964),(20,109413756493959),(23,5111645121801761647570356531896367),(30,869298093920854161),(31,480499473145944359174848778923432426545168),(33,9298167937126775603286),(45,8707921672962785788108),(47,8117504253868194504717),(49,113255738163278),(77,117660630597718),(80,927837191354318991),(81,4612203982417885093917),(85,58657297095304013478861760015225970720),(95,309514329630138465305336471574),(97,139104395444254),(101,6368958896100940945220406138454056),(102,1683603422718953213516427619811334),(104,127242468005662085500534803),(108,116009685147786),(112,703177750965524787600633831443),(114,16616891588724640790009755555990806549),(115,10604142622),(143,9335174031210079281335),(150,16644980950),(159,986391134678106271),(160,120409073868934),(163,981886983952629915),(164,1414228693312036890),(169,343045835697094726046452544527935750922272),(183,1425454),(185,9187573052075306328274),(207,11806208973588706598929),(208,38884340952089902338810253204984905775),(225,1139511317548761135),(228,194621209362531),(230,1819509228529057826),(232,255045873673483133110011969546),(233,460561452496959772361404833824),(234,2535581007247682056356713288040480),(235,10847144912192706764806),(246,1342130966160039946),(274,166038135464103),(289,15772238001),(305,11289920813158069854226),(311,1139543759182545066),(315,11419319741546961422224856298497859665496098856992),(317,139104395854013),(318,14020088505350335438901),(320,517249969341432039186687935647780430217282),(334,136352327213111),(335,10551893420373096783894),(345,109411771653769707727052827),(353,6936818042713054355603),(380,1855518784631537712),(389,2914887322415409610766),(390,869298092779511841),(391,282280555275775397087943393298),(392,9335115454173991379099),(393,47525012407767066777490307417339453472),(394,2031775),(395,20771479611373918284407259527203119136),(403,963875878675734592),(405,12027736550504451858438),(415,1630345),(425,2028466290842674116885172300431366),(426,7896044221049846505558),(427,12175328513094859710474),(428,12175328519691929477130),(431,297140974714950986839901093940),(432,1072111691360566120605158727694),(437,4549806655356813774617112663118893514687528970),(439,517249969260297448407461202620828797698114),(442,106115221422237),(448,1067481219825541326),(472,842259452384067718),(482,132506252378321),(487,1080987069898670224),(488,8265100726655300206736),(491,57491443542417847953778846112267059206),(495,12470512451469814947858),(498,9187577560622870315190),(500,1094498968963268755),(506,8265010643116403966108),(508,871610736541905742518072639502),(515,1135044011537334456),(524,777492239024432028772729323570),(526,10551929462364255281166),(536,7140032177226189398194071995605024),(539,2810156623910404798833215355708978245608529952),(543,114857140170669537115316284),(549,136904298930380),(561,1139531114865975474),(563,547230857286301562250231775387),(577,123314123386407213708361757),(579,16644685902),(582,9335137998564299866288),(583,3481963),(592,1135030266232520860),(593,12987016787981636993041),(611,76473561110659443088392348),(622,34458075451054643992657938),(625,1090000867430719627),(630,66498742345054909403119756),(638,343045835839140918520853871422220408315936),(639,13282196222757367775272),(643,136355616784584),(649,264948790484262715057731133471),(653,1090000867967975594),(658,1121528812595183792),(659,307042076882518961542083969090),(665,129206375235754),(666,76473745654662473696542925),(672,133054732230734),(673,32340979549718945017839630),(689,5132051339918259620950751416254652),(699,13724918087124272185396),(704,1117027414004564156),(705,1080977169931051089),(718,132502896500875),(720,37783396411922745173442592),(721,14362787926),(723,117570471193471488694116358),(724,1117005963795832910),(739,8458074324795364698291946002014234),(742,1013427576788140065),(748,14351864145614343323654),(749,1860046026913169450),(750,14499438098204019736582),(751,14647012050793696149510),(752,1747451634491129890),(753,14942159955973048975366),(754,15089733908562725388294),(755,1842027226665910306),(756,3023169),(757,3514655),(758,3547451),(759,148570638214975554762364370958),(761,3318025),(762,136345952141401),(763,10603913246),(764,3318029),(765,3481873),(766,614076597093027912396086845519),(767,1769969632627982370),(768,247613398103517356856889901090),(770,3449113),(771,3547417),(772,1085496716571312273),(775,3416349),(776,963856087935885343),(777,3547421),(778,1292601820317581404),(782,86867928686625),(783,3547423),(784,11585037196439035723823),(785,1805998429646946338),(786,14499591248083033849922),(787,132505379938449),(788,3187015),(789,846779546028261515),(790,3186983),(794,750248187656341085507639566350),(796,3481903),(798,3547439),(799,1121528812594921617),(800,3219763),(801,14362591262),(803,36272091640008663909163026),(805,1094478076094898330),(806,37781330205425513064038426),(809,126039408962314107372666940),(810,307039355139028688265290203164),(811,3350845),(812,26296350451642499535708185),(817,3547457),(818,14942313105852063088706),(819,963849491604750369),(820,3579064710499651502097),(821,41875550106091177529371455989481717774),(822,2842959),(823,11585118278274758623261),(824,15052993570294320398402),(825,837771247530205330),(827,5801229708097317598538673772945440),(828,10552217703737335218207),(830,3383631),(831,11678310537),(832,3481935),(833,24181431311148993462222862),(836,29319698112943135964528654),(838,86441553801713006451875865),(840,3449175),(841,12886204480),(842,109411771653779054783848495),(843,1711502556964552764),(845,3514715),(847,11806208973589243494429),(850,16242032718),(852,279807093454708262015361998880),(853,1085497268139327633),(855,1085495067505336465),(858,297137347494842340577020018722),(859,132505379938511),(860,3416427),(861,12885844032),(863,747774121335970626558962819086),(864,11806425149669892284448),(865,911199131335221672207444549680),(866,1085489020191482032),(868,828762948562706567),(869,1008906378532102201),(870,116010759078035),(871,133605830336563),(873,9335137998563628777648),(874,554660008826812758685718421535),(876,539798683541831705747122258066),(877,12550815898),(878,133051511152670),(879,136353804828750),(880,2535566147130843000300927109513230),(881,101167351906343),(882,133605831188693),(884,3416445),(885,133605831123122),(888,12765561280205473407007),(890,85771571437601),(892,111225787599529900205940815),(902,111230030490276790972842000),(908,5132066197314388150353245138157755),(923,139104597450940),(938,86867459096606),(966,86441553765684210439553055),(967,9003105606939157643476),(968,106115422945456),(969,102816284008587),(970,11142189231282564972561),(972,1094477526137757870),(973,940939013525403965817992208413),(974,1032515441575152628214060523546),(975,139104597401788),(977,1134963187700703323),(978,132506990542993),(982,7896044218846057586715),(989,136351656190009),(1020,2810232856132924627894113990431679523796025375),(1035,29319698112917294823948302),(1077,8264925050529462878257),(1078,8855301942176215605295),(1079,12322934001327489499206),(1080,14832836817),(1081,2031830),(1082,2031798),(1083,11142049619144025038865),(1084,3383583),(1085,2629919),(1086,1445673074652561430),(1087,66527299379289),(1088,106115422945434),(1089,1117024664016519257),(1090,10551947470165694996502),(1091,991256),(1092,16644833376),(1093,136354475065433),(1094,19647110820264355939139598),(1095,132506923434129),(1096,3383599),(1097,16644964464),(1098,12986944725439260139551),(1099,2892063),(1100,1825580289944514897476308764278790),(1101,16644292638),(1102,3383611),(1103,9298276039463033012434),(1104,71334297995510490581442641),(1105,1445681871819456526),(1106,136354475982937),(1107,100615380738099),(1108,119311240405195),(1109,15704465514),(1110,71334740879533037279838348),(1111,1053908840372248633),(1112,871585957584250565214088134688),(1113,14206428078128464511811598),(1114,16644522042),(1115,1134992874514653270),(1116,136354475982944),(1117,101167352135703),(1118,139101174227089),(1119,12482961466),(1120,837756402579202075),(1121,1753209),(1122,10551947470165694996494),(1123,86441775180659589822799886),(1124,16644751542),(1125,11142315338119512449038),(1126,1139547611231813816),(1127,1008911880251637793),(1128,9335174031210616398039),(1129,14630723674),(1130,13423141001),(1131,1085484072456216710),(1132,1062978716488294539),(1133,132506923163787),(1134,1364608281359892494),(1135,10551974489564368805902),(1136,16980541611),(1137,2629947),(1138,15906332826),(1139,1139547611231822012),(1140,710652844971044110869247524896),(1141,1445681871819423758),(1142,264946673646399610962649014289),(1143,1139547611231568050),(1144,1139543212648317130),(1145,19647258394216945615552526),(1146,7084400972808057208860),(1147,3121505),(1148,37783211944482009084559392),(1149,5801308953184867336126550470033439),(1150,263420692513835811210065852560387934962453700604715040),(1151,3514721),(1152,7708108003858232444792497196466208),(1153,309514329630138468605683433504),(1154,14315123807345938333762),(1155,1292586425543950368),(1156,3121473),(1157,3383643),(1158,2892123),(1159,27808651491857247890653210),(1160,3416379),(1161,2580767),(1162,3121499),(1163,139103322218696),(1164,41874454786647333307387636643906576416),(1165,29319845722916825407553568),(1166,138555109851260),(1167,96768768458891),(1168,106115489980576),(1169,139101174358176),(1170,136353804664890),(1171,136353804435486),(1172,136351656951838),(1173,6936818046562217615494),(1174,1139547611231617208),(1175,106115422945458),(1176,103366643826827),(1177,133053792575552),(1178,123157516910679),(1179,1085473625686343855),(1180,460560846300209164299276648479),(1181,13577884559340772655128),(1182,19647258394225192422604814),(1183,2892111),(1184,9335174027361318961352),(1185,29319845686895725640941582),(1186,3416411),(1187,2744607),(1188,24181431293125797785845774),(1189,132504104698016),(1190,19647258389713345988182033),(1191,1134992872366907451),(1192,837755299443515453),(1193,8929061886975671803965),(1194,1914073827399745550),(1195,8265123215508995563547),(1196,842269899086741643),(1197,136355617013936),(1198,16242098279),(1199,837756402579324955),(1200,129204428857486),(1201,3481969),(1202,1135030266030686301),(1203,15772238013),(1204,3383659),(1205,309519165923766777377276010522),(1206,11806208971939372072977),(1207,37783211921949166198521888),(1208,981884780365078567),(1209,19647258443766438262210586),(1210,19647258443769736931311642),(1211,106690913674791253176475662),(1212,136355885326525),(1213,247607957051741242705001398278),(1214,1085497266797142192),(1215,19647258394225192691040270),(1216,1044958273215070297),(1217,7600761188634916823101),(1218,14955417426364607916704153666395979791),(1219,129207784136843),(1220,106394622638968621897580576),(1221,129207784038539),(1222,1139543212648317098),(1223,12685009038),(1224,85767947010076),(1225,13023883234188380749871),(1226,139104865886383),(1227,1139544860908855483),(1228,86868264230945),(1229,14020088508102268911676),(1230,13577366650333239574576),(1231,121510599155912),(1232,1117025214578426056),(1233,121510196502728),(1234,9298280542512233455817),(1235,874060931337305936670510252112),(1236,9297861643417470869534),(1237,1121530463741739208),(1238,824256600021844102),(1239,1116998823077920928),(1240,1094477526070509718),(1241,1094477526070542490),(1242,106115422830746),(1243,129206375235771),(1244,58491143459658099099107557384271814688),(1245,1099011914909311159),(1246,24181431311140196295327758),(1247,869290945081884715),(1248,118209782145162),(1249,1292586425544015904),(1250,29319808829410534100279318),(1251,10551929440923711389721),(1252,1094498968359362743),(1253,2842911),(1254,932341341542989959),(1255,6899906540716075704350),(1256,23879015370781403396653070),(1257,11806479192865420607517),(1258,34156139337730741036646417),(1259,13356005721448725102666),(1260,27808651491856696322809878),(1261,104576031414278396255133725),(1262,16175136976),(1263,8265136760399987286172),(1264,995398333932773533),(1265,1085495068109471920),(1266,1292586425275514912),(1267,29319698112917294823981070),(1268,1292583126337929242),(1269,10551803340134145040406),(1270,104576695564622343550132250),(1271,1562802403186245664),(1272,29319845736440270149648410),(1273,1491031),(1274,1288114707726852110),(1275,871575681714698272472981307409),(1276,911199133549191299056666550380),(1277,29319698112917294823981078),(1278,13577312604388730871887),(1279,1094503914685292727),(1280,1121502422705299616),(1281,12987052816778924392473),(1282,297140974715023048830643142690),(1283,1873550777474809888),(1284,65289927305010855409795206),(1285,534855084482648927519256952966),(1286,8855491110951476633678),(1287,9187577550176570228920),(1288,1585381974309830688),(1289,9187577559523492823249),(1290,1589839395724034140),(1291,1121529913046376658),(1292,1121529913046393045),(1293,96218677125262),(1294,37782510927659966457446429),(1295,8965959893570152480902),(1296,139104933011676),(1297,136354073329754),(1298,869298093987979421),(1299,34155991763780352463994912),(1300,34156139369260888915304480),(1301,101167352135854),(1302,4612172457219889520669),(1303,102816082436238),(1304,1562802403186180128),(1305,27808651491856696255627278),(1306,950360688727310483),(1307,4464548965583463874585),(1308,1139547611231781084),(1309,5801279234161443803739097009487903),(1310,129207449002173),(1311,94904624852840169098043423),(1312,10551893412126692425745),(1313,3579082724901046706193),(1314,101167352135815),(1315,24181431293125797785845777),(1316,16912924796),(1317,1121530462130938039),(1318,106113610784913),(1319,139104597016753),(1320,86441406191725022686732313),(1321,1032515441575152628765896966170),(1322,134156726722611),(1323,24181431311140196295327761),(1324,34155069322960886986653713),(1325,34155069322960336895287313),(1326,1094475876803010707),(1327,1982678),(1328,309514329630174497402702397472),(1329,1089990971155439762),(1330,12550824023),(1331,132505111232621),(1332,9298239996914467348573),(1334,19647258430245742634549270),(1335,7464753749122787689680940827271182),(1336,792729753094414482),(1337,12953518240),(1338,132504104689824),(1339,2152272389888519780700292475952629759659417614),(1340,16980541660),(1341,227808473021290068920909422617),(1342,16241639454),(1343,136903694131257),(1344,34155991687204313848217632),(1345,12765709898993713274909),(1346,1139544861915709645),(1347,8707921672962987213006),(1348,29319845722916825407553565),(1349,10551974491763392094230),(1350,1932097572630626384),(1351,139103053611165),(1352,11806353092076122865689),(1353,14020088509751939129436),(1354,1135044011537268920),(1355,132506990485703),(1356,132506990485680),(1357,1139544311555875029),(1358,76473745663672971553325268),(1359,76171514204269011489194167),(1360,1139539912234066076),(1361,1715924790516842528),(1362,37783211944482009621430304),(1363,139104395854000),(1364,13023964301730452537376),(1365,1504313881341321230),(1366,16644571200),(1367,1139516821147566234),(1368,29319845686869884500394006),(1369,963857192078991494),(1370,139103993028762),(1371,129205569806490),(1372,10588994098295986184221),(1373,1094477526137757862),(1374,12765561280206010277917),(1375,15772434634),(1376,136128068075627420567365118791552516448262),(1377,262473513392659556898819031050),(1378,139104127246514),(1379,1121502422705299632),(1380,9298275991625619185751),(1381,8929061901822569136274),(1382,136905573728345),(1383,1139544862049919163),(1384,136903762043084),(1385,9298280542512233480376),(1386,139103993299146),(1387,11806479192865622130720),(1388,11806479192865622065184),(1389,139103993299131),(1390,139104060407965),(1391,139103993299101),(1392,71948197688359453797401791124497235982),(1393,846779546028163211),(1394,240188176272918691969226989599),(1395,139104932995265),(1396,819708462119526429),(1397,14020088505352482938909),(1398,132506923434160),(1399,132506990280785),(1400,9335174031210750632114),(1401,1058448728715903115),(1402,14362820666),(1403,123615100291544634567647238),(1404,114859759342597481028821024),(1405,117269494144196338226946082),(1406,122407096840658888262115334),(1407,11806208973589042167833),(1408,122105197422654854925770786),(1409,29319808829438021958082586),(1410,133605831155925),(1411,1085463728873414798),(1412,132502896590990),(1413,23878683284360327426474001),(1414,11745411214),(1415,1139547611097161882),(1416,139104395952315),(1417,29319845736440270149992480),(1418,8670987648019868237962),(1419,29319698112943136232964110),(1420,264948488215770193770485899281),(1421,8597119583838905966732),(1422,869295894964723857),(1423,103366643761299),(1424,72846488427326089379168412),(1425,990879889489084564),(1426,10551947455322220896270),(1427,711654512695975969),(1428,1139531664621789338),(1429,8265082710607321956496),(1430,98416425255046),(1431,8966135548799832473746),(1432,132506721845419),(1433,133053792706624),(1434,32340979549720044529565710),(1435,73146875099734884410867846),(1436,1139547057717436570),(1437,132504104689848),(1438,9298140877039728304144),(1439,73146875099734884410867855),(1440,57124143269719434202447886),(1441,96718677547955175890878481),(1442,100615985488010),(1443,6789226074074862731402),(1444,828762948696916127),(1445,139102986543292),(1447,1121528814205796553),(1448,129207784546474),(1449,12215107614),(1450,12885614656),(1451,14362869824),(1453,927828394320977935),(1454,12886392896),(1455,13825917006),(1456,15033876576),(1457,12322888959833724805134),(1458,13577312602188029493265),(1459,16107618416),(1460,34155733468823776722681870),(1461,8264843975289668640829),(1462,1121528814205788361),(1463,1753270),(1464,7600896314770914394139),(1465,12987070831177165439005),(1466,132506923581610),(1467,37783211921949165929889821),(1468,16107880560),(1469,12322934001327489499150),(1470,911186135677808726171221499951),(1471,1058470169796755610),(1472,7600923336362504347663),(1473,711622073411887134),(1474,1562793056464879630),(1475,27808651518889292021841934),(1476,846779546095444138),(1477,103366643810479),(1479,1085463728873496722),(1480,1135043461848514738),(1481,1134992874514653275),(1482,1116978476005138460),(1483,1117012560865607769),(1484,8264979100320718872634),(1485,1860030631871332366),(1486,12322906976431257542726),(1487,12322906976431257542670),(1488,9298140884736309698590),(1489,968374537145409671),(1490,12986944725439192760337),(1491,1135026963334570077),(1492,1139547611231781052),(1493,71032730812578761746538634),(1494,1058470170803527855),(1495,8633787863964255625246),(1496,12765628834750780792858),(1497,9298239962829606625341),(1498,1139540462124204220),(1499,132506923581615),(1500,36225682062139169238487847251502792840),(1501,8855419025868774957083),(1502,136905574187192),(1503,963857188186169374),(1504,15906234534),(1505,12987016787981905813536),(1507,16443531443),(1508,1139516821147680944),(1509,9298095841595022508138),(1511,264946977058585738679398146062),(1512,13355929156955920621615),(1513,32342344752912628957028366),(1514,86871888371745),(1515,794833976715789493584905240608),(1516,333508791041749035210497865856120560795677),(1517,1121528811319943351),(1518,1139544861982654621),(1519,1121502422369714342),(1520,1121523865061171383),(1521,134704335896755),(1522,9298212923638247186507),(1523,963883576465236046),(1524,9039854957905986379926),(1525,1089994262777110615),(1526,139101174431919),(1527,96768768655499),(1528,1089973376754573478),(1529,12987016787981637378080),(1530,132506923163790),(1531,1116998823077920944),(1532,29319845736439718850330655),(1533,9298086833846011830353),(1534,7600761199081552486428),(1535,130303940485286),(1536,37782916841612276182507549),(1537,981899631557959818),(1538,1089973376418955431),(1539,101167351849095),(1540,8265082685865290072207),(1541,792729752087707787),(1542,16442892434),(1543,8265069165717538734161),(1544,711622069653323793),(1545,12765628834200420999194),(1546,13355924648408021327914),(1547,67707483638684205618266255),(1548,8043492070650799120522),(1549,129204428857510),(1550,15637487750),(1551,846779546229465235),(1552,9298276039463032807607),(1553,1139547061408899260),(1554,2810232852477547639485595339878653364701233183),(1555,106115422945455),(1556,9150566931049000927325),(1557,65893947393870761792094364),(1558,1012654900665982928595003260938),(1559,102815746990234),(1560,1094478076094898346),(1561,1094477526137757831),(1562,18777373889419200718953653516160606242),(1563,6491118844266153468700924303376398),(1564,8154424767462272884882),(1565,136903225057464),(1566,9298262511619103187123),(1567,1008923970047057953),(1568,103915594236043),(1569,828762948696760467),(1570,1657454962584387632),(1571,1139547061408465073),(1572,129207784317098),(1573,8855148803289835233310),(1574,968375087236792467),(1575,977367990692626566),(1576,968375087236694151),(1577,842273747646005278),(1578,1121530462130929846),(1579,8965959894120512241802),(1580,103366643802259),(1581,14429143118),(1582,981870484633411611),(1583,86446239585456102966550542),(1584,132504104698040),(1585,139104395731128),(1586,1139547611231748280),(1587,8265123242997524987979),(1588,12322888955985366671374),(1589,16242262122),(1590,264946977058585753522872246294),(1591,1139516821147631786),(1592,1139544861982597307),(1593,1982551),(1594,1982519),(1595,13577312602188029632529),(1596,1490968),(1597,14630469687),(1598,1491059),(1600,136355684024416),(1601,711654509138894875),(1602,136355683975258),(1603,6862891406993494630427),(1604,963872585442344983),(1605,827014676003959742973000204302),(1606,1008885483583037465),(1607,133051376934940),(1608,279803768724178316658479456278),(1609,12322780866295170981919),(1610,869298093987979409),(1611,11806425149670160719904),(1612,1008859097451470879),(1613,11806208974138932191257),(1614,94911671576630870917136430),(1615,102814874550411),(1616,869298093920878737),(1617,102814874558598),(1618,56826413437437686773571754),(1619,1099011913835569335),(1620,9335043381186522202257),(1621,106115489833105),(1622,1135043453861503065),(1623,1067467471634702478),(1624,10551749296938616569873),(1626,11806461196059701379097),(1627,123617277192009961460531234),(1628,1630397080600928330),(1629,123315045737123898500644930),(1630,1058442681200525451),(1631,106390084321065885076029457),(1632,20771215915288153484462596383238602758),(1633,2069018727022511956627962493747206),(1634,9298086840441269624910),(1635,981871590655615111),(1636,871585959133831110601017581600),(1637,792357796324418850233786949664),(1638,8966135553199758000274),(1639,96218677100593),(1640,129207784399002),(1641,104576031414278396255363103),(1642,842261101785858196),(1643,1418650926796947470),(1644,963817601472126993),(1645,1139543209493790877),(1646,9335146996967126040758),(1647,6936772996820303560852),(1648,981886983952621703),(1649,2170445636063934371261629612638225),(1650,1139547609419653304),(1651,12765583798204147130397),(1652,1139547611231649980),(1653,106394364519677170971017248),(1654,47524322924691855586526018585160441888),(1655,1085489020795486384),(1656,72846488431829688939323532),(1657,14020088509750865256508),(1658,9335174032310597722319),(1659,37782510941182860168790047),(1660,1099011914909302966),(1661,1139543212648169648),(1663,1292559484488859662),(1664,8458542304514273450104985848602655),(1665,129758144315567),(1666,1121528263845806259),(1667,794830952076878642830650073119),(1668,1085497266528444561),(1669,4422100148680546801350220403245206),(1670,1085481871956377754),(1671,133054732378190),(1672,1139547611231772829),(1673,6936818046012461826194),(1674,623997043402050974995499638963),(1675,13892272158),(1676,6040436766),(1677,9298212975316300472413),(1678,129758144512189),(1679,1139547610761838780),(1680,129207784415402),(1681,72846488359728658889957440),(1682,1139540462795317436),(1683,7084252339176946802719),(1684,7084252339178893434944),(1686,104576031436796394391986205),(1687,1094475326778589318),(1688,1562817797959811164),(1689,100952906707996479672533006),(1690,123159999938646),(1691,106115422896282),(1692,10551803340134145040398),(1693,5801348564849305909820899254345775),(1694,279806791001833856837592784913),(1695,5801279225698446264863704062746656),(1697,29319808793381737081315342),(1698,7600896314764337471503),(1700,747786513489713412628992614414),(1701,708177871660773671217211375630),(1702,14429241434),(1703,8855364976073895190575),(1705,106390084321065884270723101),(1706,8264843959342521901073),(1707,136353266982990),(1708,106115422748817),(1709,16644694046),(1710,105559626096671),(1713,2292152472179838242480248364195865),(1714,7464798319193892805515998273077280),(1715,8265010637067546509468),(1719,39881018510486674731412670649995616280),(1720,136345280569367),(1721,106115490054289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2049199,get4 s2049199 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2049199 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc3af83a91a65 0x8c45ad8ae106c2 0x12cc47d8d1694d7 0x187c33e8a6b095e) (w 0x1c0a47dc6ad0d42 0x18c1d48705095a 0x29ac2fe8d5694d7 0x17d42628305036a)) (q (w 0x20b22fec305030a 0x1b0c129881d095a 0x29ac36884c50986 0x1b0e5ad823115c2) (w 0x160a5a6c5970e11 0x2e362628b5984a6 0x94c27b85831275 0x1b445c684331302))) (q (q (w 0x104c11884bb06c2 0x24ee2198ba486c3 0xd8438b86f70ebe 0x23ec5ad85fd0d86) (w 0xc140c281b5086e 0x20a21b0c02f0606 0x12cc2fec8130b2e 0x6d421b8361095e)) (q (w 0xbc1818305030a 0x218c244874a86c3 0x13046b78cc51ac6 0x1db44d48bc2886f) (w 0x309247dc7730ebe 0x24e45c14b8d92ca 0xc0c1b08d669707 0xbe25d802f060a)))) (q (q (q (w 0x12bc59e84a314d1 0xd8626284c10b06 0x4e436184130971 0x94c1b088810bea) (w 0xbc6b984bb037a 0x32b2251c303060a 0x23f4361c98908ee 0x6d41fa48fd9162)) (q (w 0x12ec25188fd07eb 0x208a251c303060a 0x141247ec7330866 0x99c52585850636) (w 0x24bc2178981114a 0x128c2598c6106c2 0xc141fa84bb005e 0x94c68644a38976))) (q (q (w 0x104c21884b90272 0xaa425d836114d6 0x22da1b0c4c5073a 0x13041b08cab1592) (w 0x128c154802f0bea 0x10c636188b086c3 0x2e4c23b89b91021 0x30745dc46c38982)) (q (w 0x82410a8cc7163e 0xe74357855311ca 0x2f0c261888304a2 0x1b0c65585a91726) (w 0x12ec1b084510862 0xd8625182a9005e 0x130451184771239 0xd8425784b3114a))))) (q (q (q (q (w 0xd8625d84a30552 0x104c25c81391101 0x128e5ad81bd15c2 0x3a357c3f50609) (w 0x99409a81cf18a2 0x12e449788810442 0x2d6c0de84a308a2 0x8c4182863d0d5e)) (q (w 0x1e437944a38606 0x1d82357c177138e 0x273a361c7031962 0x220408b86c30d5e) (w 0x128c25983f5125e 0xfd630f84bb060a 0x45c09c81770ec5 0x4b42568c848947))) (q (q (w 0x128c357c2c704ce 0x1ab41fa82a90c3e 0x203a251c02f06c2 0x13d442646c39a1e) (w 0x160c1c7839106a2 0x80c11186c312b6 0x239455b826703d2 0xaa433e82c70592)) (q (w 0x45c0bb889a9163 0x187c31e84a31162 0x1ab41fa82a90d42 0x128e5ad802f06c2) (w 0x45c0bb86dd0ee1 0xc1c1018c310592 0x12ec5ad84a3037a 0x1ab41fa82a90c3e)))) (q (q (q (w 0x128e655802f06c2 0x21c39080f500c5 0x249a031c17702ea 0x45c0318763095a) (w 0xfd4154861f0d5e 0x1abe01783610d5a 0x1d3c1638267191d 0x1b760bb8b25022e)) (q (w 0x329c1ef83ef0b0d 0xf4c40786c30b12 0x2a0c07785e50d1e 0x1de43f885a9138a) (w 0x20c39f88110e42 0x104c36e808700fe 0x1abc22884b91136 0x242c30f84bb0946))) (q (q (w 0x1ab41fa82a90d42 0x3082251c02f06c2 0x4b415489ff09be 0xfd415484a30966) (w 0xc3401783610d5a 0x2f9c66284c0805f 0x13145778436825b 0x354c396430d9232)) (q (w 0x22dc5e143618e2a 0x23f41b08433103a 0xe4420b88b686c3 0xd842a9839d0986) (w 0xfd6256812d010e 0x284221bc4bb1719 0x187c2a986770626 0xfd4096868506c2)))))) (q (q (q (q (q (w 0x4b61868437095a 0x1dcc47d89a919d5 0x46c38e412d825a 0x18c51d8a510e2a) (w 0x1ab430f86770bee 0x84c10582eb025a 0x31c2f24063805e 0x2a2c338807f0106)) (q (w 0x23a421c88c50026 0x1de43f887c30e7e 0xeb440888050e42 0x154c47d87f91786) (w 0x1304261839d066e 0x259c69d412d9726 0xae422d81eb069a 0x17b44858ced1906))) (q (q (w 0x4b435686a10c3e 0x84c03184511726 0xbc16682eb0416 0x17d4664891880c7) (w 0x104c0a9412d8156 0x4b422884fd0972 0x12ec031812d85d6 0x10dc68b4063805e)) (q (w 0x4240aa430d895e 0x1f143a087ad110a 0x184c5df8b830e46 0x23a42ba85c30dde) (w 0x130421788fd1496 0x1d02189c02f059a 0x1dec3f987c5007e 0xfe49c87231046)))) (q (q (q (w 0x19bc07083f30c8d 0x1cd42e1879b157a 0xfc3b987170eb2 0x184c2f6890b0dd2) (w 0xc4c35686a10d46 0xc3418481bd014e 0x167c175820b12ca 0xbc16684bb0506)) (q (w 0xfe03184af0966 0xbac4b280ab0981 0x24e40a940a78976 0x229405382eb12ca) (w 0x12cc01f80a79ab6 0xbc25d8063095e 0x4b201fc02f05be 0x12cc05340638976))) (q (q (w 0xb7c25d8063095e 0xfe017803f0552 0xbc01f82eb17a9 0xfe4698830805f) (w 0x442031c0871649 0xe9c44140a78062 0x130c088c5a90157 0x21ca096c4bb0982)) (q (w 0x65c60841538966 0x1bdc0c986f2861b 0xaa41ba430d861a 0xbac4a54313835a) (w 0xbc189831486eb 0xfd62cb88548627 0x94c56344379046 0x154c0d783cc8947))))) (q (q (q (q (w 0x113418e820b0612 0x147c52585b5068e 0xaa42e185c50aea 0x96c5a444fd859a) (w 0x1f5c3a88121056e 0x17f425182cd09fa 0x1ab435185ed0dd2 0x12dc25a82190982)) (q (w 0xaa425d831312ca 0x1ca2251c02f0962 0x19de2cb85a98866 0x96c37785ed0832) (w 0x2b1c5a482cd09fa 0x86425188fd04a6 0xc4c4b284b7096a 0xaa401784b10976))) (q (q (w 0xc54017441997b6 0x1f438244198832 0x19bc3a444a39002 0x13f60d081eb10ba) (w 0x128c27e8d051891 0x73c112825b043a 0x6bc11882950526 0xc1456386bf02fe)) (q (w 0x87615484b70962 0x1c1425182390441 0x13f415a4225905a 0x341468e41a18342) (w 0x73c12d82250342 0x5fc0d782950526 0x12c410582130612 0x87416682a9096e)))) (q (q (q (w 0x1304356863d0bda 0x106425d831312ca 0x1c320d0c02f0962 0x6bc118807d0b06) (w 0xb341828ac70d7e 0x18f44b186e90b86 0x15d435686a70d46 0x23f452584f706c2)) (q (w 0x684217898117ce 0x12ec1898965096a 0xbc25b84190962 0x5f444041a18552) (w 0x68416f8305035f 0xbc18a802f0552 0x8761548a728343 0x12d443981a1030a))) (q (q (w 0x28342e2402f805e 0x2d5402141a19022 0x89625d84ad0087 0x271c3ed84b30fb9) (w 0x1304356861f0f1a 0x8943ef812b08ee 0x35743df871f0fde 0x223c37f42258eb6)) (q (w 0x1f9c1ce83a90fd2 0x1a845d884c31786 0x1e3430b8879128a 0x1f7c3ed812b08ee) (w 0x10cc3ee84ad0966 0x1fbc3df871f044a 0x70c017875b1aba 0x89425a8042844b))))))) (q (q (q (q (q (q (w 0x10e25d81c3005e 0x1f6c21989c314a1 0x1c7c25684af0fba 0xb1a112c75b1aba) (w 0xb9409c87dd14ca 0x12243ef873d095a 0x271a189c7ef08ee 0x187c17282c7022e)) (q (w 0x24cc356873d04ce 0x10cc07a84c1138a 0x7840eb43618fbe 0x1fac10f82230b22) (w 0xb24317826703d2 0x4a42ee82e5058e 0x314078873d022e 0x187c0bc8b2502ee))) (q (q (w 0xa0c26086ad0c7a 0xc4c3ef87d90eee 0x70c017871f1aba 0x5dc4e58bb08833) (w 0x1f9c27ec1170947 0x1bfc691888f11ca 0x2f0c1ce83a90fd2 0xe7c1c7466f8986)) (q (w 0x4a42f283530ce2 0x5e40bb80c501e2 0x1ab4350861f0cfa 0x106421c843b0cde) (w 0x1f7425987db1702 0xc4c11287df06c2 0x1ddc38f875b1aba 0x70c01787e30fb2)))) (q (q (q (w 0x103407540438086 0x10a0b3c16102ce 0xbe0e1802f0d26 0x27fa021c25116b1) (w 0x844d841c385be 0xc4e0da8354844b 0xbac181820d02d1 0x20cc5cb89f686ab)) (q (w 0xd864c48431167a 0x337a206cd4b1065 0x20ca180c2eb0602 0x127220cc7d70256) (w 0x1a40b4443186fe 0x6d4526466f85d6 0x16242c588508d1f 0x1abe2c587108d27))) (q (q (w 0x1afe40683a90e1d 0x1b0e3e18d3f1001 0x212443480130e9d 0x1b763ea87fd0f12) (w 0x1c363eb81eb10b9 0x1a4c432859110a5 0x21c1d388168eef 0xc6c1a38ad28ef7)) (q (w 0x1e6e1548a9f0a0a 0x217c3f1c591109d 0x1a841d48b9a8ff3 0x351409588008ffb) (w 0x220e0bc8175010e 0x1f323cfc2ed0f3d 0xaa43bb48b18b16 0x24665cc87c691f7))))) (q (q (q (q (w 0xba499c5910e11 0x320c15b493985ea 0x260608e87c69297 0x31a411049a98e76) (w 0x1b44363863d0cfa 0x1cc24dcc23916ca 0xac0ee4887910e 0x1d3c0c686dc939f)) (q (w 0x28ac6028bf093ef 0x29362c887289423 0x29964f588850e85 0x87a534c1e9185d) (w 0x165c40d48dd91ba 0x266c4164a6b909a 0x1d1c2cb87409517 0x1c542198740953f))) (q (q (w 0x21a42c588549593 0x1d2434a873e95a7 0xd1401b4ae18e86 0x21b21a2c0b1016e) (w 0x4d464f486d8432 0xc4e189809a963f 0x1ad25a4c0d7183d 0x13a429344e789ce)) (q (w 0x6560ca894c8a4f 0x4a0c4c1891a79 0x119c1644013831a 0xd061a089a488cf) (w 0x271231fc2550c7d 0x68c50e46b5831a 0x26960c68d42929b 0xf424e2c2f119b5)))) (q (q (q (w 0x9944d643d18636 0x2c0e0908b02943b 0x20e25acc5ed056d 0x3d44f54b818a42) (w 0x2e0e2cb883693d7 0x61c3a54b8d902a 0xeac5b14b938eda 0x25ae090896a972f)) (q (w 0x30c45ccc203060d 0x9940074b9b85c6 0x1db44f5874a9773 0x35543b24bbf8e5a) (w 0x1da2593cb270e0e 0x1f34394874713d6 0x2efc3e84bc59032 0x11dc2604bbf903a))) (q (q (w 0x24861758920979b 0x1d125c9cb930e59 0x3745384c05830e 0x2e565ca87449823) (w 0x2af236ec6dd107d 0x227448582b714aa 0x307e1228302957b 0xeac3354c2585d6)) (q (w 0x1dac62586f70ebe 0x46c15b466b96b6 0x25aa628c2d71897 0x1dac39a876308fe) (w 0x1db24b5c76d0eb2 0x187c33c466b8cd6 0x1bf403c8b248cf3 0x75a630c7c70e76)))))) (q (q (q (q (q (w 0x17fc26e862f0002 0x13a45e84001838e 0x9d40f0800109ca 0x232c51f82b90446) (w 0x244435c863903d6 0x609586170c36 0x22220e3c25b147d 0x28ec3af41e19272)) (q (w 0x2f0c4868bb084eb 0x1d62272c12108f2 0x43c6462f98c2 0x2e6c6234001810e) (w 0x313251dc2e3060e 0x9a46264b9b84ca 0x31860448cbc988f 0x3c034813702cd))) (q (q (w 0x8ac1038344826f 0x357430e875a98d3 0x2d403281be98ff 0x2a8c67940658172) (w 0xb9c1644aa388ee 0x7a45a04c8583ea 0xb1a5a0c2cb058e 0x99c6664c8f9772)) (q (w 0x32ae693875a993f 0x152a656ca370e51 0x15ba2d2c2ff0b4a 0x34a43ef4cb187c2) (w 0x68c0cc87349967 0x1d7a655ccab0347 0x1da265ec7db0332 0xbea664c7e50332)))) (q (q (q (w 0x6fc1a2427d84fa 0x1246248874e99b7 0x2e721f4c26907d1 0x147c288466d8cda) (w 0x2245834cdf83d2 0x33b616985a099d7 0x2b8c6474cfd88ee 0x28d606f8a3495c7)) (q (w 0x2152366c6cd166d 0x22d42c587e519da 0x2cdc3d18828966f 0x3742b947a38b16) (w 0x6a43794b3781b6 0x2ec43af41ab8356 0x1b9424e46f38ed6 0x24441698d00991f))) (q (q (w 0x14641a689d099db 0x87c11081e909ea 0x229c15b4d0d810e 0x229e330865105f6) (w 0xb2a687c1ef045d 0x15f46584d1783f6 0x32c61f385728afb 0xabc14a4d2384d2)) (q (w 0xd601a834a9a4f 0x23aa694c33d065d 0x151a475c6c1046e 0x31443e14d2b846e) (w 0x176a699c75f0e7e 0xb6c4cd45db83d2 0x1bec63b87b69a77 0x34ec4114c778f56))))) (q (q (q (q (w 0x206e3a0881b103a 0x34ee1ff840b0ae1 0x34f609d813d001d 0x1ea2336c66d1761) (w 0x2ec4419429d853a 0x1f3269fc85d1022 0x20aa6a0c7a70b32 0x7ac3414a8b9516)) (q (w 0x11645454d4386a2 0x351e37489451a7e 0x188a6a5c0871021 0x2be4275868b03ca) (w 0x170c1f983df15b2 0x1e3440443df85f6 0x196c0f588791056 0x3002311c2fd0c9a))) (q (q (w 0x1f9c3ed87ef0a42 0x19363f4873d0fbe 0x1972345c0cf07bd 0x4ac22c4c019a8e) (w 0x354e44289cb1aa3 0x1eba6aac2d3146d 0xf442184c7b98f6 0x319c53d87648863)) (q (w 0x29ee3d888390e4e 0x1d6c3b88d550e2d 0x2c643804d558eca 0x200c3af88091002) (w 0x1c9c64687649633 0x1664426430d861a 0x2fc4004c8d8f6a 0x32f44014d579006)))) (q (q (q (w 0x20e40cc87e6997b 0x357e0cc87de9ab7 0x266a336c12b0cd9 0x1d9416986f1122a) (w 0x20ec412883918ce 0x1a6c4534d618fc2 0x357e6af87628d37 0x5ba6adcd5b0ed5)) (q (w 0x1e342888073137e 0x187c2478707118a 0x4ac34e869914b2 0x319c3b285210de2) (w 0x26fe41d88251072 0x1c8205bc24b016d 0x64c399424b8326 0x359e1c189a09ac7))) (q (q (w 0x35a61a88c83121d 0x1cf438f81870eb5 0x35b60c887149ad7 0xd4409082d7121d) (w 0x1fa41d381d49adf 0xfcc5024d7394c2 0x33cc0f28785108a 0xb4c57c8ad71336)) (q (w 0x266c29082b29aeb 0x115c6b98d750fd2 0x1ab43318bb106a2 0x1ba435089691216) (w 0x2a2a6b9c4c10d46 0x1bb26bac7df05a6 0x35d41d38a8d951a 0x33f43ad4d75905a)))))))) (q (q (q (q (q (q (q (w 0x242c1a88d730de2 0xf7a67ec4c10d42 0x22146a882d30192 0x33f43b587830fce) (w 0x198c30f890b0dd2 0x130435686a10d46 0xe9c546899a8193 0xf7e16981990eda)) (q (w 0x1fa43ad83a715c9 0x3246ad835107be 0x1a0a064c4bb1aea 0x10c0ea43df80fa) (w 0x68416683070462 0x204426086a30dd2 0x1eaa341c8091016 0x15240798231158e))) (q (q (w 0x113c39089631aae 0x57c0da86a70b06 0x10bc23886830982 0x12ec24e83190942) (w 0x202c4088a0d080a 0x1db2125c75f0496 0x2ec2341c82d19a6 0x25a448583510566)) (q (w 0x1ebc03d88de8567 0x26741188ac70e0a 0x187c0af81b50b06 0x267635389630d5a) (w 0x35ba455c8ab10b5 0xb4c5854a8d83d6 0x20ac3ef870503d6 0x334e0f58d6895cb)))) (q (q (q (w 0x243c585812b0ded 0x33f60f5835105a6 0x1d6c46289cb0de1 0x188a4e5c35119fa) (w 0x1c2c09582d3046a 0x2d6c4e5876b0fce 0x3cc43e462395ca 0x524529487d9936)) (q (w 0xc6418d849c9397 0x1bec2cc870895cb 0x2c2e0f58b0a99fb 0x1ff42614d5b8e0a) (w 0x1c1a3fec3a900fa 0x6960d58727034a 0x1f6c38082351631 0x154a0d5c8cf0c46))) (q (q (w 0x1b9424e83830492 0x6ac0b7843109be 0x1ba448041ab88e2 0x130c35686a30cc6) (w 0x1f7c38282d30752 0x6aa311cc5b104a 0x1e920d5c4a7096a 0x12743d2c37f0706)) (q (w 0x6ac25384df0dca 0x240663f87648357 0x130c11886530d45 0x1d7c37b83a91206) (w 0x15ba329c2d30eca 0xffc20585ed0292 0xe0c2e2849d0dde 0x272a6b4c4710a3e))))) (q (q (q (q (w 0x272e32d865d113a 0x35a42a9823115b2 0x11c421886530256 0x2345fa465385a6) (w 0x102c2b78269001e 0x1824630849d07fe 0xa6456b4609849e 0x1ab420586630b6e)) (q (w 0xe741bf84c3093a 0x3554630c25515da 0x355632984710eca 0x5bc32d88790f19) (w 0x35be118824f15b2 0x9da6bac48712b6 0x5bc40188050fe2 0x14fc118824f1ade))) (q (q (w 0xadc4718ad684ef 0x15bc2db825b0532 0xdfc24e83ff0816 0x35d42cf82770aa6) (w 0x194c6aa812b1ad2 0x129c0d584b50ab2 0x12d4480827785a6 0x66464c4653894e)) (q (w 0x9de25382770ca6 0x194e1d489071481 0x1ea4304802f02dd 0x11c432986ff0b32) (w 0x6ac3f287e10fb6 0x9dc3ad812b094e 0x9dc3f08c7f096a 0x188a13bc4a7096a)))) (q (q (q (w 0x20946af84710862 0x10c613b84b5094e 0x10c2311c37f0d89 0xb4c2d0883118c2) (w 0x9dc41287df1abe 0x129c0d584b508e2 0x127412986228357 0x9de25384df0dca)) (q (w 0xdfc6b344318356 0x93458c816e8d8b 0xf42471c23104ae 0x188c24e8aed0d1e) (w 0x10c40d584a104a6 0x90c31141ab894e 0x30940b7443186f2 0x241e49c82a91203))) (q (q (w 0x24e4154893702dd 0x6d438485990df6 0x11c4329837502be 0x6141ba415f8256) (w 0x35c504415f82be 0x16643d749378016 0x95c0da8cf095db 0x2c661c2838306fe)) (q (w 0x93c31184df191d 0x1a7430f878d02de 0x66432987131a7e 0x1dcc419812b0fde) (w 0x318623888411022 0x1a84261839d1795 0x18240b7878d10f2 0x142442a85990f7a)))))) (q (q (q (q (q (w 0x664329871318c2 0x210429f84710fde 0x1dcc0958811094e 0x18260d58833096a) (w 0x2b4a630c93704d9 0x57c2504c8f8356 0x20cc40884a71082 0x182425a81ab0ee6)) (q (w 0x292c630415f991e 0x6ae1ff840b0ade 0x182615b86cf0b85 0x20dc3d184b51991) (w 0x2f0a367c2b10b16 0x1dc467681990d46 0x203c43087ed096a 0x11c425386cf107e))) (q (q (w 0xf9c13646cf82be 0x6d432987088f47 0x5bc4908c61830a 0x1c42647c8371272) (w 0x24840c281b50ca6 0x162c41f893902de 0x12d444d812b191e 0x129c2508875090e)) (q (w 0x1b3e01f84710d9e 0x17b46a3868b056d 0x23dc5e186ad0d46 0xe8c187468b9786) (w 0x23fc22b84c311ef 0x33c632d86611216 0x2b6457c81e51409 0x35cc1fb8cf115ae)))) (q (q (q (w 0x17142e1852306a2 0xfc41cf88f68a47 0x242c47f84570986 0x35cc29186e70dda) (w 0x31c15b452386a2 0x185c44285230bda 0x4ac67681990d3a 0x1e14422876d0d06)) (q (w 0x272c34540c78ab2 0x1f9c3b5812b0332 0x148e2ac878310ae 0x19ca341c3511919) (w 0x34c45d8467381ae 0x42c390468b8a42 0x1a8c56b88850982 0x4ac67689cb0c2e))) (q (q (w 0x1f6c3af8cbd05a6 0x33223c1c4711006 0x2f0c5ce850d09e6 0x1b9c4d3867d12d2) (w 0x31c4cd8521074e 0x104c6b0852306a2 0x31fc5e140c78b3e 0x4ac3b687650a1b)) (q (w 0x23fc28c81e90572 0x1bb41c183790bda 0x102c2e1849d0dde 0x12d43c180c70aea) (w 0x11c40af86cf094e 0x129c57286cf1356 0x23fc28640c782be 0x11c42ba85c30dda))))) (q (q (q (q (w 0x31c3f487e11356 0x12d43c18ae50d9e 0xd7a063c15f094e 0xfdc24e832506d2) (w 0x324372866d0d16 0x156423884df0fce 0x1fa41d387e50fb2 0xc963ad812b0fc2)) (q (w 0x242c3508d5d1785 0xfde23883d31aa2 0x15945d181ff1415 0xbc28c851502de) (w 0x12741c1837907ee 0x57c3f48ae50816 0x1ea419289ab0fc2 0xb543ad87e50b32))) (q (q (w 0x12d43c180c705a6 0x57c20984a715ca 0x3402063c6cf0b3e 0xc9630b82d59222) (w 0x136c2f681c70ad9 0xd445d885130d3a 0x94400d41c78256 0x28fa1fbc2b10cd6)) (q (w 0x1edc34e85ed050e 0xd443458bb11466 0x3242143c0870256 0x1cac286c19301e6) (w 0x23fc0cb8cbe8a27 0x16fc34786ed0e02 0x200c405875f141a 0x19ae5d7876c8a47)))) (q (q (q (w 0x4ac3298bb10e15 0x242c37485bf0cd6 0x160c26186a10d46 0x19b60c281b5137e) (w 0xfde49083f702dd 0x292c2b587a30ad9 0x1cae043816e8e17 0x1c042c189a7197d)) (q (w 0x1e0e401880b141a 0x1d942cc89390ead 0xa1c64647858ed2 0xfdc5f0892102de) (w 0x15d4291866d0a0a 0xaa414942879356 0x160c6ab80ed16be 0xfde4018185036a))) (q (q (w 0x148e1758243060d 0x28aa1fbc75f07ee 0x2d4c3d1c2a9184a 0x1f662cc86fa8f6f) (w 0x4ac5b08c610ca6 0x1e8c422c1b5030a 0xfdc3db852308e2 0xde414385150aca)) (q (w 0xc7c1bf8383070a 0x128457289ab0356 0xac423884b5094e 0x31e36780c702be) (w 0x26ac6af857511f1 0x2b9441283a7096a 0x11c43ef82d3094e 0x31c41688010d9e))))))) (q (q (q (q (q (q (w 0xaa445d428782be 0x1ec30f87af02f2 0x1d8c38286ad0b32 0x6140d681b50986) (w 0x267455f882a87ef 0xfdc2618725178e 0x20041d38471030a 0x5ba1fbc829105a)) (q (w 0x248439287af0a1a 0x1d8c1fb850517c2 0x26ac24e8379096a 0x128457288250356) (w 0x20044168287094e 0xac423886cf018e 0x28c437840c782be 0xa1e1a881ab8332))) (q (q (w 0x5bc1e98ba31411 0x1e346a889ab0aca 0x242c43487bd157e 0x1664076885d0c3e) (w 0xd4435686a10b16 0x6ac2618ab1069a 0x1dcc1d3812b0332 0x129c25a8ae51082)) (q (w 0x20cc23887ef10aa 0x31c408815f10c6 0x1a846b18bc282bf 0xfde4088d3f1216) (w 0x6140da86530e25 0x194c34787128a47 0x21043b9812b1ac6 0x57c25384b50942)))) (q (q (q (w 0x11c406388111066 0x57e0c58d6c818f 0x113a064c0c91ac1 0x2e0441d46cf95ca) (w 0x32f46768a068f47 0x200c40087db0ebe 0xad414280ca8f6f 0xa140f48518850b)) (q (w 0x198c2f68ad703ca 0x246c55286ad09d6 0xde41c182d30982 0x1a52275c471085e) (w 0xacc4cd46958a42 0x1a8c3748c8d0a42 0x2d9c1d384bf0d42 0x2b1c471824a8567))) (q (q (w 0x5d416680f30f56 0x1a8c30f85ed1a02 0x64c09584c10d5a 0x10bc23887210ebe) (w 0x20041d3882c8497 0x101426486ce9177 0x5cc2a746cf818e 0x156406487b682e7)) (q (w 0x200c12588008193 0x238e347830c8497 0xd444eb48f7937e 0xc1c1668a8a91f3) (w 0x1a8c4ce82310dd2 0x64c1d384c103aa 0x20944158763105a 0xc220eac4710e4a))))) (q (q (q (q (w 0x5bc336899b848a 0x15ac154802f0aea 0x75447b84df0566 0x32412582f50942) (w 0x101424e838302e6 0x11c4217842110e2 0x132425a86cf0826 0x90c67740c9818e)) (q (w 0x341414941d590e2 0x1ec456b82990497 0x644095887d1396 0x1f84393876505a6) (w 0x7cc0b742b3904a 0x187c47bc78d0cdb 0x13ac35687df0eb6 0x7541598c7f0982))) (q (q (w 0x10bc2ac84710f6e 0x14543678425096a 0x2b944cf80c90a32 0x1014264849d0706) (w 0x1e343b241d5818e 0x1b0c26082b3904a 0x87c31d85eb11fe 0x8c4126816f16b6)) (q (w 0x11c458c8cef061a 0x92a275c42f0562 0x2dc37d424b8552 0x19a4079816f00e6) (w 0x4ac05f878d118a 0x1ab430f8193108a 0x31e41d38c7b097e 0x2d845af8b6716a6)))) (q (q (q (w 0x7a40ea84eb0496 0x1b3c06485150a32 0x21c44cf8383070a 0x10942508ae5093a) (w 0x10bc23884c9096a 0x2b4a05bc0c7080a 0x2fe05b80c7088a 0x3260cc89ef0de1)) (q (w 0x34fc09584b50ee5 0x1304350890b1066 0x11c421787330352 0x146447b877283ab) (w 0x1ab430f81d5096a 0x1fbc39981a90982 0x20cc408842f08e2 0x2dc572899f1082))) (q (q (w 0x101405f849d0706 0x4ac1fb41d5818e 0x12d40b9877310c6 0xe0c41984710842) (w 0xdd412587bc82e7 0x4ac42a85230b32 0x109428a88330ee6 0x7543678173096a)) (q (w 0x210424e899f0706 0x21c405f84a115ca 0x31c20280b71022 0x162c3a740b788e2) (w 0x229c05fc95105a2 0x31e07688750562 0x1d920b9c2d1121d 0x32ac3f087450316)))))) (q (q (q (q (q (w 0x1f8464c876483ab 0x10b21fbcc7f0497 0x13041e986ad0cf2 0x224a275c12b13e2) (w 0x187c3c6816f132a 0x2ec40d5869d074e 0x2ab4455812b06a2 0x11c424388891136)) (q (w 0x148e25384b5016e 0x129c125c4b50495 0x148e25a852318fe 0xac405f463b807e) (w 0x19e62948a98817f 0x277a361c4a71111 0xe9c3b646cf8632 0x2d6435647b78ebe))) (q (q (w 0x130c166825b0f7b 0x127c1ce8bb50afa 0x11c429486c51342 0x32b22bec4bb0d9e) (w 0x31a362c0bf0b16 0xe9c5e18ab111fe 0x31742be86c510c2 0x11c455684871136)) (q (w 0x5ba063c4b5016e 0x18e428c8d0d03fe 0x2764445861b069a 0x21d407689c1110a) (w 0xb3434d41ff8256 0x10b41e985631aa2 0x2a5c11884eb03fe 0x21d425d85290cf2)))) (q (q (q (w 0x2ac27541ff8256 0x12ec076842b1562 0x14c468140ab8256 0x187c3c6842b82de) (w 0x2f0c0d586ad069a 0x226c0ff8893074e 0x12d42388487155a 0x31c24d8499063e)) (q (w 0xfc05b863b0d86 0x31fc253824b018f 0x2a02063c0c7096a 0x7fe3f0883b181e) (w 0x92e214867311dd 0x127c263820b0c45 0x1b3c26f89ab1536 0x1d92275c4a70af2))) (q (q (w 0x20e44128803038e 0x215c0e3876c8ac7 0x17a45be41c79016 0x71c416457d8d82) (w 0x71c63f857c838f 0x147c0b78563005e 0x23842e88a4f0452 0x15b467c828b05e2)) (q (w 0x13ac547850109be 0x24b414c82b108e2 0x31c2bc85b309ee 0x71e25a84a7016e) (w 0x259c1bc89a31a15 0x1b3c4d585291752 0x3444275c4a70af2 0x31c496824b038e))))) (q (q (q (q (w 0xc32063c0b70562 0x1b920e3c1851942 0x934311849f09be 0x2ed44d0457d894e) (w 0x17a636785c912f2 0x5bc2f489390ac5 0x2dc25a84710afa 0xbb45da4563894e)) (q (w 0x2dc2b185291342 0x8b22b1c4a70d9e 0xcbc015857d848a 0x116403983d3085a) (w 0x1a8430f890b18be 0x121c44d80ab0d5a 0x11c44448bd5025a 0x31c43a85630d9e))) (q (q (w 0x2ae25a8c83094e 0x2ac0b7802f1111 0x129c063887505ea 0x9344e240ab807e) (w 0x5bc25381e08ac7 0x31c05588750ac6 0x162c6474563816e 0x20fc40187650256)) (q (w 0x1aba31dc4710bd3 0x226c0958c8f0ca6 0x71c01e863b090e 0x71e05b82ef08e2) (w 0x71c0b7802f0bd1 0x2ac25a82f508e2 0x17a625380c710ea 0x177433a858b0655)))) (q (q (q (w 0xe44093812301e2 0x1c1403d8a4102f2 0x1a8401e861f0cfa 0x64c199816f0d5a) (w 0x2a3c49c83a7097e 0x20b43b185f50e4a 0x1df44008831104a 0xbbc2b185e90fea)) (q (w 0x129c25a88750156 0x2dc06384710826 0x2ae3cf84de807b 0x31c01e85790e16) (w 0x245a01ec0b70562 0x1b3c22740c78886 0x2dc01e80c7080a 0x1e341a6842a818f))) (q (q (w 0x2ab4243889b0192 0x1304356861f0a46 0x10bc238888918fe 0xf405b84c9096a) (w 0x71c0b74333807e 0x31c25a8875005e 0xccc17a86c30976 0x295422c40c7807e)) (q (w 0x1ab42f68c831296 0x31a0e3c6a11216 0xcce05b803d11a2 0x127a215c1211579) (w 0x15e420284c7147a 0x31c22280b70666 0x31c2238a8f007a 0x338a01ec0b7007a))))))))) (q (q (q (q (q (q (q (q (w 0x66c39a40b7823a 0x31e6b5815f0e2e 0x22d2199c9831021 0x2ae43174443807a) (w 0x1f1c3eb873b0eb2 0x1db45dd86e0889f 0x28342df44bb90ae 0x1ce42cc87468a47)) (q (w 0x128625384a08ac7 0x1bf43e483510ff9 0x17763e187cf02de 0x3322f4c1ef0591) (w 0x115c5d8804100ee 0x1a8433e890b071e 0x1bdc1a883a90986 0x1de3b5875d0ea6))) (q (q (w 0x30c432580570761 0xdfc5728d66819b 0x137c37284a7093a 0x18be12486228763) (w 0x137c37284a7093a 0x6643d285dc8c77 0x12743e484b50eb2 0xf423887bf094e)) (q (w 0x177631d84df0dca 0x95407581c119a9 0x128c08b8b4104d6 0x2d7c6468b53010e) (w 0x11c42a98b5d0462 0x129c24e838306fe 0x137c37284a10bba 0x19ce31d84b502de)))) (q (q (q (w 0x129c3398c7f16c1 0x16b44ee4673896a 0xdfc33989bb0f32 0x18ec2ee84a7093a) (w 0xec626f86e50762 0x16b416282030aad 0x99c4dd879905ca 0xe0c31785990f5e)) (q (w 0xfc253849d06fe 0x1b941d887c71052 0x9dc250803d09be 0xec621489b084ef) (w 0x215a2abc66b0d51 0x1d92289c7b50a26 0x2d6c30f817700ee 0x1164059869d119e))) (q (q (w 0x534238811702b6 0x18be3d188408bbb 0x144e5d885130de5 0x1c1c1a88c0f07bd) (w 0x289a1efc8391076 0xa24645463b846e 0x353c21789d48513 0x283440587010f06)) (q (w 0xf7a335c8031022 0xa7a1efc83b10d6 0x187c33e82230512 0x130c35686a10c7a) (w 0x3562144cb5b00ee 0x1c840c9866b036a 0xf7a339c8030ebe 0x56c0da82c903d2))))) (q (q (q (q (w 0xc3427e43df85c2 0xc1c101868f0592 0x20e43b2808707be 0xa221efc2e108e2) (w 0x6d4164858303d2 0x534238818502b6 0x5dc03b428985c2 0x187c1288b5b061a)) (q (w 0xb2203bc5130d3a 0xc1c03b81170406 0x11c433983df0512 0x12d40b782e1029a) (w 0x22d4610887480ef 0x1e9a0a6c03d09be 0x13cc47c42898b32 0x1a8433e896910de))) (q (q (w 0x12d43ac81991786 0x1f3c1a884710f7e 0x1f243eb87d10f86 0x13ce49c890087bf) (w 0x1f241ef89070511 0x3a144c7cd094e 0x176c16443df83f6 0x1a2c2df81170dce)) (q (w 0xb9427ec52106a2 0x26ac2ba8c8d16ce 0x1d940c8896e8a27 0x2a8a2ccc7e10d96) (w 0x13f4166859918fe 0x15ac5b38c790aea 0x144c2178421191a 0x2d7c57284b51492)))) (q (q (q (w 0xf414484a709be 0x11c42508277029a 0x5741ef82ca89fb 0x5761338ba3019a) (w 0x2cc2ee88cf0cd5 0x26c400e80230db6 0x5bc4f08429143e 0x348c4e483d302ba)) (q (w 0x11c427e8267096a 0x128413b814d0512 0x12741c2837f007a 0xe1626f86e5094e) (w 0x17a41efc15b060d 0x28aa27ec2e1048a 0x13f403b82670552 0xf414484a7070a))) (q (q (w 0x1de0a682770942 0x12845768d2302b9 0xf403b87c71052 0x12d46af414d89be) (w 0x1f7c25388250d52 0x20cc290880108e2 0x24e428687ae82bb 0x1d8c39284a7104a)) (q (w 0x5343cb815d096a 0x1dc400882b105a 0x87a03bc47104ee 0x102c653414d96b6) (w 0xde44db415d87fe 0x574144c49d04ef 0x129c43a807702bb 0xf46a043858886)))))) (q (q (q (q (q (w 0x144e08b88dc89fb 0x31522ccc2cd02cd 0xa2614485db8816 0xa244cf89b715a1) (w 0xe142538d4115ca 0x26aa144c03d00ee 0x2b9424e8ad10816 0xdd213bc2770bbb)) (q (w 0x13f413b8ab702b6 0x129c1c284a10512 0xe744a1427780ee 0x5bc1218d450aa6) (w 0x940048b0d06c6 0xa342168321065e 0x102c2db856f0516 0x14b4218849d07fe))) (q (q (w 0x1f243e18ae508e2 0x10c45684289807a 0x12d43ac81990512 0x1f2413b8077070a) (w 0x87a144c4a7007a 0x18f433682371a8a 0x7a40cc8bc30d5a 0xde425a85190eb2)) (q (w 0xa243e885dd0706 0x11c43e187bf0f92 0x129c03b8385007a 0x9dc03b84a702ba) (w 0xaa427987c880ef 0x99c1708d1282bb 0x1dc1548c4702ba 0xf41c284a704ee)))) (q (q (q (w 0x35145e940778942 0x1f9a0aec7c30eb2 0x223213bc73d179e 0x1da2144c07b0482) (w 0x31ba031c74700c6 0x1d921bac2e30db2 0x20e441d87070312 0x176a0c4c8250e8a)) (q (w 0xb9c2634385880a 0x13f42538579070a 0x26aa1c2c07710ea 0xe0c56884a70d9e) (w 0x13f41c28ae718e2 0xe1603b88750af2 0x126c2bc8ad118a9 0x293c1ef8aae8863))) (q (q (w 0xba438c84310412 0xe1424d8499092e 0x1dc27e88750af2 0xd445c28456870b) (w 0x10c61578c3287bf 0x126632580571861 0x26ec4bc864b028a 0x110c25a84df1a46)) (q (w 0x10c4066449d870a 0x1dc221849d05d2 0xb9c4ff4431870a 0x110c03b8385093b) (w 0x137c69144318862 0x28ea250c26706ea 0x10c425a84a113c2 0xe14221826700ee))))) (q (q (q (q (w 0xe1421884430386 0x2c1c10485528387 0x2f0c1ce87d1049e 0x242c03986a10986) (w 0x5744ed8bd302de 0xd443ac8a430dfa 0x1cc1ef415d8f86 0x10b405a83a707a6)) (q (w 0x2ea410a820f0fa2 0x140419e83490686 0x24b42d982f10496 0x1cec24d8a8f15a2) (w 0x66452186fd02ba 0x129c25a87c90eb2 0x15e423887cf06a2 0x1f0c3e380770386))) (q (q (w 0x13aa0aec03d0f7e 0x33ec46c88711382 0x14a40e18385049e 0xe74447424b80ee) (w 0x92c0b78d45134a 0x129c3e4873b0f8e 0x1d6403b81c31a22 0x131a125c03d096a)) (q (w 0x26ac202899f12ce 0x47432986fd0496 0x1f2436787590346 0x344439d84a7096a) (w 0x1f1c3e187bf02ba 0x70c2bc803d08e2 0x127426f403d80ee 0xbb45d4411f823e)))) (q (q (q (w 0xf45258ad10706 0xe140e18579023e 0x1b743b8403d80ee 0x47e620862a80ef) (w 0x201c1ce80911141 0x20a43b48bd3134a 0x57603988370e8e 0x6842cb84b31035)) (q (w 0x2c945e986170dd2 0x304416541a18a12 0x6820d1c2671392 0x1dbc41e89a515de) (w 0x5742c8882f0e9a 0xb34115807312ca 0x142426f81a30426 0x2e2417281d505ce))) (q (q (w 0x129c41e415d85ea 0x20bc4068d2d0343 0x154a0d1c85112ba 0x217c583824f19be) (w 0x11e42618bc3073a 0x1c3c0b781a106a2 0x2c945208073010e 0x242c30f848f0d42)) (q (w 0x25740d1869d0d32 0x20bc08e818b10a2 0x343c0b741a1901a 0x70e115816e8347) (w 0x14920e9c1d30f4d 0x34c074424b84a6 0xd2074c4110ae2 0xb5c3e640358662))))))) (q (q (q (q (q (q (w 0x334c3ac424f8e8e 0xcc63af87630ed6 0x1f0c3e78bcf0e75 0x8c0ef43838f8e) (w 0x2fbc04f822c870b 0x221464343df83be 0x1ec0bc440582ea 0x10c6273854a8823)) (q (w 0x11e4221c4ad105d 0x127616d85c28937 0x23ca250c477105d 0x19c2263c07b0482) (w 0x2b5a275c4390876 0x297a279c8c510f6 0xd3402f44fd894e 0x11fc22d81570b8a))) (q (q (w 0x1ba44a2860f023a 0x55e1ea864680bf 0x1ee449c82370fd5 0xf5627e883d18ea) (w 0x15c605a806d037d 0xc3e1f88415061d 0x15221f8c4b5103d 0x1a8436384c306e6)) (q (w 0x13f45f54373875a 0x1056259880c875b 0x176e15082a30399 0x179a2eec0870721) (w 0xbfc150866b8546 0x29a2336c787108e 0x87c3a687d3022e 0x224459288c702ee)))) (q (q (q (w 0x24e43f5819910f2 0x13f441e8c750f72 0xe7c23a84c28ce7 0x1a8433686710ceb) (w 0x20bc04386730cb6 0x1cbc25984ad101a 0x211c49c87eb0332 0x20f463a87b90ff6)) (q (w 0xeb440f876f09fa 0xa8c1b986008cdb 0x5e444688790542 0x2fb420343738332) (w 0x13f441e893902de 0x14fc63a87b90552 0x2b1a29fc7770fd6 0x14fc42f824d040a))) (q (q (w 0x13f441e893902de 0x31d43dc87eb0eee 0x2bc25a81bc8c03 0x8ac61282130aa6) (w 0x2b1c1848a5f0c02 0x217c12687770552 0x1fac49c816f0a7e 0x13f441e8c750f72)) (q (w 0xc6c2208936815f 0x28d4259809f0c7e 0x2162126c293001a 0x1ee42568cd102ba) (w 0x57605784fd18ea 0xa4c1268a7104e2 0x8ac25a81d909c2 0x93663a87b914be))))) (q (q (q (q (w 0x16dc3a68c0d02c5 0x130c21784710936 0x1a8435f81c1098a 0x21e467580950096) (w 0x3f40bc800f14e2 0x1dbc0cc824d01da 0xbd427e883d096a 0x1cc0ec8a5f015e)) (q (w 0x93663a87b90456 0x219a29fc4b3126d 0x5a42eb874d0026 0x1dbc29f88710b56) (w 0x36c069825b096a 0x1f4c0078c4d146a 0x7c454c85530aa2 0x8240f78207040a))) (q (q (w 0x1fec42381d9049a 0x297c27e883d0f0e 0x3a126cc750f72 0x2fbc14a8c0701fa) (w 0x1ee452f824d045a 0x43c262424d98ea 0xa242fd86a1015a 0x203430d88790482)) (q (w 0x2540bc870f0d7e 0x13f441e80730112 0x12cc52f40ad815e 0x3c056891e821f) (w 0xbd463f810301fa 0x1cbc27e883d015e 0x1ee452f81010ede 0x93442f80ed18ea)))) (q (q (q (w 0x2b41388292815b 0x25640068c750f72 0x297c270815c81fb 0x3f4029805104e2) (w 0x1ee40568293001a 0x2dea07ec16d18ea 0xd44463815d928e 0x12b458a882f10b2)) (q (w 0x1cc113810f101a 0x138405784fd107a 0x2e6c3e9824d10be 0xa540ec80fd001e) (w 0x31d43dc8a5f015a 0x20bc2388286844f 0xe9c25684070baa 0x2bc27e883d101a))) (q (q (w 0x12cc3e98a5f10be 0x263c10481f310b2 0x3c5cd82270456 0xa540ec824d01fa) (w 0x31d43dc8a5f015a 0x2b425a876e815b 0x12d452f40ad94be 0x89e0808a5e81fb)) (q (w 0x31d43dc89c114bd 0x17cc06080a6849b 0x21427d81cd0bc6 0x10442a582790546) (w 0x258c17e82ff02f2 0x1a9c331861f0c0e 0x6644fd88950d5a 0x91c38740a7874e)))))) (q (q (q (q (q (w 0x10e421d837300f6 0x1e1c3fd8847014e 0x2bc3b780ad0462 0xec40684fd107a) (w 0x3b4087824d0e5e 0x217a053c85101fa 0x29e05680a70492 0x93626284b30d7d)) (q (w 0x3592143c2490159 0x197c330896311fe 0x1d3425981a08513 0x261c0a1813510b2) (w 0x341388407190a 0x297c14384e10526 0x1dbc63a87b9014e 0x5820d0c0af01fa))) (q (q (w 0x36c06989530382 0xbf40d0800f1736 0x83438783b50512 0xa1c42f82470416) (w 0xa5414981d914be 0x3f43b78199014e 0x13f441e80ad0462 0x31d43dc80af05ea)) (q (w 0x14dc3698552814f 0x145442c40ad8492 0xe9c0d5834d06a2 0x2034417876f08e2) (w 0x12cc25684b50baa 0x1f4c05784fd107a 0x297c056885f09c2 0xd440ae88c482c3)))) (q (q (q (w 0x12d4406882f0ede 0x216403984b3095a 0x58410485310456 0x13f441e872f0352) (w 0x2b442f87d3015e 0xed45eb416194be 0x8c412382ff0e1e 0x1cbc0d4829902c2)) (q (w 0x217c05784fd107a 0x2162056c0a7015a 0x20344178c831762 0x12b425a8b150936) (w 0x1f4c2708a5f0966 0x242c178874d040a 0x2b41668a910cb6 0x20f405382990e5e))) (q (q (w 0xbfa056c0af09fa 0x234387416197ae 0x58411882410456 0x217c4e6880d074e) (w 0x31641458b8f001e 0x7bc17382c50592 0x1cbc0d48299015a 0x20f463a87b9014e)) (q (w 0x24aa056c0af09fa 0x1ee4053800905ce 0x8c4538419998ea 0x2e3c42f83a702c2) (w 0x20f439781a90532 0x7c400680af09fa 0x58640680a7015a 0x7044d281670e99))))) (q (q (q (q (w 0x1cc044804b0d7e 0x2bc17a84fd107a 0x2f5a0d0c76f001a 0x91c17f885f0d7e) (w 0x6a414c82310492 0x13f441e80a70e5e 0x110c52f4241815e 0x8ac04981a1050f)) (q (w 0x2b40b0824103e2 0x34e43b74161821e 0x21e44c780730126 0xbc4548874d0cb6) (w 0x6643e98161059a 0x1cbc0d48299015a 0x2bc27e883d014e 0xed4584885e815b))) (q (q (w 0x58450d870e82c3 0x5860f884fd107a 0x130c0ccc4770885 0x2bc27e883d0352) (w 0x1cbc056886714be 0x333c17f416182c2 0x58435686630343 0x20f439781a90532)) (q (w 0x29c0f880af09fa 0xbec2cc874c82c3 0x20f439781a913a6 0x3302120c0af09fa) (w 0x130c07780f10876 0x21e447f8411098a 0x1dbc120865b0cc2 0x1c3c0e0880d0d7e)))) (q (q (q (w 0x254028804b0126 0x3401d81610112 0xbd43c387fb108e 0x29c39781a90532) (w 0x219c05784fd107a 0x3bc2f2404b815a 0x11c21d8cbb02c3 0x1314261817702f2)) (q (w 0x203435f876f071e 0x4404c8097011a 0x6a43c387fb108e 0x1cc05784fd107a) (w 0x23fc32d867d10f2 0x12cc40f40978cc2 0x27c0bc80f50483 0x20f439781a90ede))) (q (q (w 0x21e403980af09fa 0x2fac1f842898cb6 0xa2425b86bf098a 0x13f441e872f0352) (w 0xa2633088ff015e 0xe3c65d80470bc9 0x299c14043738986 0x12f41d3839f10be)) (q (w 0x211c21d8373073a 0x6a42cf87870ff6 0x2bc27e883d0e5e 0x1302140c0ad10ce) (w 0x3c414081998332 0x20343b7817702f2 0x244047824714be 0x2bc27e883d0352)))))))) (q (q (q (q (q (w 0x196c33e887900e6 0x198447f865d0dd2 0x219c04b800f017a 0xa06025872f015a) (w 0xa221dac9650985 0x219c39780970502 0xb0a04bc04b015a 0x8c114428184ca)) (q (w 0xb340f78281001e 0xbec118874d0fa6 0x25c17f89d315ae 0x29c39781a90532) (w 0x13f441e8c750f72 0x12c0568867015e 0x12b42508bc28097 0x297c27e883d101a))) (q (q (w 0x32fc257882e812f 0x25c11582470e1e 0x13f441e872f0352 0x12c0568867015e) (w 0x217c0d0866111fe 0x1cbc0d482991612 0x2bc27e883d014e 0x4ac221404b8096)) (q (w 0xae452f84b50ede 0xb4c56b865b113a 0x12c0f481ef0fa6 0x6a414c80ad10ce) (w 0x13f441e80a70e5e 0x31fc446404b815e 0x1ee407681010ede 0xbd427e883d18ea)))) (q (q (q (w 0x12c3bb4097815e 0x29e67f81788097 0xe741df83911019 0x214427a82090aa6) (w 0x8d41ea870f10be 0x186c31c8681043e 0x1e8405781791166 0x80c0f480ed0096)) (q (w 0x21c087880c815b 0x1dbc0d0c04b0f42 0x2400681068503 0x1dbc14080ac8513) (w 0x2b663a87b9044e 0x20f4140c1a90e5d 0x2b4161c0af09fa 0x1ee4113876e815b))) (q (q (w 0xa8c397422798ea 0x6860d0822687e3 0x20f421d84390cd9 0x126e02587a109fa) (w 0x1286089827f1601 0x130452f84730885 0x6840bc88790d42 0x13f441e822701da)) (q (w 0x128417d44fb8586 0x1e1c42385db012e 0x1cbc02587a1015e 0x196c30c860514be) (w 0x3b40d0817910f2 0x105204bc2270586 0x13ec04b86650746 0x211c26284c106da))))) (q (q (q (q (w 0x297c27e883d0ff6 0x6840bc88790d42 0x25e11382c301da 0x15fc4338cbb0b85) (w 0x14042ba8369063e 0x16e42db85e70cca 0xa6415085db05ee 0x1ba43c387fb108e)) (q (w 0x3b40d081790c2e 0x10e421d842f0586 0x2bc11984fd107a 0x25c24d83d510be) (w 0x1e84113816d0e5e 0x19217bc7770096 0x20340458555183a 0x13f441e839d073e))) (q (q (w 0x110a045c0af05ea 0x20f404584c308ea 0x1a8408189c109fa 0x3b40d0817910f2) (w 0xf5442f82310586 0x297c39780970936 0x89c0b68c750f72 0x85a045c04b0f42)) (q (w 0x32dc433853700ce 0xbec166808b09d6 0xf54119885f05ee 0x196c04b849b0462) (w 0x1cbc0d0817910f2 0x1fec4238a5f1382 0x20f463a87b90f0e 0x12c3d080af09fa)))) (q (q (q (w 0x5b405682c301da 0x126c126408b844e 0x5b427e883d0e5e 0x21e435080af046a) (w 0x22c387807902f2 0xb0c076804b0f42 0x25ea045ca5f044e 0x314022801703c6)) (q (w 0x5e40bb8221043e 0x25e13c861f0c7a 0x19240778693054d 0x211c2f085ff0bb2) (w 0x2b663a87870ff6 0x2bc33183f105fd 0x78e2568a5e8343 0x7344fd8afd050d))) (q (q (w 0x20c03f81a1015a 0xbfc17e8279012e 0x2bc3c387fb108e 0x1ab4331804b0f42) (w 0x1fe27e883d098a 0x9fc08a83350061 0x180c07c82a105f6 0x176400385f115f6)) (q (w 0x31420e8019008e 0xa7c2ee838f02ee 0x8cc087880d010e 0x181c33e807f046a) (w 0x1ab435086630c3e 0x1e1c3fd8847098a 0x2bc27e883d18ea 0xcc04b0f42))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(3,14794586003383372562438),(9,2535548817783202240660741470543901),(12,8928737590416823812127),(13,7674746351356409421964),(20,109413756493959),(23,100611824025647),(26,574469468118818963061996650630),(30,1094496220117393614),(31,16644784218),(33,927847637989466193),(37,16241778802),(45,8707921672962785788108),(47,69290471925446561645673534496610443293),(49,708149460796955863287152893984),(50,4543774792309250200223153719959688),(59,5111781306086415294320222111416352),(69,16241582194),(75,589385676195802809921743210661550512922638),(77,117660630597718),(80,927837191354318991),(81,4612203982417885093917),(83,14508844018487257410486286),(85,139104597336257),(87,16241279040),(91,264946977058585738679398146065),(95,1116978473857425467),(97,139104395444254),(99,105563720744993),(100,240188176272918688670088126495),(101,6368958896100940945220406138454056),(102,8965964399369407144070),(104,127242468005662085500534803),(108,116009685147786),(112,703177750965524787600633831443),(114,16616891588724640790009755555990806549),(115,10604142622),(116,604188189753726394869426569372),(126,1982623),(135,1982671),(136,74962256262181962155499601),(143,102816082608267),(150,106394622792125094088638496),(155,8080520668986196770950),(159,986391134678106271),(160,120409073868934),(163,981886983952629915),(164,1414228693312036890),(166,91281500151110780208930858),(169,2031823),(171,2434178864865136788155144104992786),(174,10588940058398791647246),(175,85766269313055),(176,1012654900665982928595003195398),(179,6936696433977169428620),(183,1425454),(185,227808473021317092718367973402),(196,4868357728522675850205876942798927),(202,2398346971400487747601),(204,871582935601657362921254748192),(207,11806208973588706598929),(209,102815478431790),(210,123154966519841),(213,240188176272882659873069162527),(215,869297544769052831),(225,96768432914478),(227,7160294778276284340555670570369083),(228,194621209362531),(230,1819509228529057826),(232,255045873673483133110011969546),(233,460568706568773605417541820448),(234,1008911880251736097),(235,10847144912192706764806),(240,1117015865843703855),(241,1982683),(246,1342130966160039946),(255,39881383643388024099338071821437501472),(270,136902151168160),(274,8965959893569615552647),(288,133054799429718),(289,15772238001),(293,1121528812595183809),(295,837755300987322429),(305,11289920813158069854226),(311,1139543759182545066),(314,708163969013848120573620240416),(315,38883813485617791311710777597212483598),(317,139104395854013),(318,940931148534630622182609690656),(320,1089933788496535585),(322,777460802746696892727100260392),(324,117658348609675),(334,1116998272918487097),(335,10551893420373096783894),(345,5801323809674264364125649811922976),(362,1032515439619671655611281924127),(380,1855518784631537712),(384,7121276475700266877076),(389,2914887322415409610766),(390,123155906691105),(391,34458075608697675058839570),(392,9335115454173991379099),(393,963872585375948886),(394,2031775),(395,20771479611373918284407259527203119136),(402,710651029405472784137509625887),(403,963875878675734592),(405,12027736550504451858438),(408,38884340952089902412651269944693350430),(409,9298086840439994327101),(415,1630345),(416,1135044011537080521),(418,6493974569610265067654),(425,2028466290842674116885172300431366),(426,8117436688325892325524),(427,12175328513094859710474),(428,12175328519691929477130),(431,297140974714950986839901093940),(432,871585959134110393705056444448),(437,4549806655356813774617112663118893514687528970),(439,517249969260297448407461202620828797698114),(441,2158003661430264906565246617357488003359393888857611157510),(442,626463553456856899838322901138),(448,1067481219825541326),(449,38884340952089902338576044580126580750),(450,12215181455),(470,133048558100567),(472,8966086009753754329254),(474,871585958248666650676053016608),(482,132506252378321),(487,1080987069898670224),(488,1008923428546789520),(490,1089933789570146351),(491,57491443542417847953778846112267059206),(495,62266395117725985063174278),(498,9187577560622870315190),(500,1094498968963309715),(504,1089933786348986409),(506,16912449623),(507,123158188507169),(508,871610736541905742518072639502),(514,86445058993852977741291542),(515,1135044011537334456),(518,708177872841491411418101317646),(520,10551893412126692392977),(524,9298140900131283918875),(533,1022612225890252600466699935773),(536,61146921975063847792725453171430064162),(539,16913186940),(543,114857140170669537115316284),(549,136904298930380),(551,41875103893079899000691297442077204512),(561,1139531114865975474),(563,66800641758581733673123996),(577,123314123386407213708361757),(579,16644685902),(582,9335137998564299866288),(583,3481963),(584,9335169515515353694236),(588,1094478076094898315),(589,8928935763094683385881),(590,14020088509750529499165),(593,264946977058585738679398121486),(605,2676407964343780667517497733288232014229774350),(611,279798327561780294207553060881),(622,34458075451054643992657938),(625,1090000867430719627),(626,279806791223248854758038175773),(627,36271648864101102147403810),(629,123314123386405014953541657),(630,66498742345054909403119756),(633,309512515282083774287235506190),(638,1982689),(639,13282196222757367775272),(643,136355616784584),(646,279803768724178321057532600345),(649,46847646609190231015153678),(653,1090000867967975594),(657,940906974040069923420387377230),(658,1121528812595183792),(659,37480722275694266527842370),(665,129206375235754),(666,76473745654662473696542925),(671,7969961829224555110547),(672,133054732230734),(673,32340979549718945017839630),(683,2676407954373901273142401584181868917801877534),(689,12215091228),(696,4543774792309250213741099629002888),(699,13724918087124272185396),(702,106114617491598),(704,1117027414004564156),(705,1080977169931051089),(718,132502896500875),(720,37783396411922745173442592),(721,14362787926),(722,911220587444230069240163860512),(723,117570471193471488694116358),(724,56081603305559),(739,8458074324795364698291946002014234),(742,1013427576788140065),(748,14351864145614343323654),(750,12322785372643577421855),(751,14647012050793696149510),(753,14942159955973048975366),(754,15089733908562725388294),(755,1842027226665910306),(756,103366643802266),(757,3514655),(758,3547451),(759,148570638214975554762364370958),(762,136345952141401),(763,10603913246),(764,3318029),(766,14631485530),(767,1769969632627982370),(771,3547417),(772,7708093149182888012823166202634266),(775,3416349),(776,963856087935885343),(777,3547421),(778,1292601820317581404),(782,86867928686625),(783,3547423),(784,11585037196439035723823),(785,132505983885488),(786,14499591248083033849922),(787,132505379938449),(788,3187015),(789,846779546028261515),(790,3186983),(791,9298240005718076661856),(794,750248187656341085507639566350),(796,3481903),(797,279805884528888647386187292704),(798,3547439),(799,136905372631185),(800,3219763),(801,14362591262),(803,36272091640008663909163026),(805,1094478076094898330),(806,5111761502069282085085689812615227),(809,29319845682366284873023505),(810,307039355139028688265290203164),(811,3350845),(812,26296350451642499535708185),(817,3547457),(818,14942313105852063088706),(819,963849491604750369),(820,3579064710499651502097),(821,123616354697175890374443033),(823,8117436673482283974795),(824,15052993570294320398402),(826,12986944727088460570656),(827,6510288983),(830,3383631),(831,11678310537),(832,3481935),(833,1053942374470377547),(836,29319698112943135964528654),(837,309520072839559989372977274906),(838,86441553801713006451875865),(839,12953297041),(840,3449175),(841,1982585),(842,896306371543924372040243961903),(843,1711502556964552764),(847,11806208973589243494429),(850,16242032718),(852,279807093454708262015361998880),(853,1085497268139327633),(858,3579078226246335963158),(859,132505379938511),(860,3416427),(861,12885844032),(863,8929151952371149709393),(864,11806425149669892284448),(868,828762948562706567),(870,73147797450454318183530630),(874,554660008826812758685718421535),(877,12550815898),(879,136353804828750),(881,101167351906343),(882,133605831188693),(884,3416445),(885,133605831123122),(888,12765561280205473407007),(889,856725236946700783730016108570),(890,85771571437601),(892,111225787599529900205940815),(902,9298212957725321977899),(917,95662813470735),(923,139104597450940),(938,86867459096606),(955,2031858),(957,279803768576604364068803043350),(962,1008912430006657054),(966,86441553765684210439553055),(967,9003105606939157643476),(968,106115422945456),(969,102816284008587),(970,11142189231282564972561),(972,1094477526137757870),(973,9298280542513843937463),(974,1032515441575152628214060523546),(975,139104597401793),(977,8855491120847081283680),(982,7896044218846057586715),(987,8855364983771751915550),(989,136351656190009),(990,1589803657770450970),(1004,100065222647824),(1009,16107069552),(1020,16242311280),(1035,29319698112917294823948302),(1077,8264925050529462878257),(1078,1080969473349263407),(1080,14832836817),(1081,2031830),(1082,2031798),(1083,11142049619144025038865),(1084,3383583),(1086,19647258425742143007178777),(1087,66527299379289),(1088,106115422945434),(1089,5801308950768048777592174132060182),(1090,10551947470165694996502),(1091,2031640),(1092,16644833376),(1093,136354475065433),(1095,132506923434129),(1096,3383599),(1097,16644964464),(1098,12986944725439260139551),(1099,2892063),(1100,1825580289944514897476308764278790),(1101,16644292638),(1102,3383611),(1103,9298276039463033012434),(1105,1445681871819456526),(1106,136354475982937),(1107,1059731987518848873676346228762),(1108,119311240405195),(1109,16644915306),(1110,71334740879533037279838348),(1111,1053908840372248633),(1112,12483239994),(1114,16644522042),(1115,1134992874514653270),(1116,136354475982944),(1117,8855419053355559501905),(1118,139101174227089),(1119,12482961466),(1120,837756402579202075),(1121,1753209),(1122,10551947470165694996494),(1123,86441775180659589822799886),(1124,16644751542),(1125,11142315338119512449038),(1126,1139547611231813816),(1127,1008911880251637793),(1129,14630723674),(1130,13423141001),(1131,1085484072456216710),(1132,1062978716488294539),(1133,132506923163787),(1134,14508844018487257410519054),(1135,10551974489564368805902),(1136,16980541611),(1137,1008912430007558177),(1138,15906332826),(1139,1139547611231822012),(1140,710652844971044110869247524896),(1141,34154552733070276633559054),(1142,264946673646399610962649014289),(1143,1139547611231568050),(1144,1139543212648317130),(1145,19647258394216945615552526),(1146,7084400972808057208860),(1149,133053860487351),(1150,1135024762163830873),(1151,3514721),(1153,309514329630138468605683433504),(1154,14315123807345938333762),(1156,3121473),(1157,3383643),(1158,2892123),(1160,3416379),(1161,2580767),(1162,3121499),(1163,139103322218696),(1164,8265123232005697019962),(1165,29319845722916825407553568),(1166,138555109851260),(1168,106114617442461),(1169,139101174358176),(1170,136353804664890),(1171,136353804435486),(1172,136351656951838),(1174,1139547611231617208),(1175,106115422945458),(1176,103366643826827),(1177,9664618512),(1178,123157516910679),(1180,106115153797167),(1181,106389051186294267465375761),(1182,19647258394225192422604814),(1183,2892111),(1184,9335174027361318961352),(1186,3416411),(1187,2744607),(1188,24181431293125797785845774),(1189,94906506713487256108621874),(1190,4612122915974116999197),(1191,1134992872366907451),(1193,8929061886975671803965),(1194,1914073827399745550),(1195,8265123215508995563547),(1196,842269899086741643),(1197,136355617013936),(1198,16242098279),(1199,837756402579324955),(1200,129204428857486),(1201,3481969),(1202,1135030266030686301),(1203,15772238013),(1204,3383659),(1205,4868357726708106529163214493966366),(1206,11806208971939372072977),(1208,981884780365078567),(1209,19647258443766438262210586),(1210,19647258443769736931311642),(1211,106690913674791253176475662),(1214,1085497266797142192),(1215,19647258394225192691040270),(1216,8043618117555973234715),(1218,14955417426364607916704153666395979791),(1219,129207784136843),(1220,106394622638968621897580576),(1221,129207784038539),(1222,1139543212648317098),(1223,12685009038),(1224,85767947010076),(1225,13023883234188380749871),(1227,1139544860908855483),(1228,86868264230945),(1229,106115221545120),(1234,3579078221848289452046),(1236,8043618171433854951451),(1237,1121530463741739208),(1238,824256600021844102),(1239,1116998823077920928),(1240,1094477526070509718),(1241,1094477526070542490),(1242,106115422830746),(1243,129206375235771),(1244,279805884750195533073965260814),(1245,1099011914909311159),(1246,24181431311140196295327758),(1248,118209782145162),(1249,1292586425544015904),(1250,139104395591837),(1251,10551929440923711389721),(1252,1094498968359362743),(1255,13356089511),(1256,23879015370781403396653070),(1257,11806479192865420607517),(1262,16175136976),(1264,995398333932773533),(1265,1085495068109471920),(1266,1292586425275514912),(1267,29319698112917294823981070),(1268,1292583126337929242),(1269,86441406101644783734988825),(1270,104576695564622343550132250),(1273,1491031),(1274,1288114707726852110),(1275,623996740063539188497021026335),(1276,911199133549191299056666550380),(1277,29319698112917294823981078),(1278,13577312604388730871887),(1279,1094503914685292727),(1280,1121502422705299616),(1281,12987052816778924392473),(1282,297140974715023048830643142690),(1286,8855491110951476633678),(1287,9187577550176570228920),(1288,1089973376754573486),(1289,9187577559523492823249),(1290,1589839395724034140),(1291,1121529913046376658),(1292,1121529913046393045),(1293,96218677125262),(1294,6899906537966760255622),(1295,8965959893570152480902),(1296,139104933011676),(1297,136354073329754),(1298,869298093987979421),(1299,34155991763780352463994912),(1300,34156139369260888915304480),(1301,101167352135854),(1302,4612172457219889520669),(1303,102816082436238),(1307,4464548965583463874585),(1308,1139547611231781084),(1309,9335169500120043937952),(1312,10551893412126692425745),(1313,3579082724901046706193),(1314,101167352135815),(1315,24181431293125797785845777),(1316,16912924796),(1317,1121530462130938039),(1318,942104),(1320,86441406191725022686732313),(1321,1032515441575152628765896966170),(1323,24181431311140196295327761),(1324,34155069322960886986653713),(1325,34155069322960336895287313),(1326,1094475876803010707),(1327,1982678),(1328,309514329630174497402702397472),(1329,1089990971155439762),(1330,86446239585456102966550550),(1333,15705227370),(1334,19647258430245742634549270),(1335,7464753749122787689680940827271182),(1337,12953518240),(1338,132504104689824),(1339,2152272389888519780700292475952629759659417614),(1340,16980541660),(1341,318541518243955759350364064236649652379680),(1342,16241639454),(1343,136903694131257),(1344,34155991687204313848217632),(1345,12765709898993713274909),(1346,1139544861915709645),(1347,8707921672962987213006),(1348,29319845722916825407553565),(1350,309517351981630540618521763869),(1351,139103053611165),(1353,14020088509751939129436),(1354,1135044011537268920),(1356,132506990485680),(1357,1139544311555875029),(1358,76473745663672971553325268),(1359,14362574876),(1360,1139539912234066076),(1361,37783211944481459865616416),(1362,37783211944482009621430304),(1363,139104395854000),(1364,13023964301730452537376),(1365,1504313881341321230),(1366,16644571200),(1367,1139516821147566234),(1368,29319845686869884500394006),(1369,963857192078991494),(1370,139103993028762),(1373,1094477526137757862),(1374,8377239354492949303023205873852442),(1375,15772434634),(1376,136128068075627420567365118791552516448262),(1377,262473513392659556898819031050),(1378,139104127246514),(1379,1121502422705299632),(1380,963856088674541596),(1381,8929061901822569136274),(1382,136905573728345),(1383,1139544862049919163),(1384,136903762043084),(1385,16913465468),(1386,139103993299146),(1387,11806479192865622130720),(1388,11806479192865622065184),(1389,139103993299131),(1390,139104060407965),(1391,139103993299101),(1392,7342811698354348181614135569932316),(1393,6936818045462168944774),(1395,139104932995265),(1396,819708462119526429),(1397,14020088505352482938909),(1400,9335174031210750632114),(1401,1058448728715903115),(1402,14362820666),(1403,123615100291544634567647238),(1404,114859759342597481028821024),(1405,117269494144196338226946082),(1406,122407096840658888262115334),(1407,11806208973589042167833),(1408,122105197422654854925770786),(1409,29319808829438023770046493),(1410,133605831155925),(1412,132502896590990),(1413,264943047090355745753244368913),(1414,11745411214),(1415,1139547611097161882),(1416,139104395952315),(1417,29319845736440270149992480),(1418,8670987648019868237962),(1419,29319698112943136232964110),(1421,8597119583838905966732),(1422,869295894964723857),(1423,12550643851),(1424,72846488427326089379168412),(1425,990879889489084564),(1426,10551947455322220896270),(1427,1008893188419747873),(1428,1139531664621789338),(1429,8265082710607321956496),(1430,98416425255046),(1431,8966135548799832473746),(1432,132506721845419),(1433,133053792706624),(1434,32340979549720044529565710),(1435,133605830647955),(1436,1139547057717436570),(1437,132504104689848),(1438,9298140877039728304144),(1439,73146875099734884410867855),(1441,96718677547955175890878481),(1442,100615985488010),(1443,6789226074074862731402),(1444,103366643605651),(1445,139102986543292),(1446,9664389136),(1447,1121528814205796553),(1448,129207784546474),(1449,12215107614),(1450,12885614656),(1451,14362869824),(1453,927828394320977935),(1454,12886392896),(1455,13825917006),(1456,15033876576),(1457,12322888959833724805134),(1458,13577312602188029493265),(1459,16107618416),(1460,34155733468823776722681870),(1461,8264843975289668640829),(1462,1121528814205788361),(1463,1753270),(1464,7600896314770914394139),(1465,12987070831177165439005),(1466,132506923581610),(1467,37783211921949165929889821),(1468,16107880560),(1469,12322934001327489499150),(1470,911186135677808726171221499951),(1471,1058470169796755610),(1473,15033172055),(1475,27808651518889292021841934),(1476,846779546095444138),(1477,103366643810479),(1478,15034138720),(1479,1085463728873496722),(1480,1135043461848514738),(1481,1080950782457413665),(1482,1117015863359905820),(1483,100949475365900790123339790),(1484,106115489947808),(1486,12322906976431257542726),(1487,12322906976431257542670),(1488,9298140884736309698590),(1490,12986944725439192760337),(1491,1135026963334570077),(1492,1139547611231781052),(1493,71032730812578761746538634),(1494,1058470170803527855),(1496,12765628834750780792858),(1497,9298239962829606625341),(1498,1139540462124204220),(1499,132506923581615),(1500,842273747645841542),(1502,136905574187192),(1503,708174245916458614943048925216),(1504,15906234534),(1505,12987016787981905813536),(1506,86446092146665936258908192),(1507,16443531443),(1508,1139516821147680944),(1509,9298095841595022508138),(1510,12987070831177367224352),(1512,13355929156955920621615),(1513,32342344752912628957028366),(1514,86871888371745),(1516,333508791041749035210497865856120560795677),(1517,1121528811319943351),(1518,1139544861982654621),(1519,1121502422369714342),(1521,134704335896755),(1522,9298212923638247186507),(1523,963883576465236046),(1524,9039854957905986379926),(1526,139101174431919),(1527,96768768655499),(1528,1089973376754573478),(1529,12987016787981637378080),(1530,132506923163790),(1531,1116998823077920944),(1532,29319845736439718850330655),(1533,9298086833846011830353),(1534,7600761199081552486428),(1535,130303940485286),(1536,53340385092371818682350289003013963802),(1537,981899631557959818),(1538,8264843959342521901081),(1539,101167351849095),(1540,8265082685865290072207),(1541,792729752087707787),(1543,8265069165717538734161),(1545,12765628834200420999194),(1546,13355924648408021327914),(1547,67707483638684205618266255),(1548,8043492070650799120522),(1549,129204428857510),(1550,15637487750),(1551,106115490054319),(1553,1139547061408899260),(1554,106115221545117),(1555,106115422945455),(1556,9150566931049000927325),(1557,65893947393870761792094364),(1558,1012654900665982928595003260938),(1559,102815746990234),(1560,1094478076094898346),(1561,1094477526137757831),(1562,18777373889419200718953653516160606242),(1563,6491118844266153468700924303376398),(1564,8154424767462272884882),(1565,136903225057464),(1566,9298262511619103187123),(1567,1008923970047057953),(1569,828762948696760467),(1570,1657454962584387632),(1572,129207784317098),(1573,11584825526706189361181),(1574,968375087236792467),(1575,977367990692626566),(1576,11585118260681968443421),(1577,842273747646005278),(1579,8965959894120512241802),(1581,14429143118),(1582,981870484633411611),(1583,86446239585456102966550542),(1585,139104395731128),(1586,1139547611231748280),(1587,8265123242997524987979),(1588,6494042131851214176390),(1589,16242262122),(1590,264946977058585753522872246294),(1593,1982551),(1594,1982519),(1595,911196412064095052748571549750),(1596,1490968),(1597,14631223386),(1598,1491059),(1599,105563720261665),(1600,136355684024416),(1601,711654509138894875),(1602,139100771532939),(1604,963872585442344983),(1605,827014676003959742973000204302),(1606,15704965226),(1608,279803768724178316658479456278),(1609,12322780866295170981919),(1610,869298093987979409),(1611,11806425149670160719904),(1613,11806208974138932191257),(1614,94911671576630870917136430),(1615,73450582451812418142527634),(1616,869298093920878737),(1617,102814874558598),(1618,56826413437437686773571754),(1619,1099011913835569335),(1620,9335043381186522202257),(1623,1067467471634702478),(1624,1094498968694833299),(1625,8043645193034236928064),(1626,11806461196059701379097),(1627,123617277192009961460531234),(1628,1630397080600928330),(1629,123315045737123898500644930),(1630,8265069192108837552161),(1631,106390084321065885076029457),(1633,2069018727022511956627962493747206),(1634,9298086840441269624910),(1635,981871590655615111),(1636,864777996719628321),(1637,792357796324418850233786949664),(1638,8966135553199758000274),(1640,129207784399002),(1642,842261101785858196),(1643,1418650926796947470),(1644,963817601472126993),(1645,4543735173391625697801987450568838),(1646,9335146996967126040758),(1648,981886983952621703),(1650,1139547609419653304),(1651,12765583798204147130397),(1652,1139547611231649980),(1653,1085463728873414795),(1654,1032515439619671655611617468447),(1655,1085489020795486384),(1657,14020088509750865256508),(1658,9335174032310597722319),(1659,37782510941182860168790047),(1660,1099011914909302966),(1662,12214992912),(1665,129758144315567),(1667,794830952076878642830650073119),(1668,1085497266528444561),(1672,1139547611231772829),(1674,623997043402050974995499638963),(1675,842270998598467723),(1676,6040436766),(1677,9298212975316300472413),(1678,129758144512189),(1679,1139547610761838780),(1680,129207784415402),(1681,1094498968694874259),(1682,1139540462795317436),(1683,1116998272986431638),(1684,128106930692230),(1685,13577312604388730609711),(1686,104576031436796394391986205),(1687,1094475326778589318),(1689,777488611213829415970521333810),(1690,123159999938646),(1691,106115422896282),(1692,10551803340134145040398),(1693,1094498969097773234),(1694,102815008776326),(1695,856730678146176996341057290266),(1696,12483739706),(1697,264946674421302480245042307086),(1698,7600896314764337471503),(1699,69291121041790809157195973726378098714),(1700,747786513489713412628992614414),(1701,9298086822845727629327),(1702,14429241434),(1704,12765561280206010277919),(1705,27808651527885493341773846),(1708,106115422748817),(1709,36224383817068255530060829392864927776),(1720,136345280569367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2049199 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4c4338b0f1845 0x45c05782cf05b2 0x24fc1c94031859a 0x75c65d84f50982) (w 0x46402382230caa 0x21c2d385e3008a 0x187c14f80c50c7a 0x1cba023c62d0bce)) (q (w 0x2c0457d804701e2 0x1fec42382fb0062 0x641d18c750f0e 0x2bc11984fd107a) (w 0x12c3d0861f053e 0x1b8c1114031901a 0xa9c07885e3008a 0x2c042ff86490d26))) (q (q (w 0x1ee43c387fb108e 0x1e84119808b18ea 0x2bc14c80c50096 0x1fe150872e808f) (w 0x187c14f8031008e 0x1e8404380af0c7a 0x2ba018c80d0096 0xa543dc404780fe)) (q (w 0x1d3203fc08b18ea 0x11c2f3848300da 0x77400e8023016a 0x1fec423829900fe) (w 0x8cc27e883d0f0e 0x8c4057804b0f42 0x8c03680b4808f 0x20e02581dd003a)))) (q (q (q (w 0x2b621684030c7d 0xcbc00f80250169 0x16c40368169015a 0x53c3a6808300fe) (w 0x140402382fb059a 0x11c408b808b015e 0x8c42aa823114be 0xc435684c10eee)) (q (w 0x20341d186bf073a 0x7e27e883d0032 0x297c27e81991079 0xc455388668063) (w 0xe7400f866111fe 0x9f200fc2310032 0x219c65d85e7196e 0x1fec423851f0a6e))) (q (q (w 0x2bc27e883d0f0e 0x12c3d082330aa6 0x13f441e84c1015e 0x1ba432d86a10462) (w 0x7c0bb861710f2 0x12c3d08087073a 0x20f400c880d0746 0x12b44ae401f89fa)) (q (w 0x19544178bd10392 0x1ac4338848308e6 0x16ec27e883d0bce 0xbf404b86bd04f2) (w 0x12c3d080af05fe 0xc642387fb0f0e 0xbfc01883f1015d 0x12c3d08087015e))))) (q (q (q (q (w 0x120c239812e8063 0x1c2f2860b0ce2 0x232c0628017008a 0xa7c0bb8221043e) (w 0xc432d88791122 0x1fec423852910b2 0x21c27e883d0f0e 0x1e28f804b0f42)) (q (w 0x31400b80450bc9 0xa7c0bb8221043e 0xc604388791122 0xbf4023c3f1196d) (w 0x32ec018865b05fe 0x1fec423800710ce 0x12c3d080af0f0e 0x64406839f0746))) (q (q (w 0x1e00f84fd107a 0xbf43c38847008d 0x219c65d80af05fe 0x211c17e82cd0baa) (w 0x2bc27e883d0ff6 0x13844c6404788e2 0x2264465885900ff 0x7a4022847310ce)) (q (w 0x120c65d80c5002e 0x5dc110821f0ce2 0x21e44488031053e 0x211c00380470cb6) (w 0x1e8404387870ff6 0x20341cf83a30096 0x7c27e883d0032 0x198c04b82fe800f)))) (q (q (q (w 0x1c260891b0d5a 0x211c4068087003e 0x13f441e87870ff6 0x43c02587a1015e) (w 0xeb412040078ede 0x15c405c4017800e 0x6402888e48033 0x10b406f86cd001e)) (q (w 0x1ee41978c1d135a 0x22c05782f518ea 0x216200fc04b09fa 0x239444781170946) (w 0x2034043808b167e 0x14dc43384770ede 0x13f441e84ad105e 0x1554280801f0016))) (q (q (w 0x1e8411a870f0aa6 0x1ee411880af0096 0x207c00b877718ea 0xc6003842f075a) (w 0x128c5658117185d 0x32bc42c88d5037e 0x1ee444782090032 0x22c05782f518ea)) (q (w 0x1e8400b880d010e 0x20bc02584fd0ede 0x1c1d6881f095a 0x11dc00f800b0062) (w 0x20bc29b850110ce 0x1c3c25685530aaa 0x13f441e8231046a 0x207c02587a1015e)))))) (q (q (q (q (q (w 0x10bc3bb8017075a 0x126c397401f800e 0x7e003801f0063 0x20bc5ee89a50e99) (w 0x20f42bf8a131282 0xd4a022c39d09fa 0xa7c1c780f101de 0x1ab4350861f0cfa)) (q (w 0x20bc21d84770986 0x11443384ad0e5e 0xf0c31383ef0eee 0xc411a870f078e) (w 0x2034043801f073a 0x10bc1d6881f002e 0x1e1c423876f000e 0x1e8405784fd107a))) (q (q (w 0x139a003c0fd0096 0x25c17e401783ce 0x5d200fc66305fe 0xc607781130182) (w 0x116331863d186d 0x21c00f86ad0989 0x1fec423876f0936 0x1e841ea80af0f0e)) (q (w 0x20f4087880d074e 0x12c003872f10be 0xa0452f84b509fa 0x1e27e883d015e) (w 0x302a023c13d15e5 0xe9c344404b801a 0x11e411b891a8107 0x25e11c88768117)))) (q (q (q (w 0x14c4121820b1a49 0x2be233851a815b 0xb2a05cc947172d 0xa4c060c26501aa) (w 0xa2c3c940c584ca 0x7645dc40d5823e 0x1f8207cc2950526 0x21c0d1402f805e)) (q (w 0x47447a411380e6 0x64439941158256 0x4be1bc83628233 0x4f61248b311611) (w 0x1c1c41c88ed0ec9 0x6663dd829c829f 0x23120d0c53715b9 0x43a0e4c12b13d2))) (q (q (w 0x75e29b827b1752 0x1efc3508abd1665 0x1f8417381150986 0x1d6c3f287df0e7a) (w 0x45616688cf0b76 0x10ac0f3c5911079 0x209441b87450f92 0x198447f84c305ce)) (q (w 0x233c08a82fb0cb6 0x79c41b4115859a 0x25042bf811483cf 0xee41dd839d0d6e) (w 0x4560eb83bf077a 0x87e2a685cb0b65 0x75c10f82f10229 0xa6467286b6822b))))) (q (q (q (q (w 0x2ed208ac1d7022a 0x75c08a83bb0a6e 0x299420287c6822b 0x1c9c4ab887c843f) (w 0x173a113c7e10f62 0x4542388cf51426 0x75e25b811583ae 0x8e628a837700b5)) (q (w 0x1f0c39f842b0a81 0x23fc2608be718b6 0x200c17d865b0cc2 0xb341738471122e) (w 0x1cfc0cd87370b9e 0x140414c8bdd0e42 0x14dc40385b30b6e 0x9061248b8a8337))) (q (q (w 0x1f6c0cd85790d49 0x64443e419b83ae 0x93611b8a8083af 0x2b6c55a8059025d) (w 0x4cc666427d8486 0x9fe0f98a1a8267 0x129c3ff8597100d 0x6444e342818952)) (q (w 0xa761738b4a850f 0x16dc2648a850895 0x99c6218c568587 0xb6620d8174859f) (w 0x3482019c0330175 0x3d420842f783e6 0x67439143358e2a 0x20521a9c3130e82)))) (q (q (q (w 0x18443b083530956 0xd4e0c28d590626 0xd4c3ee8c3f0b9a 0xd4c333881486a7) (w 0x12ac66c876086d3 0xd4e1b483530e06 0xe0a1b4c3511485 0x13943b5436d9232)) (q (w 0x1d643b2876d0ec6 0x2e221c9c7350ebe 0xeb60f782df048a 0x228a1ddc2ab0b71) (w 0xef611b86c1010e 0x8a21eac87902ed 0x116a1c2c22b070a 0x2cdc61c43ef88f2))) (q (q (w 0xfaa163c2c70ae6 0xfae1ff846501ba 0x13121f8cc770f51 0x4841f743ff8866) (w 0x100e0c5869e87df 0x7bc202cc310ff1 0x263a20dc2e7082b 0x196c43c817700e6)) (q (w 0x62c149829913a6 0x45c15f8d3d0eda 0x1fa420d886303b2 0x106e172874b05be) (w 0x106c20ec9b30ff1 0x1fe220ac415040a 0x345a20ac4151362 0x3ec07f800f1a7a))))))) (q (q (q (q (q (q (w 0x64453640fb882a 0xb2c3b682cd022e 0xa6407680fb058a 0x1fa40f78415051a) (w 0xaba07dc72d0552 0x7bc16280fb05be 0x272207dc415051a 0x7f455d80d909be)) (q (w 0x30400742cb83f6 0x3ec20a8c330596 0x27042c9881c81f7 0x3ee07d885f082a) (w 0x3ec0fd80510839 0x10544ac80fa882b 0x3ec0fd84050416 0x10164b5877281f7))) (q (q (w 0x1cd43a186f10e75 0x20b409587d0882b 0x107629b895a8837 0x9140f782df1949) (w 0x46c66b442b984e 0x1644003444398a2 0x119e1e9845c88cb 0x33ba24dc65b192d)) (q (w 0x131c38444a190e2 0x131e23286a50fca 0x3a273ca290ec9 0x129c08344fb8112) (w 0x144557879a8a37 0x2cec1018251013a 0x841338791184e 0x13ec0e0409d851a)))) (q (q (q (w 0x131c53e45418042 0xd1c68a44c7859a 0x99c54a85050636 0x15c61248228868f) (w 0x40c2ccc26714bd 0x56c0df459f9772 0x83416485d50166 0xb9c00c8203041e)) (q (w 0x56c1288bc882b7 0x83c18881bc82b7 0xb9c4408bc914e6 0x536436814c8623) (w 0x20b22d3c3ab1371 0x94418444bb8976 0x61418683f70b77 0xbf44848cf28b9b))) (q (q (w 0x1c4c52d88108baf 0xa722edc8630e66 0x12cc352429d892a 0x20a40c580790946) (w 0x31ac3a387e50e12 0x85c12a846514be 0x13409a847102de 0x175412081170286)) (q (w 0x14dc17381f5190a 0x314c2cf826715ce 0x12560fd85708317 0x99c0c5820100fd) (w 0x994627407f8b3e 0x30ba0c5c59f0012 0x17e40304571826a 0x5640e684c306e2))))) (q (q (q (q (w 0xa8c150861311fe 0x65437786ed021a 0xb6c2e18aa516ee 0x1ca441b87470912) (w 0x1f9442a87811086 0x3b406384fd08ca 0x16dc2ba8bdb02de 0x314c01d818b0ae2)) (q (w 0x1254133807f03ea 0x186147859f051a 0x1d1c38482db0329 0x166203fc7e510aa) (w 0x18603081018202 0x1f8441d862f1a55 0x7ec147822e821b 0x131c57141598b3e))) (q (q (w 0x564028809d0112 0x4042cf800901da 0x1734133806101f6 0xfb204ec101051a) (w 0x129c04e40fb8802 0x4042cf8009020e 0x2ca204ec16f04ca 0x167c0638497026a)) (q (w 0xa340c283050202 0x17341468061068e 0x32120acc28d0202 0x24627418b826a) (w 0x1da45e9874686e3 0xfb62328c6b1052 0x2d43528b5b0312 0x8541a480510286)))) (q (q (q (w 0x82418f82c9041e 0xe042db857f0a76 0x2740c583710b72 0x9942cf80610202) (w 0x175456d828d04ce 0x2be10080ae8313 0x1db442b84a31059 0x20e425188248803)) (q (w 0x10062008a270eca 0x21c3b68a270ec9 0x30740ad44018802 0x200c49c828d04b2) (w 0xdfc10b82310802 0x1440a1804d093e 0x56400482c9022e 0x11c42dc84f70afe))) (q (q (w 0xdc42db85c9015e 0x27410c818b0312 0x404132828d00c2 0x3212057c2670b3e) (w 0x2be2cf80af0582 0x2df20acc1f5042d 0x283449c861b12c6 0x202c408880302ea)) (q (w 0x1841a3415b8ebe 0x2be0578189851a 0xbf20c5c4e70ed9 0x151c12cc7e91766) (w 0x186c43c89630cb6 0x40428d80ae8583 0x2be132859f0012 0xdc600484ad020d)))))) (q (q (q (q (q (w 0x3ee53180fb0b6d 0x20dc3b4808707d9 0x138428b86a508ca 0xdc42db83470b96) (w 0x27405782bd04ca 0x99c2cf8101051a 0x18ec3ad437f80c2 0x131e3b6875f0eca)) (q (w 0x20ec3a586b51059 0x21e424d87e089cf 0x200224dc29f0ef6 0x126c39f88030d6a) (w 0x22c3b1449b89ce 0x1db43b2875b0e6a 0x62417181d50936 0xb34076837f085e))) (q (q (w 0x40404e80af06e2 0x22e132859f00c2 0x6263b28ba1098d 0x1f921bfcc910d49) (w 0x21e4232865b192e 0x11dc1bf429f853e 0xa7c40888011006 0x13dc2e681890ff2)) (q (w 0x22c17082e9152a 0x2bc16680ed06e2 0x167c0308101013a 0x146c1338265051a) (w 0x9942cf80090202 0x2762248ce48117 0x175a057cba10ec9 0x1dcc3b18189846e)))) (q (q (q (w 0xa7e3b687650eb6 0x200c3ed81891001 0xa7a0c4c80b1022 0x1d6c39a877305b6) (w 0xdc65b587e085c3 0x1d6c3b980af0aad 0xdfe3b6875f0eca 0x11260c280b1119d)) (q (w 0x4d60a1813512c9 0x40404584b3020d 0x22e132859f0012 0x406100898716fd) (w 0xd12100c267021d 0xa5224dc00900ce 0x12b41f644c783ba 0x11943528a5f106e))) (q (q (w 0x23944b385530792 0x1cc1338b1f04aa 0xb2410080a100aa 0x20a2029c05300a2) (w 0x1a9463587690946 0x50c08b813508ca 0x261c1e4c4fd026b 0x83c5ad82c909c6)) (q (w 0x31c0fa82550416 0x17415f815889c7 0xf34595853900d6 0x138c27e81bf0936) (w 0x2c7c0fa80530682 0x131c10082a902de 0x176133808b0012 0x2d427e8b5b0269))))) (q (q (q (q (w 0x154c60e88e5042a 0xaa406380090aaa 0x1ae0fa84e116ea 0x82c5ad83c90591) (w 0x13845ba806b04aa 0x2c7c0fa80c700ba 0x131c154816f00a6 0x99c10080090116)) (q (w 0x11941f6883680a7 0x113425686a500bb 0x99c1e88c3d0b6e 0x1cc280855309fa) (w 0x236c5848a9511ca 0x2c7c1458b8f0492 0x14c0fd8ceb092a 0x14e100826504ce))) (q (q (w 0x1ae13380d5080d 0x3563ee84a7005d 0x77209ac3a70219 0x14e029806b0012) (w 0x129c256811300b9 0x119452f86a50ed2 0x1384080406b963e 0x99c100805300d6)) (q (w 0x1e6a029c26701fa 0x23ea035c26717b6 0x944188415984ce 0x32020acc1590f22) (w 0x99c0b7893900d6 0x5f451d406b8856 0x6bc50041fb9672 0x1ac0ac81fb0552)))) (q (q (q (w 0xaa4497406b85be 0x12cc401415980d6 0x187c0bb88b9010e 0x2e4426d850f0d7a) (w 0x45c3178589107a 0x20e43b2818503d2 0x34dc5cc817d1272 0x1ac16f82c503ee)) (q (w 0x331c50e41af82b2 0x17544f083751832 0x5f4104893108c6 0xb7c1628d371732) (w 0x6ba0bec06b0856 0x80c104817d12b6 0x1ac0ac82df058a 0x1ac49c883e80d7))) (q (q (w 0x1ae215816f02b2 0xf625684b30079 0x17442ea85811186 0x15ac22f878e82b3) (w 0xbb40ac417d8dca 0x1724075866e82b3 0x12c349856d0dd6 0x6f429884df001a)) (q (w 0x914104822b0302 0x54c04f41af9246 0x8241158181035e 0x1a4a0d7c923048a) (w 0x3c26f88c31a46 0x76411581af0112 0x2f0429882090516 0x5660ac8bed048a)))))))) (q (q (q (q (q (q (q (w 0xe9c0bb85f513c9 0x1d3c407811b17a6 0x246039868f0122 0x6be51484ef0105) (w 0x17d4095835114b1 0x54c40741af835e 0x1dc40488711035e 0x216c11580730302)) (q (w 0x14c4104886110a6 0x1ac3ea851f0a6e 0x5644918185048a 0x1dc434688308123) (w 0x12420a9c4b7095e 0x54c3b884b913d6 0x7cc45541af9042 0x20c43a7822b09ca))) (q (q (w 0x6bc2588a250302 0x1ab430f8153101e 0x1ac3ea88610982 0x1cc44918185048a) (w 0x22940ac882108e2 0x17542e88581007a 0x127a0acc2ed0122 0x5644e28623091a)) (q (w 0x2442e885d50816 0x2dca048c24505da 0x1cc42fa89eb112e 0x1dc40c684ad1042) (w 0x205a0acc8310962 0x17d41d4807b01ea 0x6140da87110e62 0x20840ac874f1242)))) (q (q (q (w 0x12bc2568771101e 0x54a0acc8310962 0x12cc41088a51386 0x1dc40958653101e) (w 0x6d40d687110e62 0x56423b8921030a 0x244434806b0faa 0xfcc2ae864682a7)) (q (w 0x11dc5818aa5019e 0x1a8c33a418d85ae 0x28c432830f14a6 0xb5c23b8849019e) (w 0x1cc2051c25b0242 0x1a7430981550212 0x33e0908ce71aa6 0x10ec25980a3101d))) (q (q (w 0x1dc0678731114a 0x21a416b84770ee2 0x28e03587d50e9e 0x28e05184b51149) (w 0x28c5b9818d0f79 0x48443482d70506 0x28e03587d50e9e 0x1d3c051819d0e61)) (q (w 0x1f54434815902a6 0x3282051c09100d6 0x1bd45ea808f131e 0x614490408f830a) (w 0x33e0b7808f811e 0xc241818181131d 0x137c5c84109848a 0x15f4115828b03e6))))) (q (q (q (q (w 0x22c40514153848a 0x1a4a0acc06b02de 0x28c4c7830302a6 0x13020a9c2450122) (w 0x231443c86a110fe 0x28c0a980730b16 0x24720c0c3151136 0x21e435083610966)) (q (w 0x11dc4b2840d0d1e 0xc54048806b0302 0x5640a9807308a2 0x230a048c16f019e) (w 0x28c067c58b1a9a 0x54e2a985828147 0x2440514159873a 0x305a051c2190123))) (q (q (w 0x263c0848309184a 0x6061228ac70552 0x130c40883a710c5 0x21520cec5c3031b) (w 0x12b42cb8a9f0912 0x15d40ce8ba7116e 0x105c1c841af977a 0x131426188b7198a)) (q (w 0x1cc1098553073a 0x1a0430b86e9035e 0x309443c86a10c36 0xaa45f6808f059a) (w 0x6041228ac7131e 0x34e43b940a38146 0x1eda0c0c7d70ea2 0x1d520d7c39d0aa6)))) (q (q (q (w 0x2f642328597038e 0x34e43b481af0986 0xb340848c25048a 0x12244c780730426) (w 0x1f1c2568c88836b 0x6d43ac8b2502f2 0x4244c780730302 0x1c520c0cbed184a)) (q (w 0x317c25687ad01ea 0x1cec39a817702f2 0x4244c780730302 0x263c0478c17184a) (w 0x2b1c61283090212 0x28c122806b0552 0x2ef2047c2190122 0x165c69a40918d2e))) (q (q (w 0x30242a9809112ca 0x1cc69c86170dd2 0x1d140c28765106e 0xb34109898f1082) (w 0x2fb461283090212 0x1f2412282a9158e 0x23c444806b011e 0x2462598814811f)) (q (w 0x12bc40140a38b2e 0x4264428411104a 0x20944f589131295 0x1c9c40a87450eca) (w 0x3d404841818f92 0x2463c688851006 0x22f4383886b0f29 0x12dc40186951082)))))) (q (q (q (q (q (w 0x6142dd41b583d6 0x1d9404b80910e0e 0x6d60f58727036a 0x1964383868f0e89) (w 0x12b43b28815012e 0x17ac0da88250962 0x193c3288639091e 0x25e39381eb0c42)) (q (w 0x186c12186811555 0xc341758109158e 0x29cc0de8707181e 0x21c41d87c90552) (w 0x1ac0b784af1006 0x1d94256881501ea 0x42604787270962 0x1d1417684431081))) (q (q (w 0x424128868f0606 0x200c40a808701ea 0x12c425784ad0eca 0x23c39382a902de) (w 0xc320dac06b0f92 0x17ac04881850b76 0x5b409582b70ca2 0x94458e41fb8e4e)) (q (w 0x4840e785ee8403 0x5fc03e8745052a 0x29cc383886b035a 0x1d9425b88030402) (w 0x20e40da882503f6 0x20ec3e482a9012e 0x25e035808f02de 0x17541bc857f093d)))) (q (q (q (w 0x20e442082430f3e 0x1d1403e8d4305ae 0x6b44128803181e 0x8c416684b1096e) (w 0x4861288707041e 0x21042b285bd13f1 0x73c2ea8bdf17e2 0x18e4378822108e2)) (q (w 0x186c1a6894512c6 0x24412185170c2e 0x8c40c28727029e 0x1d9403c8203041e) (w 0x20ec15483050242 0x1ac047816f0f92 0xb3456382510e0e 0x205453b88388123))) (q (q (w 0x12bc25681091006 0x1d9403c8091104a 0x61412887070242 0x5bc1668305158e) (w 0x1c9c03587c90552 0x28aa048c83b011e 0x24404b825b011e 0x2cd441c40918552)) (q (w 0xa5403e8967039e 0x5fc4018b2b0e0e 0x23c0b784b70402 0x25e166806b0f92) (w 0x194404385eb1a71 0x1d945908c511006 0x154c515825b012e 0xbac10987451532))))) (q (q (q (q (w 0xc241818841030a 0x1f24048825318c6 0xaa4047806b02de 0x784047816f1272) (w 0x1d12035c08f02de 0x20e44208803151a 0x23e4b287c9104a 0x1d2c3b680870975)) (q (w 0x2a0a048c80b10c6 0x242c43c811d05b2 0x165c32d8769012f 0x2be41fd8a048213) (w 0x18343738155093a 0x1da4421811d012e 0x274c17e81e50f02 0x16342cb859305b6))) (q (q (w 0x165c08487e508fe 0x192c26f8132812f 0x104c54f82e513fe 0x25c2288c7304ce) (w 0x486123816e8213 0x1f34209810916dd 0xaa44cd41098b2e 0x93c26b805e8267)) (q (w 0x4cc26a81b9153e 0x21cc2cb8b6f0896 0x11fc54f405f8826 0xc2416681b90b86) (w 0x292c1228575158e 0x2dbc43982a900be 0x170a02fc6e90826 0x3846288a8302ae)))) (q (q (q (w 0xac454f824f08fe 0x165c2c9859b0826 0x2514488860f0b1a 0x4ac4e386170dd2) (w 0xb340a48a2a81c3 0x17c07081b9060a 0x1ca44e386171222 0x4ac5b782b10552)) (q (w 0x21cc2cb8cf7106e 0xc8c1ab405f8826 0x170421a850b083e 0x11ec23e85770ce2) (w 0x141ed8d5108ba 0x179c26e867b0dae 0x2b5c56c8aff03ca 0x251437486910cb6))) (q (q (w 0x271c30b861910f2 0x16342c9859b01ea 0xae439482d30256 0x4ac42187f70f02) (w 0x165c02f87e505a6 0x98c3208648800b 0x3dc0f28273054e 0x22144e38ad715b2)) (q (w 0x194444e85eb0cb6 0x16342c9859b000a 0x165c02f87e50256 0x17ac4e38728800b) (w 0x4ac00282b70ca2 0x165c02f87e505a6 0x17f442a85970ed2 0x17e20980058b2e))))))) (q (q (q (q (q (q (w 0x3860dc82ef1401 0x116c20a82d71065 0x185c4888945056e 0x1aa07bcc5d18be) (w 0xd1c51541338502 0x22c14a41498552 0x5560118224829f 0x1dca0abc2051365)) (q (w 0x5dc3b187350f3a 0x5fe32d865d10f2 0x1fbc0bb879d0c2d 0xbec3ad873d0fbe) (w 0x2d24007417f82fe 0xa7c30e8764835b 0x55c32541b58eb6 0x786104826e82af))) (q (q (w 0xa420fdc8af10b5 0x18d4111414f829e 0x5ba112c0870403 0x15e42b5424f8d82) (w 0x5f601e817c84df 0x6b2139c18713d5 0x2b413e41ad8932 0x9f65c98bbe815b)) (q (w 0x194a14fc16d1105 0x7145614197832e 0x37e06f853e854f 0xb1a0f0c1e10a79) (w 0x29ec41242bf9a76 0xb6603e85a6858f 0x31a2182c1fd0455 0x7541704309848e)))) (q (q (q (w 0xc3e1bd836485c3 0x345a188c48b198d 0x5740bc41438286 0xc5617385d282bb) (w 0xc8e22e85611829 0xd0603584a710e5 0x20c461480b710b5 0x2de434874f0e22)) (q (w 0x1cc043896102dd 0xd5e62e8980868f 0x1ca21b0c21d0681 0x13441b043658b2e) (w 0x614252805e86eb 0x206202fc3610366 0x97c2ef4379894e 0x1240f682a70c62))) (q (q (w 0xb3415c82b7038a 0x8fc2748521158e 0x258c5b285450462 0x185c30d83291222) (w 0x290452c830b148e 0xb6403d83ab0682 0x12b462e40498266 0x208a0e2c1b90f5a)) (q (w 0x6140e28049094e 0xd0415485b909ee 0x12425387028093 0x6ec1ba805f06f2) (w 0x129c3b0404986c2 0xd840d9805f0092 0x1f1405c84108093 0x1d6403d84a71912))))) (q (q (q (q (w 0x4cc02486fd0f9a 0xd840dd81b3030a 0x1242538b788093 0xaa461381488093) (w 0x297a024c0490682 0xbb4563405f888a 0x284205cc3410092 0xd0415488cd17da)) (q (w 0x77418885d48267 0x80c5f6820f155e 0x53c10e82e30366 0x38415480b90266) (w 0x12603583410092 0x295a05ccc4d14bd 0xe2c4128c670256 0x4ce2c8883681c3))) (q (q (w 0x1c243a38489032d 0x52642a895f0ed2 0x154a0d9c2530091 0xd04563821309a6) (w 0x12403583610366 0x16dc2bd83c48093 0x82c2a983c10896 0x2d0c37b406b8426)) (q (w 0x17ac32d840d053e 0x2d6c15b8651113a 0x1bf40ca87588367 0x77414a80ed0366) (w 0x7040b1811719c2 0x28ac12d84b5095a 0x5bc024802f034a 0x1c245858806832b)))) (q (q (q (w 0x26c53585970f9a 0x1adc0d28623032a 0xbc0758627063e 0xb345e3857b16ea) (w 0x82c2a98211040a 0x9a403582f30426 0x1245158a1102de 0x2c14210844c834b)) (q (w 0x86c1c741b38ad6 0x17b433e8ad9056a 0x131435686a10cc6 0x215441b87cd100e) (w 0x11b460141bb8b2e 0x6ec0c2816300b2 0x2cac22084090626 0x14641a683951152))) (q (q (w 0xe7401781b309be 0x6ce217816f0092 0x2f320ddc0510935 0x1f843f387bf1326) (w 0x22fa0e2c7ef0fbe 0x21c40d941ed800a 0x96c1088205059a 0xbcc109820b0aa6)) (q (w 0x1245158a1100d6 0x1ae28081a50b6e 0x12cc0d480630d49 0x297c3948829096a) (w 0x12fc356861f08ca 0x10bc2168a5e80c7 0x22c4b280fb00c6 0x78c024802f04ca)))))) (q (q (q (q (q (w 0xb943cc816f03ce 0x1e6427e814f139e 0x82c2a9839d00d6 0xd62031ca2b0426) (w 0x82c2a8406b873e 0x28e2031c0630426 0xb9c508892d0942 0x18e109820b00c6)) (q (w 0x20dc40389771129 0x1242cb86430fca 0x167404d88cf0117 0x15ac134800f0842) (w 0x189c28c84df0ada 0xe7410280491152 0x133c2a885ab085e 0x3ee109820b0aa6))) (q (q (w 0xf442b780891a5d 0x133c1cb80fb07fa 0x15442d580730aa6 0x1c1a07dc2130416) (w 0x76407d40e181c2 0x18c1028b090452 0x189c04f40fb8416 0xa3c2b9414f94ba)) (q (w 0x15ec0a7800e834b 0x10b20a7c1d90b6e 0x10a45f441a5834a 0x201a0d2c5b7034a) (w 0x22c20b861b12aa 0x3b42fb81790b2e 0x12e42378be30526 0x137c31181a50136)))) (q (q (q (w 0x15418f83c5119e 0x33ac2ce804b11b6 0x15ec46b897d029e 0x2a6402480fb0b6e) (w 0x2c24039822903b2 0x18c2a9839d040a 0x3a045c20b0426 0x22c13380c50f26)) (q (w 0x82c102822903b2 0x2e4007408b80c6 0x18411481d90173 0x82c10280610f26) (w 0x3e2030c08b00c6 0xb9c030829300a6 0xee404f406180c6 0x297c06f8ad10786))) (q (q (w 0x84c2a98a991612 0x82c102822903b2 0xa4c138800d00c6 0x22c07e808b00c2) (w 0x3160e08b2280c3 0x1a94075816300b9 0x254438854107a2 0x2e40068ceb0096)) (q (w 0x1cc0ec82110092 0x145c0308229051e 0x2c24045855309c2 0x82c102821300c6) (w 0x24e0498b448097 0x184049805f0095 0x18c1028b090116 0xbc402e819a8097))))) (q (q (q (q (w 0x13f42db83d10b0a 0x145c03080930096 0x2c24039808b09c2 0x81410980490aa6) (w 0x2e2025c0630416 0xa3c0ec804b0112 0x81458480610452 0xe5c10580630116)) (q (w 0x18c1098b090aa6 0x78a025c20b040a 0x20e2025c04b0116 0x1c340f586091a36) (w 0x185c48886e90572 0x356c3ef405d82ee 0x17202fc82b1002 0x8d46a140618256))) (q (q (w 0x1dac3ad875f0dee 0x233c5ad805f00c2 0x1860248b5480bf 0x229a031c3830eb1) (w 0x317462f85eb1382 0x2594031894f0662 0x35425a84a70966 0x22625680490826)) (q (w 0xcc462e84df00b9 0x7544b28063129e 0x104c06a84ad094e 0x12cc25a804902de) (w 0xa6449681fa80bb 0xae417d842503d6 0x12420980d5114e 0x175428f8ae08127)))) (q (q (q (w 0x196c04982cd05a2 0x21e42f589110d72 0xdb462e8c5f0c2e 0x75401e84ad0966) (w 0x104c06a84a7096a 0x11e40b940938092 0x1d6464181eb06a2 0x1d8c3b2876b0e6a)) (q (w 0x24c02e40958ebe 0x5bc20980d5012a 0x12b425a84a70092 0x2e545f9405d8966) (w 0x33a43a587450e7e 0x15ca049c2cd05a2 0x229c12d842909be 0xf42598093056e))) (q (q (w 0x129c02484b503aa 0x1f6c65982768127 0x182204ac7df0fc2 0x253c05ccd3f09be) (w 0x1a8404a809312ca 0x17ac48889450dd2 0x317462f861710f2 0x754259839306da)) (q (w 0x12b42538049096a 0x251437480b88127 0x317462f86171222 0x2e60af8063129e) (w 0xb5c12e835f0b85 0xe7c21e84390026 0x200439287430f5e 0xcdc3be87f5104e))))))))) (q (q (q (q (q (q (q (q (w 0x1d24251873e8027 0x130400982d505ae 0x1ba43508d3f0986 0x185c43c82c7128a) (w 0x156404a8c5f0092 0x1c9a009cc5d12ca 0x18a07ccbd5180a 0x2e4009c0f90026)) (q (w 0x342437b406392ca 0xe741d4851f02de 0xb5c5c38a2d0662 0x1cd43ac8c8306a2) (w 0x1d8c3b2876b0ee6 0x18e4b280630ebe 0x2e63b28a030ee1 0x2e407dc5371471))) (q (q (w 0xfbc1c9890b0d42 0x1d7c3b583510562 0x1d8c3b2873508f2 0x2e407d876c81fb) (w 0x26ca05cc7651786 0x144408b892903d2 0x62c27c876881f7 0x53e3b687710ebe)) (q (w 0x163c3ad80490ead 0x57e2ea82cd196a 0x1bcc1a880fb0eb1 0x53c294876b01fa) (w 0x1dc421e815f0a3e 0x198c48589691442 0x1d7c05c86ad0d42 0x1d8c3b2873508f2)))) (q (q (q (w 0x1d6c16d85a08173 0x11e43b889290092 0x1084653875881f7 0xa642ba85b7038e) (w 0x11e45e6894d1546 0x12b43b184a70eca 0x1cd4024875b05b6 0x29fc24e40fd896a)) (q (w 0x1a8c33186e913a6 0x15ec074414f8d5a 0x223c31f84df07c2 0x1db41ce83a90dee) (w 0x10bc0a78bc30986 0x1d7c024875b01fa 0x2e43b980fb08f2 0x1cd42598bd5007a))) (q (q (w 0x12b43b184a70eca 0x12d45a984b50e2e 0x154c60185188173 0x14b40f988db0492) (w 0xb4c6838ad881d3 0xb4c19288c681f7 0x53e0808baa81fb 0x262c0afcc490455)) (q (w 0x8e4101855282e7 0x1fa0c5cb510a56 0x1b5400c80770b16 0x12407680b9006e) (w 0x5a4136842d02de 0x261c080832f0456 0x82458a80091316 0xf2c10a820f0426))))) (q (q (q (q (w 0x286412d803d096a 0x15ac20784a71536 0x12cc256805b07c2 0xc6c37580df063a) (w 0xc7402d852d160a 0x31a03fc4ad0966 0x1eba0b2c18502ca 0x18aa079c72501e6)) (q (w 0xe74283419b83be 0x21d20d2c4c3025a 0xd4406441b39432 0x33c445885508ee) (w 0x171c35140cf8b16 0x11dc09582d3034a 0x22d4067883110d2 0x226c55684871156))) (q (q (w 0x124133888918fe 0x129c25a84b30366 0x15d43758a190636 0x12b403f83e10ad6) (w 0x106469f407f9536 0x1340b540cf8ee6 0x1720a3c14b028e 0x69605c816f010e)) (q (w 0x6940178b770e7d 0x204425384b302de 0xa943ea41b3834a 0x4c05c41c78e3a) (w 0xbd425684a70966 0x16ac2164013896a 0xb940b441e38ad6 0x27d416441e780da)))) (q (q (q (w 0xb940368207061a 0x45c0c2817683f7 0xb940fd816902d6 0x86e517816e83f7) (w 0x11dc22c89150a45 0x175210ec8011022 0xb1211fc2e7158a 0x1a64172848f1972)) (q (w 0xd44345845d12ca 0x210441d87a31072 0x1c1212ec8251006 0x1bf437f87131206) (w 0x1dcc481875a84bf 0x1f0a132c7630eb2 0x9c63af88010256 0x58e0c2816317a9))) (q (q (w 0x3da13bc12b1825 0x702154c44f16b6 0x5a40b58051016a 0x204419985a0856b) (w 0x6940ea80b913ee 0x12d42598965011e 0x124253816f005e 0x3ec3e1408f895a)) (q (w 0x2c8a163c8011006 0xb560c2830d0376 0x1cfc3908479146d 0xbc4008803101e) (w 0x12b4259816f034a 0x1a2a16cc049094e 0x1f3c3e8873b023a 0xbce3e187c70fae)))))) (q (q (q (q (q (w 0x3174326894f12e9 0x25940ea839305e6 0x74c1608c5e85eb 0x11244368b5b05c2) (w 0x262c03280eb02d2 0x2c540068101130e 0x83c10482150606 0xd2402d851f0426)) (q (w 0x13dc28283191876 0x258c53741d382de 0x2f0c35086a70cfa 0x1bc10a805a8583) (w 0xb862598b5e80df 0xf425684b303a5 0x16b425a84a700fe 0x115407941d387ca))) (q (q (w 0x1b4430f817702f2 0xd3428a851f13fa 0x3cc23b84188623 0xe9c188815d137a) (w 0x5760578b6716c2 0x5745b082c116cd 0x129c25a84ad05c2 0xb060f9838482bb)) (q (w 0x1fa2188c2031891 0x218c41687d101fa 0xc4618882c08627 0x13bc3d941d383a6) (w 0x2d9c30f808311be 0x13143568b5318f2 0xf9c06f85728107 0x2dec49f8bc2864b)))) (q (q (q (w 0x21c5af432985c2 0x2e4199c3290663 0x58c0b48b6712ca 0x12cc0058ce101d6) (w 0x129c03f803d095a 0x5720b1c4b502de 0x160c21782e10106 0x2d41928b5b061a)) (q (w 0x58c0528037001e 0x8e402d834d0632 0x81c1048b61157e 0x7dc101820503f2) (w 0x12cc25a816f094e 0xccc5b04037895a 0x259405c818516ce 0x3ac1dd8169060e))) (q (q (w 0xd340278ad10426 0x145c624800d130e 0xdc58a851d16a2 0xf40e9831102de) (w 0x129c25984ad00fe 0x7dc58a408390ea 0xd5c20a40a58202 0x21b431b88dd128a)) (q (w 0xc6400d8b5b029a 0x5944b280b9037e 0x5a411c805b069a 0x81c1048abf0296) (w 0x7a4101820503f2 0x12d4024816f007a 0x348c05284a701d6 0x12cc256807f0106))))) (q (q (q (q (w 0x106c3548270829b 0x18542ed415d92ae 0xd145ad815d02ee 0x5a44b280b9037e) (w 0x13c28f821302ca 0x244c3898b069a 0x2c5428e85171892 0x3ac01780a5029a)) (q (w 0xf425684b302de 0x12469184a700fe 0x2102027c4b50106 0x1ba435085bf031a) (w 0x5da052c61710f2 0x145a0a6cc5f1352 0x129c052851f03e6 0x7cc0af415d8966))) (q (q (w 0x2e40ae814d00e6 0x12cc256804f029e 0x57e4c3814a82bb 0x129c256896502b9) (w 0x704037816882bb 0x5940ae406f9646 0xf425380eb00de 0x12d4691815f00fe)) (q (w 0x12cc256814f05ee 0x13e0418049009e 0x12b40f981731629 0x99c43a40838966) (w 0x21e45ad814c829f 0x2e40df865b0936 0xa6403781651996 0xa54024802f0426)))) (q (q (q (w 0x77467c85171892 0x4044c3898b03f2 0x129c21480eb0012 0xf9c03f84b3095a) (w 0x15d4041816f0ad6 0x1be25a803d009e 0x2e40df801b0551 0xd340b2831912ca)) (q (w 0x12411c805b02d2 0x80c1038ce1157e 0x3c0fb80370412 0x5bc0378b15040a) (w 0xf4c1f380eb0106 0x15d42b6856b04b6 0x12d425684b3009e 0xde03f803d094e))) (q (q (w 0x13e1f3826b0ae5 0x12cc0c5852d00b5 0x56a01bc037095a 0xc5c405406f84e2) (w 0x200c4048811197a 0x21c6a287f1100a 0x406189883a8107 0x56e0c2814702c9)) (q (w 0x1e8a0aec3b11391 0x1ba42ee85c1074e 0x196c32e870d0cfa 0x4040c48c97077a) (w 0xdfc15a8083059a 0xcbc16a80690676 0x1f320afc321001e 0x13c4414884d0002))))))) (q (q (q (q (q (q (w 0x404126818911d6 0x5a4041839d059a 0x704038837f0032 0x94591831f030a) (w 0xbc0af8ce1065a 0xf425a84b30ab2 0x12414184ad006e 0x348c03f80eb094e)) (q (w 0x940074001867e 0x40b78bef045a 0x15d42d782f5085a 0x12b4259856b113e) (w 0x348c01b807f094e 0x96c0ae84b50092 0x614a8299052e 0x1cc04680c50125))) (q (q (w 0x2fbc116800f0296 0xf425384b5095a 0x4d46a440198092 0x8dc126889112c6) (w 0xbec080865b0cbe 0x5a40c282cd06fe 0x28402e806d0176 0x12cc670802d00e6)) (q (w 0xa5414c803d095a 0x129c25a816f005e 0xe9c16340258092 0x25fc368870d021a) (w 0xb3411b824d008a 0xdfc15a80830202 0x11602482d500d2 0x11404980830809)))) (q (q (q (w 0x5bc0178025001e 0xd241a180eb0032 0x12cc2d989ab09ee 0xdc03f803d095a) (w 0x12d40248d23094e 0x109c21082950532 0xa5c0ae800117c6 0x661a588ac8003)) (q (w 0xa540248001055d 0x81c0b480628003 0x8a40a58073040a 0x222012cbef045a) (w 0x233c0e08b5b1646 0xf425384b50966 0xf543ac40458092 0xb3417d805f0cb6))) (q (q (w 0x1745918117028e 0x233c0e08b5b073a 0x5bc017863f0a4a 0x415780eb004a) (w 0x1fc01e84ad0966 0x12469184a7006e 0xa5414c815d096a 0x2d6c0b5805c8003)) (q (w 0x82c12a816f0382 0x129c2598249041a 0x3ac25a8049007a 0x21e44fa8168804b) (w 0xbfc041865b00ba 0x12cc0b7802f06fe 0x124253803d095a 0x5ac049405f896a))))) (q (q (q (q (w 0x8bc12380730382 0x12b4075815b00be 0x12401e84a7096a 0x80c105820d0462) (w 0x1440a5405f804a 0xa6402f80008113 0x348c01b807f052a 0x16f42a3400182ba)) (q (w 0x29c20089630e1a 0xa7c11b861b11e6 0xbc1bf80870202 0x8bc31f816f00de) (w 0x52c02b80890382 0x56c0b4816b022e 0x52c59140578092 0x17e03680690382))) (q (q (w 0x1cc47982370201 0x19401781b505aa 0xd0c0b78195165a 0x82c10285050452) (w 0x17c02b82cd0116 0xdc01e84a70966 0x57425a8049095a 0x15d469180eb01da)) (q (w 0x16e460e84f70ad6 0x227c2128573051a 0x4081807f0852 0x12cc031809280af) (w 0x19625384b5095a 0x69403280731619 0x24444a280cf1a66 0x2e40ea821f0c2e)))) (q (q (q (w 0x15cc12d805712ca 0x57400080ed0852 0x12b401b84a70966 0x15ca000c4b50092) (w 0x300202bc28f0852 0x193462e82ff129e 0x2c2411582f30462 0x1240ec800f03e2)) (q (w 0xf4c2ba82990366 0x12cc2b9856d0526 0x259400080571a46 0x12425a81d5095a) (w 0x19403980b9094e 0x16945564069806e 0x8c4331896304b2 0x8ac35686a70b06))) (q (q (w 0xc240f889891612 0x23c03b81d9001e 0x10845f185b71112 0x75425689650966) (w 0x12425384b5037e 0xa2c12d806500e6 0x31744a7897280df 0x8ac17982310c9a)) (q (w 0x7c400740779612 0x1de02481d900ee 0xbc5ad863f0105 0x227c2ba807702de) (w 0x1a412d806f0ad6 0x12cc05c806500e6 0x4691803700fe 0x12d40ea84ad12ca)))))) (q (q (q (q (q (w 0x722032c4a70092 0x20cc3eb885d06a2 0x263a034c8110ee6 0x1be0b58b230112) (w 0x8ac0b481f10295 0x17c1238077931e 0x76403781c109f6 0x24f2037c04900be)) (q (w 0xdfc0418101046e 0x2c8c16681850117 0x3384022863f02d2 0x5bc0ee802f0012) (w 0x12b4259805f00de 0x1242538037007a 0x19400081cf096a 0x116691807f01d6))) (q (q (w 0x82c109895b0115 0xbc6708169059a 0x17c037816f03ba 0x222463f81cf0092) (w 0x12cc03280eb008a 0xdc03f803d094e 0x12d40248d23095a 0x89410e40458002)) (q (w 0x1544017837f04ba 0x80c103816f0892 0x55400e81e90412 0xb940078c3103b2) (w 0x99c0e78049163e 0x331c3c981dc80bf 0xa642d6805f028a 0x161c14983d3022e)))) (q (q (q (w 0x99c4e481570aea 0x402b80451376 0x12d425684b31a46 0x601b807f094e) (w 0x1f6a022ca8116cd 0x1f7c3f78477144e 0x7fc2c180450fd2 0x159c27b85b70532)) (q (w 0x12b4568842d0696 0x129c1e784b5119e 0x10841a540458966 0xc7c022889f0a06) (w 0x83c16283cf0712 0x28bc1208231041a 0x12cc1d68b8b03de 0x1164c7803d094e))) (q (q (w 0x83c12383cf0031 0x9dc079405f841a 0x1a8462e890b1562 0x130c1798b5f191a) (w 0x1a3c5b089650172 0xf3c05881850776 0x8241038019073a 0x12cc09e805f070a)) (q (w 0x66256803d094e 0x3174326894f1a8d 0x2e426182f30d46 0x2d8403b858312ca) (w 0x12d4224803d01d6 0x129c4c785ad183e 0xd0c1c28207016a 0xf4c21080190a0a))))) (q (q (q (q (w 0x15d42c3800b165e 0xd9c013804519f2 0xac25684b30012 0x8c03f803703b6) (w 0x17e00081df003a 0x242c4b186f9019d 0x2d7c64686a10d4e 0x2594032c4c316ce)) (q (w 0x3ac5b081690b06 0x17c1068247119e 0x12d4670803d094e 0x642d68c1f09ee) (w 0x2c59783d30842 0x11467c85870aea 0xac259800906ce 0x12b401b8027003a))) (q (q (w 0x77c011898f00fe 0x1f6200cc00103b6 0x18c5af814900f6 0x3ac5b080770172) (w 0x129c25a863f007a 0x92458482070016 0x11467c85870032 0xac259800906ce)) (q (w 0x77c013801d0046 0x4256803703b6 0xda463d401980fe 0x2d7c5a98c8d19fa) (w 0x8e23b8c7a803b 0x9e5af807b00d2 0x200c41c80e10f91 0x2c340b7402b8eca)))) (q (q (q (w 0x17e0398b5b008b 0x7405780271679 0x292200ecb610c7e 0x2d8400e80650046) (w 0xdc25384ad0966 0x467c8587096a 0x78a00ec4f700fe 0x2cbc00580d71a52)) (q (w 0x12cc00e83d30ae6 0x1fc0008cf90b0e 0x5bc64b81c4803b 0xb341058205070a) (w 0x8e038835502d2 0x8c4b28a93019d 0x94c06280628047 0x2d9c31f89e300be))) (q (q (w 0x198c48586e90046 0x323435686a10d46 0x16bc5688b61098a 0xf425384b3085e) (w 0x6425a84ad006e 0x1fc67c85870aea 0x15cc069825b003a 0x8e0008b2f166e)) (q (w 0x5e45e1845301e5 0x1e1430f86a102ee 0xe440b786850cfa 0x1a3c02f83df05c2) (w 0x129c5b084b30602 0x19625684b516ce 0x1cc5af857d0e55 0x2594009c0b90026)))))))) (q (q (q (q (w 0x129c25982ab00ca 0xc8419d89dd095a 0x8c2dc80df085a 0x34c0058b3701ae) (w 0xdc1e98573165e 0x467c85870032 0x222032c01d00fe 0x674317406f966e)) (q (w 0x21e405286e90d42 0x20c02240778c2e 0x253c03b814d00e6 0x25941c982f30c9a) (w 0x17c031404583aa 0x12b425980450c7e 0x6425a8037094e 0x467c85870aea))) (q (q (w 0x12cc4b2801300fe 0x6401b84a7095a 0x1a0c07940138002 0x2d843c283291922) (w 0xc342568b6705c2 0x1a2022c4a7096a 0x15d403284c3142a 0x1a3c186802b00be)) (q (w 0x640008cf90026 0x12b425a84a7006e 0x16b42a8851f0966 0x92c129839d0606) (w 0xdc02f82eb008a 0x161c009868f0966 0x6403f800119f2 0x194013402b896a)))) (q (q (q (w 0xb845b08b3d0752 0xdc256802b015e 0x4c347830d0966 0x9e25384b50002) (w 0x1bc103800b09d9 0x2c34122822907be 0x1a3c175802702de 0x12d401e84ad0966)) (q (w 0x4c03f80010032 0x2c006809e804f 0xae0e08b2301d6 0xf9c0b480d30ae5) (w 0x23411484fb040a 0x1bc01e824700da 0x1bc01584ad096a 0x12d425684b3161a))) (w 0x1fc00c803d094e 0x15c0270026 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1135040711928504503),(2,76170370379994962885828640),(3,1982578),(9,9298253512118308913308),(11,36271648864101102483046434),(12,1135040711928504487),(13,7674746351356409421964),(14,623995230640573917345941684256),(15,71946493676246668789299004826024402958),(17,5111768927291629305192227703226400),(18,4929222291516384968584573134184594),(19,9298253512118308970682),(20,109413756493959),(21,9298253512118308913327),(23,1008911881928704047),(24,708186330525489717430808944659),(25,62871559003799853403832455),(26,574469468118818963061996650630),(27,1135040712532574423),(30,16309264599),(31,16644784218),(33,927847637989466193),(35,1058448728715944075),(36,1581239),(37,1121528811051483319),(39,1094498968694907027),(41,9298280512273448853643),(43,8966135551548410093719),(45,8707921672962785788108),(46,601709589186079991250484953102),(48,12281634880),(53,817072466041644487908191199242),(55,73450582451797023033352335),(63,133605831139541),(72,41875550224951558840868848560834469920),(73,601711403275916294034275139598),(74,38884462676264131148999594988861120526),(75,58034269075629479643316253),(77,117660630597718),(78,1139547610023633080),(80,927837191354318991),(81,123159194689632),(85,139104597336257),(86,1139539912166957233),(87,9298167939323516395550),(91,41875712484228386209494762579682394143),(92,133605092458526),(95,1116978473857425467),(96,842273747041968275),(97,139104395444254),(99,105563720744993),(100,240188176272918688670088126495),(101,6368958896100940945220406138454056),(102,8965964399369407144070),(104,127242468005662085500534803),(106,864791739540963375),(108,116009685147786),(114,16616891588724640790009755555990806549),(115,10604142622),(116,1085496717443973295),(123,2810190652146569483155411855225516885367054350),(124,1008893188418838559),(125,4928935048016985983930494062166047),(126,601676641603635984366515249166),(128,41875611087037464098909102294173999118),(132,58034269075629479643529248),(135,1982671),(136,74962256262181962155499601),(137,842264395085242383),(138,76473745654660274002067614),(140,1134975280180633631),(143,102816082608267),(144,11879456814),(150,106394622792125094088638496),(151,995415378242396298),(153,15033327712),(155,8080520668986196770950),(159,986391134678106271),(160,120409073868934),(161,986391134678147211),(163,4462669911486872350414054666436754),(166,86446239720617418101612558),(167,136355750830259),(169,71334298130636074407174225),(170,1094477526070321287),(171,133603213631642),(172,8707791041080834400337),(173,4462669912695872074098568521203745),(176,1012654900665982928595003195398),(179,6936696433977169428620),(183,1425454),(190,134156727894237),(191,2810224685700863216557257870946810973326098446),(192,37222805977165798200087597716752187424),(196,343044507239979073989135101605219794280480),(203,3579082724898160984081),(204,136352328237113),(205,6936818044912413008006),(207,11806208973588706598929),(208,139104395952285),(209,102815478431790),(213,240188176272882659873069162527),(214,8965964399369407094918),(215,71334224208541891988955166),(221,792721505750491275),(225,96768432914478),(227,1116994966531817529),(230,1819509228529057826),(232,255045873673483133110011969546),(234,1008911880251736097),(235,2398346975798534291481),(240,73148867591322213893497014),(243,8117409651884519751825),(246,76170370380010360813576224),(253,5801323810279797464355303376281614),(256,31074314831330990329219108196030078990),(269,102814069145646),(270,41875550224951558840679664938878877722),(275,4543799551110257259723393423638559),(287,139102986395826),(289,15772238001),(295,11806699895636045004832),(303,41875103907943641509919635093391147024),(305,11289920813158069854226),(306,41875103907943642026428469157258592286),(311,1139547611231699154),(312,8043708259925788049435),(313,10551929455767118389273),(314,708163969013848120573620240416),(317,139104395854013),(318,86447051503473952019415152),(319,129204361502862),(320,1843278),(322,777460802746696892727100260392),(323,10551929459065653248025),(324,117658348609675),(334,139103322087611),(335,708167596529302768272017711126),(339,32040223802814887316750346),(345,5801323809674264364125649811922976),(351,73450582465323217091780786),(352,129204831518895),(353,9335174031760439386296),(357,73449143452635238231269527),(359,8965959894120512315530),(364,5030639291294800345130168803885116),(368,14429896782),(380,1855518784631537712),(386,1058448728581857422),(389,2914887322415409610766),(390,123155906691105),(391,1067481769178652810),(393,41875611087035649750921926236814172174),(394,139104597278907),(401,60154584807748857885839356254906302490),(403,963875878675734592),(405,12027736550504451858438),(408,927841581950820367),(410,708148853788291758570403495953),(419,1058442674757165071),(425,14362001441),(434,712728),(437,4549806655356813774617112663118893514687528970),(438,38884462676264130927638662805811617806),(439,517249969260297448407461202620828797698114),(440,8265006121920630620221),(441,2158003661430264906565246617357488003359393888857611157510),(448,1067481219825541326),(450,100067370721450),(457,39881586512057762335909090680954421278),(470,12953542831),(474,871585958248666650676053016608),(477,1121523865061163190),(491,57491443542417847953778846112267059206),(500,1094498968963309715),(501,121510397894811),(504,911196412064140109638250856502),(506,16912449623),(507,123158188507169),(508,871610736541905742518072639502),(511,12986944724889504055321),(513,11806208973589243486237),(520,10551893412126692392977),(525,8855419042361449373723),(526,139104865886384),(536,61146921975063847792725453171430064162),(539,16913186940),(543,114857140170669537115316284),(549,136904298930380),(563,1558361475654434842),(577,123314123386407213708361757),(579,16644685902),(588,1094478076094898315),(589,792721505079378059),(622,34458075451054643992657938),(629,123314123386405014953541657),(633,309512515282083774287235506190),(638,1982689),(639,13282196222757367775272),(646,279803768724178321057532600345),(649,46847646609190231015153678),(658,1121528812595183792),(659,37480722275694266527842370),(665,129206375235754),(666,76473745654662473696542925),(673,32340979549718945017839630),(689,12215091228),(699,13724918087124272185396),(705,1080977169931051089),(716,117660295028915),(720,37783396411922745173442592),(721,14362787926),(724,56081603305559),(748,14351864145614343323654),(750,12322785372643577421855),(753,14942159955973048975366),(754,15089733908562725388294),(755,1842027226665910306),(756,103366643802266),(757,3514655),(758,3547451),(766,14631485530),(771,3547417),(775,3416349),(783,3547423),(786,14499591248083033849922),(788,3187015),(796,3481903),(798,3547439),(799,136905372631185),(801,14362591262),(811,3350845),(817,3547457),(818,14942313105852063088706),(820,3579064710499651502097),(821,123616354697175890374443033),(826,12986944727088460570656),(827,6510288983),(830,3383631),(831,11678310537),(832,3481935),(839,12953297041),(847,11806208973589243494429),(850,16242032718),(853,1085497268139327633),(858,3579078226246335963158),(859,132505379938511),(861,12885844032),(864,11806425149669892284448),(868,828762948562706567),(877,12550815898),(879,136353804828750),(884,3416445),(892,111225787599529900205940815),(917,95662813470735),(923,139104597450940),(955,2031858),(962,1008912430006657054),(967,9003105606939157643476),(972,1094477526137757870),(974,1032515441575152628214060523546),(987,8855364983771751915550),(1009,16107069552),(1078,1080969473349263407),(1081,2031830),(1082,2031798),(1084,3383583),(1088,106115422945434),(1090,10551947470165694996502),(1091,2031640),(1092,16644833376),(1095,132506923434129),(1097,16644964464),(1101,16644292638),(1102,3383611),(1106,136354475982937),(1107,1059731987518848873676346228762),(1108,119311240405195),(1109,16644915306),(1114,16644522042),(1115,1134992874514653270),(1116,136354475982944),(1117,8855419053355559501905),(1119,12482961466),(1120,837756402579202075),(1122,10551947470165694996494),(1124,16644751542),(1127,1008911880251637793),(1129,14630723674),(1132,1062978716488294539),(1133,132506923163787),(1135,10551974489564368805902),(1136,16980541611),(1137,1008912430007558177),(1138,15906332826),(1139,1139547611231822012),(1140,710652844971044110869247524896),(1143,1139547611231568050),(1144,1139543212648317130),(1145,19647258394216945615552526),(1150,1135024762163830873),(1151,3514721),(1154,14315123807345938333762),(1157,3383643),(1158,2892123),(1160,3416379),(1163,139103322218696),(1165,29319845722916825407553568),(1170,136353804664890),(1171,136353804435486),(1174,1139547611231617208),(1177,9664618512),(1178,123157516910679),(1181,106389051186294267465375761),(1182,19647258394225192422604814),(1186,3416411),(1188,24181431293125797785845774),(1189,94906506713487256108621874),(1190,4612122915974116999197),(1191,1134992872366907451),(1193,8929061886975671803965),(1197,136355617013936),(1201,3481969),(1202,1135030266030686301),(1203,15772238013),(1204,3383659),(1206,11806208971939372072977),(1208,981884780365078567),(1215,19647258394225192691040270),(1218,14955417426364607916704153666395979791),(1223,12685009038),(1224,85767947010076),(1227,1139544860908855483),(1228,86868264230945),(1234,3579078221848289452046),(1237,1121530463741739208),(1238,824256600021844102),(1239,1116998823077920928),(1240,1094477526070509718),(1241,1094477526070542490),(1242,106115422830746),(1243,129206375235771),(1246,24181431311140196295327758),(1248,118209782145162),(1251,10551929440923711389721),(1252,1094498968359362743),(1256,23879015370781403396653070),(1257,11806479192865420607517),(1267,29319698112917294823981070),(1270,104576695564622343550132250),(1273,1491031),(1277,29319698112917294823981078),(1278,13577312604388730871887),(1279,1094503914685292727),(1287,9187577550176570228920),(1291,1121529913046376658),(1295,8965959893570152480902),(1296,139104933011676),(1297,136354073329754),(1299,34155991763780352463994912),(1301,101167352135854),(1303,102816082436238),(1307,4464548965583463874585),(1308,1139547611231781084),(1312,10551893412126692425745),(1313,3579082724901046706193),(1314,101167352135815),(1316,16912924796),(1318,942104),(1320,86441406191725022686732313),(1321,1032515441575152628765896966170),(1326,1094475876803010707),(1327,1982678),(1328,309514329630174497402702397472),(1333,15705227370),(1334,19647258430245742634549270),(1338,132504104689824),(1340,16980541660),(1347,8707921672962987213006),(1348,29319845722916825407553565),(1351,139103053611165),(1356,132506990485680),(1358,76473745663672971553325268),(1359,14362574876),(1360,1139539912234066076),(1364,13023964301730452537376),(1366,16644571200),(1369,963857192078991494),(1370,139103993028762),(1376,136128068075627420567365118791552516448262),(1380,963856088674541596),(1382,136905573728345),(1383,1139544862049919163),(1384,136903762043084),(1385,16913465468),(1386,139103993299146),(1387,11806479192865622130720),(1388,11806479192865622065184),(1389,139103993299131),(1390,139104060407965),(1391,139103993299101),(1395,139104932995265),(1396,819708462119526429),(1397,14020088505352482938909),(1400,9335174031210750632114),(1402,14362820666),(1403,123615100291544634567647238),(1404,114859759342597481028821024),(1405,117269494144196338226946082),(1406,122407096840658888262115334),(1407,11806208973589042167833),(1408,122105197422654854925770786),(1412,132502896590990),(1414,11745411214),(1416,139104395952315),(1417,29319845736440270149992480),(1419,29319698112943136232964110),(1421,8597119583838905966732),(1423,12550643851),(1425,990879889489084564),(1426,10551947455322220896270),(1427,1008893188419747873),(1428,1139531664621789338),(1431,8966135548799832473746),(1435,133605830647955),(1441,96718677547955175890878481),(1443,6789226074074862731402),(1446,9664389136),(1447,1121528814205796553),(1449,12215107614),(1450,12885614656),(1451,14362869824),(1453,927828394320977935),(1454,12886392896),(1455,13825917006),(1456,15033876576),(1457,12322888959833724805134),(1459,16107618416),(1460,34155733468823776722681870),(1462,1121528814205788361),(1463,1753270),(1464,7600896314770914394139),(1465,12987070831177165439005),(1467,37783211921949165929889821),(1468,16107880560),(1473,15033172055),(1475,27808651518889292021841934),(1477,103366643810479),(1478,15034138720),(1484,106115489947808),(1486,12322906976431257542726),(1487,12322906976431257542670),(1490,12986944725439192760337),(1492,1139547611231781052),(1494,1058470170803527855),(1496,12765628834750780792858),(1499,132506923581615),(1500,842273747645841542),(1505,12987016787981905813536),(1506,86446092146665936258908192),(1508,1139516821147680944),(1509,9298095841595022508138),(1510,12987070831177367224352),(1522,9298212923638247186507),(1523,963883576465236046),(1529,12987016787981637378080),(1530,132506923163790),(1531,1116998823077920944),(1532,29319845736439718850330655),(1533,9298086833846011830353),(1534,7600761199081552486428),(1535,130303940485286),(1537,981899631557959818),(1539,101167351849095),(1548,8043492070650799120522),(1549,129204428857510),(1550,15637487750),(1557,65893947393870761792094364),(1558,1012654900665982928595003260938),(1559,102815746990234),(1560,1094478076094898346),(1561,1094477526137757831),(1562,18777373889419200718953653516160606242),(1570,1657454962584387632),(1573,11584825526706189361181),(1579,8965959894120512241802),(1582,981870484633411611),(1586,1139547611231748280),(1590,264946977058585753522872246294),(1593,1982551),(1596,1490968),(1597,14631223386),(1598,1491059),(1599,105563720261665),(1601,711654509138894875),(1604,963872585442344983),(1605,827014676003959742973000204302),(1606,15704965226),(1609,12322780866295170981919),(1610,869298093987979409),(1611,11806425149670160719904),(1613,11806208974138932191257),(1614,94911671576630870917136430),(1615,73450582451812418142527634),(1617,102814874558598),(1619,1099011913835569335),(1620,9335043381186522202257),(1624,1094498968694833299),(1629,123315045737123898500644930),(1631,106390084321065885076029457),(1633,2069018727022511956627962493747206),(1635,981871590655615111),(1636,864777996719628321),(1637,792357796324418850233786949664),(1638,8966135553199758000274),(1640,129207784399002),(1642,842261101785858196),(1645,4543735173391625697801987450568838),(1646,9335146996967126040758),(1648,981886983952621703),(1652,1139547611231649980),(1653,1085463728873414795),(1654,1032515439619671655611617468447),(1660,1099011914909302966),(1662,12214992912),(1665,129758144315567),(1672,1139547611231772829),(1676,6040436766),(1678,129758144512189),(1679,1139547610761838780),(1681,1094498968694874259),(1683,1116998272986431638),(1686,104576031436796394391986205),(1692,10551803340134145040398),(1696,12483739706),(1701,9298086822845727629327),(1708,106115422748817),(1720,136345280569367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2049199 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11607580d31961 0x84c1dd81590039 0x2cbc0a384210416 0x7045b08b23166e) (w 0x12d425684b3119e 0x467c8587007a 0x129c02280270026 0xe9c10e405f80fe)) (q (w 0x6145b08b67003a 0x307428283430166 0x2cbc1e984210776 0x45c6708b3700de) (w 0x12b401b84b50966 0x18fc25380270aea 0x403f8cf90b0e 0x18e009805f00da))) (q (q (w 0x741dd84210045 0x2d845b38189074e 0x2c8c0b48185059a 0x17c31f806d00c6) (w 0x9c015816f008a 0x33e42ba85870026 0xf425384ad0966 0x6fa009c00100fe)) (q (w 0x1eba00ec1c103ce 0x44c33e80239916 0x31e45af86a10a1a 0xe9c5af40278986) (w 0x2445b080270057 0x259405c81bd0c7e 0x81c156816f02d2 0x26d416f888103de)))) (q (q (q (w 0x129c2598185003a 0x42568037007a 0x1140098019096a 0xb7c5cc401d80fe) (w 0xcc18f405f936a 0xe742a983890b06 0x25c408e87388067 0x187c111817711be)) (q (w 0x2d7c35680870c7a 0xd9c01984c318f2 0x81c0fa800f16c2 0xb240b781e90406) (w 0xce07c89650bd2 0x19f404a8c9b0045 0x1ab435080870cc6 0x89c2618c7916be))) (q (q (w 0xae01580908047 0x5bc011839d0aa6 0x82c15e8227070a 0x3e402f8033059a) (w 0x7466a89650172 0x129c25986db11ca 0x42568037007a 0x114009804f096a)) (q (w 0x6ec2c1401d80fe 0x82c10981450aa6 0x2da011c39d05ca 0x25429282db0b42) (w 0x160c5fe8bfb05c2 0xe7425981bb16b6 0x12b44b284b518fe 0x2d3c43a4033894e))))) (q (q (q (q (w 0x83c1c4831f0056 0x2e402c804d0066 0xdc03f803d028a 0x13c00e839d0002) (w 0x31fc25984ad0026 0x8340a9402b896a 0xe740b5806d042a 0x10e02183068067)) (q (w 0x10c08f802b02dd 0x12cc0118033028a 0x6425a803d095a 0x1fc0228013009e) (w 0x9c0484023803a 0x5bc0b5878512ca 0xc1c1868245041a 0x9e53a82df1ab2))) (q (q (w 0x26f4646835118f5 0x68a015c4ad05c2 0x2e1a019c07316b6 0x1d8c3b580af06a2) (w 0x129c25a82e10056 0xcc45a9402b895a 0x1cc0198a2f02de 0x8c0138c7f0056)) (q (w 0xf425384b316c2 0x12d400084ad006e 0x1fc02280130032 0x20ca011c01d022e) (w 0x21c10d402797ca 0x33f2019c0730066 0xe9c5b388750c7e 0x2d7c2538b610752)))) (q (q (q (w 0xcc5af40438966 0x6145a980430056 0x12cc00e81170046 0x12d4000803700fe) (w 0x21d2000c0130032 0x4009ccf90af2 0x9451c895a8033 0x403f803d0a6e)) (q (w 0x209200cc0191a46 0x25fc2a18c7f0256 0x226c11b81eb010e 0x224c45a84871156) (w 0x5a200ec049005e 0x2fc0f580870a26 0x121c455889b046e 0xbc1668893116a))) (q (q (w 0x17ac45340238092 0xdb404a814d18ba 0x8ac114807300ae 0x8140ea82d90726) (w 0x12cc16682f10416 0x12d402484a7095a 0x6fc0588b5a804b 0x114670816900ba)) (q (w 0x8ac0b781dd0cfe 0x12d4024807f094e 0x175410782150412 0xf45108019004a) (w 0xae25984ad0002 0x1fc02281690125 0x6401285d5042a 0x1cc000803d1442)))))) (q (q (q (q (q (w 0xbe25684b500de 0x124017802b1a4d 0xae000803d1442 0x56c0b780230039) (w 0xac02b804517fe 0x942ea8215041e 0x12d40248d231442 0x403f803d094e)) (q (w 0x4c00c84b3095a 0x19d461a40138002 0x196c350854915fe 0xe9c30d887912c6) (w 0x12b4298805a8033 0x34742ea401d8966 0x4c01e801d0a5e 0xf451040138002))) (q (q (w 0x331c0cd401d8002 0x53c11f4023828a 0xf40008013003a 0x3ac0e0816a8003) (w 0x1641b1831d0027 0x83426f82430046 0x12cc5c583ad048e 0x99c13584a7095a)) (q (w 0xb2401e8001096a 0x30ac4478012803b 0x14cc1bb850506fa 0x16d45688441088e) (w 0x12d425682ab0b6e 0x1346014013894e 0x14b410b85530a32 0xdf41b1402384a6)))) (q (q (q (w 0x9610a804d0a32 0xe421284230059 0xc6434789ab0142 0x1641b18c2b001e) (w 0xb2425a84ad0966 0x1a8465f8b608057 0x2d9c5248c7b19fa 0x2d6c3c281fb10f2)) (q (w 0x4140108cc7016a 0xc6c19e80eb085a 0x26ac0c283490702 0x146456883070b66) (w 0x9401589b70486 0x12cc0ed80130046 0x99c1358569095a 0x129c0a782c9062a))) (q (q (w 0x42b2801d02de 0x426f84b5007a 0x4c0fb84de8027 0x137c00040138002) (w 0x1ab43318cca803b 0x256c0cc812d155a 0x22a42a985048043 0x16dc2da8441088e)) (q (w 0xaac05c82270042 0x744b382c102de 0x82c109896503aa 0x4c16682df05ca) (w 0x12cc2b28267062a 0xf425384b5095a 0x26f40c440138002 0x6c0b78b5b0b06))))) (q (q (q (q (w 0x6fc05c82270582 0x161c21685af0526 0xc742b7832f0aea 0x30641f385530632) (w 0x1640078c0306c6 0x259c0ea8cc7069a 0xb7c172820b0426 0x7dc1628025059a)) (q (w 0x129c25a84ad0966 0x1b6c08b803d047e 0x4e00084df0026 0x91400dc2c109bd) (w 0x158a00ec0490002 0x294c67e82d70d1e 0x4ac0248477032e 0x350446286171492))) (q (q (w 0x21c63d804916c2 0x129c25a8b530092 0x5bc5af84ad0092 0x12400984b3003a) (w 0x238c07c80b88043 0x129c25a80210047 0x129c25a80228043 0x2d9c5e182e08047)) (q (w 0xaec0f485190a5a 0x21e41a689110d42 0x12d40a680f70c2e 0x12b462e84a712ca) (w 0x2d846a084b30662 0x740b784df094e 0x4c010825b0002 0x7605c80230092)))) (q (q (q (w 0x1c41b1851909bd 0xbac0b48207042a 0x3406d80d3003a 0x12b4259802104da) (w 0x1240098001007a 0x33a41078bf6801b 0x12400682ed0baa 0x33b43ed400d807a)) (q (w 0x160c12f401d8f86 0x11dc0cb40218e0e 0x31ec0958a4919fa 0x2d841708b531a82) (w 0x129c25a8013095a 0x1c8416981d68047 0x1eac13887c30fb6 0x8c123801a8057))) (q (q (w 0x3f45ae401b8002 0xac0438c7b1a82 0x5bc5a98b611492 0x4c25684b30036) (w 0x6e25a84a7001a 0x6c01e8a2110e9 0x8e51088888037 0xd343a384790191)) (q (w 0x288456a8adf155a 0x8c21e858b09be 0x442015c4a7007a 0x82c06481ab083a) (w 0xd343a785d508f2 0x137c56a8adf0a62 0x8c510802b0fda 0x22d425984a7007a))))))) (q (q (q (q (q (q (w 0x12b401f803d1442 0x288444d803d1442 0x288444384b5007a 0x8c41a34023807a) (w 0x1c7439980fd01f6 0x1c9c390871f0e4a 0x5bc12387128057 0x2f2a016c08700f6)) (q (w 0x26f41ce8bfb074e 0x8c409580fb005a 0x5bc1238706805b 0x196c43c82b31482) (w 0x4ac016884115b2 0x290c010402d8462 0x5bc23b80e9048e 0xb406a87e10fde))) (q (q (w 0x14241188243069a 0x3a45e183128043 0x1f843f7816f08ee 0x149c00c402d81aa) (w 0x2fcc5e1843b0872 0x88200cc8790d42 0x10e427a86651602 0xe7426283910876)) (q (w 0x3a4296855302de 0x212c42a80190202 0x142433a80fd0f16 0x1a0431c812b0616) (w 0x196c57f86a10c36 0x661a388c510f2 0xec5158219054d 0xa640f289c104b6)))) (q (q (q (w 0x229c15c82b7005f 0x21041698ad909e6 0xb457f8019106a 0x17ac488865b0d42) (w 0xd1c462861710f2 0xac28484130042 0x12d41fb802309be 0x4ac25984ad094e)) (q (w 0xbec08581748033 0x185c35184c10043 0x7423b82d30cba 0x6440188110fb6) (w 0x8c26f802b0256 0x12b425384b507ee 0x223c37e40198966 0x2f0c1ce83a90fa2))) (q (q (w 0x2b0400f401d8986 0xa7c04380f102ee 0x8f42a5401f8c3e 0x2bf41c881cd09de) (w 0x1bf2016c0f102e2 0x1044019c347048e 0xcc0bb403782f2 0xe9c01b802d032e)) (q (w 0x7c0b780e90fa2 0x19f44b186e915f2 0x1a9c35186630c3e 0x11dc00e86ad0d42) (w 0x1f2c3eb87bf0f9a 0x1f243e187750f82 0x8c26f802b0032 0x12b425384b507ee))))) (q (q (q (q (w 0x48438240198966 0x2904043801d868e 0xbc56c401f82ee 0xae415b8ad715fe) (w 0x17ac488865b114e 0x142400f861710f2 0x12cc400882709be 0xdaa00fc2d3095a)) (q (w 0x23a42f384850902 0x2bfc56c829903ca 0x21e4340865b15ae 0x5e2016c2d30c36) (w 0x7341a385e301e2 0x2b5c56c81e50462 0x19141318c9c805f 0x17642f18afb0c66))) (q (q (w 0x8c41a3817901e2 0x74449e40338a12 0x18cc3228263193a 0xde0bc80f10bc6) (w 0x76043807b0039 0x196c44e8033006d 0xbe1698509005e 0x13d42ee806b1925)) (q (w 0x10ec1b94033927a 0x20b445d8bf3006f 0x200441387f50efa 0xe7401b84c48073) (w 0x5bc01982310aa6 0x23fc01c80e90a5a 0x2bfc32d86610cfa 0x3c457b867b005e)))) (q (q (q (w 0x49c016801d02f2 0xb4c418801f0246 0x1f1c3ef88d31052 0x1fd441388011066) (w 0x156400c88250efa 0x137c01585090506 0x129c25a83f70046 0x2c4a00cc4b3095a)) (q (w 0x14642bb834d07e6 0xa142f381e90dae 0x740f28264803b 0x15d428f85b7085e) (w 0x2be42e185c50532 0x198c2f686e915ae 0x1d4c26186ad0d46 0x1dcc16987630ece))) (q (q (w 0x763b887590eb6 0x1edc1d4888f0ded 0xb4c51b801d073a 0x2bc3ac875b0e2e) (w 0x643af87650ee6 0xfdc259855909be 0x12b401184b5094e 0x4009800d0036)) (q (w 0x1cec16d87d68003 0x2a1c26c400d929e 0x26c02485a28027 0x14c44b38ba88033) (w 0x13141d18cba8037 0x129c321401d8982 0x8e63985a2803f 0x82c10784a71a3d)))))) (q (q (q (q (q (w 0x474641873a8057 0x26ba016cc5d0f8e 0x12417683070056 0x31cc00c402b899a) (w 0x12ac00f402f894e 0x2b40128216803f 0x12a42988ab503ee 0x2322012c2e7094a)) (q (w 0xb9c15f8a9d04ce 0x129c252849309fa 0x216a012c02509be 0x288c6b8892518da) (w 0x2a72019c0190b1a 0x11c4140803309be 0x13f401580c70926 0x125c00f8025094e))) (q (q (w 0x146201bc4ab094a 0x28ac14481f3025e 0x174415785650526 0xc9a01cc5311752) (w 0x2744436887905f2 0x126c1a3816f029a 0x4bc02a828111b2 0x259c105827b069a)) (q (w 0xb401580c7059a 0x12ac24b801f004a 0x132c25284a70a62 0xee01b84a9099a) (w 0x14c401d8ba910e5 0xde25384fd006e 0x140c004849b0069 0x82c13d812f00aa)))) (q (q (q (w 0x4c01c891712ce 0x132c25484ab0a62 0x66425384a5099a 0x13f42648299125a) (w 0xa02009c0370056 0xa6449680130066 0x12942538025006e 0xac06384c908e2)) (q (w 0x7c27e84970956 0x291405e800e8027 0x252c144825b09ba 0x20c43a782d1114e) (w 0x17ac0cc81c71092 0x644e386171222 0xa6c14c80c7005a 0x9615282a30542))) (q (q (w 0x2f4477884709b9 0x2914148810701b2 0x229c4a5828904b6 0x185c48885eb05a2) (w 0x1f4a015c019138e 0x1d32019c0131442 0x4c019802b1442 0xa8414d80c7005a)) (q (w 0x129c25280250546 0xfc2015c2990956 0x14d41c382311636 0x134422584f705fa) (w 0x24b463282d1099e 0x1ee439c87a71472 0x12ac06380130952 0x21e432d861b12c6))))) (q (q (q (q (w 0xac510882e8067 0xa6414d80250066 0x129c00c89c70026 0x12ac06384a5005a) (w 0x1d3c20187d4804b 0xb344a98ce90b1a 0x196c009802505f6 0x129c00c89c710f2)) (q (w 0x12ac06384a5005a 0x2d5425380190b26 0x62012c4a70032 0x96253802506ca) (w 0xae03980870385 0x190a019c209041e 0x9625584a7004a 0x129c00c804913e5))) (q (q (w 0x6dc6544025804a 0x1f7c0c884110e0a 0x9c409587af0092 0x4c25284a9022e) (w 0x26ba01ac0250956 0x2b7201bc04905de 0x15e401b87db0066 0x271c0bd818514f2)) (q (w 0x12a407a8035050e 0x9401784a70032 0xda019c01f0026 0x4c17781b919d2) (w 0xde6748872806b 0x2743c782c309bd 0xbec14c88730af2 0x21e432d8037059a)))) (q (q (q (w 0x2d5400f80330322 0x640178025006a 0x1ca425384a50026 0x166c25380190b2e) (w 0x2bd200fc4a70032 0x78200fc01f094e 0x2c4414e84a719ba 0x4c17385d515b6)) (q (w 0x7c11f8599003e 0x30c2009c4a70026 0x283a00fc211040e 0x962bc892d0896) (w 0x1041ec83dd1985 0xe345d88457002a 0xd4433e890b173e 0xbe0248b56802b))) (q (q (w 0xce02484b707ed 0x2c26f8c9f14bd 0xb944ff4035895e 0x2c0048157028a) (w 0x12bc25b803514be 0x3448d8180806b 0x764586400d92ca 0x233c0f640378132)) (q (w 0xe600c855304aa 0x1db420d82870e59 0x173c4b18c448077 0x3194238861b09ee) (w 0x145fc88850af2 0x12bc0b68c730bfa 0xdc0b7802f046e 0xf601a801901ea)))))))) (q (q (q (q (q (q (q (w 0xe201fc1ed0031 0x2b340064039861e 0x83418f81670af6 0x154c5b681c10462) (w 0xe41ad852d111e 0x24005802f0092 0x12dc67084a90066 0x291412d8035095e)) (q (w 0x297c02588e70096 0x260148c070736 0x12a40198035007d 0x14dc2d8854e8017) (w 0x12bc024800b022a 0x262598009096e 0x1ab4331896d1699 0x640178009077e))) (q (q (w 0xcc01b816f006a 0x1312005c4a90966 0xe745c1800b0cee 0xcc01a80190012) (w 0x297a005c4a90966 0x3621785b70af6 0x2d0c2a68a3910a9 0x15ec3848a0f0b6a)) (q (w 0x198c45f8c730b2e 0x345c184c50d5a 0xcc35b800b0532 0xbc00c803702de) (w 0xe741df84b3006a 0x1da2004c4a90012 0x16a400c400b896e 0x12cc01a400d8966)))) (q (q (q (w 0x2f3425785fc8053 0x13042388a2110aa 0x165c330800d11fe 0xd45bc80190d82) (w 0x12cc14c810f0012 0x1f3401e800a801b 0x2de400c85970e52 0x3401480090966)) (q (w 0x2405188368013 0x2601b816f0952 0xcc00484b3005d 0x3740ab40098952) (w 0x2e13389c9199a 0x13aa006c5a9106d 0xd94391402982c2 0x11cc23a8904805f))) (q (q (w 0xd60248b6e8067 0xde1f58567132d 0x2fda011c0490045 0x12447082030af2) (w 0x2ea4464403985c6 0x8c0248bc9041e 0x15e4055403d85c6 0x26d4156803704de)) (q (w 0x8c01c82c5007a 0x1a011c04905c6 0x400340378ae6 0x168c26f800a8073) (w 0x421b80970032 0x12942fe8013094a 0x454f80c70002 0x1d8c04b8772807b))))) (q (q (q (q (w 0x406387350ec2 0x2dba020c013094a 0x55c01640438002 0x10c02084a5022e) (w 0x263c039817e805b 0x31c0fe8c31059a 0x99c016803d0026 0xb614c8043094a)) (q (w 0xb3c0d6805912cd 0x287a020c2670526 0x331c020802d1566 0x31c021803f02ae) (w 0xf400984a50002 0x14ec1558024805b 0x8c17383150ba2 0x165c4cc40018002))) (q (q (w 0x6400585a28047 0xf61248c1a804b 0x1a020c56b000d 0x15e400340438ade) (w 0x1361f18006808b 0x1a027c267000d 0x9a400340558af6 0x1662ac84e080af)) (q (w 0x1a02dc9b1000d 0x1e64003405d94ba 0x18e619800680bf 0x1a032cc31000d) (w 0x27fc0034069994e 0x1b6529800680d7 0x1a037cc57000d 0x156452f407195e2)))) (q (q (q (w 0x1fe2ac877680ef 0x1a041c5590d49 0x1264003408987d2 0x23606680068117) (w 0x1a047cd11000d 0xb2c00340919366 0x2560be80068127 0x1a04bc79d000d)) (q (w 0x6b4003409982ae 0x2760aa80068137 0x1a04fca17000d 0x6c00340a19442) (w 0x7e00f80068037 0x1a005c00b000d 0x4003402d805a 0x1e01280068003))) (q (q (w 0x9603f803910e5 0x1da203fc3510645 0x3252051c747164a 0x6a43ab87a905d6) (w 0x61c38d40a58326 0x2ba43d840a78eae 0x1ce405384ab0e72 0x1ea434786fa814f)) (q (w 0x12ac3ab8191031e 0x292055c71b014e 0x1ea40d386fb04a2 0x1c6c05587b10352) (w 0xf4c02040a5814e 0x14041e386aa8083 0x29c54781a0814f 0x148421f40a78a6e)))))) (q (q (q (q (q (w 0x1ba435389630df2 0x165405240ab8d46 0x136026809e814b 0xe43f985970fed) (w 0x2b62968d02813f 0x312a057c5910fed 0x2bc04f40b385a2 0x2d5c35d8038813f)) (q (w 0x2040948176815f 0x27c0778c2c816f 0x2ee01c84b88173 0xfd205ec2e500c9) (w 0x137a002c0050212 0x2c027806f008e 0x232037c05d0072 0x45c036408d85ca))) (q (q (w 0x13c03586db059a 0x36006881880db 0x3a405683991611 0x15402140bf83e6) (w 0x2a6402c8057063e 0x11a40ec800f12b6 0xf412480bf06ba 0x14b446d80ad176e)) (q (w 0x10e34283f8807b 0x322202ac3351321 0x15e03d84111a72 0x64056c5971789) (w 0x12c42528b27095a 0x346449d8716817f 0x12449a40c58eca 0x2d8c1ff8836818f)))) (q (q (q (w 0x542064c01900f6 0x2bfc054823b01ca 0x185c30782d1033e 0x2a604f88790cb6) (w 0x46c05480c70fc1 0xe843bf88350f92 0x6406483a9074a 0x21e4350861b0d02)) (q (w 0x1c9c1d48042818f 0x31430f807b018e 0x2c9c05f88790d42 0x12c425284ad0032) (w 0x2b9c3ed404388a2 0xebc1d988110152 0x2dc41ff858316e6 0x1c8440287790f86))) (q (q (w 0x12bc021880317ce 0x12c459384ad0032 0x2fc43c86a1094a 0x2ff41ff87148087) (w 0x21e435080430e8a 0x12b400c84af017e 0x10e25284b1164e 0x2c9c02183ff1171)) (q (w 0x12b400c84b1094a 0x22e41d486de80f7 0x129402184af00f6 0x15c493407b895a) (w 0x1ab430f827500aa 0x2c9c00c84af08a2 0x12b425280430962 0x1c9c5d2872080ab))))) (q (q (q (q (w 0x10c452805500f6 0x12c459384ad095e 0x12b400c8b4d094a 0x100c57f866a8087) (w 0x1e0442187e50906 0x213c42a809f15ce 0x196c1d183a70b2e 0x21e43508b730982)) (q (w 0x1dca02ac4ad0032 0x12c425787b70186 0x15c02a88be80af 0x6443c86a116e6) (w 0x23044e34055895a 0x1d6a03dc0190eb2 0x6bc11882571512 0x1a8c3748aeb0a3e))) (q (q (w 0x15c2448b7305ae 0x15413e807b04e6 0x12b400c84b1095e 0x1d1a021c3a70086) (w 0x12b400c80430b2e 0x10e256801906ca 0x1314356861f0159 0x12b400c84b10086)) (q (w 0x21541748b288087 0x156414847108ee 0xe7c33a80150d41 0x1e04275843b00aa) (w 0x5604f88291086 0x2da41ce8553109d 0x1ca42f28015162e 0x2ee4426801106a2)))) (q (q (q (w 0x80c47286db19a2 0x1643c08c2f163e 0x4604f88371052 0x30bc00881ef0e55) (w 0x4a409287cd0e8e 0x20dc664812b023a 0x129c02487691052 0x1dc63e84b5095a)) (q (w 0x1f8c01c4011822e 0x14e0298bb8802b 0xbf417d81e50195 0x2e202ac6630bda) (w 0x241202bc175016e 0x27c312407b813e 0x2b604f85d88153 0xdba05cc09f0a4d))) (q (q (w 0x27c4c240bf813e 0x31604f84ea8187 0xca00ec09f0039 0x27c0144033813e) (w 0x27e65180188053 0x62016c4ab0059 0x12b421b40c796aa 0x32e01c88228193)) (q (w 0x33602481190fdd 0xe740d883b51081 0x24f2058c0b50162 0x2c4389823500fa) (w 0x16c0b7867f039e 0x27407f8811060a 0x4fc09d800f0012 0x1243f7804f008e))))))) (q (q (q (q (q (q (w 0x32a023c0bd0122 0x23fc0238773138e 0xbec32d866110f2 0x244166820b022e) (w 0x1243f781f700d6 0x246a54047803e 0x3b443c89ad02ee 0x2b4c17d8a6d0cb6)) (q (w 0x1fbc027805f0532 0x1b6c08b816f0092 0xa4a02fc2cd009e 0x1ae02780630136) (w 0x17c04589c1086d 0x12a40468cda80fb 0x1e440887130012 0x73c1008073010e))) (q (q (w 0x80c00f807d00b6 0x7a4035829915a6 0x13c0b7805f00ca 0x7e0b680490fde) (w 0x12cc41980051045 0x5b40248811095e 0x9c2338036800b 0xbf4118830509be)) (q (w 0x21e441989450cb6 0x5d40a180510c2e 0x2440608117001e 0x1ac0768093059a) (w 0x1fbc02780630526 0x32a013c01f0092 0xb3408b8a6d01ea 0x1ccc0f782c50122)))) (q (q (q (w 0x1fbc02780270532 0x16002801f0092 0x137a00fc0c900dd 0xa645698733008e) (w 0xe4064800b003e 0x2102002c0050ee6 0x1fbc39984ab0352 0x1406687730092)) (q (w 0x165c4cc803e800b 0x12ac25280130032 0x129c063401f894e 0x2a00fc049003e) (w 0x2f2013c4df00ee 0x9c03b802d03ee 0x7c25384a50092 0x9e2ba8040803f))) (q (q (w 0x1a1c03a8081076d 0x11d401980a9015a 0x39c05d402d88e6 0x129c25a84b3095a) (w 0x9e419c8016806f 0x1a8417e82ff17e6 0x20c05d40178cb6 0x129c25984b5095a)) (q (w 0x10609280ac8073 0x2ec2c881a10e8d 0x129c25a84ad0966 0x12cc05d859110aa) (w 0x5425384b5095a 0x13045e6847108f2 0x3bc01683d6808f 0x440bb8175010a))))) (q (q (q (q (w 0xb61d185910f02 0x1460bb808507ad 0x1a8430f890b0059 0x12cc05d80470d5a) (w 0xdc25384b5095a 0x4401c402d8072 0x12b425980bb0b22 0x2152023c4a7096a)) (q (w 0x2fd4053884d13da 0x21c0b78933004a 0xdc02389e700e6 0x12cc05d85910072) (w 0x242c25384b5095a 0x1f32023c4c50d42 0x157c1a68bad0166 0x116422d884d02de))) (q (q (w 0x28c23c8d2d010e 0x164402c80110e8e 0x17b44858015008e 0x131435686a10c3e) (w 0x12b425980bb005a 0x2bc01c8037096a 0xaea00ac4a70092 0x1f3442681e900fe)) (q (w 0x263c5c5827f0056 0x21c0b78073048e 0x25a4384801113ce 0x1ab435085ed1216) (w 0xdc00a8bf3074e 0x12cc05d85910072 0x5625384b5095a 0xdc00a80110cd1)))) (q (q (q (w 0x12cc05d85910072 0x5625384b5095a 0xa432b81cb05b9 0x3c423b8475018a) (w 0xd3c314807a8057 0x19f41c8838f0656 0xbec01584c30d42 0x23140bc80f10216)) (q (w 0x10e4331861f016e 0xae1d389a50876 0x8f427f80b913f9 0xb400b854a805b) (w 0x5dc19588790006 0x11dc22a86290d66 0x19d4261807b0152 0x1b441c8838f173e))) (q (q (w 0x10e401586850d5a 0x1522001c3a70876 0x1a143688b9d0172 0x42c44282dc802f) (w 0x187c17e82ff0542 0x195c19580170cc6 0x11d401980c50c52 0x10ec21c847708f2)) (q (w 0x5e0018085074e 0xa8c2dc87890861 0x258c17f82990542 0x1ab435384f70cc6) (w 0x10bc00b84c3144e 0xf5a00bc3a70876 0x1862015c4c3121a 0xf7413080e301a2)))))) (q (q (q (q (q (w 0xa405685e702ea 0xac23a8033018a 0x5c11e87810022 0xe9c0018081010a) (w 0xe21d85890b22 0x213c42a88f11099 0xae1a6801780b2 0x2514340845d173a)) (q (w 0x5d41ee86170c36 0x11dc0408029015a 0x252421d803308ea 0xa409480408053) (w 0x10ec01986290656 0xe3c5cf802a8053 0x3c40bc861b0d02 0xc2c88029010a))) (q (q (w 0xdc01c8049015e 0x12d425684b30176 0x5423b8413094e 0x12cc05d85910f02) (w 0xa625384b5095a 0x242c3c0801100a1 0x130c35686a10c3e 0x164401c80370052)) (q (w 0x12d425684b30176 0xa600a843b094e 0x156c1a680bf002d 0x1ba422c8bb108b6) (w 0x4402b8617128a 0x12405780030b22 0x12b425980bb006e 0x12f420984a7096a)))) (q (q (q (w 0xe7c062843b0872 0x1e0400a80390052 0x12b425980bb0b22 0x2ec63e84a7096a) (w 0x129c25a84ad0966 0x12cc05d85911052 0x210c25384b5095a 0x12b425980bb0b22)) (q (w 0x2ea001c4a7096a 0x12d425684b3149a 0x2ea001c003094e 0x12d425684b30266) (w 0x292001c003094e 0x12cc05d83f70092 0xc25384b5095a 0x362cb800c8007))) (q (q (w 0x192008c0030e46 0xb9c2e880010412 0x5600d84de8003 0x6455a809f1541) (w 0xc03b40178006 0x14c0a086da8037 0xae02280008053 0x82016c0030032)) (q (w 0xb6c04b865d0c2e 0x1d84004808d1592 0x1243ee83530972 0x168c02786db022e) (w 0x229401688fd0032 0x4421980031026 0x1b432e89d28043 0xa4c56484df0532))))) (q (q (q (q (w 0x11dc01081830262 0x1f741a988130016 0x168c02786db0092 0x10cc01688fd0032) (w 0x8600188a50022 0x22dc14c857516ed 0x4e403180691592 0x23f4010802908d6)) (q (w 0x13c3ee86db005a 0xd4c2d180190092 0x4400188a50866 0x3440a40118036) (w 0x29b2006c0030022 0x45c09c829906e2 0xa43f086db00c6 0x12c43b28049009e))) (q (q (w 0x7c2d140118192 0x4c01f40218006 0x7c4f980208027 0x1841a9400d801a) (w 0x2aa45e6402d8006 0x2bfc2f3801c8067 0x21e4119865b0d42 0x3d40438a5111e6)) (q (w 0x8c5aa401d85a6 0x8e255800306a6 0xa6401bc94d0e81 0x1b6c149809f0073) (w 0x12a4004881500a6 0x642d18025001a 0x1d02020c0031046 0x12e435a8009011a)))) (q (q (q (w 0x344098021102a 0x642d1816d004a 0x2b3c03840478006 0x640278025008a) (w 0xe2024c0030b46 0xa436d80630272 0x129440a8049000a 0x13c012800d008e)) (q (w 0xa600185a30032 0x24020801709bd 0x840b6800b0972 0x9400c802901da) (w 0x1200bc0030b46 0x5c0248139006e 0xa4c0108299102a 0x13c01480ed0132))) (q (q (w 0xc2d180190fba 0xea00bc01b001a 0x1cc39b822b049e 0xbfc0bc82cd0462) (w 0x5b4331861f05f6 0x130441b402191c2 0x283c14c80210d5a 0xc02280a108e2)) (q (w 0x2bc01f8025001a 0x165c07a816d0006 0xc009801b002e 0x1304412401382da) (w 0xac00289650212 0x45c4e388790d42 0x12e4004808d0db6 0x9400b816d001a))))))))) (q (q (q (q (q (w 0xc009804f0562 0x252002c01f0036 0x1140508461002a 0x1dd40614009804a) (w 0x2b5c0bc80310f86 0x1ab4331861f0c0e 0x253407a83ff13f6 0x7040f88cea8027)) (q (w 0x12c3648137001e 0x3e12484a5004a 0x4c1ce804d0a49 0x137c044800f0532) (w 0x6c0b6803d0492 0x5bc012804308a2 0x201c3c087cd003a 0x20dc00b8843095e))) (q (q (w 0xa9a007c00d094a 0xa6415182a10156 0x27ec0098055024e 0x2de45f983a70d5a) (w 0x1e04169801d001e 0x20dc3e688071086 0x3d4012800d0006 0x2bc25784510b36)) (q (w 0x165c00480c9094a 0x3e002801b002e 0x21e43508b73153d 0x1b6c08b8139138e) (w 0x324007804f0022 0xc00284a50012 0x3d400d8025001a 0x160018b6f002e)))) (q (q (q (w 0x2622b80270b85 0x3e00180050c85 0x2a7c057869f0f99 0x1ab404785970cc6) (w 0x130414c84df0032 0x11c450780950002 0x3400180450142 0x19c6014001804a)) (q (w 0x7a42a982170a32 0x15411887090096 0xb4c5308b430532 0x165c42187cd0066) (w 0x1a8c331806d0032 0x10dc23b8bcd0d5a 0x5bc2968283001a 0x46012800301d2))) (q (q (w 0xb4c48586e90011 0x1f3435086a306a2 0x165c23b8bcd100e 0x137c0018a6b086e) (w 0x1e26f80070016 0x26001800d0022 0x147c0b788d9168d 0x171464b823100ba)) (q (w 0xcc1698a610532 0x1b400c85970f9a 0x1ab4331847716f2 0x10dc5e686a30dd2) (w 0x34003800d0006 0xc2fe80090006 0x12ac00d8001015e 0x3c2558b8d001e))))) (q (q (w 0x12c432140018006 0x600280030002 0x6000800316dd 0x425b80030c85) (w 0x6a45c14001800a 0x40018353005a 0x4011800316de 0xba000c003006a)) (w 0x10006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h76 h86 h95 h97 h111 h115 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2049199 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4104,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1069,(R u98 Z2151 98),Z3417⟩,⟨Z315,(R u18 Z1306 18),Z2341,Z3684⟩,⟨Z557,Z1649,Z2690,Z3906⟩,⟨(R u111 Z759 111),(R u98 Z1943 98),(R (R Z3013 u90 90) u114 114),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1154 u31 31) u55 55),(R u111 Z2197 111),Z3488⟩,⟨Z350,Z1406,Z2378,Z3758⟩,⟨Z628,Z1746,Z2755,(R Z3928 u76 76)⟩,⟨Z792,Z2015,(R u59 Z3074 59),Z4031⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4140,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1202,Z2252,Z3553⟩,⟨(R u1 Z411 1),Z1490,(R (R Z2458 u47 47) u64 64),Z3813⟩,⟨Z663,(R u98 Z1836 98),Z2872,Z3950⟩,⟨(R Z828 u76 76),Z2051,(R (R Z3199 u61 61) u64 64),Z4051⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),Z4163,(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,Z1245,(R u111 Z2304 111),Z3618⟩,⟨Z460,Z1529,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),Z3861⟩,⟨Z718,Z1892,Z2932,Z3970⟩,⟨(R u18 Z971 18),Z2093,Z3323,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4109,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 (R u82 Z1109 82) 86),(R u98 Z2158 98),Z3445⟩,⟨Z329,(R u59 Z1361 59),Z2345,Z3697⟩,⟨Z569,(R (R Z1657 u95 95) u128 128),Z2700,(R Z3912 u115 115)⟩,⟨Z779,Z1955,(R u63 (R u59 Z3019 59) 63),Z4013⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4127 u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1177 u95 95) u119 119),(R u111 Z2209 111),Z3495⟩,⟨Z369,Z1427,(R u127 (R u111 Z2416 111) 127),Z3762⟩,⟨Z633,Z1765,Z2781,(R (R Z3934 u76 76) u115 115)⟩,⟨Z796,Z2020,(R Z3097 u64 64),Z4035⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4149,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u86 Z1212 86),Z2261,Z3582⟩,⟨(R u1 Z421 1),(R (R Z1497 u95 95) u125 125),(R u111 Z2462 111),Z3827⟩,⟨Z668,(R u98 Z1841 98),(R (R Z2883 u55 55) u64 64),Z3956⟩,⟨(R u18 (R u1 Z840 1) 18),Z2057,Z3220,Z4056⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4167,(R u86 Z281 86),(R u86 Z281 86)⟩,Z1277,(R u111 Z2313 111),Z3633⟩,⟨(R (R (R Z506 u66 66) u76 76) u90 90),Z1536,(R u34 (R u18 Z2560 18) 34),Z3874⟩,⟨Z722,Z1905,Z2958,(R Z3975 u115 115)⟩,⟨Z1023,Z2109,Z3335,Z4075⟩⟩⟩,⟨⟨⟨⟨Z88,Z4113,Z88,Z88⟩,(R u86 (R u82 Z1119 82) 86),Z2166,Z3456⟩,⟨Z336,(R (R Z1389 u95 95) u123 123),Z2365,Z3719⟩,⟨Z587,(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨Z783,(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3029 59) 63),Z4019⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4131,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1182,Z2229,Z3521⟩,⟨Z400,Z1447,(R u127 (R u111 Z2424 111) 127),Z3774⟩,⟨Z647,(R (R Z1798 u97 97) u115 115),(R u86 Z2788 86),(R Z3938 u76 76)⟩,⟨Z812,Z2028,Z3117,Z4041⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4155 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u86 Z1222 86),Z2276,Z3595⟩,⟨Z429,Z1503,(R u111 Z2468 111),Z3832⟩,⟨Z692,Z1866,(R (R Z2907 u119 119) u128 128),Z3960⟩,⟨Z924,Z2062,(R (R Z3225 u125 125) u128 128),Z4061⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1286 u81 81) u90 90),Z2329,Z3641⟩,⟨Z517,(R u86 Z1546 86),(R u59 Z2603 59),Z3881⟩,⟨Z735,(R u34 Z1918 34),(R Z2962 u123 123),Z3979⟩,⟨(R u86 Z1052 86),(R u34 Z2119 34),Z3351,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4118 u115 115),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R u59 Z2180 59),Z3463⟩,⟨Z345,Z1394,Z2374,Z3738⟩,⟨Z620,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),(R Z3922 u76 76)⟩,⟨Z787,(R u111 Z1999 111),(R u63 (R u59 Z3036 59) 63),Z4025⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z4136,(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,Z1192,Z2236,Z3540⟩,⟨Z404,(R (R Z1471 u31 31) u61 61),(R u111 Z2430 111),Z3803⟩,⟨Z654,(R u34 Z1813 34),(R u86 Z2795 86),Z3944⟩,⟨Z819,Z2040,(R (R Z3122 u123 123) u128 128),Z4047⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4159,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1233 u84 84),(R (R Z2299 u47 47) u61 61),Z3613⟩,⟨(R u65 Z447 65),Z1513,(R Z2487 u128 128),Z3854⟩,⟨Z697,Z1877,Z2912,Z3965⟩,⟨Z960,Z2076,Z3317,Z4065⟩⟩,⟨⟨Z308,(R u18 Z1299 18),Z2333,Z3661⟩,⟨Z536,(R (R Z1628 u31 31) u64 64),Z2652,Z3900⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1936 98),Z2992,Z3993⟩,⟨(R u86 Z1059 86),(R u34 Z2132 34),Z3378,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4105,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u86 (R u82 Z1103 82) 86),(R u98 Z2152 98),Z3427⟩,⟨Z317,Z1341,Z2342,Z3686⟩,⟨Z558,(R (R Z1654 u95 95) u128 128),(R (R (R Z2695 u84 84) u114 114) u115 115),Z3907⟩,⟨(R u111 Z763 111),(R u98 Z1948 98),(R (R Z3015 u90 90) u114 114),Z4007⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4123,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1155 u31 31) u55 55),(R u111 Z2201 111),Z3489⟩,⟨Z351,Z1411,Z2379,Z3759⟩,⟨Z630,Z1751,Z2761,(R Z3929 u76 76)⟩,⟨Z793,Z2016,(R u59 Z3075 59),Z4032⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4141 u115 115),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1205 u22 22),Z2254,Z3555⟩,⟨(R u1 Z415 1),(R Z1494 u95 95),(R (R Z2459 u47 47) u64 64),Z3816⟩,⟨Z664,(R u98 Z1837 98),Z2875,Z3951⟩,⟨(R u18 (R u1 Z833 1) 18),Z2053,(R (R Z3200 u61 61) u64 64),Z4053⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u22 22),Z4164,(R (R Z272 u2 2) u22 22),(R (R Z272 u2 2) u22 22)⟩,Z1259,(R u111 Z2306 111),Z3619⟩,⟨Z462,Z1530,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3866⟩,⟨Z719,(R Z1900 u97 97),Z2946,Z3971⟩,⟨(R u18 Z972 18),Z2096,Z3325,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4110,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u86 (R u82 Z1113 82) 86),(R u98 Z2160 98),Z3446⟩,⟨Z330,Z1369,Z2358,Z3703⟩,⟨Z575,(R u34 (R u1 Z1663 1) 34),Z2710,Z3913⟩,⟨Z780,Z1958,(R u63 (R u59 Z3023 59) 63),Z4015⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1179 u95 95) u119 119),(R u111 Z2214 111),Z3496⟩,⟨Z375,(R (R (R Z1441 u76 76) u84 84) u90 90),(R u127 (R u111 Z2418 111) 127),Z3763⟩,⟨Z634,Z1770,Z2782,(R Z3935 u76 76)⟩,⟨Z797,Z2021,Z3111,Z4038⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4151,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1216,Z2266,Z3589⟩,⟨(R u1 Z423 1),(R (R Z1499 u95 95) u125 125),(R u111 Z2463 111),Z3829⟩,⟨Z670,Z1850,(R (R Z2884 u55 55) u64 64),Z3957⟩,⟨(R u18 Z887 18),Z2058,Z3221,Z4057⟩⟩,⟨⟨(R u86 Z283 86),Z1280,(R u111 Z2315 111),Z3635⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R u86 Z1540 86),(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨Z723,(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125),Z3976⟩,⟨Z1038,(R Z2112 u97 97),Z3337,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4114,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u86 (R u82 Z1120 82) 86),Z2170,Z3458⟩,⟨Z340,(R (R Z1390 u95 95) u123 123),Z2367,Z3726⟩,⟨Z588,(R u34 Z1719 34),(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨Z784,(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3030 59) 63),Z4022⟩⟩,⟨⟨⟨Z174,Z4132,Z174,Z174⟩,Z1187,Z2230,Z3524⟩,⟨Z401,Z1455,(R u127 (R u111 Z2425 111) 127),Z3794⟩,⟨Z650,Z1799,(R u86 Z2789 86),(R Z3939 u76 76)⟩,⟨Z813,Z2029,(R (R Z3118 u123 123) u128 128),(R Z4044 u115 115)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4156 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u86 Z1223 86),Z2283,Z3596⟩,⟨(R u65 Z440 65),Z1504,(R u111 Z2470 111),Z3842⟩,⟨Z693,Z1867,(R (R Z2909 u119 119) u128 128),Z3961⟩,⟨Z935,Z2064,(R (R Z3226 u125 125) u128 128),Z4062⟩⟩,⟨⟨Z300,(R u18 Z1290 18),Z2330,Z3642⟩,⟨Z518,(R Z1549 u90 90),(R u59 Z2608 59),(R Z3895 u76 76)⟩,⟨(R Z746 u47 47),(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125),Z3980⟩,⟨(R u86 Z1053 86),(R u34 Z2125 34),Z3357,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4119,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1132,(R u59 Z2186 59),Z3464⟩,⟨Z346,Z1400,Z2375,Z3739⟩,⟨Z621,(R u98 Z1736 98),(R Z2751 u125 125),(R Z3923 u76 76)⟩,⟨Z789,(R Z2007 u119 119),(R u63 (R u59 Z3037 59) 63),(R Z4028 u115 115)⟩⟩,⟨⟨⟨Z194,Z4137,Z194,Z194⟩,Z1199,Z2241,Z3542⟩,⟨Z405,(R (R Z1473 u31 31) u61 61),Z2435,Z3806⟩,⟨Z656,(R u98 Z1826 98),(R u86 Z2799 86),Z3945⟩,⟨Z823,Z2043,Z3177,Z4048⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4160,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,(R (R Z2300 u47 47) u61 61),Z3614⟩,⟨(R u65 Z449 65),Z1516,Z2488,Z3855⟩,⟨Z701,Z1881,(R u59 Z2915 59),Z3966⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),Z2077,Z3318,Z4067⟩⟩,⟨⟨Z309,(R u18 Z1302 18),Z2335,Z3670⟩,⟨Z550,(R (R Z1629 u31 31) u64 64),Z2653,Z3901⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1937 98),Z2994,Z3995⟩,⟨Z1063,(R u34 Z2137 34),Z3395,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4106,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u86 (R u82 Z1107 82) 86),(R u98 Z2154 98),Z3434⟩,⟨Z318,(R u59 Z1345 59),Z2343,Z3688⟩,⟨(R Z559 u76 76),(R (R Z1655 u95 95) u128 128),(R (R (R Z2696 u84 84) u114 114) u115 115),Z3908⟩,⟨Z777,(R u98 Z1949 98),(R (R Z3016 u90 90) u114 114),Z4009⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1156,(R u111 Z2203 111),Z3491⟩,⟨Z352,Z1413,(R u127 (R u111 Z2411 111) 127),Z3760⟩,⟨Z631,Z1752,(R Z2776 u22 22),(R Z3930 u76 76)⟩,⟨Z794,Z2018,(R u59 Z3080 59),Z4033⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4145,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u86 Z1210 86),Z2255,Z3560⟩,⟨(R u1 Z417 1),(R (R Z1495 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3823⟩,⟨Z666,(R u98 Z1838 98),(R (R Z2880 u55 55) u64 64),Z3952⟩,⟨(R u18 (R u1 Z836 1) 18),Z2054,(R (R Z3201 u61 61) u64 64),Z4054⟩⟩,⟨⟨⟨Z275,Z4165,Z275,Z275⟩,Z1273,Z2309,Z3620⟩,⟨Z472,(R u86 Z1534 86),(R u34 (R u18 Z2551 18) 34),Z3868⟩,⟨Z720,(R Z1903 u97 97),Z2947,Z3972⟩,⟨(R u18 Z981 18),Z2102,Z3327,(R Z4073 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4111,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u86 (R u82 Z1114 82) 86),(R u98 Z2161 98),Z3451⟩,⟨Z332,Z1370,Z2361,Z3704⟩,⟨Z581,(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨Z781,(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3024 59) 63),Z4017⟩⟩,⟨⟨⟨Z139,Z4129,Z139,Z139⟩,(R (R Z1180 u95 95) u119 119),(R Z2220 u123 123),Z3498⟩,⟨Z378,(R (R (R Z1444 u76 76) u84 84) u90 90),(R u127 (R u111 Z2420 111) 127),Z3764⟩,⟨Z639,Z1781,(R u86 Z2783 86),(R Z3936 u76 76)⟩,⟨Z806,Z2025,Z3112,Z4039⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4153 u115 115),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1217,(R Z2271 u76 76),Z3591⟩,⟨(R u1 Z424 1),Z1500,(R u111 Z2465 111),Z3830⟩,⟨Z671,Z1852,Z2897,Z3958⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2059,Z3222,(R Z4059 u115 115)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1282 u81 81) u90 90),(R u111 Z2317 111),Z3637⟩,⟨Z512,(R u86 Z1541 86),(R u59 Z2596 59),Z3878⟩,⟨Z724,(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),Z3977⟩,⟨(R Z1046 u22 22),(R Z2115 u97 97),Z3339,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4115,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u86 (R u82 Z1121 82) 86),(R u59 Z2173 59),Z3460⟩,⟨Z342,(R (R Z1392 u95 95) u123 123),Z2369,Z3733⟩,⟨Z591,(R u34 Z1723 34),(R (R Z2747 u119 119) u125 125),(R Z3918 u76 76)⟩,⟨Z785,(R u111 Z1986 111),(R u63 (R u59 Z3031 59) 63),Z4023⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4133,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,Z1190,Z2232,Z3536⟩,⟨Z402,(R (R Z1469 u31 31) u61 61),(R u127 (R u111 Z2427 111) 127),Z3800⟩,⟨Z652,(R u34 Z1803 34),Z2793,Z3940⟩,⟨Z817,Z2031,(R (R Z3119 u123 123) u128 128),Z4045⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4157 u115 115),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u86 Z1224 86),Z2285,Z3602⟩,⟨(R u65 Z443 65),Z1507,Z2474,Z3848⟩,⟨Z694,Z1874,(R (R Z2910 u119 119) u128 128),Z3963⟩,⟨Z936,Z2065,(R (R Z3227 u125 125) u128 128),Z4063⟩⟩,⟨⟨Z302,(R u18 Z1293 18),Z2331,Z3644⟩,⟨Z519,Z1606,(R u59 Z2614 59),Z3896⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1924 34),Z2965,Z3985⟩,⟨(R u86 Z1057 86),(R u34 Z2126 34),Z3372,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4120,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1151 u31 31) u55 55),(R u59 Z2190 59),Z3465⟩,⟨Z347,Z1401,Z2376,Z3741⟩,⟨Z622,(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),(R Z3924 u76 76)⟩,⟨Z790,Z2011,(R u59 Z3042 59),Z4029⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4138,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1200,Z2242,Z3543⟩,⟨Z406,Z1478,Z2446,Z3809⟩,⟨Z658,(R u98 Z1828 98),(R Z2800 u114 114),Z3946⟩,⟨(R Z825 u76 76),Z2045,Z3197,Z4049⟩⟩,⟨⟨⟨Z244,Z4161,Z244,Z244⟩,Z1236,(R (R Z2302 u47 47) u61 61),Z3615⟩,⟨(R u65 Z450 65),(R Z1525 u22 22),Z2512,Z3857⟩,⟨Z707,Z1886,Z2922,Z3967⟩,⟨(R (R (R Z966 u81 81) u84 84) u115 115),Z2083,Z3319,Z4068⟩⟩,⟨⟨Z310,(R u18 Z1303 18),Z2337,Z3680⟩,⟨Z554,(R (R Z1630 u31 31) u64 64),Z2665,Z3902⟩,⟨(R u111 Z754 111),(R u98 Z1938 98),Z2997,Z3997⟩,⟨Z1064,(R u98 Z2145 98),Z3399,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4108 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u86 (R u82 Z1108 82) 86),(R u98 Z2157 98),Z3439⟩,⟨Z320,(R u59 Z1357 59),Z2344,Z3690⟩,⟨(R Z560 u76 76),(R (R Z1656 u95 95) u128 128),(R (R (R Z2697 u84 84) u114 114) u115 115),Z3909⟩,⟨Z778,(R u98 Z1950 98),(R (R Z3017 u90 90) u114 114),Z4011⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4125,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1167,(R u111 Z2207 111),Z3493⟩,⟨Z353,Z1418,(R u127 (R u111 Z2414 111) 127),Z3761⟩,⟨Z632,Z1763,(R Z2778 u22 22),(R Z3931 u76 76)⟩,⟨Z795,Z2019,(R u59 Z3081 59),Z4034⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4147,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u86 Z1211 86),Z2257,Z3561⟩,⟨(R u1 Z420 1),(R (R Z1496 u95 95) u125 125),(R Z2461 u64 64),Z3826⟩,⟨Z667,(R u98 Z1839 98),(R (R Z2881 u55 55) u64 64),(R Z3955 u115 115)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2056,(R Z3202 u61 61),Z4055⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4166,(R u86 Z276 86),(R u86 Z276 86)⟩,Z1274,Z2311,Z3632⟩,⟨(R Z483 u2 2),(R u86 Z1535 86),(R u34 (R u18 Z2557 18) 34),Z3873⟩,⟨Z721,(R Z1904 u97 97),Z2948,Z3973⟩,⟨(R u18 Z985 18),Z2106,Z3328,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4112,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u86 (R u82 Z1115 82) 86),(R u98 Z2163 98),Z3452⟩,⟨Z334,Z1381,Z2363,Z3706⟩,⟨Z585,(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨Z782,(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3025 59) 63),Z4018⟩⟩,⟨⟨⟨Z159,Z4130,Z159,Z159⟩,(R (R Z1181 u95 95) u119 119),Z2223,Z3500⟩,⟨Z388,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u127 (R u111 Z2422 111) 127),Z3773⟩,⟨Z643,(R (R Z1795 u97 97) u115 115),Z2787,(R Z3937 u76 76)⟩,⟨Z811,Z2026,Z3113,Z4040⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4154 u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1218,(R Z2275 u76 76),Z3594⟩,⟨(R u1 Z426 1),Z1501,(R u111 Z2466 111),Z3831⟩,⟨Z681,Z1854,(R (R Z2906 u119 119) u128 128),Z3959⟩,⟨Z917,Z2061,(R (R Z3224 u125 125) u128 128),Z4060⟩⟩,⟨⟨Z288,(R (R Z1285 u81 81) u90 90),(R Z2327 u125 125),Z3639⟩,⟨Z513,Z1542,(R u59 Z2602 59),Z3879⟩,⟨Z726,(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125),Z3978⟩,⟨(R u86 Z1051 86),Z2117,Z3341,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u86 Z1126 86),(R u59 Z2178 59),Z3462⟩,⟨Z343,(R (R Z1393 u95 95) u123 123),Z2371,Z3735⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),(R Z3919 u76 76)⟩,⟨Z786,(R u111 Z1993 111),(R u63 (R u59 Z3035 59) 63),Z4024⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R Z4135 u115 115),(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,Z1191,Z2233,Z3538⟩,⟨Z403,(R (R Z1470 u31 31) u61 61),(R u127 (R u111 Z2428 111) 127),Z3801⟩,⟨Z653,(R u34 Z1810 34),(R u86 Z2794 86),Z3943⟩,⟨Z818,Z2034,(R (R Z3120 u123 123) u128 128),Z4046⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4158,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1228,(R (R Z2297 u47 47) u61 61),Z3604⟩,⟨(R u65 Z446 65),Z1510,Z2479,Z3849⟩,⟨Z695,Z1875,(R Z2911 u128 128),Z3964⟩,⟨Z941,Z2070,(R Z3229 u128 128),Z4064⟩⟩,⟨⟨Z307,(R u18 Z1297 18),Z2332,Z3651⟩,⟨Z525,Z1617,Z2647,Z3897⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1932 98),Z2989,Z3987⟩,⟨(R u86 Z1058 86),(R u34 Z2131 34),Z3375,(R Z4091 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4121,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2192 u47 47),Z3467⟩,⟨Z348,Z1404,Z2377,Z3756⟩,⟨Z625,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2753,(R Z3925 u76 76)⟩,⟨Z791,Z2013,Z3071,Z4030⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4139,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1201,Z2247,Z3547⟩,⟨(R u1 Z408 1),Z1479,(R (R Z2456 u47 47) u64 64),Z3810⟩,⟨Z660,(R u98 Z1829 98),Z2859,Z3949⟩,⟨(R Z826 u76 76),Z2047,(R (R Z3198 u61 61) u64 64),Z4050⟩⟩,⟨⟨⟨Z247,Z4162,Z247,Z247⟩,Z1241,(R u111 Z2303 111),Z3617⟩,⟨(R u65 Z452 65),(R u86 Z1528 86),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),Z3860⟩,⟨Z713,Z1888,(R u59 Z2928 59),Z3969⟩,⟨(R (R (R Z967 u81 81) u84 84) u115 115),Z2088,Z3321,Z4069⟩⟩,⟨⟨Z314,(R u18 Z1305 18),Z2339,Z3682⟩,⟨Z555,(R (R Z1631 u31 31) u64 64),Z2671,Z3903⟩,⟨(R u111 Z757 111),(R u98 Z1942 98),Z3003,Z3999⟩,⟨Z1065,(R u98 Z2148 98),Z3405,Z4103⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
