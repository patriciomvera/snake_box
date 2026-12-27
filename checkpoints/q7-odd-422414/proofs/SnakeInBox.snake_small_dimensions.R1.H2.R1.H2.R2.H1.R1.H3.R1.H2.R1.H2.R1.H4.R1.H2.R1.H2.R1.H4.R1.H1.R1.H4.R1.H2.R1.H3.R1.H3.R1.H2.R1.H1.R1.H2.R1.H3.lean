import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2548303 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123156980039726) (lf 155655) (lf 155655)) (lf 3288670247) (lf 1504246261309030414) (lf 712759)) (node (node (lf 113809185431691) (lf 123159127523406) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688721) (lf 14832803989) (lf 3457327)) (node (lf 100615582834835) (lf 66524816023577) (lf 139103322218709) (lf 3482023)) (node (lf 8117414157133615890572) (lf 1745101) (lf 1941613) (lf 119857237147676))) (node (node (node (lf 4764917767) (lf 12214640694) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 53331750395921) (lf 139104664395965)) (node (node (lf 114908697059469) (lf 133055269191766) (lf 114908697059469) (lf 114908697059469)) (lf 32439284424723) (lf 14430052505) (lf 3375425)) (node (lf 10330428900450345598984) (lf 103916399648939) (lf 1585320401323032608) (lf 83572547584016)) (node (lf 35736342749201) (lf 4899528713) (lf 8855504637150434525356) (lf 117658348077086))) (node (node (node (lf 1812062219) (lf 12483084346) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 132505178579089) (lf 3482023)) (node (node (lf 3422740499) (lf 131956428636256) (lf 3422740499) (lf 3422740499)) (lf 7852171315) (lf 1558296054712647706) (lf 3490127)) (node (lf 50029859659787) (lf 103916399665309) (lf 1908965) (lf 131951059927056)) (node (lf 123705863905425) (lf 120410416455883) (lf 64329148424243) (lf 12483584058))) (node (node (node (lf 112710479093899) (lf 16241279040) (lf 112710479093899) (lf 112710479093899)) (lf 1360113478899417102) (lf 120410953375891) (lf 3473695)) (node (node (lf 99516339626131) (lf 15704342630) (lf 99516339626131) (lf 99516339626131)) (lf 3691405351) (lf 68725718605901) (lf 3490145)) (node (lf 120409073868939) (lf 35738222010417) (lf 136904835670185) (lf 10201374744)) (node (lf 1482921) (lf 6241787981) (lf 136905641320629) (lf 15704809578)))) (node (node (node (node (lf 1138823) (lf 128654538260526) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 936862535504150670) (lf 8121131065)) (node (node (lf 96217938927759) (lf 128656685744206) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446953) (lf 1540278906820018198) (lf 3195187)) (node (lf 100615582834823) (lf 136901614297241) (lf 139103322218653) (lf 3252619)) (node (lf 1288047087694594062) (lf 1630279) (lf 68727060930605) (lf 131951865233436))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 58827831894059) (lf 101553310987325458780586000) (lf 139104597278908)) (node (node (lf 114910844559501) (lf 14630559834) (lf 114910844559501) (lf 114910844559501)) (lf 100617462112403) (lf 16711852185) (lf 3522881)) (node (lf 12416393367) (lf 1548349) (lf 15101206689) (lf 100065222246416)) (node (lf 53328528777241) (lf 1646791) (lf 1657386792527921232) (lf 15369224222))) (node (node (node (lf 5033385995) (lf 136351925076026) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 132506252353681) (lf 3178761)) (node (node (lf 5570453523) (lf 835685) (lf 5570453523) (lf 5570453523)) (lf 12416622771) (lf 121510733373595) (lf 3342675)) (node (lf 87421711769747) (lf 139100906021021) (lf 7047274567) (lf 85772107743256)) (node (lf 352291) (lf 120410282221707) (lf 134706483716275) (lf 13825064995))) (node (node (node (lf 918828891648401546) (lf 14362001475) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510351) (lf 1089988771796639890) (lf 3195173)) (node (node (lf 954862087519273109) (lf 16912449638) (lf 954862087519273109) (lf 954862087519273109)) (lf 12416639155) (lf 68725987057741) (lf 3211625)) (node (lf 8043618172539877081226) (lf 1441187618644951072) (lf 59930564976683) (lf 131951596797976)) (node (lf 1876149) (lf 15906480331) (lf 139104933028021) (lf 16241680498)))) (node (node (node (node (lf 1335435) (lf 138550143057966) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 1712209) (lf 16712016057)) (node (node (lf 113811198697611) (lf 138552290541646) (lf 113811198697611) (lf 113811198697611)) (lf 132503030833297) (lf 118211594469526) (lf 3211577)) (node (lf 118208171532423) (lf 1531963) (lf 8265136760400524181660) (lf 3219847)) (node (lf 1318945) (lf 47834057990151) (lf 132507057873101) (lf 10603487262))) (node (node (node (lf 7305658333200028598407) (lf 12482773050) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90068884532266470469812234) (lf 123709085573321) (lf 3162371)) (node (node (lf 7674566190327676371080) (lf 131956025983066) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213631667) (lf 16711753881) (lf 3227973)) (node (lf 6789122479188201341064) (lf 68723839311931) (lf 128658163130530) (lf 113259361976336)) (node (lf 35736342700049) (lf 1908937) (lf 132507057856721) (lf 133051511095326))) (node (node (node (lf 11476787339) (lf 14362001472) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 50033618214931) (lf 3424537)) (node (node (lf 12013756563) (lf 16107044965) (lf 12013756563) (lf 12013756563)) (lf 16443187381) (lf 120960977551514) (lf 3391835)) (node (lf 120407060603027) (lf 1135011022429913260) (lf 6912794663) (lf 100065759117336)) (node (lf 1466531) (lf 129206509461643) (lf 134156727894194) (lf 14630469667))) (node (node (node (lf 43431850270727) (lf 835651) (lf 43431850270727) (lf 43431850270727)) (lf 1450033) (lf 7852499029) (lf 3326245)) (node (node (lf 30238650343447) (lf 138554169589866) (lf 30238650343447) (lf 30238650343447)) (lf 1515577) (lf 123709890977997) (lf 3457387)) (node (lf 103914386186389) (lf 811075) (lf 1630361895557480490) (lf 86871887822876)) (node (lf 30239724199943) (lf 14027432077) (lf 991335) (lf 16912769148)))) (node (node (node (node (lf 1543577607) (lf 113261912113206) (lf 1543577607) (lf 1543577607)) (lf 12416524425) (lf 62128917192783) (lf 1711436585663037500)) (node (node (lf 6420178585566483398790) (lf 15369683030) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1080961229026328720) (lf 15101255881) (lf 3506491)) (node (lf 7896026205551422750854) (lf 1414163272303001626) (lf 9298167940976408625308) (lf 3473789)) (node (lf 53328528793629) (lf 118210990497927) (lf 130307900154029) (lf 102265185058846))) (node (node (node (lf 110511187435657) (lf 119859250413626) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 123709085573265) (lf 3260675)) (node (node (lf 7674638256168252833928) (lf 15033213024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8929061900174174208146) (lf 1117015867118911640) (lf 3162443)) (node (lf 50031738724379) (lf 68723839311925) (lf 860261) (lf 9664503824)) (node (lf 88521357631633) (lf 58829979639883) (lf 132506722107568) (lf 11678277678))) (node (node (node (lf 13624500363) (lf 1876032) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 118211795902611) (lf 3375389)) (node (node (lf 29139004497941) (lf 16643981413) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 53332555817037) (lf 3318163)) (node (lf 120407194820755) (lf 1499311) (lf 62129454243881) (lf 113259898847256)) (node (lf 1384611) (lf 1053962173263995018) (lf 2007157) (lf 1335397))) (node (node (node (lf 25840603750411) (lf 16643981379) (lf 25840603750411) (lf 25840603750411)) (lf 26941189333009) (lf 1810645) (lf 3162411)) (node (node (lf 47830836371463) (lf 136355683172466) (lf 47830836371463) (lf 47830836371463)) (lf 35737953542169) (lf 121510733455517) (lf 3285391)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 129758144512170) (lf 10469507100)) (node (lf 100616656707719) (lf 8707854109071898132620) (lf 942167) (lf 11677491246))))) (node (node (node (node (node (lf 548871) (lf 11677769774) (lf 548871) (lf 548871)) (lf 3825541159) (lf 1504245711217672206) (lf 13798705061769037660214)) (node (node (lf 87420906365063) (lf 13825253454) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605713) (lf 1761367) (lf 3506479)) (node (lf 87421443301511) (lf 94300641405253634983526424) (lf 123709890928797) (lf 3506545)) (node (lf 1302559) (lf 1876173) (lf 68727060930667) (lf 123155772080156))) (node (node (node (lf 9597689991) (lf 15369420854) (lf 9597689991) (lf 9597689991)) (lf 58827026571307) (lf 62128917192777) (lf 139104127525053)) (node (node (lf 97316511015049) (lf 136353804124246) (lf 97316511015049) (lf 97316511015049)) (lf 63225878437907) (lf 16711868569) (lf 3408193)) (node (lf 10330428900450345582600) (lf 103916399648923) (lf 193520556703776) (lf 85771570872336)) (node (lf 53328528793617) (lf 7047094345) (lf 9298226494919463764140) (lf 119857371365406))) (node (node (node (lf 2885804043) (lf 128655343566906) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 132506252353737) (lf 3514795)) (node (node (lf 5570224147) (lf 133055940280416) (lf 5570224147) (lf 5570224147)) (lf 4094107701) (lf 1558296054712582170) (lf 3539279)) (node (lf 50031738740763) (lf 139100906021045) (lf 1941733) (lf 133050571571216)) (node (lf 1008894837821505688) (lf 129206509478091) (lf 7718330451) (lf 524323))) (node (node (node (lf 95118293082253) (lf 16643981376) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899384334) (lf 133605092909203) (lf 3490079)) (node (node (lf 99516339658901) (lf 16107044966) (lf 99516339658901) (lf 99516339658901)) (lf 3691405335) (lf 68725718605853) (lf 3514795)) (node (lf 6862900449933387776138) (lf 1441187618913452080) (lf 1080992018976014504) (lf 15369175064)) (node (lf 1876137) (lf 7315529805) (lf 139104664576213) (lf 16107044899)))) (node (node (node (node (lf 1204359) (lf 131953073193006) (lf 1204359) (lf 1204359)) (lf 3288670217) (lf 114363102478478) (lf 8121032761)) (node (node (lf 113810124972175) (lf 131955220676686) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446929) (lf 14430134471) (lf 3309875)) (node (lf 118209782161559) (lf 136901614182553) (lf 139103053717661) (lf 3277175)) (node (lf 1288047087694561294) (lf 47834058006599) (lf 110016824868412175078228012) (lf 133051376877596))) (node (node (node (lf 13355835527) (lf 133053121708086) (lf 13355835527) (lf 13355835527)) (lf 58827026554891) (lf 123709085573325) (lf 139104060407996)) (node (node (lf 114910844559497) (lf 15369715802) (lf 114910844559497) (lf 114910844559497)) (lf 133602945179827) (lf 16711950537) (lf 3547567)) (node (lf 10268876937) (lf 35738222026805) (lf 123709823778976) (lf 102264245534736)) (node (lf 35736342732817) (lf 15638012103) (lf 1657386792527921200) (lf 10604036126))) (node (node (node (lf 10403029131) (lf 138550948364346) (lf 10403029131) (lf 10403029131)) (lf 7315365933) (lf 8855446076609772716176) (lf 3522833)) (node (node (lf 10403111059) (lf 1876070) (lf 10403111059) (lf 10403111059)) (lf 12685058227) (lf 120960977617098) (lf 3424599)) (node (lf 87421711769739) (lf 139100905971869) (lf 7047274535) (lf 86871619387416)) (node (lf 417827) (lf 129206375243915) (lf 134706483585203) (lf 13825761358))) (node (node (node (lf 1171471) (lf 14630469699) (lf 1171471) (lf 1171471)) (lf 11879702671) (lf 1089990970819895442) (lf 3227941)) (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 12416639143) (lf 53332555702301) (lf 3309929)) (node (lf 1286173) (lf 581699) (lf 1630362445917470794) (lf 133051108442136)) (node (lf 1026919682631073954) (lf 13758980237) (lf 139104664330421) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 102266795671606) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 53331750412365) (lf 136905574121656)) (node (node (lf 113810124955783) (lf 119861129461846) (lf 113810124955783) (lf 113810124955783)) (lf 132503030800529) (lf 15101255893) (lf 3359035)) (node (lf 118209782210711) (lf 33539064487963) (lf 9298167940976811344028) (lf 3375485)) (node (lf 18144022470681) (lf 56630151012359) (lf 132507057873069) (lf 10940039198))) (node (node (node (lf 9740205152083120300038) (lf 12482797626) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129204227498123) (lf 132505178595529) (lf 3187075)) (node (node (lf 7674638247921714299016) (lf 133055537627226) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133602945163411) (lf 1117015867253227720) (lf 3293509)) (node (lf 1269787) (lf 68723570860085) (lf 133056209641634) (lf 117657408552976)) (node (lf 53328528744465) (lf 1646729) (lf 132506990739664) (lf 136350046027806))) (node (node (node (lf 13624270987) (lf 14630469696) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 102158438002440724053245970) (lf 3522841)) (node (node (lf 14161240211) (lf 16108003440) (lf 14161240211) (lf 14161240211)) (lf 12685058197) (lf 120410617757850) (lf 3473755)) (node (lf 102814874558603) (lf 1532087) (lf 1908841) (lf 102264782405656)) (node (lf 1859747) (lf 129207314768011) (lf 134156727763122) (lf 14631067738))) (node (node (node (lf 25840603766799) (lf 15704342595) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622125) (lf 1745107) (lf 3162407)) (node (node (lf 47830836387863) (lf 133057014022256) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 139103322218715) (lf 3506539)) (node (lf 103914386186381) (lf 598083) (lf 130307900334283) (lf 95667980976156)) (node (lf 56628540203047) (lf 15906611405) (lf 991319) (lf 100067235512366)))) (node (node (node (node (lf 1543626759) (lf 117659958689846) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 53331750412305) (lf 1711436585662906428)) (node (node (lf 1187857) (lf 14362132566) (lf 1187857) (lf 1187857)) (lf 1080961229026295952) (lf 16711950551) (lf 3522875)) (node (lf 1253401) (lf 1414163272302936090) (lf 1843297) (lf 3506557)) (node (lf 18144022437905) (lf 118211393151111) (lf 139104396091597) (lf 10603724830))) (node (node (node (lf 900812294652502150) (lf 123157785346106) (lf 900812294652502150) (lf 900812294652502150)) (lf 6862972516324592599178) (lf 132505178595473) (lf 3293443)) (node (node (lf 1204243) (lf 15369764960) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 1794139) (lf 3342667)) (node (lf 32437673615379) (lf 68723839311917) (lf 893029) (lf 15369109520)) (node (lf 88521223381137) (lf 99739700883462732043010058) (lf 1085497268139327664) (lf 12214255651))) (node (node (node (lf 7453250302387237781643) (lf 835648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1433647) (lf 133605361361107) (lf 3359007)) (node (node (lf 46731190542357) (lf 16644874360) (lf 46731190542357) (lf 46731190542357)) (lf 3825655859) (lf 68725987057755) (lf 3375457)) (node (lf 120407194820747) (lf 1499295) (lf 108807751456828358694338600) (lf 117657945423896)) (node (lf 1417379) (lf 1679437) (lf 112434528969722038816768052) (lf 835619))) (node (node (node (lf 25840603750407) (lf 16912449603) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688745) (lf 2007253) (lf 3244331)) (node (node (lf 47832447049751) (lf 138554706460786) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023605) (lf 139103053766861) (lf 3375473)) (node (lf 8117414157133615939732) (lf 1679561) (lf 129758144315562) (lf 10469531676)) (node (lf 783718705347707014) (lf 1695823) (lf 942135) (lf 113261375242286))))) (node (node (node (node (node (lf 155659) (lf 15369355310) (lf 155659) (lf 155659)) (lf 2751782921) (lf 113813078204559) (lf 2039929)) (node (node (lf 96216999387271) (lf 15369617486) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446957) (lf 5839151127) (lf 3522863)) (node (lf 100615985504407) (lf 136901614297269) (lf 139103322218701) (lf 3539313)) (node (lf 17044242358287) (lf 1876181) (lf 62129722712141) (lf 10469818396))) (node (node (node (lf 13355786375) (lf 12214648886) (lf 13355786375) (lf 13355786375)) (lf 58827831877675) (lf 53331750363153) (lf 139104597410012)) (node (node (lf 114908697059465) (lf 138552827412566) (lf 114908697059465) (lf 114908697059465)) (lf 92487031301390908245950482) (lf 16711950549) (lf 3473729)) (node (lf 84122774184073) (lf 12550824107) (lf 1585320401323032608) (lf 86871082516496)) (node (lf 53330676293663) (lf 12101532530700077023240) (lf 9298240007367613317292) (lf 123155906297886))) (node (node (node (lf 5033287691) (lf 131953878499386) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 123709085524113) (lf 3547567)) (node (node (lf 3422773267) (lf 136354475212896) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 1558295504352788506) (lf 3342673)) (node (lf 85231410240267290920763402) (lf 103916399599773) (lf 2007269) (lf 136349106503696)) (node (lf 1008894837821472912) (lf 113813212455051) (lf 7718199347) (lf 1335360))) (node (node (node (lf 112710479126669) (lf 16912449600) (lf 112710479126669) (lf 112710479126669)) (lf 1360112928808026126) (lf 133605361344659) (lf 3522847)) (node (node (lf 117108525703317) (lf 16241279078) (lf 117108525703317) (lf 117108525703317)) (lf 3691307031) (lf 68725987057749) (lf 3539297)) (node (lf 8043618172539944263826) (lf 1441187618913452064) (lf 1117020815994978472) (lf 10201382936)) (node (lf 1482925) (lf 14027432139) (lf 139104664576181) (lf 16107462768)))) (node (node (node (node (lf 1335431) (lf 133052584837166) (lf 1335431) (lf 1335431)) (lf 3825541129) (lf 114363102445710) (lf 16712114409)) (node (node (lf 113811198713999) (lf 133054732320846) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849709) (lf 14430134423) (lf 3326259)) (node (lf 118208171532435) (lf 833265998702641304) (lf 139103053652125) (lf 3449251)) (node (lf 1288046537603203086) (lf 56630151028807) (lf 110016824881924623227781164) (lf 136349911810076))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 132505178595533) (lf 1139544861982818492)) (node (node (lf 114910844690577) (lf 14630568026) (lf 114910844690577) (lf 114910844690577)) (lf 133603213615283) (lf 15101141145) (lf 3178821)) (node (lf 12416393365) (lf 35738222026797) (lf 1859683) (lf 9664200720)) (node (lf 53328528777233) (lf 1712329) (lf 1657386792527724592) (lf 128653464518686))) (node (node (node (lf 11476770955) (lf 548928) (lf 11476770955) (lf 11476770955)) (lf 11879686315) (lf 1728595) (lf 3211543)) (node (node (lf 12013723795) (lf 15704342629) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 990912328639266970) (lf 3539287)) (node (lf 120407194837147) (lf 139100905906333) (lf 6913024071) (lf 10200834072)) (node (lf 1368227) (lf 129207314800843) (lf 133605898215603) (lf 14362001443))) (node (node (node (lf 17043571204107) (lf 15033172035) (lf 17043571204107) (lf 17043571204107)) (lf 11745452175) (lf 1744981) (lf 3260709)) (node (node (lf 17044108140563) (lf 133056611369066) (lf 17044108140563) (lf 17044108140563)) (lf 12282388631) (lf 68725987057693) (lf 3359083)) (node (lf 85837127663781805736280084) (lf 614467) (lf 1630362445917470762) (lf 136349643374616)) (node (lf 1368103) (lf 14832771277) (lf 9298276040562678857908) (lf 16644333688)))) (node (node (node (node (lf 89070240874630) (lf 12214337590) (lf 89070240874630) (lf 89070240874630)) (lf 11879653513) (lf 53331750412361) (lf 2072701)) (node (node (lf 113811198697607) (lf 123159664394326) (lf 113811198697607) (lf 113811198697607)) (lf 797232803100295312) (lf 16711868629) (lf 3391803)) (node (lf 118209782145159) (lf 33539064422427) (lf 9298167940976811278492) (lf 3391869)) (node (lf 18144022470673) (lf 118211393167559) (lf 139104127639757) (lf 95668115193886))) (node (node (node (lf 84122371432583) (lf 113262180548666) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 114912858284177) (lf 3195139)) (node (node (lf 7674638256168252850316) (lf 136354072559706) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133603213598867) (lf 1008923978503880856) (lf 3342661)) (node (lf 32437673631771) (lf 68723570860077) (lf 1876069) (lf 119856431841296)) (node (lf 53330676293657) (lf 15638012041) (lf 132506990739632) (lf 138549069316126))) (node (node (node (lf 11476885643) (lf 15033172032) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 120410953392339) (lf 3244315)) (node (node (lf 14161436819) (lf 16241279077) (lf 14161436819) (lf 14161436819)) (lf 16443220149) (lf 1810525) (lf 3490139)) (node (lf 120407060603019) (lf 1532079) (lf 66528037642343) (lf 10201071640)) (node (lf 434217) (lf 981897982156300426) (lf 1099011914909499570) (lf 15033172003))) (node (node (node (lf 43432789811215) (lf 16107044931) (lf 43432789811215) (lf 43432789811215)) (lf 26941189365777) (lf 14832804051) (lf 3211559)) (node (node (lf 47832447000599) (lf 136355548954736) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 123709890977949) (lf 3539307)) (node (lf 103914654638221) (lf 630851) (lf 130307900137643) (lf 100066027552796)) (node (lf 56628003266567) (lf 14832738445) (lf 991287) (lf 102266258800686)))) (node (node (node (node (lf 2617368583) (lf 119858981978166) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 62127843434513) (lf 1711436585126035516)) (node (node (lf 82209907429036952849072136) (lf 128657222615126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1466419) (lf 15101255833) (lf 3277117)) (node (lf 31337759285257) (lf 1414162721943142426) (lf 193520556802128) (lf 3539325)) (node (lf 35736342749209) (lf 113263121064070) (lf 139104396091565) (lf 10603749406))) (node (node (node (lf 900812294652559497) (lf 12483076154) (lf 900812294652559497) (lf 900812294652559497)) (lf 8633913990596238000266) (lf 132506252353741) (lf 3326211)) (node (node (lf 1812111379) (lf 15033221216) (lf 1812111379) (lf 1812111379)) (lf 3825639475) (lf 51133398212635) (lf 3359055)) (node (lf 50029859659795) (lf 68723839311901) (lf 958565) (lf 9664512016)) (node (lf 123705863938201) (lf 99740291179273090748661770) (lf 1990771) (lf 12215148598))) (node (node (node (lf 86321394720907) (lf 15704342592) (lf 86321394720907) (lf 86321394720907)) (lf 26941189349391) (lf 133604958691475) (lf 3408159)) (node (node (lf 86321931657363) (lf 16912449637) (lf 86321931657363) (lf 86321931657363)) (lf 3825655847) (lf 53332555816989) (lf 3408225)) (node (lf 120409073901723) (lf 1433759) (lf 136905372803273) (lf 119856968712216)) (node (lf 1482915) (lf 5436448843) (lf 139104933028083) (lf 1335398))) (node (node (node (lf 43433863667727) (lf 117661569302606) (lf 43433863667727) (lf 43433863667727)) (lf 35737416622097) (lf 1745045) (lf 3359023)) (node (node (lf 84023517546404981246148614) (lf 138555109113976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 35737953443865) (lf 121510733389981) (lf 3408241)) (node (lf 8117414157133615939724) (lf 1745097) (lf 1062978719843958954) (lf 113260167282716)) (node (lf 819747502366670982) (lf 1504246261309063238) (lf 843863) (lf 117659421818926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677777966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 114363102478534) (lf 8121131113)) (node (node (lf 113809185431687) (lf 13825261646) (lf 113809185431687) (lf 113809185431687)) (lf 35737416572945) (lf 5839052823) (lf 3162419)) (node (lf 118208171548823) (lf 136901614297257) (lf 123709890863261) (lf 3342709)) (node (lf 1288047087694594070) (lf 125358554317000) (lf 68726792478765) (lf 128653330300956))) (node (node (node (lf 10134610055) (lf 128655075131446) (lf 10134610055) (lf 10134610055)) (lf 32438747488267) (lf 62128917192721) (lf 139104597409980)) (node (node (lf 97316510998665) (lf 123159932829786) (lf 97316510998665) (lf 97316510998665)) (lf 92487031319405306755432466) (lf 15101239449) (lf 3506497)) (node (lf 10268893333) (lf 12550758555) (lf 15101305041) (lf 95667175669776)) (node (lf 35736342732825) (lf 14027399367) (lf 1974385) (lf 10604027934))) (node (node (node (lf 2885902347) (lf 133053390143546) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 132505178546321) (lf 3383707)) (node (node (lf 5570256915) (lf 138553498501216) (lf 5570256915) (lf 5570256915)) (lf 4094074901) (lf 121510733439179) (lf 3277139)) (node (lf 85232590957988797898440714) (lf 139100906021037) (lf 7047274595) (lf 138548129792016)) (node (lf 319523) (lf 129207314784459) (lf 134706483716307) (lf 1335363))) (node (node (node (lf 112711552868493) (lf 13825065027) (lf 112711552868493) (lf 112711552868493)) (lf 11879702699) (lf 981902380739747986) (lf 3178789)) (node (node (lf 954862087250813074) (lf 16643981414) (lf 954862087250813074) (lf 954862087250813074)) (lf 11437233557518980268054) (lf 53332555767837) (lf 3178857)) (node (lf 8043618172539944263818) (lf 1441187618913386528) (lf 1925227) (lf 128653061865496)) (node (lf 1876141) (lf 14832738507) (lf 139104933028053) (lf 16241279011)))) (node (node (node (node (lf 1204363) (lf 136351119769646) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 113813011087502) (lf 16712114361)) (node (node (lf 113810124955787) (lf 136353267253326) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849681) (lf 14430036119) (lf 3359031)) (node (lf 118209782145171) (lf 1116994424628740264) (lf 9298167940976811344076) (lf 3187075)) (node (lf 720663361889681550) (lf 56630687948871) (lf 139104396091627) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 138550679928886) (lf 13356032135) (lf 13356032135)) (lf 90068884478223274941366282) (lf 114912858316945) (lf 1139544861982818492)) (node (node (lf 6493974569610265067656) (lf 128657491050586) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602810945683) (lf 16711950489) (lf 3195205)) (node (lf 12416393353) (lf 35738222026781) (lf 63229100089443) (lf 9664225296)) (node (lf 53330676293661) (lf 15638077641) (lf 1657386792259289136) (lf 131951999451166))) (node (node (node (lf 10403045515) (lf 13825065024) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 50033483997203) (lf 3277079)) (node (node (lf 14161207443) (lf 15705350250) (lf 14161207443) (lf 14161207443)) (lf 12685090997) (lf 120960977617050) (lf 3359067)) (node (lf 102814874558611) (lf 851282596235411612) (lf 6913024039) (lf 95667712540696)) (node (lf 1400995) (lf 120410416439435) (lf 134156727894226) (lf 14362632278))) (node (node (node (lf 17043571204103) (lf 1876035) (lf 17043571204103) (lf 17043571204103)) (lf 792729753094504590) (lf 7852433491) (lf 3309861)) (node (node (lf 17044108140551) (lf 136355146301546) (lf 17044108140551) (lf 17044108140551)) (lf 828762948696850582) (lf 123709890978005) (lf 3391851)) (node (lf 86322065875085) (lf 680003) (lf 1630362445917274154) (lf 138548666662936)) (node (lf 56628003282983) (lf 15906513101) (lf 991347) (lf 16912449571)))) (node (node (node (node (lf 1006706695) (lf 12214362166) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 62127843434569) (lf 1711436585663037532)) (node (node (lf 113811198828687) (lf 14362124374) (lf 113811198828687) (lf 113811198828687)) (lf 1080961229026328744) (lf 14430150809) (lf 3473723)) (node (lf 7895918115861830975622) (lf 1414163272303001642) (lf 9298154428528259072156) (lf 3416479)) (node (lf 35736342749213) (lf 113812943986823) (lf 139104127639725) (lf 100066161770526))) (node (node (node (lf 92919001391241) (lf 117660227125306) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 132506252353743) (lf 3227907)) (node (node (lf 7674638256168252850312) (lf 138553095848026) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 6863008549520194945170) (lf 1117010369560772760) (lf 3375433)) (node (lf 50029859676187) (lf 68723570860061) (lf 827491) (lf 123154966773776)) (node (lf 53330676293649) (lf 1663051) (lf 132506990543024) (lf 11677319203))) (node (node (node (lf 13624369291) (lf 827456) (lf 13624369291) (lf 13624369291)) (lf 12684992653) (lf 133605092925651) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 16242221170) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002857885867424759956) (lf 53332555817045) (lf 3539291)) (node (lf 120409073885339) (lf 1532063) (lf 62129454243913) (lf 10201096216)) (node (lf 10773348927599370633250) (lf 1053955576194228362) (lf 133605831098546) (lf 15033720928))) (node (node (node (lf 43433863553039) (lf 16241279043) (lf 43433863553039) (lf 43433863553039)) (lf 35737416622121) (lf 16443416787) (lf 3309863)) (node (node (lf 47830836371475) (lf 138554572243056) (lf 47830836371475) (lf 47830836371475)) (lf 66524279136281) (lf 139103053766869) (lf 3244397)) (node (lf 6936696433977169445004) (lf 696387) (lf 129758144512202) (lf 102265050841116)) (node (lf 88859811120682653817520134) (lf 15906480269) (lf 942183) (lf 11677466670)))) (node (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 62128917192781) (lf 139104664527069)) (node (node (lf 79724190736521) (lf 131955757547606) (lf 79724190736521) (lf 79724190736521)) (lf 32439284441139) (lf 16711868617) (lf 3350935)) (node (lf 10330428900450345598996) (lf 12685107379) (lf 193520556802080) (lf 3383707)) (node (lf 53328528793625) (lf 117661167575174) (lf 132507057627309) (lf 113260301500446))) (node (node (node (lf 1138699) (lf 15369453626) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 123709085556881) (lf 3350935)) (node (node (lf 1812127763) (lf 128657893703776) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 1558296054712647754) (lf 3457359)) (node (lf 32437673615371) (lf 95509714816837451367415836) (lf 1876195) (lf 128652524994576)) (node (lf 123705863938193) (lf 99740291233316286277107722) (lf 7852679219) (lf 12482723875))) (node (node (node (lf 112709673787531) (lf 16107044928) (lf 112709673787531) (lf 112709673787531)) (lf 1360113478899417126) (lf 133605361377491) (lf 3440927)) (node (node (lf 99516071190675) (lf 16913309820) (lf 99516071190675) (lf 99516071190675)) (lf 3825655831) (lf 68725718605909) (lf 3473761)) (node (lf 120409073868947) (lf 102266796621982) (lf 136905372803241) (lf 123155503644696)) (node (lf 1417385) (lf 6241755211) (lf 136905641320661) (lf 15704342563))) (node (node (node (lf 87420906365067) (lf 119860592590926) (lf 87420906365067) (lf 87420906365067)) (lf 62126769446959) (lf 16443482325) (lf 3408175)) (node (lf 87421443301523) (lf 66524816023593) (lf 139103053766813) (lf 3457393)) (node (lf 8117414155484147122316) (lf 1876169) (lf 129207784521898) (lf 117658213859356)) (node (lf 1384489) (lf 1504246261309063182) (lf 843831) (lf 119858445107246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23fe140828b0fed 0x23fc393827f0e59 0x240620c83fc91ff 0x23d4481c5f111c5) (w 0x241e1d68386920b 0x242620783a70815 0x20b2485c5fd1145 0x1cc130490d8bfe)) (q (w 0x196e38f865a921f 0x244e0c389118d42 0xd9a48ac71f0d41 0x50c0c349179222) (w 0x1ecc42481a51233 0x17c43b2491b916a 0x22f42f888c4923b 0x24860288098923f))) (q (q (w 0x234491c42f0815 0x249e32286a8924b 0x190c353492986d2 0x20ea495c66306d2) (w 0x12841c3492d8286 0x24c638f867c925f 0x2102499c1a50a45 0x1b6a49ac8ad0286)) (q (w 0x17c448649378cb6 0x239c2fa8824921b 0x1c7c349490d921a 0x1cf249cc6db0d27) (w 0x1c9249dc8e3084e 0x19ba49ec7af084e 0xde40eb86b30db2 0x25062f888bc927f)))) (q (q (q (w 0x132a48ac9150cf9 0xf944834943879a 0x23824a2c40d120f 0x1c7c37d49478be2) (w 0x10bc21a83869293 0x199632286649297 0x162c33587090ded 0x171c2bb458b83ae)) (q (w 0x253e49886fa929b 0x19824a8c27f06d1 0x1e224a9c6810e02 0x17c44244955865e) (w 0x17cc47a49579082 0x256e2f988c492b3 0x148a4aec5fd1081 0x216a4afc4270366))) (q (q (w 0x17cc44d49618be2 0x242c47349638be2 0x50c0c4490b92c6 0x20b24b3c1a512cb) (w 0x206a4b4c5f30c02 0x228e4b488a30bea 0x9824a2c945081d 0x1e543cc89698452)) (q (w 0x6940d0873692d7 0x74415a801492db 0x25c62f888ac92df 0x199c343c70f0d0d) (w 0xd8a4b9c1d7054a 0xb442f649758662 0x25e601781fa92ef 0xe9c1ce842d070d))))) (q (q (q (q (w 0x25f64a9818892f7 0x25fe0cf80f10315 0x189a4c0c2c9056d 0x1a824c1c24f04a2) (w 0xd9418b89858d26 0x16ca4c3c1a50662 0x1a0413149898b1e 0x262e0c586610c82)) (q (w 0x133c2958473120d 0x17742e9498d89a2 0xd9c488818a931f 0x1c5438b86dc9323) (w 0x26563e780149327 0x1a9c4cbc6e30dc1 0xd9c4cdc5211333 0x1afe38086be933b))) (q (q (w 0x1a84323867d04c5 0x10024cfc3670cfb 0x1b6c323c6470d7a 0x1a0c37186c09343) (w 0x268e13184010d83 0x1a8a4d2c9370a41 0xd9a4d3c7150e2e 0x26a637086430d4e)) (q (w 0x26ae0a881550029 0x1b6c4d6c71f0d9d 0x26c63218698935f 0x19744d9c7170d29) (w 0x26c64d886d4936b 0x26ae3e089ab1071 0x54c3e9c7d30029 0x53e4d58157029e)))) (q (q (q (w 0x520a9c9ad0e25 0x1f1400a49ab8fe2 0x1f5e3eb80148f8b 0xe1a3e0c7c10029) (w 0xe1a4dbc4f10862 0x13424dcc5050a02 0x24ba4ddc4fb0782 0x1904340492f892e)) (q (w 0x15141a786268d03 0x26f60f381e90a86 0x5960b3800f02c9 0x520b3c42b070d) (w 0x1a3a4dfc15902b6 0xa7418c468f8e3e 0x150c2a286249383 0x1b2e38686ca9387))) (q (q (w 0x1aa42d786450e09 0x271630087a08d53 0x1ef400a49c78f2e 0x1a1632286848f7b) (w 0x1c524e4c4fb070d 0x190c33149cb8e2e 0x215417a88c48c87 0x1c443344663903e)) (q (w 0x22524e6c1d70d22 0x1f3c0f5495b92b6 0x1ab41bc47cf9132 0x150c2a28626939f) (w 0x237c3f881ea93a3 0x1e842f987b28fe3 0x127425788a291bf 0x75c31f867093a7)))))) (q (q (q (q (q (w 0x14fc2a285d08c7f 0x275649886da8ce3 0xd5c40949d784c6 0x8d611a857a93b3) (w 0x1af24edc5dd0ba1 0x277e36d89dd8e3e 0x19824f0c7170da1 0x279620089e38d7e)) (q (w 0x2624f3c59b0b6d 0x27a6206840700a6 0x10324f5c3cf0995 0x1e3a4f6c091073e) (w 0x1e124f7c331065e 0x211a4f8c841065e 0x62a4f9c78b065e 0x273418149f59256))) (q (q (w 0x1ee400a49cd91b2 0x1f2e3e5801493ef 0x27e629f85450b9d 0x16e20fdc1cd03f5) (w 0x15924fdc20f0422 0x27f62db85b5075e 0x27fe2fe85f71141 0x21043d581350f09)) (q (w 0x15042a286129403 0xeb41d885b89407 0xeb41f2844a940b 0x1bfa503c40d081e) (w 0x138c4534a098c82 0x15ea505c783118e 0x1bb2506c24f04b2 0x8a418d4a0f8e3e)))) (q (q (q (w 0x9f41b44a11866e 0x19f633e83689427 0x15b42d589490dd9 0x77c0f2830e8ddb) (w 0x285e1098294942b 0x168a50cc9a706c9 0x261418c4a1b8a86 0x1c3c3184a1d86ca)) (q (w 0x287e0eb80070cce 0x16da510c2230456 0x8a41324a2384e2 0x289e0ac87c4944b) (w 0xd9a514c6a106cd 0xcc4515c261122a 0x18c40034a2d84fa 0xe9c1cf46318c66))) (q (q (w 0x1bf64e586fc8c67 0x18ce20786330815 0x19fa517c98506cd 0x1a5634a8a318e2e) (w 0xbd617982f50ed9 0x203a4c2c9850635 0x204a519c8490452 0x5742674a3585e6)) (q (w 0x28e62198386946f 0x1872322c6450d35 0x14fc299469b8b02 0x1a4c389453383a6) (w 0x15402b857e9477 0x28fe2c08618947b 0x15fa520c3cd081d 0x15e2521c05100a6))))) (q (q (q (q (w 0x252435e4a458b1e 0x190435249498b5e 0x163c31246418dfe 0x272627b89c88dff) (w 0xb543124a478996 0x1c5c3774a498c56 0x2936219840c9497 0x1bba4a7c94f04c1)) (q (w 0x1c3c35c46ef9462 0xde41dd86ad0d73 0x1ab627789b68777 0x18a24dbc3cd09a5) (w 0x9f43a04a318bce 0x96c13f8a4f9016 0x293e47f8a4e94a3 0x218a529c5830c39))) (q (q (w 0x124c1c342f785ee 0xe7252ac491072a 0x29662488a578752 0x16b252dc45f09a5) (w 0x13c41c34a5d8b06 0x298619b877894bf 0xb6016802f0921 0xeb4531c479070d)) (q (w 0xe542034a6587da 0x16dc10b856494cf 0x11ec1c34a698b66 0x124c24c838694d7) (w 0x29be1cd849094db 0x20c2538c4ab070d 0x11d41c34a738452 0x29de028801494eb)))) (q (q (q (w 0xa62277c4ef14bd 0x59a14cc29b03be 0xa8450f41678862 0xb542f6429b853e) (w 0x76400a429f8c42 0xa86221838683b3 0x14aa221c5530c25 0x11ec3124a5f875a)) (q (w 0x14c629f853094f3 0x14524d4c9a90a3d 0x148a289c5130702 0x1b8c3814515884e) (w 0x29f623f85ce94f7 0x101a53fc45b099e 0x13cc3144a81879a 0x2a161d484909507))) (q (q (w 0x147a543c0730e51 0x13540c38a89926e 0x117c52d84cb0266 0x134c1f384ce9517) (w 0x2a3e0798186951b 0x175a548c3370635 0x1c5c32e4a938562 0x2a5e4da8188952b)) (q (w 0x2a6619881a10632 0x2a3c54dc9b50635 0x15c1eb4a9d826a 0xd9254fc4cf0996) (w 0xfcc2d14aa1867a 0x2a8e2c1856a8b47 0x2464368ca950da1 0xe1a54ac1430986))))))) (q (q (q (q (q (q (w 0x29c2552c4ad094e 0x10f41504a71894a 0xee409b84c28543 0x16cc12a85a2887b) (w 0x1c0436945a38b72 0x167c1c346f18de2 0x148a380ca050b6a 0x2aa60c48aa7926e)) (q (w 0x61a555c0750836 0x8c01d4aad826a 0x130a011c0b9016a 0xa44f44aaf89b6) (w 0x13c2054ab1881a 0x26bc28f4ab380ae 0x15da55bc4c1156b 0x1b8255cc3c30b2a))) (q (q (w 0xac42e84a7b94f6 0x2af622f87fe9577 0xff255fc1a50fed 0x1fda560c52313be) (w 0x17fc3f94ac3836e 0x61a563c807158b 0x17c44034aa7954e 0x7ea565c80f1593)) (q (w 0x17f43fe420f841e 0x2b3e2f8880e959b 0x1fca568c6dd0a3d 0x17f44034ad38bea) (w 0x2b5e0da87f695ab 0x2b6640384951599 0xde255fcabf0f29 0x2b6456746b58d6a)))) (q (q (q (w 0x269c30e4adb900e 0x1fdc19887f495bb 0x2b8619887f695bf 0x61a571c23912dd) (w 0x249c5504ae5926e 0x10442034aa18dca 0x102c015840695cf 0xe6c013840e95d3)) (q (w 0xd5c56f4aeb94de 0x2a8428f4aed8f2a 0x2bbe19b83189543 0x147256acad50ff9) (w 0x15fa578c5a914f6 0x29de575840b14ee 0x2bce3fd84190a39 0xacc56687b914ee))) (q (q (w 0x1c5438b86dd158a 0x173c2eb85d90c2e 0x1e5253bc8071022 0x2bde3938af58116) (w 0x2be62038ae9073d 0x68c29089370311 0x1e543938143084e 0x1ac00a808f0102)) (q (w 0x1fd43dc840b15d2 0x67c0a18aa6926f 0x3ac089874f0f2a 0x2bee3fa84910946) (w 0x1064183844315e1 0x24dc4038acf0ff6 0xacc15582b103d6 0x20143dc85c9158e))))) (q (q (q (q (w 0x2afa221c4db1016 0x147c21387270116 0xd4c49b4afd8a3a 0x2bcc57e840a926f) (w 0x185c38a87170dba 0x29dc22185d30bb2 0x16641f783e90b02 0x204426d85911016)) (q (w 0x201456d83870b2a 0x166620c85ac8887 0x1c560288ae30475 0x2b3c38bc49b1599) (w 0x110c4008a77900e 0x110c26587fe8887 0x2b6c1c383f307d2 0x118c49b4443900a))) (q (q (w 0x26bc290493795f2 0x1fdc0a181a50982 0xd4c1ad87f50f2a 0x2b1c49b87fb0832) (w 0x16541f7881109b6 0x24de4058443089a 0x2b1e1c384571599 0x201c2218805126e)) (q (w 0x164456349379002 0x201c2218805126e 0x24dc1f48ac6926f 0x24de4038443100a) (w 0x24dc3ff845f1599 0x201c38b88070886 0x2ada221c807159e 0x1e543fb8143034a)))) (q (q (q (w 0x24de1a9835b0fea 0x2b1e2f082ab0ba1 0x1032358c6b106f1 0x50c5764adb8052) (w 0x1a6418b831d15c7 0x1b8419286e30fea 0xf0c3fd84190a3a 0x136c2bc8577043e)) (q (w 0x175c2ee829d1022 0x2bb640584430b9e 0x1302570cae1062d 0xc4c0ff89730192) (w 0x186c0f583350666 0xa742e985d90bc2 0x1a6438d86cf15c2 0x1b8436d86e30e3e))) (q (q (w 0x1ee43db84db0a3a 0xc4e2de88051006 0xc4a367c5dd0c49 0xfb436788110bfe) (w 0x1443fa840b0822 0x15ec10f82390466 0x77c0fd42338786 0x183c1a982ef0476)) (q (w 0x8e6159810f0ba6 0x1ee41198015158a 0xf0c575857b100e 0xd4c57d42338886) (w 0x201c2ff87f3073a 0x174c30782ee8627 0x87c1db857a873b 0x1a6435e8ae11202)))))) (q (q (q (q (q (w 0x1b8436d86e30e3e 0x1af620c84db0a3a 0x14341f38a0d069d 0x1af440886cf0c4e) (w 0xe7414e85c90556 0x12441c483530fea 0x1fcc189802d022a 0x106440384430bfe)) (q (w 0xe1c57682330ff6 0x1d3a119c80b100a 0x128c3f98a8b01e2 0x543ca82390332) (w 0x2bac559857b137e 0x2a443fa42398f72 0x1a642bd821f064e 0x106428e86e10dc6))) (q (q (w 0x1dcc40882390ff6 0x135427e83ed1392 0x2a341e381330996 0xe1c22182330ffe) (w 0x2002119c80b100a 0xc72119c2330936 0xf0c57c42398286 0xe761c381670627)) (q (w 0x1af61e384f10995 0x8ce40382331599 0x174a370c2110ac5 0x130a38fc5e10556) (w 0x42c25c47b78286 0x1acc1bc49bf8922 0x2a2e1e384ca8d67 0x173c2eb82cd0bd9)))) (q (q (q (w 0x201c1198ace9523 0x1c542f085d28467 0x16dc2af824d03d6 0x15ec2058ae90b66) (w 0x16da38ac3c3085a 0x26a439382710882 0x67c19881431556 0xd4c3ca87f70fea)) (q (w 0x1d3c56284db06b6 0x2b343fd88070946 0xe1c1198715100e 0x1c563dc88050886) (w 0x201c38a87171001 0x6940db8af68e2b 0x1c5638a8aca8e2f 0x28342d9855f03d5))) (q (q (w 0x189c1f383ed0596 0x2b3c2ee86cf0ba6 0x110c3dc87151022 0x8cc4028387100e) (w 0xffc4ef85208e2b 0x16da576c07515c3 0x1541f6823b049a 0x1ee454684cb064e)) (q (w 0x1c543ff83c70af6 0x110c40283870466 0xc9e4d085228467 0x8ca36ac6e30da9) (w 0x584269423395b2 0x147c49c83188dc7 0x1ee60d281430e2b 0x15e42bb805907a9))))) (q (q (q (q (w 0x2b6628086249343 0x135426d86251021 0x201c1198ace95e7 0x2b3e14e83168467) (w 0x189257bc4790a55 0x1d40c44afb9372 0x2bfe179836895fb 0x279603a89e50311)) (q (w 0xae2298c1d30a61 0x73c11d42b983a2 0x8f60e7823c8477 0xada0fec1cd03f9) (w 0x15144bb42b783a2 0x17b62a285ec92ef 0x158a2d0c5430b41 0x150c2d245638a82))) (q (q (w 0x15962a085648b4b 0xa7a4c0c1d11301 0x724117429f88fe 0x7360e68978845f) (w 0xef21dfc36d077d 0x72411843bd86da 0x156e29c855a8463 0xa9a2edc53d0bb5)) (q (w 0x72c15242a78396 0x163629d858c854b 0x7da229c36f08a5 0x72c4b941f7838e) (w 0x25e63f589cc92e7 0x1a4e6c1c91441 0x18f4003463b8c76 0x18d631a80068c7b)))) (q (q (q (w 0x1a31bc637000d 0x199c0eb40078c72 0x199e33481d68c73 0x75a334c66b03ad) (w 0x19bc0eb466b8cda 0xde6357837883af 0x180a1d2c6b70749 0x1c3432846038e16)) (q (w 0x192e355864a8ca3 0x19ca329c6ab0ca5 0x1c3c33c466d8e1e 0x19ce38886888cdf) (w 0x199a31ac7110c69 0x1c441bc46678e22 0x18de384863686f3 0x1ac2334c7090cd1))) (q (q (w 0x1be400346798e12 0x19ae37c866a800f 0x1aca31dc6d90c75 0x1a7c34646898db2) (w 0x18f634f863c8d1b 0x520eec1dd0029 0x73c00a41d383a6 0x7460e88014839f)) (q (w 0x520edc1db0029 0x1f6400a469f8f8e 0x1abe3c980148d57 0x52358c7dd0029) (w 0x1f9400a46b38fd2 0x1b663f680148d6f 0x7aa00ac7e10029 0x440f5400d801a)))))))) (q (q (q (q (q (q (q (w 0x4e00981ea8023 0x27b20f5c545053d 0x64c54e429f8012 0x1c260d18aaa8df3) (w 0x9540ef85650b71 0x4e457745659436 0x1c3629885ce8e17 0x1c3e008800d03a1)) (q (w 0x16da388c1390ee5 0xc542b7479387e6 0xd9c32085ac8f8f 0x1f761e484d08fb3) (w 0x29a23f0c3c115f1 0x11d453e47e58b36 0x174423b85d68fd3 0x27b64f181888fdb))) (q (q (w 0x14c1ec4a218806 0x286a53ec40d080e 0x2a762d985b904aa 0x1682555c6d10989) (w 0x2b64577c62904b2 0x2c0619d863e95b3 0x4e430e81530985 0xd9a581c33709c6)) (q (w 0x16b2582c3310c82 0x33c2334b079412 0x2c2e06a84669613 0x14aa586c52d0bad) (w 0x2c3e283843f037e 0xc6a588c27106cd 0x18f43644a97952e 0x344fb4b1388a6)))) (q (q (q (w 0x174a58ac0110026 0x2c6614e8b17889a 0x2c324f6c9ed07fd 0x27da586c29d089a) (w 0x185a58dc10f022a 0x249c1b24b1d8b02 0x20342fb8806963f 0x61c48883649643)) (q (w 0x2c960c387949647 0x1692593c3490c51 0x2ca62bb857f04a2 0x1892595c58f1341) (w 0x1342577c5e715de 0x132a596c3b70266 0xf345944b2f876e 0x1aa635483689653))) (q (q (w 0x2cc609b84e30981 0x1242599c2d50c55 0x26bc2624b358056 0x1fdc3ca81431266) (w 0x2cde1a9835b0fea 0x163259cc3e70aed 0x2c52122c56b048a 0x6bc4d4458d900a)) (q (w 0x2cee4cb851c962b 0xe1a59ec3650fed 0x29e259fc50b0a1a 0x2b5c28f4a7988f2) (w 0x2d0e22689369683 0x185a5a2c1b506c9 0x115c2e74b479396 0x17942e84b498bc6))))) (q (q (q (q (w 0xf1c2bb4b4b8556 0x26a43fb4b4d8b22 0x147a5a7c2710652 0x2d4e30d8b519326) (w 0xd945aac9990a3d 0xcc458f86e496af 0x2d660aa8a5a963f 0x2c525adc5d90ba1)) (q (w 0xb542f64b15865e 0x163c4a686fe96bb 0x2d7e4d28186929b 0x2d861d683b11311) (w 0x11a25b1c0dd01ad 0x1af45b2c4d101a6 0x2d9e1c084f1078e 0x27025b4c2a10a55))) (q (q (w 0x2dae26785d30266 0x2d6a5b6c49316d1 0x18fc3834b5b8a5a 0x13f427c838696df) (w 0x19a433d822e96e3 0x19a64c9861c845f 0x19ee27683370a42 0x1c9a5b9c59b0c49)) (q (w 0x11042d94b758526 0x15741c34b778b22 0x127c24a838696f3 0x12c4254838696f7) (w 0x2d965b284ca96fb 0x133a5bfc33106c9 0xcc41b34b8182a2 0x122c5978ac09707)))) (q (q (q (w 0xc143094b2f8712 0xd343154b858bd2 0x2c142d74b878b2e 0x2e265078aa2960b) (w 0x2c9607581131649 0x1fca5c5c3311351 0x201c5c6c5ff1686 0x127c5c68232971f)) (q (w 0x2b2c40385fd0ffa 0x8cc55e84db1642 0x201c2fe87fd093e 0x186a55ecacb1642) (w 0x11942eb4a199432 0x200455e8810971b 0x110c5798b8e957b 0x2ada5c7c3b10466))) (q (q (w 0x6d428687f50e22 0x189c579844d068e 0x1d3c2c687f70d9e 0x2e1418385950466) (w 0x1fcc5bd849f0946 0x201c2fe85ff0ffa 0x17744028b8f0c26 0x272436747119002)) (q (w 0x110e4028443171f 0x1ffc221849f15a9 0x2b2c5908abd0e22 0x10642c18af08887) (w 0x1fcc5a185ce8e23 0x2c8440385ff0a62 0x2af656584db0c1a 0x14742a38b890db5)))))) (q (q (q (q (q (w 0x2e2a388c4190e22 0x1c0413887f7036a 0xc542b84701900a 0xff4261861b0a9a) (w 0x27744d68a0f1396 0xee428e86db0dba 0x2dd42dc431589b6 0x163418a84110836)) (q (w 0x173c3fa85d90e02 0x2c845a1871f1526 0x202c2ff87f3092a 0x128c3a788070e22) (w 0xc561dc84db1596 0x167c380c2910b75 0x202429883148e23 0x110c4088ad5157a))) (q (q (w 0x2b5c56843159002 0x2af622684bf13c2 0x166c4058419166d 0x173c2268abd15e6) (w 0xee42ff85310fe6 0x128c3a788071012 0x2b2c2ee880516f6 0x110c18a8ad51642)) (q (w 0x183438643159002 0x185c2ec870c957b 0x160c28e86dd1396 0x55458d4af18832) (w 0xcdc1c487730922 0x19144ee831907fa 0x117c28e86e50db6 0x132a579c1331642)))) (q (q (q (w 0x163258dc3f307d2 0x16ec39382930e22 0x185a2c6c4110836 0x19144e5831d0ad2) (w 0x147457986e50dba 0xa7415887f50b1a 0x14c42ff85d70fe6 0x1c342ec85e1100e)) (q (w 0x202455e8af11016 0x2dec58d8a8d0266 0x2c8422f88051596 0x2bc627d86ce8e23) (w 0x2dec58d87111022 0x2c84565880508be 0x1ffc221880115aa 0x3ac2484711862a))) (q (q (w 0x4cc5978aa715e7 0x17842c64b2f899e 0x2cbc20c880b0e1a 0x5343ca819f157a) (w 0x128c2678b1b0e9e 0x1636402845f16f6 0x2b5255ec1b50a45 0x204427687730b1a)) (q (w 0x110c4008acb1642 0x1c4426a83150ffe 0x117c58d8b7a8b1b 0x16343678ad5165f) (w 0x2b2c402871109aa 0xc5659083150ffe 0x2bc22c6c3ed070d 0x16ca388cb7b165e))))) (q (q (q (q (w 0x16743134acb87ca 0xe1c2cd86ce95e3 0x2cde22d89c9165f 0x2c2e2e78b0b0ba1) (w 0x2bd218aca770629 0xf0c3a7840b033e 0x2bd64028b7b0946 0xf0c20587170fed)) (q (w 0x158a38bc4a9070e 0x12c438b4b43842e 0x101c1d48af88e2f 0x2e26239894296eb) (w 0x8ea5c8c3c116c9 0x1ae41de4b9384a2 0x11dc4a146b9939e 0x2bbc1c3447788fe))) (q (q (w 0x2e461c08b9095df 0x1342070c0e105ad 0x14420542d796e2 0x2e2623c8b8880a3) (w 0x18fa5cac37d0a21 0x25ca5cbc2850512 0xa240618b99857a 0xa1448c87b906ca)) (q (w 0x1fdc3ca83311352 0xd4c1ad89370fea 0x200c40385ff0fe6 0x1b9433289270b7a) (w 0x117c24f82328f73 0x200c3dc87fe9007 0x1ee659088111002 0x1ee456b84a30e9d)))) (q (q (q (w 0x1ee656a880b1002 0x1fea401c3b70815 0x104428f831515ea 0x1ee428e84270e4e) (w 0x2afa3dcc80b1002 0x1ee456a4abf86b6 0x2b7e1a98ade8f73 0x1ffc3fa8ae30981)) (q (w 0x1fcc226845f0562 0x17fc2e785d10ffa 0x176440385310bfa 0x26b44e586170c3a) (w 0x20242c186db0dba 0x2afc56242b19022 0x1ee4158851f100e 0x203c4058b211002))) (q (q (w 0x2c9454282328563 0x2afc49b8143089a 0xd6c3ca83530fea 0x1e5640287108467) (w 0x1ffc2ff82330fe5 0x201c56688070f2a 0x1d3a119c6e50cca 0x147456b84110e2e)) (q (w 0x1fec40282330a3e 0x24dc3f94233862a 0x113422f87ff0bfe 0x177440385310b9e) (w 0x2c8440782b10466 0xf9c53142339002 0x8ce1198ad48563 0x8ca38bc3c1125d))))))) (q (q (q (q (q (q (w 0x2dbc2ed42339592 0xeae1d584068f2b 0x173a3dcc3d10815 0x202622b87f58bbe) (w 0x202e232815f09a5 0x16ca491c3c31245 0x288c4d4493787d2 0x2b7c30e87f70b02)) (q (w 0x272c40385ff0fe6 0x10b456b851f0dba 0x20142518b7b0e9e 0x200456a83150ff6) (w 0x101a55fc8110466 0x10b451c4ac58786 0x10cc2ae8a9c9473 0x10cc5334acd870e))) (q (q (w 0xc4e1bd831294cf 0x203a56fc45b0b9d 0x2d3c3134abf957e 0x10b42cd8ad70b6e) (w 0x20142518b7b0e9e 0x1f842988b0a95c7 0x2bd61bd83810626 0x163c5b08a79070d)) (q (w 0x1fdc49486e494f3 0x1d3c1788ad71682 0x2814258861304e2 0x11cc386474f8aba) (w 0x201457a8a79070e 0x2cf23fbc5dd15c6 0xca4493861305e2 0x18a43728ac30b62)))) (q (q (q (w 0x299428e87270d9e 0x1d3c3fb84110876 0xc543fd85dd100a 0x2c84400880f157e) (w 0x12ca119cac90466 0x29f2259c37b0702 0x1d3e1bd8727872a 0xada2b2c3e90ac9)) (q (w 0x24dc54e47f78596 0x15962b28a68926f 0x148a53ac3e714e9 0x133254ec5a914f6) (w 0x2b4a55fc491080a 0x27dc4078a6f022a 0x133c1e0815116f6 0x201422f84cb13d6))) (q (q (w 0x1fec276877309aa 0x136c3ff8b21062a 0x1dce40082331022 0x2b523ffc4651701) (w 0x11cc23547738ee6 0x20461f783869003 0x122c1f783e9080d 0x1b3c2e7849f070e)) (q (w 0x1ff44078b490bba 0x135440285fd0be2 0xc543fd88070a62 0x110c11987731642) (w 0xc5653d85ae8467 0x63a221c4270a2a 0x29dc11947738292 0x1fee4d8831a8467))))) (q (q (q (q (w 0xdec1d48b6114f9 0x201e1f98626900b 0x16ca4fbc0f11529 0x16ca53bc38707e6) (w 0x19a428f4ac38c1a 0x2b2618a85228cd3 0x20b2569c1390981 0x136c5c54ad58bde)) (q (w 0x2b8e0a487bc95af 0x26a2550c4ed1541 0x20b257ac33d09da 0x17dc4124b218602) (w 0x136c4cd8b82964b 0xe6c23989449337 0x52c5714b3d94de 0x2d0656e8b8295c7))) (q (q (w 0x20925a7c1b11029 0xc045ab4b6f8bfa 0x4ec09f863c9703 0xd94162861a9717) (w 0x9dc31c42c58672 0x26145c14b9b84e6 0x50431d4b9d8662 0x140c1c34b9f827a)) (q (w 0x137458a4ba18a0e 0xcac17c83649747 0x28c62858a30974b 0x75a4f3c44113cd) (w 0x1ef25d3c27304ee 0x3441180130022 0x2eae0da88149753 0x2eb623d84730b9d)))) (q (q (q (w 0x2ebe0db827d1335 0x18a25d8c47308cd 0x3244b94bb38596 0x134406984ca976b) (w 0x2c262398b08976f 0x2ee628f89af097d 0x2ea24efc9df07fd 0x10e42954ba99046)) (q (w 0x8741da80229777 0x95431540238172 0x8440fe4bbd84a6 0x2f061d88386977f) (w 0x2f0e3de896f1719 0xab615685e10ba1 0x1a25e2c2530b6d 0x1a60bc817b04ae))) (q (q (w 0x1d7a5e3c1370311 0x198e17986630946 0xf609782190079 0xcdc5088a3b14a5) (w 0xe6c043840c825f 0x2f2e4e484ce9793 0x253e52e8229129d 0x2f361c38479099d)) (q (w 0x16324c2c98506cd 0x163626984d108ea 0x175c2e782cd056d 0x2f462308a58979f) (w 0x175a5e9c45f0bad 0x2f5622f85cf059a 0x175a5ebc243143d 0x2f6622f8bd5056e)))))) (q (q (q (q (q (w 0x2d8a5e6ca8d1799 0x198c40f4b6388c6 0x2f6e2398a6e8cc7 0x15da34ac695062d) (w 0x15ba5c9c57f1726 0x2a145e646ef8dde 0x102c1d3858c979b 0x7bc50f43a7881e)) (q (w 0x29ec2924bdd83ea 0xfcc288452594ba 0x4ba5efc6290c4e 0xb34309412f89da) (w 0x16042bd4be18572 0x19be337863897c7 0x97a225c3ed0895 0x9fc57f4be58d0a))) (q (q (w 0x11cc245894495ff 0x25161db857088e7 0x295e248802b14ad 0x1c9e1bd83ad0e4d) (w 0x2f8a5f3c27d1705 0x13425f1c5ad043e 0x2fa6371846908ea 0x11a2401c4111005)) (q (w 0xe5c526446988ea 0xe1c22d8bca949b 0x2fb61d4839e97d7 0x16ca5f7c5dd1575) (w 0x2dec5854bf18aba 0x15fc3148543098e 0x1744192831f0af2 0x184a263c5dd0b9e)))) (q (q (q (w 0xadc4c081e91782 0x173c06a84c71783 0xada263c5dd0ba2 0xf9c165857d0642) (w 0xc862ca86250c4e 0x3541908bad098d 0xc862ee85d10b9e 0x77c10985b90b49)) (q (w 0x241c1d88613061a 0x15fc2a18b7d070e 0x2f0419282ad0af2 0x17442e780d50642) (w 0xfa42bf430d975a 0x16442b144c78af2 0xc9415b81e106f6 0x158a2bec0d5098e))) (q (q (w 0xf9411d82670b6e 0x184c2be85770796 0xadc4c081e103ca 0xc341bd84c7064a) (w 0xc362e885cf01aa 0x2144192c5fd10b5 0x227c2fe88e28797 0x1dc03e87248afb)) (q (w 0x1e7c03987309783 0x17fc40a4bc19782 0x221a5fac85b17e7 0x22f25fbc8190bfe) (w 0x10025fcc81f0bfe 0x10742d7438f871e 0x20a42ff88e297f7 0x2a7620c8a9c97fb))))) (q (q (q (q (w 0x277e20c89df0a45 0x21543cd81a30e59 0x1e842fe87aa97ff 0x208c2ff88ca9803) (w 0x17f42ff881a9807 0x226c3008824980b 0x28242d54c05980a 0x1e7c09a877c980f)) (q (w 0x4d43c44c09906a 0x147a605c8450f5e 0x3c44fa4c0d89da 0x1e5c2ff87aa981f) (w 0x23a42ff882e9823 0x305620c83fe9827 0x21f260bc5fd110d 0x1f43cd4c19982a))) (q (q (w 0x343594c1b909e 0x1f0260ec8d70022 0x4c41f8011001a 0x3400886ae983f) (w 0x30863d480130f52 0x3400880130f89 0xfbc50d4c2390b2 0x119a50dc5b50b72)) (q (w 0x13743c74c2588ea 0x127c01e478f89b6 0x13743bb40318062 0x27741ff403d9076) (w 0x30a62c785b4984f 0x29621fec3b907f9 0x11641c34c2b88c6 0x1e0427688b688b3)))) (q (q (q (w 0x1774313478f8f1e 0x30be0298a5a985b 0x2c5a618c3f30b41 0x1e3c5054b178bb2) (w 0x189c61886288f1f 0x10fc22283869417 0x26e44e48510887f 0x111623f8b3f07da)) (q (w 0x1b8630983b10dc1 0x30c61e9815509a1 0x30ce04080870d5d 0x1eca61ac4190a41) (w 0x17dc2f887b1185a 0x30e62aa85aa986f 0x1bfa61dc5c90a65 0x18aa599c58f1666))) (q (q (w 0x1eaa222c627088a 0x30dc3d54c3d8bee 0x30fe02b8162986f 0x31062f483430c4d) (w 0xab4621c5f70f61 0x31042c787ab0a62 0x31161838c109883 0x184c30f8621186d)) (q (w 0x271a30fc55f188a 0x184c2cd830716f6 0x18862af87a90c4a 0x18842ee8c3d0f61) (w 0x3104310cc210c3e 0x29c44dc8b72938f 0x1b3c6214c378f52 0x2dec2fe87a09883))))))))) (q (q (q (q (q (q (q (q (w 0x1eac3d48c410b36 0x1e6c5118ba29883 0x1e8c3b883870b36 0x272459f8a6508f2) (w 0x183461b87a51882 0x271c3cc87a90aba 0x288e1678612938f 0x2dec4e24c378bd2)) (q (w 0x2e143cb87a90b36 0x189e2f48c370c4e 0x271c313861f1841 0x17a451186288c3f) (w 0x187e4e3861f0c42 0xe1a310c3b90985 0x9c44944627888e 0x27160ab84ce9253))) (q (q (w 0xc6a4e3cb7b1761 0x24c434982610082 0x8a42b64a238452 0x308626d87a29763) (w 0x102a61bc6850dad 0x2342054c41879a 0x35415c4c438872 0x311e16685cb188b)) (q (w 0x175a624c3b911e1 0x16843174c4b8a62 0x2b4a2d0c3810a02 0x1eaa317c44d0daa) (w 0x6dc5164c4d8be2 0x286e2af8a1a945b 0x313e1bf83850969 0x19b41bc800303ed)))) (q (q (q (w 0x81c2ad86e70dd2 0x6dc3d240038a72 0x18aa1bcc96d0e4a 0x106440c46e78b2a) (w 0x13d44c646e99052 0x314603e881892db 0xe1a629c4190a45 0xfbc53545eb8bd6)) (q (w 0xeb453284450c52 0xcbc0d7899c98ab 0x315e24c84ee933b 0x316607f81030f79) (w 0xfdc032834f0c55 0x2c262468b0898b7 0x30ca5ffc37917fd 0x41462c4c338116))) (q (q (w 0x1c3e009870e98b3 0x2a42402c3ad1009 0xdb435c4a9193f2 0x1b8650186e08d73) (w 0x286a57ac1af15e9 0xdec3f04a1b83be 0x2f760e38bdc8fc3 0x2e02033c06718b5)) (q (w 0xfd40334b81836a 0x307e41f8c1e80cf 0x1fb63f685ed0ba1 0x58a59ac0271669) (w 0xe9a62dc0090016 0xbc5df4c5d879a 0x317e4cb851e977f 0x3186448841b0e8d))))) (q (q (q (q (w 0x2682631c3e507a9 0x150c2da4c658a86 0x27243ee45b58a82 0x16411d47dd97d6) (w 0x184a5f5c5790aee 0x10744404c6785aa 0x2443574c698e6e 0x131c2d24c6b812a)) (q (w 0xf4431945798af2 0xee426245a58012 0x31be1dc857098db 0x15c21dac3b50075) (w 0x167431546f18de2 0x31ce2838a6c98e3 0x34008801303a5 0x19ac34e4c758a7e))) (q (q (w 0x158c1d783aa8d3b 0x31de22f85ce8757 0x297263cc0ef0c79 0x298a37eca530dfa) (w 0x16aa63dc4910752 0x2c5c30d4c7d8b02 0xf3457c4b178982 0xc141838c7498ff)) (q (w 0x15402c8a5a9903 0x3216243818a9907 0x2794504854917f5 0x10744b281430cc2) (w 0x24541b14bfb80ea 0x340e7491584c2 0x4d43c04c878026 0x322e0c489651913)))) (q (q (q (w 0x1bbe11486ef12d1 0x229a646c5dd0c25 0x3222647c8810772 0x17fc4724c898286) (w 0x3ec078875a9923 0x204c114882681f7 0x4c00687d69927 0x6a43904c958022)) (q (w 0x50c3b841ad835a 0x3cc40d4c978272 0x259207dc0fb0ea2 0x325264cc26112a6) (w 0x27541304c959176 0x4c00686b093ab 0x307264dc8cb0022 0x1b041ff4c1d8026))) (q (q (w 0xedc2b746c184c2 0x327e0398c98993b 0x1d0c3d882290346 0x10ec2dc4ca191da) (w 0x329622f8bcc9947 0xd9a653c07d0805 0x6741b24ca984fe 0x81c2ad4cab85e6)) (q (w 0x1f444042078a96 0x32be03e898a995b 0x27d2598c6d11661 0x1c1a658c27d00e6) (w 0xb0415285db0d1a 0x294447f885e8583 0x209c0f988e08d1b 0x25d247fc26312d2)))))) (q (q (q (q (q (w 0x84c14b4a5195ba 0x2c410a829695bb 0x1fec2614297816a 0x2cfc5c188a49967) (w 0x2674372877f124e 0x32d644c84d50a42 0x50c65bc0730311 0x32ee1148c9e9973)) (q (w 0x1a2265ec9271689 0xce45804cbf89ca 0x10e02182309603 0x8c627484e50d69) (w 0x10e12f804304c5 0x97a65fc4e9197d 0x740fb46958d2a 0x148a00ec25f04c2))) (q (q (w 0x10641dd4cc18846 0x330426d84e909ca 0x28244cb8a5314ba 0x1a8c35286a71396) (w 0x17fc44d43bb86ce 0x330602e817689d3 0x7631c866d0039 0x28aa336c0eb030d)) (q (w 0x136c2904cc380d6 0x331e1e68ae8998b 0x18265a9860916ad 0x283c18d8b2d0ae1) (w 0xf3c2054cc98d26 0x206a666c0811997 0x4fc31844e989d2 0x224c0a18aae9037)))) (q (q (q (w 0x15ea557c3b7079a 0x33462c88ccf8786 0x334e2c883c70af5 0x1dfc66acb0f1549) (w 0x6840cb88950e66 0x6743ad8899034a 0x32d665a89428eb7 0x335e30e85690985)) (q (w 0x2c5e4e589e1162d 0x63266cc42b0fc1 0x33120c6c31b136a 0x10ac5524cc5884e) (w 0x4d4276871499b7 0x136c5af4715866e 0x1b4421e4cdd8286 0x337e1d88562887b))) (q (q (w 0x224a670c65b0311 0x338e099814309a2 0xc62672c4dd15a5 0x12945b44ce7826a) (w 0x33ae23e818099d3 0x10fa2d6c4270b59 0x18a2676c52b094e 0xb6c18c4cef8bba)) (q (w 0x112c2054cf186ca 0xb8418b444b9212 0xb86498869304be 0x25d416d82dd0d29) (w 0xb8619882e10d42 0x16dc50283f3070d 0x21f455783a68d2b 0x4cc44c806b00fa))))) (q (q (q (q (w 0x18624bac1431126 0xe9a5adcbb116b6 0x4ec40d4945928a 0x33ce2838a709037) (w 0x166c1c34cf58a56 0xedc1e68c1899ef 0xe043f48aee9833 0x1e431d4cf986fa)) (q (w 0x35415b4cfb80f6 0x33f62f1862881ab 0x163c2db4cff870e 0x227c39984491a03) (w 0x340e138827f04fa 0x227c39981bf16d1 0x2da644c827f04fa 0x1a52682c0fb0f41))) (q (q (w 0x14243bf469588f2 0x341e194832f19de 0x2c5a684c95304c1 0xe9a685c4db0286) (w 0x290e2bf8a4300aa 0x342e0a189c11a15 0x342a686c35909d1 0x343e35086a30d26)) (q (w 0x1f3a688c3b90f6d 0x1c7a689c305060e 0x15741c387cf08b6 0x16e42c985910abe) (w 0x1eda68ac8990b6e 0x18741db8713135a 0x16dc2ae858115f2 0x9c4399843b1946)))) (q (q (q (w 0x136c6878b8317ce 0x2be644a81a50662 0x2dd468bcb891471 0x1a844d68aaf1132) (w 0x20dc198827106ce 0x153c4a24aaf834a 0x2e7412f806b0266 0x227411489691136)) (q (w 0x1a844988a0f155e 0xcc444c827106ce 0x2be44498895034a 0x242c3d08d0d0ffa) (w 0x32d24a2c837114a 0x10cc399845b04fa 0x3454208843b1472 0x225427488371132))) (q (q (w 0x16dc53f8a38955f 0xc6c2c081330a62 0x1a4c50789cb16b6 0x261c35086a3053a) (w 0x694198889906ca 0x8a457c8893112a 0x9dc12f4987913a 0x4fc09d897317ba)) (q (w 0x1a4c18b831b057a 0x2d6e11483311262 0xe1c56fc5df15bd 0x10ec65187e10aba) (w 0x2d6c3508be70e66 0x14c456387cf047e 0x227450d89871136 0x2be44498945155e))))))) (q (q (q (q (q (q (w 0x20dc44c889710d2 0x13a448588a505b2 0x22543d081a50b7a 0x15ea11fcd0d0ffa) (w 0x15ba4a2c24d04aa 0x8a42c18a230776 0x9fc1b386a1141e 0x160452843bb8662)) (q (w 0x87c671857b09aa 0x1a8432d89150312 0x22540d2833106ce 0x2e742088be2922b) (w 0x26b403589751882 0xd9c3528a090d42 0xf340d2833104fe 0xbbc2e689b692eb))) (q (q (w 0x3ac09982f10afe 0x62448a81ed043e 0x25d41318a2b0316 0x224c1dd889d079a) (w 0x1a84687865b1262 0x8fc44f827f06ce 0x2294198889710d2 0x1e840d284e9106e)) (q (w 0x8fe68687fd112a 0x186c23780c90581 0x27844e583190982 0x50c4b2865d1366) (w 0xedc48a45cd89b6 0x2f742a882f90806 0x1c327860301fa 0x624131813b003e)))) (q (q (q (w 0x88432d893113ba 0x28ac4c886a1044e 0x1f3444b886906ce 0x1ff411f887d00fa) (w 0x16f43d081a51a1a 0x2294198890b0c0a 0x20dc27482d9112a 0x148c49c8b6a8277)) (q (w 0xe1c2ef845b08f2 0x1ccc2088441088e 0x4ec138827d1a2a 0x1f42e688931132) (w 0x34343fe823f10fa 0x18142de87a1034a 0x225445283311216 0x4ee41b84e905b2))) (q (q (w 0x16dc2dc859f16f1 0x167e2208626844f 0x1f3c5d68603844e 0x189e50d8531158e) (w 0x9c4274890b1132 0x1ccc0d283311456 0x4ec44e8229145a 0x1f441b8895114a)) (q (w 0x1ff43d0823f10fa 0x1354671413b9a1a 0x265c0c48c19186a 0x1a9c44e865b13ba) (w 0x10641b3894f0d42 0x224c09d889f04fe 0x8fc43e807d0b9a 0x1e840d28d0d0ffa))))) (q (q (q (q (w 0xcc448586050b7a 0x13a416c8895114a 0x8a418b413b906e 0xc5c0628b98847f) (w 0xd6c09d40c58636 0x17dc44d413b89d2 0x4ee09d85cd9142 0x21423e6c0eb1231)) (q (w 0xedc671413b8276 0x281459b8466912f 0x17442e78bad0566 0x2d0a48ac8990bba) (w 0x2cfa49ccc8d0762 0x253e6468cef0762 0x2e124bacc2d13fd 0xb2c505498799be))) (q (q (w 0x1ff22f4c1e50bd2 0x7b41774a059a1a 0x288e30585aa9417 0x1b3c19484d51351) (w 0x226c4ff858f185a 0x1ccc2208a78945b 0x28b4138827d1a02 0x2b3c4ed4a2d9132)) (q (w 0xd9c35089ff0d26 0x253c5788d1294a3 0x1dfc4ff88990bba 0x13a45288329065e) (w 0x13a2557c8370452 0x2abc13889ff122a 0x28b444e8531122b 0x1b3a516c8951136)))) (q (q (q (w 0x26a42d584d50b02 0x147a557cc8d0aa6 0x344c2cb86cf09aa 0x226c2fb88a1155e) (w 0x1a94504889f09d2 0xca41b386a7132e 0xd6c3d04acf912a 0x13a441b813515e3)) (q (w 0x9fc5674af98efe 0x21444858a2d113e 0x2282567c13b140a 0x1a942fb8a09155e) (w 0x253c4ff4aaf86ce 0x344c557832f0efe 0x13a444a88371132 0x165c4ba4aaf9136))) (q (q (w 0x227c13f889b155e 0x4ec4858acf145a 0x29424baca0510a2 0xca4528c89b0a62) (w 0x20dc44e822904fe 0x33bc27f8b0a955f 0x1dfc4ff85dd19f2 0x226c2988a51065e)) (q (w 0x8a444f827f1132 0x227c4ba8aaf113a 0x20dc502890b145a 0x2bc209dc13b10a2) (w 0x2254274813b034a 0x1f44b2413b90a2 0x10e40df8cf492eb 0x1f4399887d145b)))))) (q (q (q (q (q (w 0x22640a181891972 0x10dc1898a7094a3 0x16445384aaf9132 0x2b3e39984490b6e) (w 0x1a845c18be704e2 0x1f444c89650cb6 0x100a59bcaaf10fa 0x2be42a884f5112e)) (q (w 0x24c44ee818904c6 0x20dc5c186a10cb6 0x1f4452813b10a2 0x1ff4274835b0f42) (w 0x9f456748979a1a 0x2cdc449889704e2 0x226444d8aaf10fa 0x229409d8851106e))) (q (q (w 0x1e8468687fd1216 0x2c5a557c4e906b6 0x1dfc14e8acf89c6 0x2be60a18a510632) (w 0x1ab40b3845b1285 0x226466c8a708d5b 0x2cdc44b887c966f 0x226c4ff8af91126)) (q (w 0x1e8448583310276 0x196c35184e906b6 0x9fc5c186a10d26 0x34343fe8aaf113e) (w 0x225e4288837114a 0x1a6a557c0c31625 0x11243bf85b709c6 0x1c4c44f873314a2)))) (q (q (q (w 0x9c413f827d0c86 0xc6c5ce86990d26 0x8a457883310286 0x20dc4498d0d0ffa) (w 0x229409d885109d2 0x112644b889d1216 0x1ccc5b4807312d1 0x263426781bf08b6)) (q (w 0x4cc09a877f09ea 0x226449886930636 0x189c44f469b8452 0x2f9c138827f0e66) (w 0x226434d86a11706 0x2294198813b09d2 0x22744858851106e 0x28142e68af1112e))) (q (q (w 0x2e32224c4e90892 0x248c53846278566 0x1f4039887d0e66 0xd644b287fd00d6) (w 0x20dc44c835b0f42 0x1dfa399c65b09d2 0x50c528831b065e 0x1ff4114835b0f42)) (q (w 0x196c27488511a1a 0x1ccc44e88370d26 0x1cce09d890b1126 0x2264367859514e1) (w 0x2d9c538487d89e6 0x1a6a43ec89910fa 0x32745b2469b9a0e 0x2a0c31585e70b02))))) (q (q (q (q (w 0x14bc44d489789e6 0x228444b83291992 0x21f444e82290d36 0xd6c3d083590ffa) (w 0x20dc507873309e6 0x242c224813b10a2 0x1b9c538452f89d2 0xca4197877f0a12)) (q (w 0x1ff4681889906ce 0x4ec428883706b2 0x226a34dc4e90892 0xd9c13f889f122a) (w 0x17346838531113a 0x112409d8851106e 0x242c29786a10d36 0x33b209dcd0d0ffa))) (q (q (w 0x1d6c57841c18382 0x4ee274813b10a2 0x112628182a119e9 0x14be26d8a891971) (w 0xd061a083451751 0xd1631b8655028d 0x17360c5895304c9 0x28aa34dc5f711cd)) (q (w 0x1214572473384fa 0x1002242cab70a3e 0x1b6c33289dd190a 0x2dba3fec5230dca) (w 0x1a7419f48378c02 0x17f42fc88e4867f 0x21f626d861a8d3b 0x225e13e80731321)))) (q (q (q (w 0x12d2450c07b173d 0x184c23c83b18762 0x157c14985b8922b 0x31443cb49538876) (w 0xbd45908750931b 0xbd417b8754940b 0x3ec07a874a85eb 0x1f40c540f58906)) (q (w 0x236a528c0f305ef 0x446434a838bde 0x2be62ee8b0a95e3 0x18aa589c595199d) (w 0x2c8659f83870b36 0x1c3a59bc6410b55 0x23ba5a1c2910526 0x235a5adc8f50b1e))) (q (q (w 0x235c60e4b6593f2 0x9f403b8a2a96cf 0x2c1e583866096d3 0x22f22ccc27f0b31) (w 0x29ec61a4b6f8bee 0xc5461a4a7b8b32 0x30843da43158832 0x30d44cc895096f3)) (q (w 0x1ca42ff873c9333 0x10f621e8bc6970b 0x13ae27584e70d69 0x218a5c6c4d50a41) (w 0x19945e34be392c2 0x1a840998ce09833 0x12160a18484983b 0x1ca4417841b175d)))))))) (q (q (q (q (q (q (q (w 0x31462fe88e89843 0x22b2643c5fd0e79 0xd346384c9d8bfa 0x32d62fe88bc98e3) (w 0x342a667c3250275 0x210266cc9b30662 0x97418d4cdf8bfe 0x1a9c34c836704bb)) (q (w 0x1dd42ff878499c3 0x313662687b299c7 0x27fe4ff869d1135 0x836318820d0c71) (w 0x5f2676c3d100b5 0x2c0b44cf580c6 0x50c40941698012 0x340e032817899f3))) (q (q (w 0x5e267ac34d19e9 0x9f465d4d0781ca 0x38c1a5817a9a1b 0x344e26d84849a1f) (w 0x32ba68aca3311dd 0x22b268cc2dd05be 0x23e268dc81d0bfe 0x17c4443469b8d36)) (q (w 0x347e26d86089a3b 0x34862f785f111c9 0x348e0e481c704c9 0x196c4d986a119e1) (w 0xaf44bc4cf18cba 0x349e02e80b09a4b 0x31c31b86550289 0x5161dc8786818f)))) (q (q (q (w 0x34042c783af0889 0x160c44543af9852 0x29940bc46379112 0x1e1e0d7877c8cab) (w 0x349a694c4d70d69 0x136c4574d278072 0x95c0bc4d2b91e2 0x17743704d2d86a2)) (q (w 0x13542c08a7a8dc3 0x34c62fe88509a5f 0x8e2699c1990ef1 0x1bc43db42398452) (w 0x93457846f18452 0x17ec5924217842e 0x2c94648882a964b 0x2ac05383f89923))) (q (q (w 0x211411488ea814f 0x20d403e87988157 0x34de2fb88e09a6b 0x294a69cc1991559) (w 0x68c2974d3b8e26 0x1da40da885e8a5f 0x6940cf87549a7b 0x6940da874a9a7f)) (q (w 0x1d442ff87649a83 0x4400687d29a87 0x216a006c8ab0026 0x6cc39140118bee) (w 0x1e320d6c1ad0e92 0x224a0d9c8fd09da 0x31444524723993a 0x22964ac889e9127))))) (q (q (q (q (w 0x256644886370c39 0x32760c486d10c41 0x5dc0be848101cd 0x2eb42b084b48903) (w 0x163c5f54561991a 0x351e23b89769a8b 0x22da6a4c4770bd9 0x74a6a5c84b0286)) (q (w 0x13326a6c10f022a 0x106c3a14d4f82aa 0x1c543c64d51911a 0x277a6a9c84911fa) (w 0x8a447849df80fa 0x30c445a4d559096 0x23f426a84db0366 0x1a6e690869a9863))) (q (q (w 0x22326abc5f711c5 0x309a6acc8870bee 0x23a2613c6db0836 0x4d418d4d5b8bee) (w 0x35764248d150f1a 0x1f469a814310fd 0x12e26afc18b030e 0x20e26b0c4910752)) (q (w 0x1524200403d807a 0x4dc41c4d638b5e 0x15442004d658eee 0x1a144ee82631acf) (w 0x2e4a6b4c7050df6 0x6646a94d6b879a 0xa042214d538f1a 0x35b60e7857e8887)))) (q (q (q (w 0x23d24bec97d04c1 0x232a2d6c7450b5a 0x17f444e4d6f8be2 0x294c458489d91c2) (w 0x1e142fe877e9ae3 0x22b42f888b48eff 0x56c4fc8ca49ae7 0x8741da4d7588be)) (q (w 0xed604b8c6a843b 0x3d2346c25b0d19 0x16d44fe40f585b2 0x2b662808ad893fb) (w 0x32c244bc1a1112d 0x66438a4c6b8342 0xa6e0e5829a8e2b 0x180a113c1e7044d))) (q (q (w 0x178c56c460383ce 0x1a562da869495b3 0x2a82301c2910c05 0x9445784aa1835e) (w 0x32c62798b0a95e3 0x133c26582b3187d 0x3cc5564d778bae 0x12de57b84b6955b)) (q (w 0x270a57bc50319d5 0x32c62a283851962 0x231447e81b30cd1 0x1e1455687aa8367) (w 0x19a644d88410eca 0x24fa556c5f111d1 0x102a49fc5590aae 0x2b4a134c57b04d2)))))) (q (q (q (q (q (w 0x1a4c4d683191632 0x27942a8826299d7 0x35e622f84ca93cb 0x1f326bdc33719cd) (w 0x1cc5e347cd8cca 0x2f1e41c87770e56 0x117c6bb87e91521 0x19d400081f69aef)) (q (w 0x60e5866712e6 0x429b853b1761 0x99412382bf0402 0x8a44b482390636) (w 0x19844d98a4b0d02 0x1eb2000c1430cba 0xa7411c41cb92d6 0x14de5e387988403))) (q (q (w 0x19d603e800112e9 0x35822bcc1cf0af1 0xacc08785d308f6 0x17c4358496b88c6) (w 0x34fc6a0879a9763 0x2dc0ba80b2978f 0x20c40da875282eb 0xbbc0f081fa9afb)) (q (w 0x31326a3cd471a92 0x147c3728665030e 0x117c0aa84ce9a93 0x2bd426a88ad0f0a) (w 0xcc413f8b8115ae 0x23a442d88e30eca 0x174a6bfc9570be2 0x35fc5d84d8188fe)))) (q (q (q (w 0x8cc1ad896b178e 0xd4c485869b0a36 0xf345db4bb186b2 0x136c5a8887c9aff) (w 0x117c4a18a5896a3 0x238430488ad09aa 0x23a41dd833115ae 0x17c408588711192)) (q (w 0x258413f896312ae 0x36161ad87aa9b07 0x360c6c3c1a50be2 0x16926c1c23312c2) (w 0x360c34d4d898102 0x2ec61ac8bb106a6 0x240a6c1c15505ad 0x6ec6604bb19762))) (q (q (w 0x18b62c0862c9983 0xe1a514c3291451 0x25426c5c3951376 0x22b418089191222) (w 0x255c2f88c4d0eca 0x363e49389509b1b 0x147c31e84231a51 0x24cc20f80ed0a46)) (q (w 0x3bc4a886a7132e 0x1d943d588ad0602 0x17c43ed88711192 0x34a601f82331b1a) (w 0x33d23dcc0810f71 0x2c414b8039167e 0x2040dd805d1b1b 0x364646584111276))))) (q (q (q (q (w 0x2b24372860b1b1d 0x221a6c7c27f0a46 0x1e146c784191b22 0x22b4119827f1746) (w 0x258469485f11082 0x36465d8835306b6 0x135427f89f11351 0xf3c4ef88869b27)) (q (w 0x9fc6c984d1076e 0x36444b085f10f56 0xd4c1198bb106b6 0x2cfc683838693bf) (w 0x2046c68435085e 0x361c4b04d0780ba 0x4c24efc9df1b1b 0x2d8a6c8c0dd0376))) (q (q (w 0x3484087896b0566 0x1e125b1c51b12c6 0x9fc4568b631746 0x119434d4b639082) (w 0x2d8c13f8d93099e 0xd4c5d885f10d62 0x361c119896113be 0x34cc3cd49df92c2)) (q (w 0xe1c12a80a696c7 0x2d40588297167e 0x221c0dd8409072a 0x125c20884191276) (w 0x52c69489631b1e 0x9fc4568ba30f0a 0x232c027804b00ae 0x277c4b085f11082)))) (q (q (q (w 0x29e1a98bb10466 0x132c4b1845f1a41 0x15c13f80a71b26 0xd4c4ef89610be2) (w 0xfe2053cbb10466 0x2cfc03385950786 0x178c2f28531070e 0x175c208893b150a)) (q (w 0x363c3c28a590ba6 0x9fc5d189631a42 0x8cc2f888411196 0x296438b896a80cf) (w 0x364c5db89631a42 0x32c0698067115a 0x17c446586b101a2 0x277c4b0827f0a36))) (q (q (w 0x29c1198bb106a6 0x29e1ad8c4c80cf 0x19e4b08067034a 0x130c260846f0d71) (w 0x1ae60dd8d06852f 0x3582033c0671205 0x114c07e846d0236 0x18f400386c90c9e)) (q (w 0x24644b2801b0186 0x2adc372844d0cca 0x6e0a1851b0a3e 0x13fc3b289f11701) (w 0x3294267810b09aa 0x19a364c8cb08be 0x182c2d7406786b2 0x115c2e9471786d2))))))) (q (q (q (q (q (q (w 0x5de0dd81769207 0x2d8c0d781a50ee1 0x213c0d2879e92c3 0x2d8e27f84ce93bf) (w 0x2e0642d81a50f55 0x6943574bb18be2 0x1ee43a24d078f8a 0x14844478411084e)) (q (w 0x23bc4cb8c31186a 0x23f45c183bb0d4e 0x30c613f88d910f2 0x1a4c3dc8d150635) (w 0x10643508745111e 0x26741b38411084e 0x9fc19784dd0272 0x268a694c849101e))) (q (q (w 0x1b5a4d1c5490a96 0x1bc4261854f17ca 0xe5421a8409076e 0x39c0bf84d5167e) (w 0x1d14035805d0d72 0x2d245a58cbb1932 0x236c29888ef1a2a 0x23d4407827f11ce)) (q (w 0x1a6c485800f10c6 0x16b221ac8490286 0x87c504857b0b02 0x1d1465c8c9f0cc2) (w 0x282435f8d628b5b 0x10644ba807d0cc2 0x248c59f8cfe8d73 0xf442d680811212)))) (q (q (q (w 0x1e3434d88db086a 0x30c435c888f1a52 0x203c431827f1092 0x33b221ac8f511ce) (w 0x1d1410f8d1500ba 0x259465c831b00d6 0xd9c350865b0d26 0x1ae444784350652)) (q (w 0x1e341ad87b30286 0x212413f88b51a52 0x218c1a988f5101e 0x1b0221ac06711ce) (w 0x34543d9841900fa 0xf3c1e98113111e 0x10d452d8ca5076e 0x9fc46d890b0d36))) (q (q (w 0x218c1a988f5101e 0x3744b5443580ce 0x35c45a8ba30f1a 0x43c1598463194a) (w 0x10d436c890b0d36 0x203c13f83531092 0x218c47a88db0a36 0x246a21ac35900ce)) (q (w 0x147c07586e50cca 0x212443c87eb0036 0x16b601f87b3116a 0x16bc196832b127d) (w 0x249c35cca0906ce 0x1b0629186e50dbe 0x196c35086b90cc1 0x246e1448d248d73))))) (q (q (q (q (w 0x17dc1ad84830b59 0xd4c16c88631216 0x1b0249fc06711ce 0x21e43f58ab30822) (w 0x25d2360c84911b2 0x1b0444784190d72 0x236443c87eb04fe 0x1ae63d988b51092)) (q (w 0x1ae4360c359101d 0x137426c878d0296 0x239c45a893f09ae 0x23d4431843506a6) (w 0x9fc51746b980ce 0x1e34197880f1aba 0x1ecc47a83591092 0x3ac542493f90c6))) (q (q (w 0x117c32d8a471a72 0x30c41b3869b0d42 0xcbc47a88db04fe 0x5543d986c10f1a) (w 0x212448586b902b6 0x19c431805706a6 0x175c34d46b9886a 0x2c4c49746c18a62)) (q (w 0x2e1c11d869b12d6 0x2b5c47e8b3f0d82 0x236c28d880f04fe 0x12441d48a5901a2) (w 0x32c069835b02ca 0x212445a88f51216 0x19c43186b90db2 0x1b061ac843506a6)))) (q (q (q (w 0x26a455085891235 0x46c47e8d530366 0x250c6b08a4709aa 0x29645c483cd0752) (w 0xcbc485893f0922 0x5640a887b30f1a 0x34c1a988490d82 0xb6435c86d90196)) (q (w 0x218c47a88db0a36 0x1eca08dc43500ce 0x218c08d81a506b6 0x164028411b80ce) (w 0x6ce3f2838680a3 0x136c21ac3310c11 0x28e43a781b28c13 0xd6c6268675110e))) (q (q (w 0x2d2447088cb05b2 0x17c442d860911d2 0x8cc48586b992ae 0x1a6c2de83530236) (w 0x1d3e1ac86c18a62 0x147c00d87cd0dc9 0x26fc4bd81b28037 0x2e1c6a285c716c2)) (q (w 0x137437f87850bc6 0x6c465851b09aa 0x1824474835b189a 0x17cc3ed887110b6) (w 0xb644ab89630be2 0x1a6c2de803f06a6 0x1d3e1ac811b0e9e 0x7740e88a450fd9)))))) (q (q (q (q (q (w 0x29a20e7c1d3039e 0x24bc2508591085a 0x43c4b58a5913f2 0x1a6c0e7890b08c6) (w 0x1d3c08d851b0d82 0xe0c1f48a688d83 0x1d3e53e840706f6 0x1b023e6c3b715cd)) (q (w 0xbba360c97106b2 0x30a44fe82110436 0xbbc10782118b1e 0x29141278d44841f) (w 0x1f964fd81fa849f 0x242a3f6c2cd1765 0x1b0434d84cf08be 0x216c21a88e89237))) (q (q (w 0x2e0a21ac9570be2 0xd4c21a493f84e2 0x216a48dc91b09aa 0xd4c4b185f10d92) (w 0x1b26360869b1236 0x1b9248dc3590465 0x1f9417749299252 0x15c027863293f7)) (q (w 0x16f435c811a93fb 0x25c4119890b0a62 0x1ae61ac83530d36 0x28be06880d30bad) (w 0x13ec63d80eb1a91 0x5542658d7709aa 0x2a4c4fc81d100ae 0x242c22f8bd306b6)))) (q (q (q (w 0x14c435c8a2f0266 0x1ed235cc6c90d36 0xbb42e94a9392ea 0x132c28c8c7b08fe) (w 0x163c2c8890b08be 0x55451e857b0a7e 0x146c0e7805700aa 0x1a6c35c811b0d92)) (q (w 0x13244a241cf8d82 0x8441098c75177a 0x242a107c5e5041e 0x174c1078d4714b2) (w 0x34406580d3145e 0x1ae4364811b039e 0x73e1ac86c10d36 0x83e0db81b50e41))) (q (q (w 0x73a108c43b0f71 0x163c2bd41cf9b1a 0xf4c2988a9088ff 0x1ae626784d309fe) (w 0x1b063d481a510b1 0x11fa364c43b1999 0x23bc10f88fd07a2 0x9f465d897d15ae)) (q (w 0x1ecc0a181a500e6 0xe1c5a488fc88ff 0x14c41e2839509b6 0x844205840d0b5a) (w 0x11fc3a2843b0102 0x16f43d981a511b6 0x279223fc849116a 0x1f40d2827d0836))))) (q (q (q (q (w 0x9dc15f8bb48b5b 0xc6c11c84c5048e 0x23bc68a83b912d2 0x1f4424814311b2) (w 0xedc51042bf901e 0x87c2a8857b13cb 0x28f603e826104c6 0x28f413889e714f1)) (q (w 0x159c66c88fd16b6 0x1a042d68745057e 0x197433089b313c2 0x50c23f888f12ea) (w 0x242c2fe83531092 0x46c2d382d9116a 0x1ecc0d288e711b6 0x203c36c886306b6))) (q (q (w 0xafe34d85bd039e 0x1e342a881351441 0x29fc03e86b90b9a 0x3ac2988d15111e) (w 0x32941db83d3079e 0x236c485845f14b6 0xd4c42488e7101e 0x1ecc0d2869b057e)) (q (w 0x73c36c886306b6 0x37c2f642bf86b2 0x25ac2e98a390366 0x43c06b8a8508fa) (w 0x46c28d890b08c6 0xafc34d82b311b6 0x43c52c40df839e 0x1a6c06f890b08c6)))) (q (q (q (w 0x43c65240df857e 0x11fe14e823e857f 0x29ba2d6c3c114e1 0x11ae0058bdb08d6) (w 0x17361bd859515f5 0x10322f6c5e31205 0x115c52a46b980a6 0x175a407c42b02ce)) (q (w 0x2fa2481c2b308c6 0x29524b5c00f02c2 0x132a22cc49908b2 0x150449b49e78792) (w 0x150c2d945658aca 0x43c5e84a3d8a82 0xf3c55984d094ab 0x279e4f38a9e9543))) (q (q (w 0x29b2573c27f0b55 0xf3c4b54afb8782 0x29a42c88a6c92d7 0x3d46824b5b8932) (w 0x10ac56c816681eb 0x236c1c3442b886e 0x2d1a5c3c49b0932 0x116c54f4b478b06)) (q (w 0x76c2bc4ba38702 0xf6600483d883b7 0x2b320edc1d303b5 0xcc46594579947a) (w 0xbd617a88149767 0x22ba5daccdf1025 0x8243354bbd9ae2 0xb14120853d0d8e)))))))))) (q (q (q (w 0x186c23784531706 0x50c260445386ca 0x1b1e68e888e8cd7 0x1b4648c86d10cd5) (w 0xa842d1855d12ad 0x140e41f8ba10a06 0x1e92170c22905c1 0x22fc3af8c8f13ee)) (q (w 0x8a464c49f7903e 0x209c2ff88e097a3 0x277e4ef888097cb 0x2fa645f81a510b9) (w 0x25ca614c1a510a5 0x54c5294c318182 0x323c3d283310f6e 0x215446088a7117e))) (q (q (w 0x30a661487a282a7 0x207a5f4cbe90f59 0x9fc3774c8f8bfe 0x1d540c9879a999b) (w 0x6743a441938ef2 0x350c0da8bf499db 0x217c20c852499ff 0x161c3ca452595ae)) (w 0x8243f188d108de 0x2dfc529887d0c3a 0x2c3c331058a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,297137347494770285183347638311),(3,14794586003383372562438),(6,981883686357368922),(8,942144),(9,1026919682631073939),(10,1053922586415644778),(13,185595272101254884112373154271383159115971277650911242),(14,411078048925814595148352666896638757109794),(17,70427603630808318149271692),(22,118211594215559),(24,5050852365374812762992500056113287),(30,8265123232005697019962),(33,747805852612901954708832616486),(40,114363102224523),(51,9150666025084814041185),(52,544755278406032920444406988938),(83,16644497438),(85,8855491099955487432747),(98,52174511276858908223245567086349860904),(99,1683603422718953213516427619811334),(106,950361788171845811),(111,1116993323237687393),(112,73751411801025943633633427),(122,7896026205551489114135),(125,963870386016215063),(141,1117024661265236065),(151,309519165923789295375412863002),(157,14362820694),(162,8633778838071021232156),(167,707150362641645626),(169,39881586512057762335782971745420148795),(178,981886983952629915),(179,1026944424327389391),(180,981886983952621703),(186,62871116281940435107168392),(187,56825306493165181198278796),(198,18136064199188363872485390),(201,711654513232576545),(214,702645114417979425),(217,76473708761178723988406472),(224,1026944424863801489),(229,747786512751789650465547075598),(230,109413085282471),(231,1116993321895403617),(232,98416089710726),(233,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,9298240006262598221958),(238,99515601338502),(245,136355885326525),(251,10847144912192706764806),(253,95668787273862),(254,100066833784966),(256,94907281256061970101428255),(259,1621361843598065703),(262,16616688727486171559200521059907477510),(263,684626314707607585),(264,1085496716705276043),(267,1049464069583937707),(270,128103306305670),(275,9187564032779745624237),(279,2150183021712667094620374800023562),(280,123315045737123898500644930),(281,1425454),(282,1062978718233223343),(284,94904624852840169098043423),(285,837765199746654346),(286,1053944578930204810),(287,11585037196439035723823),(290,7383693401798483610300883088785451),(295,76473450479738993235148974),(302,94902890714776554564698127),(308,71335294263840300300902575),(331,470970237928200221631537325737655631298570),(332,131953275027600),(333,2028404386284037923462673126735878),(335,7896143326083057836171),(336,1085492869623087313),(338,11289920813158069854226),(339,11289920815357093109778),(342,1121529913046163637),(344,125359158288584),(347,837769598330101906),(348,1089973376486105234),(351,73450656243292862095245459),(352,36272091640008663909163026),(354,114859759342597481028821024),(363,8412701696994047139994),(368,37782879758955350617096239),(378,1116992773347082297),(379,10551893420373096783894),(390,9187577560622870315190),(393,1058463574136578253),(394,34155991763780352463994912),(400,9335174031210683580598),(402,712768),(403,3579028681705249832974),(415,2515266397298923014271456770277404),(416,6973711533059362496566),(418,1825580289944514897476308764278790),(444,1008893187613794337),(455,12322888959833724805134),(462,71032804631084653700833480),(466,15200585535083281694728),(467,8412701699742960402574),(469,1080992017566744744),(471,9335137998015148032176),(472,1049461872842670232),(474,932341339932188702),(477,20771479611373918284407259527203119136),(478,12175328513094859710474),(479,12175328519691929477130),(485,1753152),(492,1053962173263995015),(510,12322906976431257542726),(533,76473524262212790373720271),(538,76171477058518255598796832),(542,264946977058585738679398146062),(543,1026944424327389329),(545,4169432588349073522705),(546,9335115476167445512380),(548,75264524628598619060306077),(549,72543814313632103021019278),(553,284378989985798848779419333305396402693291713761640466),(556,68917073721254765286047891),(564,1089992620221554834),(565,8929206034605582499975),(569,1026938926702125198),(571,1103511116020621519),(575,11585361481450796834863),(576,465519862336850895076083253388),(578,29319845736439718850330655),(601,136354475983053),(603,74961702814824861019668632),(611,129207784546474),(628,14362787926),(629,123314123386407213708361757),(631,1026944424931451080),(641,623994626214553097877681578042),(649,1135030266232520860),(650,1585329197751205905),(658,39879375439696420898725019364037623840),(663,37782510941167466200686609),(664,1917155),(665,1982691),(667,5801308944722386652897029327806496),(685,13282196222757367775272),(688,5132066197314019215469570044534936),(689,131957033337000),(690,76171477306278364961136840),(700,623997044324487271618285527244),(702,16107880560),(707,2329632696468329879731737701441493948657032057077398642720),(709,2515288693821595256373964144181282),(710,8412701700842472407194),(716,111225344855148633803726895),(719,1085492868750647441),(720,626471413208890032881357258924),(721,76171219020335037466517712),(722,1058463574068936843),(726,9187505493132153839819),(730,16175112368),(742,9335151508814030446797),(749,13724918087124272185396),(756,9335174029561348661427),(757,9335156008563756302517),(758,1139544310817661106),(769,1121528812594897041),(772,37783396411922195417620512),(783,9335174030106943537182),(784,12765628834750780792858),(787,1094498968963309715),(790,1139544860908814445),(791,15828256725347812728861),(792,14351864145614343323654),(793,963884133267914886),(794,14499438098204019736582),(795,8855491110951476633678),(796,14315123789751604543522),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(800,3023169),(801,3514655),(802,3547451),(803,1860030631871299598),(805,3547409),(808,3449113),(809,3547417),(810,68916483177718935928864908),(813,3383583),(817,8265109719003764891705),(818,3547423),(819,14499591230488700059682),(820,708166386865487349836331925536),(821,12765561280206010277919),(822,1288112508703596570),(823,11031603344631304355874),(824,16309330098),(825,3219763),(826,18943669410329915909079727572120764447),(828,14647165200672710262850),(829,37782916796570231252451357),(830,19647110820272602746191886),(832,3481903),(834,3547439),(835,3186995),(836,14942313105852063088706),(838,131951059410991),(839,3383607),(841,3383611),(842,132505983910064),(845,2031858),(846,1982551),(847,80273610948675),(852,34155991687204313848217632),(853,80273610948709),(854,73450914538247790649811151),(855,711649014735487006),(856,80273610948710),(857,1089951383434608754),(858,15052993570294320398402),(859,1080944184179867760),(860,936862535571259531),(862,1058469622188753101),(863,3481935),(864,125904685375521),(867,16644685902),(868,1085487920612253835),(869,3449175),(871,1139547611231781084),(872,27808651527885493341773846),(874,3514715),(876,1116972981198831736),(880,9335174031211018780839),(881,986403780672577675),(883,1139539913106628796),(884,8855364996965891448886),(886,34156139382775536758947882),(887,32644945066125572801159182),(888,264948790484262715057731133471),(892,26296350451642499535708185),(894,37783101309053563100954672),(895,1139544862318485724),(896,8892393620597372199057),(900,436892596644823057),(901,11585118278274758623261),(902,134156727959762),(903,1026919683100868776),(904,9335174031210213761239),(906,4612122900030191558685),(907,911220587444230069240163860512),(911,1121529911972389045),(913,14631485530),(915,1053962174002225353),(921,19647258389718843613388814),(935,74962293200712710368125126),(941,963817603619627039),(953,5903674262249538740366),(959,14362574876),(963,7600761173241754034209),(967,1135030266030686301),(969,1085489020191482032),(987,12765561280205473407007),(988,1058460275534078091),(990,819735405792378934),(992,837749804301860922),(994,80273610948672),(995,109411771653769707727052827),(997,927821796849270862),(998,113812741693515),(999,963869287847886934),(1001,981864992377716826),(1003,1008886590141939808),(1004,34156139261156903793066016),(1006,76473524235186243129000075),(1008,986405980098650317),(1010,1085481871083888774),(1012,133605831188693),(1014,139102986346675),(1016,1135006073687965820),(1018,1121529913046376658),(1019,851282596369686674),(1021,1562782060006162458),(1022,29319661219454985995280398),(1023,1094495670428213395),(1024,133055538421906),(1025,113808983597131),(1026,1139543211507310793),(1027,1139544860976062652),(1028,1121529913046393045),(1029,1094495119531794579),(1031,73450656270314461604733078),(1032,1067478470241165512),(1037,117570471193471488694116358),(1051,1491031),(1086,14020088509750865256508),(1097,16913186940),(1099,2398346971400487747601),(1102,15705227370),(1104,1002758937318736161087940681743),(1105,16644751542),(1106,136355549724784),(1135,136353804435486),(1151,91282533276818569756532750),(1152,12322934001327489499206),(1153,1094498968694874259),(1154,16644964464),(1155,125358554357963),(1156,113813011112078),(1157,2031830),(1158,2031798),(1159,11142049619144025038865),(1160,2629919),(1161,1445673074652561430),(1162,75264635291046463315312792),(1163,1292568831210160160),(1164,10551947470165694996502),(1165,1499182),(1166,10201538584),(1167,16644833376),(1168,6420237140058287759494),(1169,1058459725644046478),(1170,932357836364963985),(1171,3547457),(1172,1589867979603378208),(1173,1292568830941724704),(1174,8264979067335235330075),(1175,125358755643545),(1176,3383599),(1177,1585320400517603359),(1178,981886980193509403),(1179,9298244509318241714379),(1180,9335174031211018780849),(1181,1080943082252017745),(1182,8855148803293056737310),(1183,11806713413031996907552),(1184,15033376864),(1185,1058466873409683663),(1186,129206173704365),(1187,15704465514),(1188,1508768004556062768),(1189,1026937277300465809),(1190,76473524293741835720483018),(1191,76473745663674069051441309),(1192,11806425149669892284448),(1193,1121528812259319953),(1194,8855139778499468304443),(1195,16644522042),(1196,940910601039015841510602686524),(1197,136354475982944),(1198,12482961466),(1199,1585329197751148561),(1200,86871888371745),(1201,1753209),(1202,10551947470165694996494),(1203,86441775180659589822799886),(1204,11142315338119512449038),(1205,8929210537655454359691),(1206,8412728727934975844506),(1207,1094477525801844870),(1208,14630723674),(1209,282280554095039643588122443794),(1210,86441553765684210439553055),(1211,1135043461982617785),(1212,614054529363309102598229131288),(1213,8892357580805304279174),(1214,14508844018487257410519054),(1215,10551974489564368805902),(1216,837771247731761298),(1217,139104596893867),(1218,19647258443765338347929626),(1219,9335174029557926109352),(1220,1139543212648366288),(1221,14508844000472858901004302),(1222,7600878300365559554063),(1223,1139547611231568050),(1224,19647258394216945615552526),(1225,3121505),(1226,963850593868234838),(1227,3514721),(1228,279803768724178326555694850080),(1229,309514329630138468605683433504),(1230,29319845686888028321480733),(1231,19647258394225192422604814),(1232,8707921672962785788108),(1233,31738103154494604124217358),(1234,1292586425543950368),(1235,3121473),(1236,3579082717203525926944),(1237,1134987379708313724),(1238,3383643),(1239,2892123),(1240,2842939),(1241,3416379),(1242,2580767),(1243,1058466323049865370),(1244,1139536065151606984),(1245,1139531116141191322),(1246,139103590367388),(1247,614085967264501865862003212471),(1248,1414228693312036890),(1249,16980418780),(1250,990912328639144093),(1251,9187505489283326247058),(1252,1139536064883155144),(1253,3416445),(1254,2170465435547780508135207559380998),(1255,14315123807345938333762),(1256,16980418748),(1257,15100985497),(1258,1589797059895312398),(1259,1589797059895279630),(1260,100066228912182),(1261,1139547611231699122),(1262,3383631),(1263,1008919576832491553),(1264,3416411),(1265,2744607),(1266,61355900246275644908060686),(1267,8634067138824709456011),(1268,62871780463815627174445190),(1269,990912328639307915),(1270,24181431311140196295327758),(1271,1134992872366907451),(1272,837755299443515453),(1273,8929061886975671803965),(1274,19647110820264355939139598),(1275,2609492117454485580598184480279985158177120288),(1276,16309330130),(1277,596749969867399328943599435910),(1278,963884130113773702),(1279,1982678),(1280,837756402579324955),(1281,16711983288),(1282,1116992773347090489),(1283,8855446075509857976462),(1284,3481969),(1285,828762948696719399),(1286,129206173802669),(1287,3383659),(1288,94905289007684416478355482),(1289,11806208971939372072977),(1290,136351858475181),(1291,833263249520951440),(1292,37783211921949166198521888),(1293,9298280541963685331113),(1294,19647258443769736931311642),(1295,2028404384168011861222355525255174),(1296,23879015370781403396653070),(1297,13577348635934797013040),(1298,11142315338119445266446),(1299,8080390061846948790336),(1300,1855586954687938592),(1301,19647258394225192691040270),(1302,9187505493131348123793),(1303,133605830647955),(1304,1139547609218121885),(1305,9150422825756194070571),(1306,6863008486290155315225),(1307,990912328639144095),(1308,1085492868750647503),(1309,3121467),(1310,16175112400),(1311,1711498158918238268),(1312,1058466322848465038),(1313,71032804635591001771688075),(1314,1139543212648317098),(1315,9335079442422691348680),(1316,139104060407989),(1317,3416427),(1318,1085481323139809415),(1319,1080959577744744497),(1320,86441406191725022686732313),(1321,14020088508102268911676),(1322,8080642291466648051846),(1323,968389382431228047),(1324,968389382431228038),(1325,1094495120404332698),(1326,13577366650333239574576),(1327,123709823721632),(1328,702630265642000443),(1329,125359158296776),(1330,15302631633),(1331,1085485721589465289),(1332,9150670557827808493768),(1333,134705476894920),(1334,125359426822348),(1335,968389382498336903),(1336,136904500322508),(1337,837728358858350635),(1338,1026942225236975816),(1339,72846340947973834312122568),(1340,1139543212648333516),(1341,279807093454708262015361998880),(1342,8634058125577939419334),(1343,1094498968963555482),(1344,1058466322915647686),(1345,16644874355),(1346,118211594494102),(1347,6715263390866586460175),(1348,157786428899360),(1349,1058466873409683661),(1350,120410617782426),(1351,10551929440923711389721),(1352,9298276039463033012434),(1353,5801393116181322650086596155924512),(1354,27808651491856696322809878),(1355,18136064199188913963876366),(1356,309504657042854804172140847118),(1357,1292566082363932698),(1358,4169450606599229530144),(1359,8634067138824709456076),(1360,990912328505090187),(1361,13356005721448725102666),(1362,125359426732185),(1363,3579028655864109285398),(1364,3579028655864109285390),(1365,1292583126337929242),(1366,16912449657),(1367,2312407645893552182416986398081030),(1368,62871780463815627778539664),(1369,114363102093451),(1370,190771777732640),(1371,3579082731498653351962),(1372,1139539913509298381),(1373,1099011914909311159),(1374,1585320400517603353),(1375,544759813907237043329574289551),(1376,3579028681705518579744),(1377,1121531013564825808),(1378,1058460275534569670),(1379,1121529913046130869),(1380,4169432588351288246304),(1381,1085497268139303115),(1382,623997044324487280414646984908),(1383,1032515441575152628214060523546),(1384,228704928890912),(1385,12765561280206010277917),(1386,136351656599606),(1387,37782510941170765541015584),(1388,76473524289237686672859340),(1389,936862535235461255),(1390,1080965627274182828),(1391,1121529913046425813),(1392,29319845686895725909377038),(1393,6715331001493094449206),(1394,1589788262728417302),(1395,13577312604388730609711),(1396,114363102478471),(1397,968389382498762887),(1398,240188175867049786649616834577),(1399,626472924366164552817562976456),(1400,1067478468093370536),(1401,118211594469399),(1402,563003284097728541),(1403,8301994203254759858316),(1404,76473745663672971553325268),(1405,8412728727938667241675),(1406,10551893412126692425745),(1407,96718234826095207838384153),(1408,123617277192009961460531234),(1409,4612172457219889520669),(1410,309519165813032273038830600224),(1411,1292595222710714416),(1412,14631461015),(1413,9003105606939157643476),(1414,133597307232307),(1415,123708816728209),(1416,1441249191900184608),(1417,1139539912234213546),(1418,3579082717203458818077),(1419,1032515441575152628765896966170),(1420,134156726722611),(1421,130306826453197),(1422,1711498158918238300),(1423,13023964301730452537376),(1424,76473450448206100000374941),(1425,19647258430245742634549270),(1426,1491059),(1427,1139544860908806301),(1428,76171182131347190535807180),(1429,76473450479738995181469900),(1430,120960976511003),(1431,626472924476876542457211945160),(1432,10588994098295986184221),(1433,1139543212648267957),(1434,118211594018951),(1435,1445717610041507888),(1436,1062978719844114637),(1437,235851754471504),(1438,8412683685340961161351),(1439,1139536064882999453),(1440,309517654212968340240143351840),(1441,8892357563211104788625),(1442,11806353092076122865689),(1443,15385147571206445949020),(1444,1139544311555875029),(1445,1139544311555612853),(1446,1085496717980950733),(1447,819684821210177553),(1448,4612208489316584226848),(1449,4612208489316651335712),(1450,176478126571552),(1451,3579082717203525992480),(1452,8966104026352293486731),(1453,74962293205221808694550736),(1454,1135043461982617789),(1455,29319845686869884500394006),(1456,139104396075209),(1457,1139531116342124698),(1458,15369650290),(1459,1089970077414260850),(1460,23878683284360327426474001),(1461,777500098112323837167787278395),(1462,8892357587952868188320),(1463,15033327712),(1464,1026942225773822109),(1465,1139544862318362829),(1466,117661704511690),(1467,1085496718383489169),(1468,9298140884736309698590),(1469,136904500240588),(1470,136904500150425),(1471,11806479192865622130720),(1472,86868264493089),(1473,11806479192865622065184),(1474,12214992912),(1475,1013428127887097976),(1476,129207314849999),(1477,123615100291544634567647238),(1478,1585388571379499040),(1479,76473745663678469782593736),(1480,8929215044004330725581),(1481,8670987639222433071242),(1482,8265136760399987286172),(1483,123616834470152191827386402),(1484,282280554205729115229634494482),(1485,117269494144196338226946082),(1486,37781330205425513064038426),(1487,122407096840658888262115334),(1488,1026944424931295389),(1489,8966171583096624423118),(1490,11806208973589042167833),(1491,122105197422654854925770786),(1492,819754099772031030),(1493,819708462119526425),(1494,16309305557),(1495,309514329630138468605683425297),(1496,86869539561505),(1497,309512818472836928721450778650),(1498,12483739706),(1499,120960977551507),(1500,3579082731498653696032),(1501,1013430876330262673),(1502,940906974040123966614305194044),(1503,128106460790951),(1504,927828394320977935),(1505,601707171482019217629267410998),(1506,1085497266528559277),(1507,86871619936289),(1508,968388282986668167),(1509,9335079442422691332250),(1510,8412701704141543784598),(1511,8966135548799832473746),(1512,264946673646399610962649014286),(1513,1094498968963571890),(1514,1094498968963571893),(1515,16616688737389691836617105506075492358),(1516,73450582456316567458594962),(1517,968391031765778567),(1518,2089335797133173826439968242941962),(1519,76473561110659443088392348),(1520,75264561540079722029277330),(1521,2031680),(1522,15704965226),(1523,96718677547955175890878481),(1524,1053965468711075873),(1525,8707921672960638042284),(1526,14362927238),(1527,9335174031210079281335),(1528,1121528814205796553),(1529,12214657088),(1530,1491008),(1531,13825917006),(1532,15033876576),(1533,2292167328366708793777896890294289),(1534,16107618416),(1535,123155906691105),(1536,14362591262),(1537,1876150),(1538,1753270),(1539,1914091971288039472),(1540,7600896314770914394139),(1541,8855274911783164182555),(1542,1585335794820972573),(1543,160949132097932079029763121166),(1544,12215107614),(1545,16912924796),(1546,12322934001327489499150),(1547,13825138766),(1548,15975290212992829071374),(1549,927828388952268815),(1550,1445740694684819470),(1551,837768498281513018),(1552,41874373622328765723465496250787741743),(1553,98967590600768),(1554,995415378779332754),(1555,13023838208638473871374),(1556,981871586695659553),(1557,8966086007002491936902),(1558,1139547611231781052),(1559,8966104026349072146571),(1560,282280554095039643588122443799),(1561,932325396946477086),(1562,12987016787981905813536),(1563,2842927),(1564,13577348635934797389872),(1565,16443531443),(1566,10604142622),(1567,7490215850328657715346),(1568,1058466322915647630),(1569,1013423729169260689),(1570,1089987120784113843),(1571,134704335896755),(1572,9298212923638247186507),(1573,133606367969458),(1574,16644292638),(1575,125909115519128),(1576,16912449623),(1577,1585329197751590944),(1578,139103523446972),(1579,1026944424931451095),(1580,716156463526002742),(1581,837756402579759239),(1582,8670996655768945770638),(1583,235851754471456),(1584,9298086833846011830353),(1585,981899631557959818),(1586,8671001163217602461900),(1587,1121523863249158325),(1588,8265069165717538734161),(1589,2398328957001978265617),(1590,12765628834200420999194),(1591,13355924648408021327914),(1592,1139543211641249949),(1593,1026944424931418269),(1594,124806650757288),(1595,1099011914909573335),(1596,1012654900665982928595003260938),(1597,8412710711340798935190),(1598,1657454962584387632),(1599,8670956120623587909832),(1600,1121521114201645228),(1601,1094495120404078731),(1602,10551929462364255281166),(1603,9664389136),(1604,981870484633411611),(1605,86446239585456102966550542),(1606,1139547611231748280),(1607,123157516968032),(1608,1982646),(1609,8633913996085943459883),(1610,1008905284121591904),(1611,711654509138894875),(1612,225322920576877649162462814222),(1613,98967590600806),(1614,264946977058585738679398121486),(1615,225322920576877649162462814225),(1616,40213893347573537596200208750065614895),(1617,1085495067438088337),(1618,8966144560948835467414),(1619,12322780866295170981919),(1620,11806425149670160719904),(1621,11806208974138932191257),(1622,8265069139324829949967),(1623,23878056036510077672480790),(1624,9335147001915733975254),(1625,27808651491857247890653210),(1626,15033172055),(1627,10551749296938616569873),(1628,86441553675605619815735313),(1629,264946673646399610962649014289),(1630,15975317252734481530905),(1631,122408351372412926619615298),(1632,56825306493165181198278795),(1633,43221496398194944313212960),(1634,106390084321065885076029457),(1635,1058466322915647623),(1636,1022604971449958754996294475818),(1637,986402681496125579),(1638,279807093823562070999276314638),(1639,14362820672),(1640,1085496716705767594),(1641,1085496717511073962),(1642,1026944420635943057),(1643,7708172341677700124820318760296474),(1644,1032515439619671655611617468447),(1645,1026944424126046361),(1646,309514329630138465305336471574),(1647,12482723895),(1648,1059696320886729280101571313679),(1649,12215091228),(1650,12765583798204147130397),(1651,11584825526706189361181),(1652,9187564041576979857568),(1653,8377239354492949303023205873852442),(1654,5756068733877083168796),(1655,1139547611231649980),(1656,86742825904327642453377050),(1657,1121521666642124957),(1658,76472675437228434505547921),(1659,9335137999114659856584),(1660,6863008500583537827867),(1661,122406174417886809864421391),(1662,1139544311153205436),(1663,100065759469601),(1664,1139543212648169648),(1665,66498483964537087903039633),(1667,5829828728713110102049),(1668,1292559484488859662),(1669,8458542304514273450104985848602655),(1670,264946673867810079443064709137),(1671,76472675473257231524511897),(1672,104576031414278396255363103),(1673,37782510941182860168790047),(1674,9150639005139001606187),(1675,8892389114799460065487),(1676,23878388113937700028153887),(1677,14631223386),(1679,37783396411922195417628704),(1680,1982585),(1681,166029410197518),(1683,515043810768819082324989821067),(1685,9298212975316300472413),(1686,5111711970866114490478215791067284),(1687,586850375942205011821372760096),(1688,14362140736),(1690,7600896314764337471503),(1691,15704416362),(1693,15200680128819680215100),(1694,1080947480969617441),(1695,83569393541151),(1696,711652310518341665),(1697,12215058456),(1698,76473450479738993033724076),(1701,9298140900131283918875),(1702,1022435325195247754),(1703,8117553796212875042955),(1704,8929151952371149709393),(1706,9298212957725321977899),(1707,16107069552),(1708,16242032718),(1709,16912449651),(1711,5801308950768048777592174132060182),(1712,74961665925842512922214550),(1714,8043618171433854951451),(1715,12322888955985366671374),(1716,111527207249060129654824974),(1717,71032730817082911062605962),(1718,8670987639219748421766),(1719,1876089),(1721,16644784218),(1722,8966104026349407748235),(1724,1094495670428688586),(1725,11585118260681968443421),(1726,837753100084658209),(1727,1058466873409659027),(1728,1094496219781808306),(1729,8412701696994047139979),(1730,12281757726),(1732,1058463574068961419),(1733,626466576730762747728709083290),(1735,36574175444396339576037408),(1736,55616380669045303061651592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2548303,get4 s2548303 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2548303 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217c52985830f8d 0xee425f85250b0e 0x26b437289270c42 0x1b744e586db141e) (w 0xcc45de45258a3e 0x2cec38d458790a6 0x22c42c384190e37 0x2174688879a8b0f)) (q (w 0x249c4d68b8310a6 0x1e5628f86e50db6 0x14943db86090f35 0x147c36d89ad0772) (w 0xc6c06184528c13 0x50c48c866b0662 0x18243d687df10ba 0x199432289ad1396))) (q (q (w 0x1b9436d86dd124e 0x1c6c52944538a3e 0xcc40d287af0832 0x1edc4d7851c8c13) (w 0x182442f879b0832 0x161c2298be90772 0x251c47744538a36 0x1a842ec8cea8b0f)) (q (w 0x182619b8b7f1432 0x1c6e65580f11225 0x2c5a3e3c53f18c9 0x2c3425f49139382) (w 0xee4114823f0ae2 0x251e50789ad0d26 0x1a844a38ad7117d 0x14824d7c3311706)))) (q (q (q (w 0x1de20d8077184e 0x1cda4e0c35b17e9 0x83e107875f0362 0x1a8435186931225) (w 0x28661ac881c9227 0x2c3614982910019 0x19aa3c9c3ed0f25 0x29a258bc1430ff6)) (q (w 0x1e4a59dc3ed07e6 0x30d25dec3e7128a 0x118c15b4be98dba 0x294c4a38712856f) (w 0x319610f857a984f 0x1974655c9b31a15 0x191410085d09a0b 0x188437886d70a5a))) (q (q (w 0x23f2100c1430772 0x29a2296c8e90be2 0x1822378c4990936 0x1e2418081a70272) (w 0x182642f88f50ed2 0x126c685c35b1219 0x33b60cb8cec9a23 0x2e0c68ec27f1235)) (q (w 0x244c4868c4d19da 0x2f8c1988d11192e 0x126c24e86f10c12 0x145c1c183f31ae6) (w 0x126c293847909aa 0x149e6b788da8a2f 0x145e24d851718e6 0x2b420a9c45302a5))))) (q (q (q (q (w 0x23143d98cd9034a 0x309c45f445390c6 0x34ec69e46099182 0x1bc62de8525128e) (w 0x217413f81b51335 0x1bc447587670832 0x336456846098c12 0x15ea378c79f13be)) (q (w 0xc4421a48db8476 0x342c22989411762 0x10d628b8d7309aa 0x8cc2e8864508fd) (w 0xd742ec86e508a7 0xcc40da8b530a3e 0x213c3ac888908ff 0x26c411f49df9102))) (q (q (w 0x1744226829d097e 0x1c4c30d85d90b9e 0x22fc19883b9128e 0xd6c67f471390aa) (w 0x251c36d851f15a3 0x1cfc0dc8022928f 0x26bc138827d0b76 0xcc44a38767036a)) (q (w 0x20523b3c5310e26 0x1d9c4e0494786b6 0x14c44ef835d0466 0x26be1ae82328ecf) (w 0xd645f24bb18e26 0x8cc56886050a4a 0x16f426a83310c12 0x1492304c4a30c0a)))) (q (q (q (w 0x2ec4304885d15a2 0xfb428985bd0ece 0x11e428783f507e6 0x128c29889df0c0a) (w 0x149626a8517086a 0x214c453847f115d 0x145c26a85250eba 0x11fe29884350946)) (q (w 0x220443f86f1109d 0x8cc1ac89f68a4b 0x1e943af8713033a 0x9c434a460990aa) (w 0x14943048bc70f2a 0xd64229460989aa 0x2d4c40e86e50bb2 0x30a419885ff0a3e))) (q (q (w 0x214c45688a7115e 0x11fc29281530c12 0x16f426a84830a62 0x145c23c850f07da) (w 0x323a0a9c4350946 0x312229c8bd06b6 0x924632831705b6 0x272c5bf861d0412)) (q (w 0x1b7429e89270c8a 0x147c4d48b530dca 0x135456882498662 0x16f422989c10946) (w 0xfcc1f3843502a6 0xb6e23c85170a1e 0x9c434a8d1d1181 0x1c6c489881f1706)))))) (q (q (q (q (q (w 0x1d7c1988143033a 0x135445388550f4a 0x128c23c850f07da 0xf9c1f9824888a7) (w 0xd6440a424989aa 0x17fc304c23308ff 0x214c3cd885b12ea 0x147c37286650492)) (q (w 0xb6c2928453178e 0x135421a84a302a6 0x11e428b850f0b7a 0x21fc20c88b082a7) (w 0xb6e10f8c9e8493 0x10d645389750f49 0x114e0a9849b0a59 0x145e0d28ab50f6d))) (q (q (w 0x8ca292c1530a59 0x1bc61ac835b1526 0x22da389c9751235 0x147c37286650de2) (w 0x22442ff882f036a 0x23a426a84a30ede 0x114c46388650a4a 0x17c43c6415382a6)) (q (w 0x32ca229c9f1065e 0x1df2292c139065e 0x1bc6440887f19ca 0x21543c181970f49) (w 0x69448f471b92c2 0x114a3b3cc4d17c6 0x142448f44538622 0x1e561bd8b948efb)))) (q (q (q (w 0x21544608c690d51 0x244e64b83188d53 0x213a4b0c4991371 0x1e5459d47878f0e) (w 0xc444de89610a22 0x1df43cac15308f2 0xd6448649df82a6 0x2594022851693ef)) (q (w 0x1f24427879f0036 0x19942de848310ce 0x313200dc51f0dca 0x1b94332801b12ea) (w 0x13544978bc70a3e 0xd6c16c82330a1a 0x1ea200dc9f7121a 0x151444288cf0402))) (q (q (w 0x8cc486835b0036 0x54c26a89df13ee 0x1f1c53c401b8f2a 0x11400d8d72808b) (w 0x6e0a987950a1a 0x217a022c9bd12c1 0x182c3c6420192aa 0x9fc4ce83630b5e)) (q (w 0x249c50483590466 0x106428e86e50dbe 0x2f8c48286c708a6 0x6c26a891f121a) (w 0x182e1888153008a 0x24ba3bec1530efa 0x19ac05347958a4e 0x31ec36d844d135a))))) (q (q (q (q (w 0x46c20c81150a3a 0xdfc48689050d8e 0x1e5423c84d50972 0x1434284801b0efa) (w 0x6e6b981530c16 0x276a053ca0506d1 0x191418c829d0a62 0x1e0c09c86210dae)) (q (w 0xdfe24d8881117e 0xb2c1a782530d29 0x2f7c188853113b6 0x14441f681530bba) (w 0x182e00d849b08f2 0x14743c384191a79 0x2c64260477d8a3e 0x1b943228c971226))) (q (q (w 0x1bc23c3c6db135a 0x113456984bf028a 0x1b6c4d685310b9e 0xdfc251860b0efa) (w 0x177423c8bdf0652 0x13540a9801b0936 0xdfe09c8cea828b 0x26a413887930a21)) (q (w 0x229c26a87810352 0x177423c8bdf0652 0x128c3ae849b02a6 0x22c2305c8530036) (w 0xbcc40e860b1a3a 0x147c3728927168a 0xca426a88531352 0x54c2ee847917be)))) (q (q (q (w 0x128c3ae87810352 0x6c24d8145114e 0x216465e86d6828b 0xbc41dc8329097e) (w 0x233c3b189d1089a 0x22ac44289f91406 0x13540a28b3f1176 0x127c251849b02a6)) (q (w 0x18bc34c41458036 0x87c165831b0ba6 0x157c2bd8a0d192a 0x4e419485dd1312) (w 0xe342ab83a48c5f 0x2e5c08e86b5082e 0x18bc460836706ca 0x19640b680d901b6))) (q (q (w 0x4e40d38ceb0d42 0x1d7c3c188bd10aa 0x22e443687d51102 0xca425185dd0936) (w 0x4e43fd8ad281b3 0x63c0c889a90ef2 0xa5411d807f00aa 0x2c2458b861f04ce)) (q (w 0x87c16585d3089a 0x15ec506827118ea 0x2624680855f0aee 0x36e19485dd0622) (w 0x1e2413f81b51351 0x8cc1bf87490ef2 0x1df436d878706ba 0x128c2ee80d901b6))))))) (q (q (q (q (q (q (w 0xbcc50c40d98652 0x9fc4938233168a 0x1df44d488b10dca 0x6a419488530c16) (w 0x229c251875d0f02 0xfb41f983e701b2 0x11e45ef851107b6 0x13540a981450bba)) (q (w 0x2cfa06cc01b0936 0x51406c850d0f8e 0x6e0a9801b093e 0x33b43a581a70ee1) (w 0xd4c48640d98326 0x36c00d895681b7 0x1e64598853681b7 0x47641c884b0eee))) (q (q (w 0x36a0a2c9a71951 0x5b628981538936 0x1cac41d83b900ed 0x64e41a88430466) (w 0x3602133c41b15d9 0xb145cd437f88ea 0x10403880c6871b 0x26b41ff84bf0c42)) (q (w 0x106c29086db13ba 0x1e4439280718772 0x307a063c7ad0f3a 0x1c21d2c2910526) (w 0xa3c39581b704ce 0x140c287883b0f26 0x210c41988310772 0x6c26a87bf106a)))) (q (q (q (w 0x14c43f4816d02d6 0xd6c409407186aa 0x2ee2133c8410bfe 0xe943c94417889a) (w 0x64c66f8813158e 0x20ec1338799034a 0x1354418849b0a1e 0x36c29887e90036)) (q (w 0x99e1ab819380e2 0x2f04063897f0e51 0x16ec3728b430cca 0x128c306851f1a86) (w 0x2ee422685d70b9e 0x14c45f283b900ee 0x1de1198bf717f2 0x1da063c1c50901))) (q (q (w 0xab40b5801b09aa 0x143c1f983ed0706 0x5b406d81930936 0x1c413385310fd2) (w 0x30440d28bf280e3 0x1c403bcbf91702 0xd4c13380db0936 0xd4c40e40718326)) (q (w 0x5ae41c88ad0bfe 0x23aa038c01b00e2 0x198c354416d8832 0x2d5457f419390aa) (w 0x222c40c8759036a 0x5b2133c881109e 0x5b620184010772 0x160c53d84a31af9))))) (q (q (q (q (w 0x20c4422883b0466 0x100e41a88431096 0x303a0a2c14514a5 0x1e943af827f00fa) (w 0x215440f88c10cc6 0x21543d2875f033a 0xd642ff881288eb 0x210424d84d50806)) (q (w 0x14842a48b808807 0x1afc36d83fd0b52 0x26b42c184191412 0xee425f8bfd0da6) (w 0x2ff45a386dc87fb 0x11342e785d90a3e 0x1dc6098be507fa 0x2fdc2988bf906ae))) (q (q (w 0x6c06d840309aa 0x100c1a9807102a6 0x5ac00d807101b6 0xf9c11a40718036) (w 0x6c5da407787e6 0x1a1403e826082d7 0x350428f86e51822 0x2fd42518bf717f2)) (q (w 0x15ec1388357043e 0xf9c1f984d50f26 0x8d628780770466 0x147c13f807d13a9) (w 0x11d45e38bfd1822 0x87c5fa8bf70946 0x8cc26a83570af6 0xf9c1f980db046a)))) (q (q (q (w 0x11e4287816b00ee 0x27ea03bc07102a6 0xaac38f80091612 0x157c6408c1f0476) (w 0x16cc2bb857b128a 0xfb41f983e70f26 0x6c23c83590a1e 0x1c403b815301b6)) (q (w 0x152c3378042846b 0x1a142c482fd05f2 0x1b9453d8999062a 0x128c28e87531afa) (w 0x13541ac823304fe 0x210441e87bf0ace 0x20d442284191062 0x6c425883b046a))) (q (q (w 0x54c03b807101b6 0x2b22021c07706a6 0x6943cb40718a96 0x84c49c4077903e) (w 0x14c418f89da82a7 0x17740b5847917be 0x8d6021890d0936 0x64a1fec49b1219)) (q (w 0x217a0c9c855041e 0x64c0d689a9062a 0x267a0c9c2670d1a 0x215445e81f3041e) (w 0x5aa0d6c68d103e 0x157c2d941f386ae 0x154c0118192841f 0x1de460c879a8047)))))) (q (q (q (q (q (w 0x1df44d486e510a6 0x2e43468bc1035a 0x54c0118c8d0432 0x7cc38d81c3041e) (w 0xfb41fa8c750946 0xca43118343068e 0xff423c8bdf0a22 0x5ac26a83550466)) (q (w 0x243411a83210bba 0x14345bd40238086 0x8c1a489d102a7 0x8e021816b121a) (w 0x173a0b5c9111951 0x1ddc0d78531082e 0xee441885dd09aa 0x20ec41a88391086))) (q (q (w 0x6c02180db0936 0x20fc02180db02a6 0x87c51541938036 0xd6c2bd82711a6a) (w 0x26a20d6c3e70f26 0x188c0d6884504fe 0x11e45ef85110652 0x1ddc022883b035e)) (q (w 0x6c41885dd09aa 0x8c0c983590466 0x54a022c04301b6 0x36c00d8045107e) (w 0x6e01183530086 0x8e2fa85fb11f1 0x8e0118ad51055 0x2cba021c07d1235)))) (q (q (q (w 0x3d43cb40459386 0x28f42d640db81f6 0x3d624d843716ea 0xa8207dc2e91301) (w 0x25142db41538a7e 0x14fc53841938b26 0x140428284f31616 0x21020d6c49b0bba)) (q (w 0x1dda0f9c785066e 0x20e441a8843087a 0x1eac37c87848433 0x324211ac7651082) (w 0x9fc430426785b2 0xb8c16f8a1c8543 0x25944888b7e85bf 0xc561a9884685c7))) (q (q (w 0x27fa190c35b0f61 0x20420643438936 0xd0e1a1869a868f 0x196c349825d0311) (w 0x27cc09a83650d42 0xd4c42388610f16 0xd6c3d88359101a 0xe1a1fec2671056)) (q (w 0x2f3416b845507d2 0x259409980eb1166 0x2dea201c1890316 0x235c11488ed0b22) (w 0x2f3415d8c44887b 0x3ac4598bdd05de 0x7b409980bf027e 0x9940c4818b12ca))))) (q (q (q (q (w 0x1a5c34c86810c86 0xbc41b0843d018a 0x211c43b88d511ae 0x9dc1ad87b106a6) (w 0x203413f88f304e6 0x99c415886106b2 0xaee46b840283db 0xca447d8a3119ed)) (q (w 0x196c350836516fe 0x235c0f683fd0576 0xd6c3d88353108e 0xd64406827f11e6) (w 0x7b6133882b10c2 0x223420583e916f5 0x23940f6806b00fa 0x16dc2dc869b0aba))) (q (q (w 0x20343d8827f11e6 0x235c1ac835b10c2 0xaee0c882671056 0xff613383531055) (w 0x1aca200c07d0801 0x44c4ff4403821e 0x100e08a8402887b 0x11d613383591055)) (q (w 0x27d2240c1350311 0x44c08587b1178e 0x230c133882b01d6 0x62a279c8610686) (w 0x140e03985019a12 0x1daa287c59b16f5 0x6940da87b1020a 0xd0c46182671056)))) (q (q (q (w 0x10f43d8410590c2 0x97a21ec2671056 0x2dec34d45138406 0x22344ff88d7085e) (w 0x10f423a880d00fa 0x152619683148a6f 0x2234035848f0819 0x10f423a880d00fa)) (q (w 0x2e9a29bc53713fe 0x2d8a2c4c11f058e 0x1e2c47d8155091a 0x135c27384e51166) (w 0x99c41589ff0806 0x62c32d86db0a3e 0x230c21e80eb0a6e 0x1402273c1050686))) (q (q (w 0x2e9c0eb89910486 0xd92280c2f905fa 0x235428084f30b12 0x11d440688610fce) (w 0x20ac4ff810b0ed6 0x1a8432f865104ce 0x3ac29b818b0cb6 0xd1a085c43d020a)) (q (w 0x1a2420a888d091e 0x10441f084e70216 0x21dc46a85230a3e 0x27fc20183431186) (w 0x196c36d82671056 0x41407585370316 0x362c459410b887a 0x27a4559846d09ae)))))))) (q (q (q (q (q (q (q (w 0x109465f86b511f6 0x148c28f84111aa2 0x21dc46b8403022a 0xd0c46182671056) (w 0xb0c0eb863f0306 0x1f9c635898b0406 0x225c13e85030486 0x196c36d88d510c2)) (q (w 0x42c3a180730316 0x4140758475101a 0x148a1a3c9ff087a 0x196c36d83470842) (w 0x42c3a180730316 0x230c0758105087a 0x41623a880d0686 0x2f5a00cc0190419))) (q (q (w 0x2fc023801f0406 0x62c0c4826304c2 0x42e16186650d0a 0x1a440768d210605) (w 0x235431c86670c62 0x83613387e710ee 0x218413385491055 0x23b42998a44868f)) (q (w 0x2e0c11488fb07c3 0x87c23a880d10c2 0x20ac101825f062a 0x1a1423a880d04ce) (w 0x80e430892706d2 0x2a9c201c81b0629 0xd1c101820d0c72 0xb0c085807b00f2)))) (q (q (q (w 0x21dc46a836906ce 0x2184133882b0fce 0x1b944938475101a 0x10861a188c30a46) (w 0x2dc1f48b7d0439 0x102c15d8ca30b6e 0x235c4ff869b1792 0x9f43a1843b04e2)) (q (w 0x8764308475101a 0x27fc2308695157d 0x259c35981331166 0x1ac04380810312) (w 0x10ec1fe8847043a 0x9c408283431186 0x11d4406827d0e86 0xe84019410590c2))) (q (q (w 0xbe41b282c70246 0x19245cd864f01fa 0x840248631000e 0xffc0c480bf190a) (w 0x223403e82f70802 0x108413e8277020a 0x249c332865313ba 0x235429186e50db6)) (q (w 0x230c13387e710ee 0x11d440688610686 0x23940f685b68043 0xce2ae827113fe) (w 0x11d4406888d00fa 0x104434d82710b72 0x2cb44be40498042 0xcfc45982290dde))))) (q (q (q (q (w 0x18fc35a84eb09ae 0x185426a83431186 0x21841b483670586 0x21dc3f38475101a) (w 0x2df447c412391aa 0x235c17e82ff0ed6 0x134445941ed90c2 0x15bc09983b70772)) (q (w 0x7b4091824312fa 0xda41b3810b0dea 0x21843f3887711aa 0x135423a880d00fa) (w 0x13ac26b814683db 0x1c31e86570d6a 0x25a405f801f008e 0xbdc0c4826304c2))) (q (q (w 0x7b4350865b1262 0x23542c7859b11da 0xd0c46187e710ee 0x160423a880d00fa) (w 0x7c023863c800f 0x6241318261017e 0x1f432d893105ee 0x7b65c18314828f)) (q (w 0x23ec11881470d42 0x1f9c43b88d5000e 0x203443082671056 0x2234209841508ea) (w 0x1241a188c30042 0x99c0f6882a800f 0xca431588fb10c2 0x90e26a886106ce)))) (q (q (q (w 0x23ec1a2896907c1 0x7c10f804709ae 0x1ad42758231017e 0xbdc0c4826304c2) (w 0x1a8432d8931028e 0x21dc46a80070486 0x11d4406807d0fce 0x844468413082a)) (q (w 0x1e02483431186 0x1b94493810b06d1 0x124003851f1352 0x21dc46a888d00fa) (w 0x21841a188c30fce 0x61a003c475101a 0x80c10686390806 0x42c1a3807b00f2))) (q (q (w 0x4144d483690586 0x147c37289270cca 0x20ac3f3887711aa 0x21841a188c304ce) (w 0x11e0038475101a 0x27fc46b850f0c55 0x7b447d40498d36 0x20ac1b383290092)) (q (w 0x11c26a886104ce 0x153c12f41058f62 0x35ac47682291992 0x24c423a880d1542) (w 0xd4c42388e50a66 0x211c19882671056 0x20ac26d88b306a6 0x21841a188c304ce)))))) (q (q (q (q (q (w 0x2abc26241ed89aa 0x1ec03c840b076e 0x259c48c814300d6 0x80e4d6865b09ae) (w 0x2d9a106c59d1789 0x8342d9855f1492 0x7b447d80490a1e 0x135446b89ff0d36)) (q (w 0x8420881050d42 0x11e3d88047000e 0x1ac34d80330b71 0x1c0238271043a) (w 0x1e3d880210822 0x1a010c55d0b71 0x1e133882b06b6 0x22ca00ec5130039))) (q (q (w 0x23b41e082291932 0x23cc1508ac5080e 0x211c23a880d000e 0x20ac1ad87b106a6) (w 0x152c4eb403384ce 0x10445648523008f 0x122c239806b0066 0x23cc15083431186)) (q (w 0x239423a880d000e 0x1a6c4ff88d716f6 0x15dc65088b28067 0x241c21783ef0996) (w 0xa841a188c314ca 0x11d4406800711e6 0x125446b8b7b0a66 0x211c1ad869b13fe)))) (q (q (q (w 0xcc133882b06a6 0x110c03980468093 0x42c1b3404792be 0x48a082c92706d2) (w 0x1b9c31588ed0b02 0x2e0c194832d11f6 0x23cc150886106ce 0xf6c23a880d000e)) (q (w 0xd6c3d88353108e 0x42e26a82671056 0x25a4459894311d9 0x23942fe89310406) (w 0x414372851f09aa 0x203400388f30542 0x21dc3f3886108ea 0x48e1a188c311aa))) (q (q (w 0x1a841b482fd0215 0x148c28f84230246 0x21dc46a81050dca 0x21841a188c30fce) (w 0x203400388f30542 0x235c5bd876b08ea 0xd4c423869b13fe 0x99c415835b0f62)) (q (w 0x18aa019c0490066 0x145c47d82031452 0xf0447688b30776 0x248c1db83e907ce) (w 0x1d0c019806b0816 0x211c3d88049008e 0x21dc46a835306b6 0x230c133882b0fce))))) (q (q (q (q (w 0x23cc15088610686 0x17f423a880d000e 0x235c5bd876b11ca 0x61a019c69b13fe) (w 0x11e076811f017a 0xca024c54b0b55 0xce34d89ff0946 0x1f408286e50a45)) (q (w 0x1f9c43b88d50f62 0x106440682a110c2 0x23cc4618033111a 0xd6c1a18475000e) (w 0xc82003c2671056 0x230c4308007034a 0x1e133882b0686 0x2e2019c0a90301))) (q (q (w 0x5e2054c1790256 0x62a05ec05d0296 0x7c414d410b8cca 0x26cc340823904ca) (w 0x1974330827504f2 0x8a40398cb91976 0x7b617983648247 0xc9a0f8c07d1441)) (q (w 0xca431642038832 0x249c50483670b32 0x9fc29186e50dbe 0xea4540420d8832) (w 0xa04487421d875a 0x98626d84be8487 0x1f12133c3b70989 0x2e213ac111021a)))) (q (q (q (w 0xf5212bc25304ae 0x32ec3d2427987ce 0x16a14dc737117e 0xf3c55980510122) (w 0x8a414e831c8543 0x2fb41ec8b748577 0xbd2161ca7d16f6 0x1641fc42f5940a)) (q (w 0x674528404d809a 0xedc09989ec80b3 0x259218ac4cb1796 0x326a190c1431556) (w 0x23fc5da43278bee 0xd0e4e48628867f 0x21021a2c08f1995 0xf944d043478bee))) (q (q (w 0x67454743a18aee 0xf6621d85b687ab 0x1d6c09d83570f41 0x141c68143db90a2) (w 0xfe626d851e87c3 0xb4630782d1061d 0x228a1fec4b11145 0x100e03283ff96fa)) (q (w 0x1952210c92b0311 0x3740bc44258142 0xf601e8218887b 0x2bba10cc2cf18cd) (w 0x13dc1c0837d1712 0x11d6213852088db 0x123e0e084ad1371 0x13a2273c3e7080d))))))) (q (q (q (q (q (q (w 0x62c3cb44eb8bf2 0x91c1638a1e89e7 0x11c08f820b002e 0x5e0c5812106d2) (w 0x102c20683a90561 0x132c61f84ce808f 0x5e00b8364823f 0x48608781150d6d)) (q (w 0x1dc43c087b70eed 0x218c0cb878c8417 0x91e1ed81978be6 0xb1e45881431089) (w 0x97a1d4cd3f10a9 0x17dc00344f784fe 0x9442ba823c8a03 0x166211ec26f00a2))) (q (q (w 0x2efc11e42518c82 0x328c1ec840b081a 0x10ec1ac828f011a 0xf4411b857e847b) (w 0x272423b86fe846f 0x6221ecc4331472 0x10ce0398427160e 0x32a2287c3cd1485)) (q (w 0xf34484425184a2 0x14de1798c0e8a27 0x14aa2a4c07312f9 0x298a2b7c509037a) (w 0xca2bac1310766 0x245c57e4033815a 0x299434a40ad8516 0x9545f882988b13)))) (q (q (q (w 0x22f40cf876484ab 0x6741d4419f8f56 0xa665e3875f0f4a 0xea61b389a710f9) (w 0x45a2c9cb0f14e1 0x329a08bcb7b16fa 0x22ea2ccc2f713c6 0x225c39e45a98d82)) (q (w 0x27b22d6c85b0f56 0xa6c45345bb8772 0x182e2fe88ca8beb 0x6220f8c1f10465) (w 0xef2000c1430002 0x18642b484890716 0x137c27085db0d6a 0x14228866b098a))) (q (q (w 0x18fc4b986bb0e0e 0x2e0c5d282090482 0x272c36586a116fe 0x197432f865b13c2) (w 0x17e430080f3151e 0xe2e19881430be6 0xe2c1dec4af0ec9 0x1f6c241890b0636)) (q (w 0x22f40a188c910e2 0x17f442d83311a26 0xa9433986908717 0x3dc10482bd0606) (w 0x24645478b7f1706 0x1a6434986430d42 0x17cc2fc86010716 0xe2e2fe885b0286))))) (q (q (q (q (w 0x1a643218a8f0779 0x22f40a1838b0632 0xcc4241890b1a26 0x17f43d585fd10b6) (w 0xe2e2fe872311d2 0xef620783e50819 0x7360fd81cd15b5 0x130c1058337116d)) (q (w 0x19744d989e10632 0x1522105cc891916 0x170443e440f826a 0x272c18c84518cd6) (w 0x50c32e89b313c2 0x1022241c4db12ca 0x179c1a144df8782 0x11545e5434386fa))) (q (q (w 0x21c52644e186fa 0x17062a18af08a93 0x2aa2edc53117a5 0x69446345e784fe) (w 0x124c5c3462190ca 0x18b62ee85ce8c47 0x2952317c38115b1 0x6e405e463d8016)) (q (w 0xf860df83e0817b 0x32c21a1c3850685 0xe0c2e646418a7e 0x19264f589e68b9b) (w 0x162229bc19d0a6d 0xe1427045898b6a 0x168e51e85a289c3 0x1112327ca3d14d1)))) (q (q (q (w 0x60c6af444593a2 0x195621b8b5a8ca3 0xa5a117c1c9045d 0xa0421942978a7a) (w 0xc564e483148867 0x27f20e7c605039d 0x181403346578012 0x9f448b818880cf)) (q (w 0x6f44b6465980e6 0x140e13e85028cbf 0x198e31483f31859 0x102a337c94b1791) (w 0x1eca339c9091022 0x160c33d46898bde 0x4ec1c5895c8cf7 0x1d9407985ac8d2b))) (q (q (w 0x1e6c60d83208d2f 0x22f2354c8531062 0x34144b346b39702 0x85c2d946c18662) (w 0x131c2c883a10b6e 0x1d74078881c842f 0x5ee696817a8743 0x1e643da899b0f35)) (q (w 0x50c63644c78f46 0x2114360885e8d97 0x622373c8f71162 0x175a377cc8b1aca) (w 0x230215ac463056a 0xee419046e78dce 0x1ed445b884b11e2 0x312445b46f19122)))))) (q (q (q (q (q (w 0x1b3c12c870e8deb 0x1c6a383c9db19de 0x2caa387c19102fa 0x292c6374217842e) (w 0x96436747438cba 0x14dc3af474999de 0x1dae48e876c8eb7 0x1e6c3d7828b0e49)) (q (w 0x1d6c40f44c7898e 0x1db665687a48eb7 0x222a3bec4db1121 0x212a3c0c7af00fa) (w 0xcf64f78777067a 0x134a3bec77d10fd 0x2d02234c4d108d2 0x1ab454047838662))) (q (q (w 0x272c58e857a8d5b 0x77c26d86dd0476 0x7ec2ec886507f2 0x174c4c783590532) (w 0xacc1ad810f05de 0x2154231800b06a6 0x17042bf478b90a6 0xf3c6c145778aee)) (q (w 0x126624c864e8aff 0x29da2e0c15b144d 0x213a3cac47914ca 0x2d623d0c85f0832) (w 0xcf441847b187a6 0x165c5068c2c8f6f 0x1f1e20c88448b2f 0x83a3e4c2711629)))) (q (q (q (w 0x2b1c186420f8b22 0xaf431f430d8bc2 0x148c20a82308fab 0x353448642318a3e) (w 0x2dec536847b1ac2 0x2f4c29883c7125e 0x15c0998319053a 0x232c6bc84cf16d6)) (q (w 0x2dec486405788be 0x2a341e98d4d08f7 0xc640998a5b194a 0x173c2e98531053a) (w 0x15c26a861b0bb2 0x272c4d988cb08be 0x25cc002822e80af 0x28e435c8a66800b))) (q (q (w 0xd2406c422f872a 0x282451183628c37 0x1ae638e8719124e 0x1c6630e8a3b0635) (w 0x1f9e2848a5f14d5 0x1cca3fdcb0f14d9 0x8cc3928bff0452 0x1e6c03583b51866)) (q (w 0xacc2318c4a8e67 0x6c424e874a901b 0x8a413e87331456 0xed461982330e4a) (w 0x1e6c3cc833d00d6 0xed63d68353101a 0xe3a399c4af01b1 0x22b21c7c5551292))))) (q (q (q (q (w 0x325c3bb48118a02 0x4de6448839026e 0x2b240dc5f90275 0x33e440e40ad8342) (w 0x1d040d081049057 0x1f8c46888750d1a 0x1b6c28f484790be 0x21de52d801a90c3)) (q (w 0x15aa43ec00b1855 0x821eec3dd07c6 0x1962010c3871472 0x142c67e456b8342) (w 0x33bc5f7834e910b 0xe1a446cb4b0e92 0x2fca44bcb89043a 0x230e41888b386a6))) (q (q (w 0x30bc42c82751949 0xf2c22f8b350b82 0x170624d8be284eb 0xd5441848d58796) (w 0x1cb442787090286 0x27043cd8085012a 0x21646a885510a6 0x2f8a459c8b310b5)) (q (w 0x219246bc2990946 0xedc3d084db129a 0x235c3548aa9156e 0x6c45988310286) (w 0x214c4e0879b00d6 0x21541e58b35089a 0x216042823311aa 0x50c19087cd1551)))) (q (q (q (w 0x21c5ff88c30d53 0x113446a8855010a 0x1ac42983cb166a 0xac4e0879b10b6) (w 0x1f3622f8b34810b 0x21642d80851a62 0x230e02781510f89 0x2a92277c4ad09dd)) (q (w 0x216438d80d90d7a 0x1f1431e8bf291ab 0x21452d89b700a6 0x216c192885108be) (w 0x219419b8b5291af 0x1af44e484d510aa 0x225c10e894311aa 0x20c42e98a570bb2))) (q (q (w 0x1de40af80d10196 0x235c02788c30f8a 0x117c13a808510b2 0x2fca13ac32510a2) (w 0x2143e2885b021e 0x12e4307878a90a3 0x205423182b30ba6 0x2f8c25184950bfe)) (q (w 0x9d42e087c510b6 0x295c2488405072a 0x2143e2846310a2 0x216c2ff847e880b) (w 0x50c459883088ff 0x9d4429885f0866 0x10ce396847f0466 0x33445f1885916f5))))))))) (q (q (q (q (q (q (q (q (w 0x170442a8bff0866 0x2484029857b0b02 0x1e6c23f80850132 0x2140408404810b) (w 0x163c59c8b2a810b 0x2df453889148133 0x13c453844058bba 0x40c0c744339196)) (q (w 0xb4c0be41038106 0xb4e007805d01ce 0x116c62d8b711285 0x131223fc37d18ba) (w 0x1cc08244b98286 0x1f6c46485c184fa 0x1eba3c5c73d10e2 0x2df2428c74100e6))) (q (q (w 0xb3416587ed100e 0x198e2ee8662900f 0x2994459c3e715d1 0xfbc1f48ae89187) (w 0x2df42ee88c30c4a 0x280c00588070572 0xa6e14d883a900f 0xd412bc25706a1)) (q (w 0x1a540c883790e1e 0x2ba41e083eb02d2 0xd4c403835b0796 0x42418482ef0556) (w 0xd4c5ff86949187 0x2e7458280aa91ab 0x184c4ae855318a2 0x163426581330b96)))) (q (q (q (w 0x280c119813b11aa 0x4241778353100e 0xc241ad8bff0822 0x172e1ac83cb149e) (w 0x8ec30981df0755 0x172c5c9857b1876 0x10bc1f28a3907de 0xd641a980091186)) (q (w 0xc240848a0305de 0x1a521d5c38106f6 0x10b457483eb0e1e 0xd4c0b4837b0ac6) (w 0x78416682cb0c26 0x2c1d582b91722 0x424177880706b6 0x280c5be83530612))) (q (q (w 0xfb445941098612 0x280c0848b7d059b 0x182c09d41098612 0xa41a983bd16fa) (w 0x23a2017c109005e 0x232445e88410776 0x22742fe810990e2 0x31f21d5c13b0afa)) (q (w 0x19842a986251412 0x24642ee8c8d09aa 0x1a74391838b090a 0x11b41d843bd8306) (w 0x252c2d643b1991a 0x23a4620847f0662 0x232c1de83b10756 0x1a741e585a704fe))))) (q (q (q (q (w 0x8cc01781830bfa 0x4ec079851b06b2 0xeec3a343b186a6 0x1cac39f87390e5e) (w 0xd6c14c43bd8886 0x14ac0c886948887 0x59c57484ab0562 0x11b62ef85dd0a8a)) (q (w 0x11b4255839d0e19 0x119e252800b08ce 0x11b65bf89111231 0x1fc40ce80f305e2) (w 0x280c3d486411156 0x78c0f3883f0ec6 0xf2c257846703d2 0x126c1ad89ff0276))) (q (q (w 0x4cc32f876488cf 0x103c4be80f30efe 0x232c0d080730a06 0x27c411a44a58bfa) (w 0x129439e81c1145a 0x8cc114827f0866 0x227442088cb06b2 0x4ec2fe8c010afa)) (q (w 0xd6c57483cd046b 0x126c1e5835308ce 0xe74015847e894b 0x17f411a88cb0d5a) (w 0xf2c25284310d3a 0x126c1a984670276 0xd4c23380f506b6 0xbbc2b08be08057)))) (q (q (q (w 0x2ac40138295142e 0x1574526854904aa 0x15e41c38021072e 0xd641a98a3d0016) (w 0x14c43f0802b005e 0x1a7211acae9079a 0xd4c09d823515be 0xd6c57483cd0a62)) (q (w 0xe0453c82c2846b 0x1a5451e8805096a 0xbc221823506b6 0xed211ac02b06a6) (w 0xa743c7811d0416 0x5a407382ef02f2 0x1b3c1a98ac70c22 0x8cc40085310b66))) (q (q (w 0x2b141f483eb0886 0xa40e283b70782 0x29d40358093012a 0x2dec251849f089a) (w 0x2f6c59e8bc915d2 0x8d408a839b14de 0xa6015800b147a 0x110c29182f11251)) (q (w 0x216445d8a030b6a 0x10440158b7b0946 0x321a08ec029085a 0x10ec37289271426) (w 0xd4c09d83cb0052 0xbc22183590466 0x32d4291802b023a 0xd4c09d80290822)))))) (q (q (q (q (q (w 0xac08e802f0886 0x16c436788e88417 0x1cf448a861317ce 0x257434e85fd0bbe) (w 0x32d429186e5124e 0x110c51c820b05e2 0xd640178c4f0466 0x4741a983cb0276)) (q (w 0xac01484110876 0x1b943c58d848053 0x476014893b0a46 0x1a14423807104c5) (w 0x281a038c5230dca 0x1dc2038c07100d6 0x1e64263832f129e 0x1c41ad83290f52))) (q (q (w 0x249c1b4836705e2 0x293c01585230dca 0x117c1cd825b0052 0xd4c09d811514de) (w 0x1c608e85010bfa 0x5e403483f70d9d 0xc403586ef02f6 0x265c28f84d505d6)) (q (w 0x39c35086a70cb6 0x24178830506d2 0xe6c0148a4f0016 0xac25181c517b6) (w 0x29bc22f835b02d2 0x1b9a018c353022a 0x2b141f486cf077a 0x184c5bd8a750aa6)))) (q (q (q (w 0x281c6238a0300d6 0x1a622f849f05de 0x2ba403481f90399 0x10441ad893d0062) (w 0x4541cd8a6f00e2 0x17f428083530276 0x47412d80290056 0x2dec4a584de8063)) (q (w 0x2f6c23585011196 0xc404381150736 0x3104391406993fe 0x1d2447483ab07f2) (w 0x148c28f841109aa 0x17f43538c9b132e 0xd4c2be813b12a2 0xc404380290056))) (q (q (w 0xbc40348307060a 0x2cf407d867080e3 0x1c41a981150016 0x2e018808700d2) (w 0x1a604381151679 0x1d9442083b11b09 0xbc2be813b0bfa 0x21c014802b00d2)) (q (w 0xc40058a0306a6 0x2c45d80688017 0xc601583590466 0x229c1a9835b0535) (w 0xac00588c104fe 0xc41ac82330052 0xe6c0148a0680d3 0x15ea038c0310056))))) (q (q (q (q (w 0x2b141e1821f07de 0x20ec4538069193e 0x1e94280835308be 0xc439b80710126) (w 0x4541cd8a6f16f6 0x230413f88bd1176 0x8cc014802b0016 0x17f444a402986b2)) (q (w 0xac00588bd0052 0x1e6a005c3590466 0x2cf403580930d52 0x29bc226839b10b2) (w 0xd4c22f883110a6 0x216c01588550a02 0x2c1e5811514de 0x110c251802e8017))) (q (q (w 0x1d3a005c02b0016 0x145442f40299472 0x236a015c8550e5a 0x454537402f941a) (w 0xf44028857a8063 0x33c06589b680d3 0x1c6c24e80d880e3 0xf6c2578196823b)) (q (w 0x5a606c871b023a 0xf1402f805100b5 0x1e1202dc0811566 0x336c295405f8bee) (w 0x17bc077830282f7 0x199c4b9863b0d22 0x65e06082bd03ae 0x19345d2883701f9)))) (q (q (q (w 0x208431886350c72 0xa0c14388170f76 0x7f450d890c838b 0x71407b813b167a) (w 0x1a4c13788190d42 0xc64035807500de 0x87c11681971532 0x8cc30a85670622)) (q (w 0x208c41083310cb2 0x9c407588170f76 0x24320e6c283050e 0x3b409d87510946) (w 0x1b403781c501ee 0x1a4c32186a10312 0xc440e6831b0d32 0x17e407e406d8662))) (q (q (w 0xbf4345864d054a 0xaf40cb863b0c6a 0x62418c806f0182 0x8b4112865b0d26) (w 0x1b41b38b9d0d42 0x205c3dd88210662 0x346c133840a80db 0x175c5e98a39089a)) (q (w 0x4ec2988c91175a 0x1be14e8823106e 0xa2c2d586070581 0x294c30c85bf08e2) (w 0x30403788290b06 0x62418c881900d6 0x26b44e58a0915fa 0x1a8c352865b0d26))))))) (q (q (q (q (q (q (w 0xcc42b383110d42 0xa2c036882880df 0xcc40378b8306ca 0x17642b4861880db) (w 0x2f6468d85d1098a 0x2c940038531180a 0xa9405d80c90ace 0xa1c31c8687164a)) (q (w 0xd94112829d057a 0x1a8418d83191706 0x196c4d989e11396 0x1eec03681870cba) (w 0x1b619883111042 0x1b467882df030d 0x7ac2e9406d8662 0x1fc0c7406f8fee))) (q (q (w 0x128c6a140f78296 0x243430084e90352 0x127c5b840fd85b2 0x126c45e41979196) (w 0x13a42ff80fd0353 0x71616c890d0c02 0x7cc02bc0570db9 0x22f4474851f039b)) (q (w 0x1e140e2849b0e22 0x17fc4658311032e 0x180427484d5121a 0x65e2fd800705b2) (w 0x71611982e110b5 0x7ae13885ff051a 0x8cc3d5852f1709 0x744048808f0102)))) (q (q (q (w 0x23a40f58c9b055e 0x2f94298862d0baa 0x162453280471a36 0x2dec166849b117a) (w 0x6c3ca860d0abe 0x232c2fd8007032e 0x1804274849f0bfe 0x8ea0fec2d9121a)) (q (w 0x33445de826900d2 0xac42c483f303fa 0xc44532849f16f6 0x6c48685ff1196) (w 0xb6430084e9032e 0x2dea0fec5fb000e 0x30dc19f420b859a 0x2443d582330cd6))) (q (q (w 0x102c138806b011e 0xe1c6688a750f26 0x82c358822f00a2 0x113423184571472) (w 0x65c68d801b03fa 0x1c30084e909aa 0x17fc46583110bf6 0x48a0cbc2d9121a)) (q (w 0x2f943d582330346 0x334468d808f0122 0x35e42058b85117a 0xf1402d849b00a2) (w 0x1c30084e9085a 0x21c416c890d0bf6 0xfc0cb85ff1192 0x232c30084e916f6))))) (q (q (q (q (w 0x48e16c890d0bfe 0x8ea0fec8cb16f5 0x16440c985b704d2 0x82e2168cd10786) (w 0x16e4138826b0389 0x1ac423185cf0c1a 0x23a42168ae90816 0xdec0cb8381008a)) (q (w 0x7f4105853117ca 0x13a418881230bfe 0x24342fd80070c02 0x24c0cf41c585b2) (w 0x11342318bb90d62 0x17842e784a308e6 0x16dc26d81eb1936 0x24dc1f48d1b0abe))) (q (q (w 0x232c0e283b70782 0xdec1c0804511d2 0x65c216849b117a 0x7f4105853117ca) (w 0xc4448681230bfe 0x1c16c860109d2 0x33443e41238bf6 0x22f20cfcbcf0bae)) (q (w 0x71616c85ff19fe 0x23a445e8ad710b5 0x17ec0038495008a 0x1804274849f032e) (w 0x9c42ff82d9121a 0x7ac5458d1a83d7 0x67c29885910b6e 0xc442fd8007038a)))) (q (q (q (w 0x232c5bd84a30246 0x65c30084e90936 0x7162ff82d9121a 0x15ec1ae804d0475) (w 0x50c5f287ab0b22 0x2ee455b83b70772 0x2dec09188870622 0x346c26d844d1196)) (q (w 0x11447481c508be 0x127c2fd8007092a 0x1804274849b117a 0x17fc16c890d032e) (w 0x126c45e84a319fe 0xb64486860109d2 0x128c67f404d8bfe 0x1804274849b117a))) (q (q (w 0x48e2ff82d9121a 0x13a20f5c2d919fd 0xb6448686010946 0xcc41798b5683fb) (w 0x1804274849b117a 0x65c026874911d2 0x17fc2fd8007121a 0xb640fe8d430246)) (q (w 0x13a422f81c483fb 0xb642fd80070c02 0x136c0fe885a838b 0x1d2447481c51a36) (w 0x126c45e85fb000e 0x24340cb860109d2 0x13602685ff05b2 0x71642d833103d9)))))) (q (q (q (q (q (w 0x148c0f6c6e5124e 0x1146a181eb11d2 0x10440cb849f0946 0x17fc026849b117a) (w 0x17ec003890d092a 0x13616c860109d2 0x135427e81cd0a39 0x1c441e388e91af2)) (q (w 0x221c20c88cb16f6 0x14c40268bfd0bfe 0xc44486845f033e 0x180427485fb000e) (w 0x65e2ff88bd05b2 0x7cc07e80571819 0x23a46bc8b710f0a 0x127c5bd87110782))) (q (q (w 0x232c4868311032e 0x1c16c860109d2 0x126c2ff88bd0bf6 0xb64486860109d2) (w 0x128c0e28d4280af 0x136c28e86e5124e 0x2ff420c80571a36 0x126c45e8887009a)) (q (w 0xb6430084e9121a 0x86415b40fd8bfe 0x14c42a9862d0ba2 0x17742c08595153a) (w 0x3f460986cf19de 0x126c5bd88bd0246 0x180427488870036 0x2ff418885fb000e)))) (q (q (q (w 0x232c16c890d009a 0x1fda026c0570bfe 0x177431685d108c6 0x1e1c04b823a81fb) (w 0x2cfc28f8069008e 0x15ec36784d507da 0x14c41e18595141a 0x346c188832901fa)) (q (w 0x1c2ee804d00ae 0x13a45bd849f0bf6 0x24342ff88cb0c02 0x2cfc5ef404d85b2) (w 0x127c24a804d19de 0x17fc465860109d2 0x17ec00385dd00ae 0x48c28d82d9121a))) (q (q (w 0x243430084e90352 0x350a026c2d90bfe 0x128c091851f03da 0x13a424d88bd09b6) (w 0x15c68d890d0c02 0x17fc02688e905b2 0x15e0dc80f6809b 0x1f1204bc0fd19dd)) (q (w 0x1aac34f80150776 0x168207bc9ab0d6e 0x10fc3f38af700c6 0x3f6284852b161e) (w 0x1622091c50f1ad5 0x6ec054419784e2 0xedc26a8ae08153 0x132a0cfc4d3099e))))) (q (q (q (q (w 0x196c1db86db171a 0x67c099818913da 0x2fc0a08018833f 0x62404e82c50676) (w 0x272c50983670316 0x1b7449386650c96 0x9f426d85210dca 0xf8c2c5401980e6)) (q (w 0x35ec4da84808353 0x71603a82e28377 0x73608a810f0f89 0x1b5c2db89271621) (w 0x2c0c09c84c30b02 0x301a0f5c33109c6 0x7b630c86a50c0e 0x1daa0f9c3230c55))) (q (q (w 0xd5411941fd8936 0xd9c35c81ec844b 0x8b626d8bb283db 0x8be26b84d9139d) (w 0x52c05e847d05a5 0x9563318006846b 0x1a133cbd3000d 0x1d440c426f9956)) (q (w 0x65420742838e52 0xa2e54d8480850f 0x6560398135032a 0x1a146c4370815) (w 0x263c00342958bae 0xa9600d86ce8537 0x1c6a15bc87d000d 0x91c46f42c38e66)))) (q (q (q (w 0x1c6c06c82c3093a 0x1c940ce8720848f 0x6c40d0874a8587 0xcc418c42c38586) (w 0x232c44b42cd8286 0xb7e0cc867a85a7 0xb8e1e78b711a9d 0x1e1416f835d0f55)) (q (w 0x23a416988e105c6 0x11543718a471082 0x102c48484111296 0x249462188bd0c66) (w 0xf3c04080091196 0x1c52169c6c911c6 0x14cc2e987ab053a 0x3174594847702b6))) (q (q (w 0xe04471812f11c2 0x291c47486e31082 0xf3c1be88cb08aa 0x4bc24988bc825f) (w 0x239a097c6c90102 0x23a42f989c915de 0x22f43d5884105be 0x104421c815b02c2)) (q (w 0xe7c47084090b1a 0xe04097889b0b4a 0x20400488cb06fa 0x8cc36488e3079e) (w 0x8dc091412f85a6 0xb4e22f8006846f 0x1a15cc5bd0571 0xabc00342ab8556)))))))) (q (q (q (q (q (q (w 0xb7e2f08006855f 0x1a171c5e5000d 0x173c00342eb8ba2 0xc8e2e980068607) (w 0x1a19fc96f000d 0x171c00343978b92 0xec62ee8006873b 0x1a1dac5e3000d)) (q (w 0x116c00343bd88ae 0xfde22e800687c7 0x1a207c465000d 0x177c003443188c6) (w 0xace15980068887 0x14ca22bca5b000d 0x29fc003445b8b7a 0x117e548800688bb))) (q (q (w 0x1a231c6cf000d 0x18bc00344658e3e 0x11ae5a4800688cf 0x1a238c7e9000d) (w 0x1c4400344739012 0x11f6585800688ef 0x1a249c80b000d 0x1ffc00344a5975a)) (q (w 0x12d65ec80068957 0x1a261cbd5000d 0x2f0c00342ad855a 0x131e4ed8006898b) (w 0x1a26ccc77000d 0x2aec00344df8fba 0x1406616800689c7 0x1a281cc8d000d)))) (q (q (q (w 0x2e3c003451d9906 0x152665280068a67 0x1a2afccef000d 0x16f44ff4561958e) (w 0x15e62de869a8ad3 0x1a2c5c5bd1ab1 0x35d400345a18dc2 0x171e48180068b63)) (q (w 0x1a2e4c627000d 0x203c00345cb8bda 0xafe15f80068b9f 0x1a2e8c5bd12d5) (w 0x16f401145d3945e 0x6e00d80068047 0x1a2eacba3000d 0x2be400345d79af2))) (q (q (w 0x177e31680068bbb 0x1a0d6c1ad000d 0x2b3c0034045808a 0x176e2ed80068bc3) (w 0x1a2f1c671000d 0x16f423445e58fea 0x17b63a4800688d3 0x1a2cbc597000d)) (q (w 0xc3400345f390ee 0x181e3838006861b 0x1a2dec5bd1021 0x2034003460b8f62) (w 0xad615a80068c33 0x1a312c6c1000d 0x22140034097812e 0x101620280068c4f))))) (q (q (q (q (w 0x1a13ac275000d 0x10ac003406f80de 0x18b644680068857 0x1a23fc47f000d) (w 0x1f340034085810a 0xdfe1bf80068c5f 0x702003c2a5000d 0x80442241c189de)) (q (w 0x20c411c885c8403 0x17aa152c8530f36 0x7a431586290b36 0x17ae298856089df) (w 0x2b020f0c1e1130d 0x69c40a46338832 0x18e624787288c6b 0x13ae011849b09d5))) (q (q (w 0x142431ac6350ee9 0x19063a88bab103e 0x6bc0d58639103d 0x19040d5c8151046) (w 0x2c402e8c588c73 0x12841fe464d831e 0x20921fec823167e 0x1dc40a465f8be2)) (q (w 0x18e41fe87748cc7 0x123c33143fd8c82 0x10f43de46399046 0x28403f808315c6) (w 0x284093818e8143 0x49c0b88c54824f 0x84c09841279046 0xd2c1a68c591752)))) (q (q (q (w 0x2bc0938181017a 0x5cc62a41278142 0x49c02e8c59031e 0xb42050c8230142) (w 0x316409886290426 0x193402e816f02e6 0x2de05080b70162 0x209420c827f071d)) (q (w 0x16e441684e91052 0xc2c10d8065125e 0x36445d481790426 0x1ef467a8d0f01ba) (w 0x1fcc40c8c5915c6 0x224045807f0106 0x207c05080b700d6 0x28640a8823091e))) (q (q (w 0x2b8c67a8d0f1751 0x18e40508035006e 0x1dd2050c3fd0322 0x1d42050c0a10356) (w 0x20b205bc0a10c6a 0x207c2c981278cbe 0x1d444118815036a 0x1d42050c0b70142)) (q (w 0x6dc0d8881f13a6 0x2860508729102a 0x6bc05bc9d3103d 0x1dd440a81a70ea2) (w 0x5ce326866282e3 0x69e0988c590cc5 0x5bc0b941ab8322 0x19402e8aa50356)))))) (q (q (q (w 0x5c40c888230162 0x2054081807682e7 0x6440b780dd0f7a 0x6440d3817100ba) (w 0xfc4552817100ba 0x2f462c41039046 0x4c4532881500ee 0x5be0b881911046)) (q (w 0x69e129835706a1 0x6444118a6502f9 0x251446d417d82e2 0x1bf41c3882707de) (w 0x318c1ae84db075a 0x5f40a5814d103a 0x69c1ab88130662 0x167c414881500ee))) (q (q (w 0x5bc07280e31296 0x2bc1388cd5103e 0x208c0b984110206 0x5c4050882f0322) (w 0x1fc04187bc81cb 0x198c1f08aa48207 0x208c62c87bd0196 0x644098802702e2)) (q (w 0x2c942f9414b81ca 0x14c027811902f2 0x3c03f805d0102 0x64409880270296) (w 0x13c0e502e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,297137347494770285183347638311),(2,18943649122957368540276134029824450600),(3,76473745632143375913828466),(5,136903090692231),(6,981883686357368922),(8,942144),(9,1026919682631073939),(10,1053922586415644778),(11,29233222134314315883381309761762851770956257607690),(12,1393932703973667667987760962823637930990624785),(13,995415378846400626),(14,411078048925822023393198867443441444667426),(16,75264524628591471295561904),(17,16644489331),(19,455616946227182705814020735009),(20,614091105900283564829848494278),(21,12987588814957059768352),(22,118211594215559),(23,71335294236808805858263178),(24,968389382498607239),(25,66498631664601462463430801),(30,38884462676264130927638662805811617806),(33,100610615795727),(34,76473745654662473360932978),(35,1026942225035681934),(36,13577312604388663361575),(38,483383),(40,114363102224523),(43,716158662482206859),(44,86441406191734919298015257),(45,936862535705043083),(47,10469924892),(51,1080964524876439649),(52,1062978718636040331),(54,3691708065215589379378009461702673),(55,614085060385566118166249226354),(56,1058466322848080019),(59,8264961087019841667105),(66,71032324934643153002971200),(75,626472923849592661209804882034),(76,76473450479738995382894798),(80,139100435169313),(83,96723215973969593341706272),(84,544756487922148345432622899340),(85,8855491099955487432747),(86,34155069282443883503108113),(91,100065826570294),(94,8117283551094550700171),(98,52174511276858908223245567086349860904),(99,37222197420689303460929253647274082444),(106,950361788171845811),(108,86871888822305),(109,963870386419859479),(111,1116993323237687393),(112,73751411801025943633633427),(114,455616946227169193365871181857),(122,1121528813467689167),(123,41875550224929795667250472380984057888),(125,102266997989522),(126,5132043911673302775957305420914833),(129,6715330995445109481526),(130,71946493676246668789299004826024402958),(132,5111721873477040855380016698351648),(133,1950076232918024206),(139,75264044905129473217806470),(141,1117024661265236065),(142,118208104464417),(143,66499000698567076326113426),(144,8855405529915917942896),(145,71032804635591001771557038),(147,16644489270),(151,542282120144496184293996077082),(155,8043618172539943247899),(157,14362820694),(162,309519165923766780676683456544),(163,8377647825138995449960361045000223),(167,707150362641645626),(169,1085492319867273425),(178,981886983952629915),(179,1026944424327389391),(180,86871887847455),(181,10588940040805330313248),(182,827016490425324027076103684110),(184,100066027552801),(186,62871116281940435107168392),(187,56825306493165181198278796),(189,8412728728487885799577),(198,18136064199188363872485390),(201,1085496716772851885),(202,18136064221712409658892305),(203,16175046705),(207,542281209391555010140188172302),(212,2515288693821595278891962281033762),(214,1139547610023698546),(217,76473708761178723988406472),(221,37781108803955435071840270),(224,1026944424796692625),(226,2535526529422292022065112981692433),(229,747786512751789650465547075598),(230,968374535333167168),(231,100614307520609),(232,98416089710726),(233,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,9298240006262598221958),(238,99515601338502),(240,1139547611030020277),(245,4888575735318684794046332956573725),(246,309521583996838996413585424416),(248,52591188072104872689000474),(249,9335115471767922434203),(251,10847144912192706764806),(253,95668787273862),(254,123709487775768),(256,1080966175620202557),(257,4169401053257620783118),(259,1621361843598065703),(261,8892389103253648261258),(262,5132053810958133362690667242184736),(263,9187564045424129581225),(264,1085496716705276043),(267,626470506330030860124707995828),(268,136904768463029),(270,129207314800841),(274,1531950),(275,9187564032779745624237),(278,309514329630111447007919161370),(279,117269494288334069109948482),(280,1010265462141132823406800551968),(281,1425454),(282,66496823753066854281781387),(283,71032804635591001771557003),(284,94904624852840169098043423),(285,837765199746654346),(286,1085481322133446801),(287,11585037196439035723823),(289,11142342353119804121105),(290,7383693401798483610300883088785451),(291,10604478497),(292,8855419053355559501905),(295,76473450479738993235148974),(296,279807093454649707523289243680),(298,1139547608681250930),(299,623984650916158647625929859208),(302,94902890714776554564698127),(304,12765709902292852555850),(307,1017933926738837618),(308,71335294263840300300902575),(311,1032479775902164654429017956383),(314,1058466318552809536),(316,995415378242396298),(321,7600878292668978028559),(323,17833426938439130755080209),(325,148570637919755583192276615182),(326,1085491219147604110),(330,124258908258418),(331,57491484122092335728539755907505143818),(332,123155906756641),(333,1139547609016713330),(335,7896143326083057836171),(336,8080610766818475344011),(338,777497074875284440977139712047),(339,11289920815357093109778),(341,100617462112370),(342,1121520564580032626),(343,99517816004722),(344,125359158288584),(345,100617327632498),(346,1017931725836279922),(347,968387179649851506),(348,837768498751094899),(349,11585361481450729627674),(351,68916852360312683276427378),(352,36272091640008663909163026),(353,711652313672458273),(354,114859759342597481028821024),(355,8855419042361449373723),(358,94905288935630121780789279),(361,120410953375858),(363,8412701696994047139994),(365,423402998674928286149736914961),(367,136905640812658),(368,37782879758955350617096239),(369,139104664068210),(373,134155586650226),(378,136351656902713),(379,10551893420373096783894),(385,134155586912370),(390,1121525514999603314),(393,1058463574136578253),(394,42041460298368810253023847579014914062),(400,27506087995559712257204238),(401,134154512908402),(402,712768),(403,98967590600819),(414,1135009371148263485),(415,842271545871089778),(416,6973711533059362496566),(417,1139547609620979900),(418,986402681496264843),(419,12483190842),(444,1008893187613794337),(447,121510330515570),(453,76170370379994962885828640),(454,528181378281776867204016186337521666637856),(459,134705409581170),(462,134705409843314),(464,8043600154838469697559),(466,8892168412026620747834),(467,8412701699742960402574),(468,309520072249192106574746091552),(469,5111761502069503482040066704269344),(471,9335137998015148032176),(472,139104933027954),(474,139104664330354),(477,20771479611373918284407259527203119136),(478,118211795902578),(479,12175328519691929477130),(485,1753152),(490,10551929459065653248025),(492,76473450479740094760231119),(493,14362001441),(494,1630361895557537869),(496,8301958157414907936913),(497,120410819158130),(507,117112149532786),(508,1585335794821455904),(511,1026938376476344473),(512,12322785372643577421855),(513,68916667744238864759398541),(514,626472923923384140555722621042),(519,120410684416114),(523,7784962898852928110624),(528,19647110820264355939172366),(530,564563830191873523129261367439),(533,76473192193796215496368242),(536,118211661160562),(537,1121520017106231398),(538,5801323809674264364125649811922976),(543,1026944424327389329),(545,136905641074802),(546,1139540462124204220),(548,75264524628598619060306077),(549,72543814313632103021019278),(552,517286689366230118061172669833153459150879),(553,1116978473857425467),(555,986406529451376754),(556,68917073721254765286047891),(557,1859699),(558,1017933926604423282),(559,9298276030116244635762),(561,1139547610761887858),(562,1121511768218574962),(563,9335133493865563725938),(564,8080637785666051260531),(565,1139534964968824946),(566,309512515282083774287235506198),(568,124259646742642),(569,1121520566459342962),(570,12987016787981905428497),(571,9335174022963272540274),(573,125358755643574),(574,9003029041347177382002),(575,39050697307853656492086834695792287858),(576,10551803340134145040398),(577,2535585955985303143781221217329166),(578,29319845736439718850330655),(583,1139536065151049873),(585,986399381619105906),(588,9150670557827607224528),(594,15168348274),(597,990912325082046578),(601,136354475983053),(602,68312389450507019835555954),(603,74961702814824861019668632),(604,12765556771658043711519),(609,1017933926738862194),(610,559615093345517799776568885302),(611,1139547610090455154),(620,1099002568590942322),(623,76472970792321186748522610),(624,1139531116678127770),(625,1099002566443196530),(627,995409880751382726),(628,14362787926),(629,15100985459),(631,9335137989766931775669),(633,86444911428887246354432014),(635,11142342363015744405542),(640,1139547610761625714),(641,1139547610493157490),(647,8670996659618042208395),(649,1058466322848489614),(650,1585329197751205905),(651,29319845736432572427624479),(654,986406527370879090),(658,27808651491859996669722653),(659,2031845),(662,16913465468),(663,37782510941167466200686609),(664,1917155),(665,76473745632148873740353650),(667,2398324453952106733582),(676,8412701704137785655410),(685,13282196222757367775272),(687,1139547609687883890),(688,1121520564311597170),(689,131957033337000),(690,76171477306278364961136840),(692,1753203),(693,2398346971400487780369),(695,1139534414742790297),(698,564567458592767445992035500180),(699,1058470170803470504),(700,2031731),(702,16107880560),(703,8412701699742826209419),(707,16644915306),(708,16175046832),(709,13825368142),(710,8412701700842472407194),(713,1121521666641600657),(715,9335174026810422042738),(716,23879015370789649801011222),(719,1085492868750647441),(720,9335174029557993103474),(721,9298244509318241820880),(722,1058463574068936843),(724,125909115060257),(726,5829819701717679595542),(728,8080642265625910141042),(730,16175112368),(733,264946674421302465400494309390),(734,14630674522),(736,8782530966338704681682979587874833),(739,1017931725567844466),(740,1017933924591100018),(741,1139528917520367730),(742,1139544861915750605),(743,68917073721255864999002226),(744,8080637788417044865139),(745,124255217016946),(746,8634067138824910782578),(747,990912328974811250),(749,1053962723757801586),(750,76473745587107379573063794),(751,1139547610090717298),(752,1032495794575179479080858001434),(753,15369388146),(754,1121520566325100658),(755,72544183090809514660061227),(756,9335174029561348661427),(757,1121524962358108274),(758,1139547609687761010),(761,8154429267762761384050),(762,38884462676249622268006569637300264992),(769,1121528812594897041),(771,626472923923406661850783613042),(772,4295409710),(773,8670956121169920614514),(780,1053960522586808434),(781,9334903784441547784225),(783,9335174030106943537182),(784,1135030259721445407),(785,123709488201848),(786,309519467786282299260091490318),(787,1139527816330846322),(790,76473745587108477003858034),(791,986406525491798130),(792,14351864145614343323654),(793,4169401053257889529888),(795,8855491110951476633678),(797,14942159955973048975366),(798,986406529720049811),(799,15089887040847405711394),(801,3514655),(802,3547451),(803,1860030631871299598),(804,1053963273782313099),(805,3547409),(807,1117025214578426056),(808,708167596529302768272017711126),(809,3547417),(810,74962293205221808694550735),(811,117661636976779),(812,19647258389713345988214801),(813,3383583),(817,1008906382692761633),(818,3547423),(820,708166386865487349836331925536),(821,12765561280206010277919),(822,1288112508703596570),(823,8412683688093565460615),(825,8744783628215493673102),(826,18943669410329915909079727572120764447),(828,14647165200672710262850),(830,19647110820272602746191886),(832,3481903),(834,3547439),(836,136350045986846),(838,131951059410991),(839,3383607),(841,3383611),(842,9298140915528608497696),(843,391234996908447230999887470623),(847,80273610948675),(855,711649014735487006),(856,80273610948710),(857,123155906347041),(858,15052993570294320398402),(859,1080944184179867760),(862,1058469622188753101),(863,3481935),(867,16644685902),(868,1085487920612253835),(869,104576031409769848825667615),(872,27808651527885493341773846),(874,3514715),(876,1116972981198831736),(884,8855364996965891448886),(886,34156139382775536758947882),(888,41875428490876228158385511650449162254),(890,9298212975317508284491),(892,26296350451642499535708185),(895,1139544862318485724),(896,8892393620597372199057),(900,436892596644823057),(901,11585118278274758623261),(905,86444948020647964447080479),(906,4612122900030191558685),(907,911220587444230069240163860512),(908,37782916774041237999403034),(909,123155906789409),(913,14631485530),(915,1053962174002225353),(921,1121520012877856801),(929,10588913037351588585514),(935,74962293200712710368125126),(941,554652149332885408491537424398),(947,136354475524129),(950,8265069173412978876431),(953,5903674262249538740366),(958,9298140911124588765262),(959,14362574876),(960,8855364983772758269967),(961,37782916774043986778521632),(976,1080977166776803392),(987,1135009371148230714),(988,1058460275534078091),(990,819735405792378934),(992,837749804301860922),(994,80273610948672),(995,8855274878243026100282),(996,6530584301838933647389),(997,927821796849270862),(999,963869287847886934),(1001,981864992377716826),(1002,123616354661143794283773986),(1003,1008886590141939808),(1004,34156139261156903793066016),(1008,986405980098650317),(1010,1085481871083888774),(1014,139102986346675),(1016,1135006073687965820),(1019,851282596369686674),(1021,1026944424528289937),(1022,29319661219454985995280398),(1025,113808983597131),(1026,1139543211507310793),(1037,14362820723),(1045,8043618185727237677083),(1064,8855148803294063091727),(1072,226505905635360),(1097,16913186940),(1099,1058471271456170188),(1104,1002758937318736161087940681743),(1105,16644751542),(1106,136355549724784),(1133,71335294236807155785498762),(1135,136353804435486),(1152,12322934001327489499206),(1154,16644964464),(1155,125358554357963),(1156,113813011112078),(1157,2031830),(1158,2031798),(1164,10551947470165694996502),(1165,1499182),(1169,1058459725644046478),(1170,932357836364963985),(1171,3547457),(1174,8264979067335235330075),(1175,125358755643545),(1176,3383599),(1177,1585320400517603359),(1178,981886980193509403),(1181,1080943082252017745),(1182,8855148803293056737310),(1183,11806713413031996907552),(1184,15033376864),(1185,1058466873409683663),(1187,10670833718),(1189,1026937277300465809),(1192,11806425149669892284448),(1193,1121528812259319953),(1195,16644522042),(1196,940910601039015841510602686524),(1197,136354475982944),(1198,12482961466),(1201,1753209),(1202,10551947470165694996494),(1204,11142315338119512449038),(1208,14630723674),(1209,282280554095039643588122443794),(1210,86441553765684210439553055),(1211,1135043461982617785),(1212,614054529363309102598229131288),(1213,8892357580805304279174),(1214,14508844018487257410519054),(1217,139104596893867),(1218,19647258443765338347929626),(1221,14508844000472858901004302),(1222,7600878300365559554063),(1224,19647258394216945615552526),(1225,3121505),(1226,963850593868234838),(1227,3514721),(1229,309514329630138468605683433504),(1231,19647258394225192422604814),(1233,31738103154494604124217358),(1234,1292586425543950368),(1236,3579082717203525926944),(1237,1134987379708313724),(1238,3383643),(1239,1302574),(1240,2842939),(1241,3416379),(1243,1058466323049865370),(1245,1139531116141191322),(1247,614085967264501865862003212471),(1249,16980418780),(1250,990912328639144093),(1251,9187505489283326247058),(1252,1139536064883155144),(1253,3416445),(1254,2170465435547780508135207559380998),(1256,16980418748),(1257,15100985497),(1260,100066228912182),(1262,3383631),(1264,3416411),(1266,61355900246275644908060686),(1269,990912328639307915),(1270,24181431311140196295327758),(1272,837755299443515453),(1274,19647110820264355939139598),(1280,837756402579324955),(1281,16711983288),(1282,1116992773347090489),(1283,8855446075509857976462),(1284,3481969),(1285,828762948696719399),(1286,129206173802669),(1287,3383659),(1288,94905289007684416478355482),(1290,136351858475181),(1296,23879015370781403396653070),(1298,11142315338119445266446),(1301,19647258394225192691040270),(1305,9150422825756194070571),(1306,6863008486290155315225),(1307,990912328639144095),(1308,1085492868750647503),(1311,1711498158918238268),(1312,1058466322848465038),(1314,1139543212648317098),(1315,9335079442422691348680),(1317,3416427),(1318,1085481323139809415),(1319,1080959577744744497),(1321,14020088508102268911676),(1323,968389382431228047),(1324,968389382431228038),(1326,13577366650333239574576),(1327,123709823721632),(1328,702630265642000443),(1330,15302631633),(1331,1085485721589465289),(1334,125359426822348),(1335,968389382498336903),(1336,136904500322508),(1337,837728358858350635),(1340,1139543212648333516),(1342,8634058125577939419334),(1345,16644874355),(1346,118211594494102),(1347,6715263390866586460175),(1348,157786428899360),(1349,1058466873409683661),(1350,120410617782426),(1354,27808651491856696322809878),(1355,18136064199188913963876366),(1357,1292566082363932698),(1359,8634067138824709456076),(1361,13356005721448725102666),(1364,3579028655864109285390),(1366,16912449657),(1369,114363102093451),(1371,3579082731498653351962),(1372,1139539913509298381),(1374,1585320400517603353),(1376,3579028681705518579744),(1377,1121531013564825808),(1378,1058460275534569670),(1380,4169432588351288246304),(1381,1085497268139303115),(1382,623997044324487280414646984908),(1387,37782510941170765541015584),(1390,1080965627274182828),(1393,6715331001493094449206),(1394,1589788262728417302),(1395,13577312604388730609711),(1397,968389382498762887),(1401,118211594469399),(1402,563003284097728541),(1405,8412728727938667241675),(1407,96718234826095207838384153),(1408,123617277192009961460531234),(1409,4612172457219889520669),(1414,8892312527214696603738),(1415,123708816728209),(1417,1139539912234213546),(1418,3579082717203458818077),(1421,130306826453197),(1423,13023964301730452537376),(1424,76473450448206100000374941),(1425,19647258430245742634549270),(1426,1491059),(1427,1139544860908806301),(1433,1139543212648267957),(1434,118211594018951),(1435,1445717610041507888),(1438,8412683685340961161351),(1439,1139536064882999453),(1441,8892357563211104788625),(1446,1085496717980950733),(1447,819684821210177553),(1448,4612208489316584226848),(1449,4612208489316651335712),(1454,1135043461982617789),(1455,29319845686869884500394006),(1456,139104396075209),(1457,1139531116342124698),(1458,15369650290),(1460,23878683284360327426474001),(1462,8892357587952868188320),(1463,15033327712),(1464,1026942225773822109),(1465,1139544862318362829),(1466,117661704511690),(1467,1085496718383489169),(1468,9298140884736309698590),(1469,136904500240588),(1470,136904500150425),(1471,11806479192865622130720),(1473,11806479192865622065184),(1474,12214992912),(1477,123615100291544634567647238),(1484,282280554205729115229634494482),(1486,37781330205425513064038426),(1487,122407096840658888262115334),(1488,1026944424931295389),(1491,122105197422654854925770786),(1492,819754099772031030),(1493,819708462119526425),(1495,309514329630138468605683425297),(1498,12483739706),(1499,120960977551507),(1500,3579082731498653696032),(1501,1013430876330262673),(1504,927828394320977935),(1508,968388282986668167),(1512,264946673646399610962649014286),(1518,2089335797133173826439968242941962),(1519,76473561110659443088392348),(1521,2031680),(1522,15704965226),(1523,96718677547955175890878481),(1524,15348200029416728420384),(1525,8707921672960638042284),(1526,14362927238),(1528,1121528814205796553),(1530,1491008),(1531,13825917006),(1532,15033876576),(1533,2292167328366708793777896890294289),(1534,16107618416),(1535,123155906691105),(1536,14362591262),(1537,1876150),(1538,1753270),(1540,7600896314770914394139),(1541,8855274911783164182555),(1542,1585335794820972573),(1544,12215107614),(1545,16912924796),(1546,12322934001327489499150),(1547,13825138766),(1549,927828388952268815),(1550,1445740694684819470),(1552,41874373622328765723465496250787741743),(1553,98967590600768),(1554,995415378779332754),(1560,282280554095039643588122443799),(1562,12987016787981905813536),(1564,13577348635934797389872),(1566,10604142622),(1568,1058466322915647630),(1574,16644292638),(1577,1585329197751590944),(1579,1026944424931451095),(1580,716156463526002742),(1581,837756402579759239),(1583,235851754471456),(1584,9298086833846011830353),(1589,2398328957001978265617),(1591,13355924648408021327914),(1592,1139543211641249949),(1593,1026944424931418269),(1594,124806650757288),(1596,1012654900665982928595003260938),(1597,8412710711340798935190),(1599,8670956120623587909832),(1600,1121521114201645228),(1603,9664389136),(1609,8633913996085943459883),(1612,225322920576877649162462814222),(1613,98967590600806),(1614,264946977058585738679398121486),(1615,225322920576877649162462814225),(1619,12322780866295170981919),(1620,11806425149670160719904),(1623,23878056036510077672480790),(1627,10551749296938616569873),(1628,86441553675605619815735313),(1632,56825306493165181198278795),(1633,43221496398194944313212960),(1634,106390084321065885076029457),(1635,1058466322915647623),(1638,279807093823562070999276314638),(1639,14362820672),(1641,1085496717511073962),(1642,1026944420635943057),(1643,7708172341677700124820318760296474),(1646,309514329630138465305336471574),(1648,1059696320886729280101571313679),(1649,12215091228),(1651,11584825526706189361181),(1652,9187564041576979857568),(1657,1121521666642124957),(1661,122406174417886809864421391),(1667,5829828728713110102049),(1670,264946673867810079443064709137),(1673,37782510941182860168790047),(1674,9150639005139001606187),(1675,8892389114799460065487),(1676,23878388113937700028153887),(1677,14631223386),(1678,100612897775665),(1679,37783396411922195417628704),(1681,166029410197518),(1683,515043810768819082324989821067),(1685,9298212975316300472413),(1687,586850375942205011821372760096),(1690,7600896314764337471503),(1691,15704416362),(1697,12215058456),(1698,76473450479738993033724076),(1701,9298140900131283918875),(1702,1022435325195247754),(1706,9298212957725321977899),(1707,16107069552),(1709,16912449651),(1712,74961665925842512922214550),(1715,12322888955985366671374),(1716,111527207249060129654824974),(1718,8670987639219748421766),(1721,16644784218),(1727,1058466873409659027),(1732,1058463574068961419),(1733,626466576730762747728709083290),(1735,36574175444396339576037408),(1736,55616380669045303061651592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2548303 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40c40a89d300ed 0x5c4072802701ba 0x2c42cf8adc804f 0x22c15b4053815e) (w 0x1dc1ae80530206 0x1942f78815142a 0x125c251892f105a 0x5c40c88823093a)) (q (w 0x95a072c0270252 0x63c0bb8425059e 0x4b409483570292 0x4a606883228233) (w 0x13ac4bb813181a6 0x46403b859307c2 0x5c405081911046 0xe0440a8027025a))) (q (q (w 0x84c1678ba88233 0x141c50a80b90302 0x6444118593087e 0xca0a4c38102e2) (w 0x2c40298a6504a6 0x1dc1ae8103015e 0x208c1c081190292 0x9c09681710322)) (q (w 0x39441183ff102a 0x3940b888230806 0x37400d8178804f 0x1dc08381030a92) (w 0x64441185ef102a 0xce2ba84b302e2 0x3fc06e808b02f2 0x205418780770206)))) (q (q (q (w 0x5c40c8882303ca 0x3fc0194053905a 0x205403b81030116 0x38c0bb8179059e) (w 0x64441180531752 0x198a019c82d02e2 0xd40b8803315c6 0xce013809f006e)) (q (w 0x20a42c183b91999 0x96450685b7104e 0x8642c4856280a7 0x9e440e80531752) (w 0x20640bb817916e2 0x2b8c06e87f313b2 0x40c044807f0116 0x208c019881500ee))) (q (q (w 0x5c4050882f0322 0x1ac01b80350072 0x9c04f80a3014a 0x2d7409887bc8067) (w 0x2a42538181009e 0x164c5d0812b0046 0x294051809f0066 0x5c405081911046)) (q (w 0xce01380350072 0x14e4118cd502e1 0xe1c12983ed0169 0x1bc16a84431752) (w 0x17e43fb88230646 0x2f402e8b71184a 0x41c62c80ff09d2 0x1dc571818f024a))))) (q (q (q (q (w 0x6444118341102a 0xdc01a803902e2 0xde0298033004e 0x63c0928cc118b1) (w 0xd40b8819115c6 0x198c01b8033004e 0x6dc05b402780a6 0x9e0138729102a)) (q (w 0x228a019c29d0645 0x5c441187fb0b26 0xd45a78728806b 0x207a01ac0270ea2) (w 0x9c3a880351756 0x205417a8016804f 0xd624d8c04802f 0x16043c14037921a))) (q (q (w 0xec4486405384e2 0x111c380406f89b2 0x2cfc63840778aba 0x1de2ce81e700ee) (w 0x2262cd842d0b6d 0x18e14880630171 0x69414c84a10795 0x12c4250895a813f)) (q (w 0x142c14c8387013e 0x237a04fc71b0a1a 0xe4031861f0942 0x167c28683870532) (w 0x64438d8bff0a16 0x2c2031c5a9013e 0xd6c013409f8766 0x32a413f8b368143)))) (q (q (q (w 0x174c06685488147 0x2ca052c4b504ce 0x106c41487291686 0x2a32054c8230832) (w 0x117c2788b1b03e6 0x99c169849b14da 0x2b9460640af894a 0x4cc3cb806f105e)) (q (w 0x27142678a370eea 0xb4c24880eb004e 0x208c05280af103e 0xb4c5468b7a80df) (w 0x70c05840b79046 0x124453780250506 0x61c0c480eb00d6 0x57432d8797004e))) (q (q (w 0xfd4251851f0db6 0x58428c84c507da 0x117c05b813302ae 0x208c05282d3004e) (w 0x2e623884d50a36 0x1b9463d86650cd9 0x207c05c851f09f6 0x9c0ae8797015e)) (q (w 0x135441180a505a6 0x2de05b81268173 0x2de05b81330171 0x207c1f580a91581) (w 0x2bc48383871032 0xe641cd8025094a 0x5841c484c50c5e 0x175c267806f076e)))))) (q (q (q (q (q (w 0x99c26180a5016e 0x1be1698823004e 0x208c29883c708f5 0xca054c5d700de) (w 0xcdc5a983190bb2 0xce41780271026 0x2be4c683550fe5 0x206401383890406)) (q (w 0x5743cb8b5f15e6 0x1dd42f981330066 0xb4c5b889c90562 0x1b94322841909aa) (w 0x2a462b881f18a6 0x2de01388191046 0x20a405b849f024d 0x16243e48814816f))) (q (q (w 0x207c26a814d0eea 0x2e641180a918ae 0x13f427d80330ee9 0x1e5c0c380eb18f6) (w 0x199416981330172 0x207c28f86e50c8a 0x1354013882318ae 0x29a019c8130152)) (q (w 0x24bc2c4881504e2 0xb4c0198a8d16f6 0x207c28f86e5124e 0x1354013882318ae) (w 0x5a019c0b70152 0x1d440c3818b0082 0x15245bd892f01d6 0x1eec41084c907ce)))) (q (q (q (w 0x194c3328927102e 0x315c40f851f0dca 0x2a426a80271046 0x5e01983570f2e) (w 0x17cc09980af0311 0xcc1ab8797002e 0x207c28f86e50cca 0x1354013882318ae)) (q (w 0x43427940178152 0xf3c2a481d301d6 0x1b94332806f0992 0x208c62b881f0a3e) (w 0x5c05484d5004e 0x1e5a019c62f00d6 0x2acc0c481d302b2 0x18bc01984570266))) (q (q (w 0x2994037804700d6 0x207c28f86e50cca 0x1354013882318ae 0x14ca00bc0170152) (w 0x13a2019c58f16c2 0x208c2fc802316f6 0xcf453088648047 0x17f424d88988083)) (q (w 0x1f3a037cc9b0a4e 0x7a403740a78c02 0x208a037c1e703c6 0x7a427184d9014e) (w 0x79c2a281e30a7e 0x7a40f381e3064e 0x79c0f18326814f 0x138c60140a983d2))))) (q (q (q (q (w 0x2be2a2853f0152 0x7a42f180d516c9 0x1a9c4cb8522816f 0xa3c39d81b71706) (w 0x16cc2da841104e2 0x22ec61185430a82 0x79c0f187f100de 0x2e6057883f03d2)) (q (w 0xc244cb8abd0ec5 0xd8c2fd80230d4e 0xe0c5418a0305e2 0x308c198806f1176) (w 0x7a40f381e30fe2 0x2e0c1ad85a88047 0xa7411f86930d42 0x308c198806f0bc6))) (q (q (w 0x8cc0f381e903c6 0x233c17088230046 0x16d4208827117d6 0x150c2a0853f0b66) (w 0x1fc461180af107e 0x8cc0f481e703c6 0x3ec28140238172 0x178c05b82b30a4e)) (q (w 0x8c2a083110152 0x270c0538510815f 0x2bc41f89d10692 0x8c03783850706) (w 0x150417485028047 0x29e05b85270bc6 0x29a057c4d51869 0x14fc5f540a78152)))) (q (q (q (w 0x2da05cc1e70a86 0x2e405bc0a906b2 0x16a41ad88228173 0x8cc13f83bb05c2) (w 0x1fc405c88cf016e 0x21bc29a883f014e 0x79c0f481e31846 0x8c469806f1176)) (q (w 0x14fc05484e28047 0x8e60180230a8a 0x341c3eb406f891e 0x2a65ff8081014f) (w 0x2de040894b0811 0x210411b82291a6d 0x2e6011845b0bee 0xd9a05bc023016d))) (q (q (w 0x1043db40bd949e 0x3360268bb48083 0x25ea06ec023070d 0x8c49740e38046) (w 0x3ee0118a6481cb 0x59a07fc0231391 0x8c53641038046 0x4960118a708233)) (q (w 0x2b32009c0230025 0x8c5bd41278046 0x4b60118a788257 0x11da098c02316d9) (w 0x8c5b841498046 0x55e0118b7c8297 0x2cf20aec023167d 0x8c2c641678046))))))) (q (q (q (q (q (q (w 0x5c601183a682df 0x10fa0b9c023148d 0x8c51c41778046 0x5f601189c682f3) (w 0x31ea0c0c02309bd 0x8c2a441a78046 0x6be0118cf28357 0x6ca0d8c02305ad)) (q (w 0x8c2e741b38046 0x70e0118458836f 0x362a0f1c023057d 0x8c57d41e58046) (w 0x7a6011865483cf 0x31ca0f9c0231685 0x8c5d042038046 0x866011859e8427))) (q (q (w 0x11a10dc0230629 0x8c4a540478046 0x94e01183d8846f 0x19ba12bc0230a1d) (w 0x8c08b42598046 0x9e60118672822f 0x181a010c0230041 0x8c59042918046)) (q (w 0xafe01185928563 0x345a167c0230afd 0x8c3fd42d18046 0x85e011821685ab) (w 0xa216bc0230809 0x8c0bd40298046 0x3f601180fc82f7 0x48a170c0230855)))) (q (q (q (w 0x8c23f41238046 0xbd6011889685d3 0x702185c02319d1 0x8c1d741c18046) (w 0xc560118448861f 0x315a052c0230149 0x8c01943278046 0xce1f685a28047)) (q (w 0x5f219ecb0106c9 0x2fb21a0c3cf078a 0x170442e43498916 0x134426a84750dca) (w 0x68c46687df10e6 0x152c17281f68347 0x2fc102863b0cee 0x2742d781c7003e))) (q (q (w 0x2824131818b0312 0x1b7c34286650c96 0x7e14085150dca 0x1a0c04ec9970a29) (w 0x254416e8002817f 0x16bc4268d8f0a96 0xdcc1ba86a70e06 0x2fc131809d06ee)) (q (w 0x12e2001c281003e 0x98200fc36f06da 0x21c204ec36f06da 0xafc43640bf8bfe) (w 0x91c0d081a50e5e 0x3320d0c84d0f3a 0x8740b940cd85b2 0x26120fbc2d3079a))))) (q (q (q (q (w 0x20cc3bd8229065e 0x56c0b08155048e 0x816439884d0266 0x21e210ec46310f5) (w 0x17c443842618be2 0x126c2fe88688503 0xb76438826110e2 0x21c2172c3e30bc9)) (q (w 0x18ca1a6c8690bfa 0xdac2518757036a 0xb74436884d06da 0x21e21b1c875069a) (w 0xd8e1b182818502 0x1ac1b9ca890311 0x1e740d280fb1882 0x26dc26a813306b6))) (q (q (w 0x2fc40b884d1286 0xd3416982dd10da 0x8121bac36310ce 0x3ec15087f904fe) (w 0xf3c32484570096 0xdd430c80310d3e 0xd34169836310ce 0x2fc40b884d10ea)) (q (w 0x115c07d8ab28097 0x81616983cf13d6 0x1f4150c3590ff1 0xdb41b581331442) (w 0x205c426879d034a 0xd8e16e886d017e 0x6ac07585990541 0xdac3ce81a506c6)))) (q (q (q (w 0x2fc40b884d06da 0x81443382dd10da 0x81408985b0840b 0x982089c0bf102e) (w 0x175c1e388710256 0x1cbc0f980b2840b 0x1c2401283e507d6 0x219c1eb82670986)) (q (w 0x45401885310922 0x21b405f88170c5e 0x12c3ce811305ba 0xb4c26781330bae) (w 0x186434f4261840a 0x2fc40b820504c2 0x65c58a42058226 0x57c0a888330ef6))) (q (q (w 0x2fc40b884d03c6 0x135402582dd10da 0x69c27e81628097 0x1a7c08a81ab06a6) (w 0x44c16980bf102e 0xd6c102804b040a 0x12e1a680bf102e 0x44e1d88b730255)) (q (w 0xd6c36d80630a3d 0x44c26a84bf135a 0xdbc1b685f110f2 0x12c43580bf102e) (w 0x18e436834d10e2 0x1b6c42681a507f1 0x12c435809d135a 0x65e1ad879c813b)))))) (q (q (q (q (q (w 0x21ec05f8817013a 0x205a031c86d00c6 0x18a04ec0bf06a6 0x684190406385ba) (w 0x2ebc10e41a18f3a 0x8dc436872f0896 0x102c13c84110206 0x18c025886b109a)) (q (w 0x816433809d1066 0xdb4035808f0341 0x20cc025886b06de 0x1e720d0c867013a) (w 0xd6c43d886d0c4a 0xacc218829b0936 0x213403581a10d3e 0x274419804b10d6))) (q (q (w 0x2fc40b800b069a 0xf0c09541a190ce 0x125443381a1040a 0x7c0cb41a1869a) (w 0x8a42b886f30daa 0xdc41b681a110e6 0x12c435809d1066 0x205c15080bf102e)) (q (w 0x21b20cbc281017e 0x1b4c35f890105ba 0x21ac1b6836b003e 0x65c04e88330096) (w 0x205a00fc06310ea 0x7c3ce80bf06b6 0x12e2fb8870803f 0x7a031c32f19cd)))) (q (q (q (w 0x3b463c401f8096 0x6c089404b803e 0x2fe10c85b6813b 0x21920cbc45501b9) (w 0x2edc0b1419d833a 0xe5415b41a189a2 0x115a102c4310922 0x10ec5e4421d879a)) (q (w 0xa0654d818684c3 0x1d54396819b0f35 0x50c140419b8586 0xb0e25285dc8543) (w 0x2b5c1b48a350ea5 0xb761fc86e5124e 0x136c1fc89930c2d 0x6760ce87b4869b))) (q (q (w 0xd8e16986bd0231 0x61a1b5c1b90ee5 0xdb600f818b1142 0xc8a04cc0991665) (w 0x26410b436f8886 0x99c2e489948133 0x74210bc33f098a 0x4ec00b82670b8e)) (q (w 0x17f42fb85ff042e 0xdc611b87b8842f 0xc8a1bac35317f9 0xcdc5a985d90b7e) (w 0x5cc26a88f70e2a 0x2a1409583c70342 0x344065800f120a 0x6640af884501a6))))) (q (q (q (q (w 0x1ebc0a887891182 0x241424d857d02b2 0x17dc2e485310afa 0x5ca065cbfd11c6) (w 0x78a068c205079a 0x32c2be8bfd1aae 0xd9410480c48197 0x34e493864506ce)) (q (w 0x2ff20acc4ad0425 0xd4c422415f86b6 0x5660ac817a8333 0x5ee42f83310331) (w 0x14aa0acc1bd02b1 0x31ba0ccc1190a0a 0x15f20d0c3b9048a 0x344a0dec9050936))) (q (q (w 0x128c44f4205834a 0x21142d088f7040a 0x22c418482ef06a6 0x23040af87af0196) (w 0x40442f82b3037a 0x5ee0bd88f6840b 0xc62102c2051209 0x1b9423786450582)) (q (w 0x136c1fc8b51156e 0x211414d88f702f6 0x22c405d860506a6 0x69415982d90196) (w 0x23040af87af10be 0x347a05dc431037a 0x35842e588f702f6 0x10c408780bb11ea)))) (q (q (q (w 0x69415980cb1162 0x23040af87af10be 0xbba05dc205037a 0x131c0678c810b42) (w 0x23dc452829b0bda 0x1b6c28f83f909aa 0x2ec44f83d50cb6 0x217c0d282050ed2)) (q (w 0x1ebc06588b10566 0x2ee0de88c102be 0x19e2067c01f1399 0x7c35a415f803e) (w 0x69600f863082f7 0x2e2a0dec01f173d 0x7c5ee4205803e 0x91600f83ba8427))) (q (q (w 0x412160c01f19f5 0x7c0a34105803e 0x8c600f8230828f 0x170200cc01f0031) (w 0x7c1174337803e 0x8be188813a803f 0x4da11ec3550479 0x60c0b441378306)) (q (w 0xc2e18a830a82d3 0x8ba033c5a700cd 0x1cc001422f8716 0xe396879b10aa) (w 0x321a18ac2d30cad 0x257409a832f0cb2 0xc94600813b0efe 0x8cc192c13b048e)))))))) (q (q (q (q (q (q (q (w 0x115c0bc8b7486ab 0xdde1e784d307c6 0xd4c1e78457199d 0x2a411b8d268707) (w 0xb3c27a83790532 0x3c0048191048e 0x5c61e781708153 0xeaa1bcc4270e55)) (q (w 0x24417a823306a6 0xddc22b84ff02e2 0x134c1f183830152 0xdec1ad83cf09a2) (w 0xd560488354870b 0xe140b8808106a6 0xe161ad83cf08ae 0x72c39f81a3117d))) (q (q (w 0x2ac6aa8931028a 0x293c05e8a2b0d42 0x134426a806b0102 0x102205ec233079e) (w 0xfcc03480bd073e 0xb3c06e829f0082 0x241c2818102de 0x2a41bb845706a6)) (q (w 0x134426983e30706 0xd52054c35b079e 0x2a427a81710102 0xd4c1e784d108ae) (w 0xf3c48440a986b6 0x210a05ec0a9009e 0x20c4422884b028a 0x47c1f68ab282df)))) (q (q (q (w 0xd4c18a835b001e 0x69a0b8c0a902aa 0xdfc29885a505da 0x13c0b880dd08e2) (w 0x3c0aa811f017a 0xd6c1a980a9062a 0x1cfc32c885c8153 0x17e405440bd8f5a)) (q (w 0xf3c53382ce82e3 0x2442b582328303 0xd1420587ab1402 0x12540bc41a3879e) (w 0x23a419881810346 0x15e4420885b0e7a 0x2a40b8813b0bee 0x1e920b8c3530d92))) (q (q (w 0x60642a87370cb2 0x21943a386590f69 0x69e05c89848347 0x4cc054879b0f32) (w 0x69c39541cb82b6 0x72c09980a90cb2 0x28fc2bd41a78d1a 0x6ec42e89cb0b7e)) (q (w 0x32dc03982290cba 0x20c43968779032a 0x68c34681cb034e 0x1040b880a9079e) (w 0x246c0ad80550266 0x17c2fb812e80ab 0xf3c492890901ba 0x17e02781330152))))) (q (q (q (q (w 0x2104474827f1739 0x4cc2fb8d570172 0x17c11981710152 0x91c054801100aa) (w 0x12bc344405582b6 0x5a41ad871b01b2 0x2e4515405f8152 0x2e4143412f8152)) (q (w 0x4bc418872d0ef2 0x8cc3468c3d0152 0x1ac040808f0122 0x10402f81710152) (w 0x1eac50086588173 0x442fb835b0e7a 0x2a41ac82330082 0x3c234405f80be))) (q (q (w 0x11e4266412f879e 0x4bc205823708aa 0x15405c80a9079e 0xeb4203405580be) (w 0xf3c167839500bf 0xd4c02a80a90ad2 0x26ec095857880ab 0x15405485d102c2)) (q (w 0x3fc0f2805e8173 0x3c23484d109c2 0x17e02a80a9079e 0x3fc1ca83ad0819) (w 0x69c001885e81ff 0x8dc08184450652 0x242413c841102f2 0x132c22a811d1566)))) (q (q (q (w 0xd6c1e7803f01fe 0x55411980b900aa 0x2a440d805f009e 0x2c94001c3590172) (w 0x115c0018c0480ab 0x5a02ac3cf00aa 0x95c2d2845b019a 0x1540b0804f0006)) (q (w 0x2c940528c04809f 0xc027853100bf 0x35b2001c05502c2 0xc0e980031afe) (w 0x17f409d404f976e 0x29616984ce80ab 0x18840ce849d0edd 0x2540b340a98f6a))) (q (q (w 0x2e61ac8c12812b 0x318419b86e51265 0x3fe3f788dd0e8e 0xedc232844d0641) (w 0x334c2bd87f1116e 0x1bc2081c591041e 0x288208ec44d05a6 0x40a097c6f51a96)) (q (w 0x47422086030476 0xd6c3da807d01fe 0x8cc463876f036a 0x126c251812b092a) (w 0xd4c248884b0172 0x22440048865022a 0x132a081c8930016 0x4740978b1b1596)))))) (q (q (q (q (q (w 0xd6c3da80a900fa 0x4ac44883530066 0xc0a019c3890016 0x2a403e811d0c1a) (w 0x2c448835b0f6a 0x40c29883530066 0x180c10787f08067 0x119446380ff0882)) (q (w 0x2a4081848b0936 0xd641ad82330f6a 0x2c24a812b10ca 0x2a4019891a8153) (w 0x1644034820a8067 0x268c2d74069885a 0x9045cc40a99ad2 0x4540b340ff8412))) (q (q (w 0x476539885c8207 0x1a14178836904be 0x152c3728613124e 0x56e56485230aa6) (w 0x9c40e82dd1029 0x31d42bb4161905e 0x65620c819e82e3 0x67626d89a512c9)) (q (w 0x13ba0d1c6db18a5 0x7a0d3c34b02ba 0xc1c006401f8846 0x50c41841b5860a) (w 0x164406e41bb90a6 0xabc16f83228397 0x7f60fe875e83cb 0x3920d8c3c90361)))) (q (q (q (w 0x4a2105c2d31636 0x33401341298862 0xa1e1ab825786b6 0x117a14fc2550255) (w 0xb540cd42af8a62 0x12742518766859f 0xb3c06c42dd850e 0xa1e14382dd0532)) (q (w 0xb3e23081510999 0xea16ec2370815 0xee05880b5042a 0xdba058ca8501b9) (w 0x2341194215877a 0x1f0402687bc811b 0x118a16fc35706b6 0x11045fe42ed8b2a))) (q (q (w 0x584138827f016a 0x128c095806505da 0x2d640a890d164a 0xee404b822d105d) (w 0x2d464988270a62 0x2fdc48688150036 0x1345fc8d1b164a 0xd74119835706b6)) (q (w 0x63c0a6813302ce 0xb7c04181b90222 0x20e1ab835b176a 0x22c52b8b250861) (w 0xd6c041810d06d6 0xee04f803a8107 0xec0dc80fb0469 0x17403f80090372))))) (q (q (q (q (w 0xee0418057020e 0xfe202bc1bd174d 0x24b4453405d963e 0x1fc5ce88c680ff) (w 0x22e06586b68107 0x213a04fc5fd0d65 0x98a05ac85312ea 0x2882083c2650bce)) (q (w 0x189447e410d8712 0x139c53e414d90c6 0x109c0358aa882c3 0x63e4628745140e) (w 0x8ca0dcc0eb1415 0x18fc11840018002 0x8d64bc822d85f2 0xd64129819311b5))) (q (q (w 0x94e00183cd0b1e 0x223c477807d1449 0x133c0d8819684cb 0x8b45bf419782aa) (w 0xb7e1f485b68363 0x47c24084d51511 0x67c20c80cb0f12 0x2612065c18300fa)) (q (w 0x74c133430584fe 0x13fc255864903a2 0x13dc3f1431585a6 0x99442441c7838e) (w 0x79e0f385d684cb 0x6440ac8bbb0335 0xc8626e852482b3 0x19c0438103039d)))) (q (q (q (w 0x272c22882cc80cf 0x1a843518693135a 0x92c0d440878662 0xbfc1b08c390b5e) (w 0x1d343b2855505f6 0x6a618087690ec2 0x3f639e81bf01f9 0x6fc0bb8a5f096d)) (q (w 0x5de284806f05aa 0x255c125c1431ae5 0x13fc052890a85f7 0x4d409988fd0f1a) (w 0x23a45b18a0085ff 0x4cc4b185f105a6 0x60c17d895705fe 0x4540e742fb8af2))) (q (q (w 0x93a1a2c1ab05ff 0x163c37f862b073a 0xd7601b881e86ab 0x193c32c82190e89) (w 0x18ac5b083b50652 0xd86119858f0dfe 0x3454132854f18dd 0x292c34083610b0e)) (q (w 0x6c4ba865d0cc2 0x8cc45a88e7111e 0xd86034812c84cb 0x5e401483950365) (w 0xd84014c53108d6 0x242c1ac826506d7 0x9fc03e80a884cb 0x246c44788f506ef))))))) (q (q (q (q (q (q (w 0x223c47a88e70832 0xb542298ca886ff 0x2fec32d87450d42 0x23d4473827f12ea) (w 0xdfc462891b111e 0x23d412c818e8707 0x46c01883bd0736 0x2c4c08c411b8a36)) (q (w 0x63e1198c9f043e 0x35c19182e301d1 0xacc218810f0b96 0x2f243dc81650db2) (w 0x1d14037843905aa 0x8cc13f8183031e 0xe0c08d88c506b2 0x35e13288f5116a))) (q (q (w 0x1d1419781bf0f19 0xb8468689850332 0x9fc06b88ef1a2a 0x46c46283590466) (w 0x99447a88b50706 0x15e447e890d1216 0x38a06bc95705f6 0xf944df802f0012)) (q (w 0xed432780dd02a6 0xd5437f862b16c2 0x6c1ac858f0132 0x161c33a88ac8013) (w 0x242a071c5f10d8e 0x8cc16c80e30012 0x1bc39e400986b2 0x242a037c8bd0eca)))) (q (q (q (w 0x15e4486800906d6 0x10642b788bc8013 0x1c5c22981a90822 0x17c413f8ca912a2) (w 0x1a84363891b120a 0x159c330865b1412 0x62402186c681d3 0x38c48d40e981d2)) (q (w 0x35c00480e905b2 0x24342bc82fb12ae 0x363c033893a81c7 0x73c17f80950466) (w 0x19e2f8890512c6 0x1ac449180eb0385 0x2f243dc806b1646 0xb5421c842108a6))) (q (q (w 0x63c037873d0602 0x9fc2f888bd12c6 0x114a04ac9050466 0x66439e8985037e) (w 0x161c1708d0d0452 0xd64119827f012a 0x24144568067117a 0x242bc89630be2)) (q (w 0x38c17d895701ae 0x2606b8aad121a 0x19e2c78b610c9d 0x2d8403384110435) (w 0x161c15d826680cf 0x19744d980670a62 0x1b1c169807d0312 0x19e1ac82331216))))) (q (q (q (q (w 0xb4c01881d104cd 0x6ca04ac5c90006 0xc0c0e883b5149a 0x25448540d7852a) (w 0x19e03382530a62 0xd8c074837f1189 0x1f44be40e39216 0xd641198d1504fe)) (q (w 0xedc086849081d3 0x13fc18a85d7022a 0x19744d980630f0a 0x99c14e82d30312) (w 0x82c6b0410d8a62 0xc5407e862b022a 0xc643c2832909fe 0xa7423582d300c6))) (q (q (w 0x22f2031c53104ce 0x2c462d8b0f18a6 0x61c07581ab14b2 0x18c34c8643132e) (w 0x17c408680750e7a 0x38c298846b01d2 0x19c48281830d8e 0x342031c90b05a6)) (q (w 0x25429881d31a9a 0xb4c03180030062 0x15e44ab852d1216 0x26486800905f6) (w 0x52c1c489e50bad 0xbfc62d8a850922 0xb4c0c181cf068a 0x19e2c8849880c7)))) (q (q (q (w 0x1d609885290c46 0x1d446280430299 0xfec00d88b50c2a 0xa14144800480eb) (w 0xb345c18ca9057a 0x197432d89b30d42 0xcc423689190502 0x32a448d40058286)) (q (w 0x1c4c068c65b0d42 0x24198807511ea 0x1d62bc8849116a 0x2dfc5c180c101fd) (w 0x26cc35082cd0636 0x50c198865d0cb6 0x9bc36e83f881c7 0x3f645a88c501d3))) (q (q (w 0x3fe424833103d2 0xf441e181c303b5 0x3f40db810d8816 0x38c0c4806b0206) (w 0x3fc47a800501d6 0x15e42b38075111e 0x50c48682d911b2 0x18544248331116a)) (q (w 0x60c424822f0012 0x25c203ac0090c2a 0x250207ec9570286 0x25c407fc3311a3e) (w 0x14a403381188237 0xfec00d811b0262 0x5ac0c4406792ae 0x19c48d807d120a)))))) (q (q (q (q (q (w 0x1d407e89570662 0x462033c5790012 0x255c08d86c700d2 0x1ac081810c8233) (w 0x3ac07181b70312 0x17c436388c9000a 0xb6430a8567120a 0x255c08c811b12e2)) (q (w 0x1d400480fd00ce 0x19e485890d0af2 0x231203ac5650519 0x1c9c559807501be) (w 0x186421d82610db2 0x6244ba806b111e 0x9fc0718745120a 0x8cc5ce82810cb2))) (q (q (w 0x236445a83591466 0x161c19882d90c2a 0xb540e2873c81bf 0x7ac0fe87850602) (w 0x3f6098849d0a52 0x2c0c39e82d50f09 0x3f44828583015a 0xcc41fd83b90036)) (q (w 0x2056c5f1115a 0x1d4358806b0122 0x10dc3a783950736 0x34740f64001915a) (w 0x186400089050b06 0x3fc68f80ad0d8e 0x161c06f85f1115a 0x92c19882d90c2a)))) (q (q (q (w 0x15e4033800912ae 0xaba000c90d1216 0x1e3436c84f907a6 0x280410188bc80cf) (w 0x45403383450be2 0x78c0d58457014a 0x4d4485813305a6 0x60c00085790c2a)) (q (w 0x8d2033c00912ae 0x2e0c15e82090482 0x26cc35086db0632 0x2c8c140865d0cb6) (w 0x1fac46c8331030e 0xd641db81f080eb 0x316c0a583890bae 0x6ac52c8a850922))) (q (q (w 0xb641fd807501d6 0x2d4a03ac2d30306 0x250c09484d50bb2 0xc429886d9043a) (w 0x1d44478003012a 0x14c203ac2d30662 0xc6414e826706c6 0x79c44740919366)) (q (w 0x19740c483270086 0xcc403a88c50122 0x1b1c021806280eb 0xc616981cf0062) (w 0x2dfc180849d03f9 0xc445e80910d46 0x242c03a83310be2 0x242bc895700ce))))) (q (q (q (q (w 0xfe2000c90d0002 0xc632d80098db6 0x47c66984790a31 0xb4c007851d0c16) (w 0x33744018a94801f 0x45f1406389b6 0x19e143890a8003 0x1f409740018002)) (q (w 0xbbc1af40759122 0x348c08240ad872e 0x1f1c41a40df8d0a 0x3fe13786a281fb) (w 0x40e0a180431939 0x292c36585c30341 0x1974389410d93c2 0x135c0af86f7021a))) (q (q (w 0x17dc69b88c90206 0x40e20984150b4e 0x34dc1dc804313d9 0xd1c2c581030286) (w 0x26622d86150132 0xcc424180430b15 0x10e04c83471ab6 0x1bfc04cc5310585)) (q (w 0x4ec4ae848509aa 0x412081c3b1013a 0x164437285b704e2 0x8cc69a812b07f2) (w 0x1efc41e818306b2 0x6941c6410d8822 0xe4c4e586a11316 0x166432e865b0aa2)))) (q (q (q (w 0x940ba41198ca2 0x5fc52c8a570922 0x2ee40738065089a 0x3ac15b84a30256) (w 0x4cc0a0813d0232 0x8cc69a803d193a 0x210c1d283b906b2 0x106c395810d0bd6)) (q (w 0x21043df883d0822 0x6c42584db106a 0x60c0818695092a 0x6241c98056807b) (w 0x60c69a8401020a 0x199441a87bf107a 0x27744e582c51236 0x1b9436d86dd124e))) (q (q (w 0x136c420803d0a42 0xbba01ec1031096 0x184423282ab091a 0x4ac1078b770fe2) (w 0xd6430180330fca 0x25d42a687428067 0x2e41198d5500ea 0x15e474889111e2)) (q (w 0x1254208803318c1 0x8cc03e8aa90067 0x60c34a805706b2 0x1d608188910286) (w 0xf403a833101d1 0x16f401ec0010086 0x1d604e87228087 0x2e62db85910255))))))))) (q (q (q (q (q (q (q (q (w 0x26444cf82ab0371 0x6d405c8271161a 0x104420d87350c06 0x39e1ac823300fa) (w 0x37c4cf86c31acd 0x86439a410380fa 0x40c138827d0172 0x22a4456849501ce)) (q (w 0x1d445b833110fe 0x1a541ac82331072 0xada073c0750306 0x128c3ae4103821e) (w 0x43645487d1045a 0x28940fa82050461 0x1a8432d89310312 0x34c372810d16fe))) (q (q (w 0x8a4515827704e6 0xb641ac823300fa 0x21fc45487d1115a 0x20e403a88b70662) (w 0x402180e7115e 0x10c03a8695007a 0xf60008183007a 0x25d432d81a31aad)) (q (w 0xf42c583471236 0x9fc05440438b7a 0x211441a81831a6a 0x210407e891b00eb) (w 0x3f6176812a81cf 0x196c31281a311ee 0x2e0a086c97500fa 0x3f4448833101fe)))) (q (q (q (w 0x8cc086888b04fe 0x224a07fc01b06b2 0x8342be410d9a26 0x4341d883590466) (w 0x4ec60b848509aa 0xf400080e701fe 0x19d447040ff8086 0x1afc083816d0aa2)) (q (w 0x25d403e86610d02 0x39c16c83590466 0xb3415e8c308233 0x19943228b7f1232) (w 0x1c741448285124e 0xcc431b8a530f06 0x222c44188910efa 0x154c281411b9112))) (q (q (w 0xca418382330146 0x157c14883590b02 0x464445811b000e 0x14c42b082d90036) (w 0xb0c086400781ce 0x14c407380070276 0x10c01e800101fe 0x22c41bb891a800f)) (q (w 0x1c456824910fe 0x86405c4007807a 0x2e0c0c08271007b 0x125404e88c70662) (w 0x196c2fe86a10276 0x2dbc1ac8233086a 0x22f441d80010306 0x10e003807f1102))))) (q (q (q (q (w 0x1407184351235 0x4ec00d80fd118e 0x10c46085f70bfa 0xb6400081830ace) (w 0x220445c88bd1076 0xa82002c007114e 0x8cc21a822901c6 0x274463833106b2)) (q (w 0x22e441d82d90306 0x15445f88a71102 0x2f42021c8bd0002 0x246c0c1876d04fe) (w 0x22fc5b780431182 0x1c41d88a7000a 0xf2003cb25000b 0xa0c312403d851e))) (q (q (w 0xf468d804d1826 0x118a01ec495013a 0xf460240438b1e 0x140c1835f176a) (w 0x2fa201ec0070002 0x304c19884db04de 0x6c07e8bf717fa 0xf468d8bb5180a)) (q (w 0xf60028001000e 0x15c1dc84db0a2d 0x25c5da8be517ee 0x346c60285310036) (w 0x14000803d000e 0xc3a002c00517f2 0x93c5228d45049a 0x60c5008372800f)))) (q (q (q (w 0x135427f85f7007b 0x27c41a182b0809b 0x7e417740578652 0x326c3588307022a) (w 0x69c03b81970572 0x1e14500828a80ef 0x15c5b4873d00ee 0x8a42fb807d0306)) (q (w 0x8cc22d80071a6e 0x18f4026849f06b2 0xd64119807d068e 0x1e12003c5690002) (w 0x2fa026c03d09da 0x3740a584d107d2 0x1cf41388a970266 0xcc40268b691456))) (q (q (w 0x17dc69b88e90452 0x127c24a80dd169a 0xd64119807d08b6 0x1400383470002) (w 0x232411888e8800f 0x1e003856880af 0xf626a84ff0079 0x30d409f83df077d)) (q (w 0x6244b48c150d76 0x24c44ee81470dca 0x9fc0d180df0cb6 0x1f6c1ac823300fa) (w 0x12ec2fb8d571192 0x162c0028007068e 0x2a3408a8116800f 0x25e16980778356)))))) (q (q (q (q (q (w 0x175c54f83e91585 0x196c36d851f09aa 0x136404b81330312 0x1cac1d280b90a62) (w 0x67c42284110836 0xb4c0818465032a 0x1f442080550306 0xb4c0c1807681c7)) (q (w 0x2e449f803280ef 0xcc46aa40338822 0xa5414e8319063a 0xb4c0a480330a62) (w 0x175c1db8ca68067 0x4ac24884fd0712 0x32c0aa812101cf 0x26cc35f86a10066))) (q (q (w 0x62432e86610cb6 0x6540cf80770266 0x38c03e82d30206 0xa4418385028067) (w 0x18b4022834b0aba 0xf431485310baa 0x326a011c3b10046 0xf62dc86030526)) (q (w 0x17f427c814b0aba 0x1f5402b40cb8822 0x1b6c11082090632 0x63459189911366) (w 0x624243865d0cb6 0x133c1db81331442 0x232423280cb0996 0x1ff420d873d0fb6)))) (q (q (q (w 0x32e19885fd00fa 0x15745f880530b71 0xc32029c4d50296 0x15745f8803d0ae6) (w 0x14c26883c701ba 0xe4407c8488807b 0x1b343728057040a 0x8a4515827301a6)) (q (w 0x2324099803d11c2 0x106c39e84110fb6 0xcc42fe807d0ffa 0x88413b87d4807b) (w 0xc6c1b3836500ae 0x26cc35086db0632 0xf40c4865d0cb6 0x134065844d07c6))) (q (q (w 0x15f401188930662 0x1ff446487db0832 0x38c03e82d90bfa 0xd6411980330276) (w 0x8e00280070002 0x2222019c103012d 0xd9c11482710172 0x196c4d986a10636)) (q (w 0x176a01ec8350cba 0x175c05983c703e6 0x316c01284fd00ca 0x1ac52c84910162) (w 0xf40c3818901d6 0x4cc32c87310432 0x8cc44883310066 0x20d40c183590292))))) (q (q (q (q (w 0x961698465092a 0x197430589cb12b1 0x45426a818b0f96 0x30240d580a501d6) (w 0x622019c1830266 0xcc4445803301a2 0x2222019c8351122 0x8cc3e582450c16)) (q (w 0x30240d58359022a 0x40c41a88830266 0x2b201ec1491122 0x99c191802d0c1e) (w 0xc64075829d14b2 0x1a843218693030e 0xd641198ca919c2 0x22441988033007a))) (q (q (w 0x40c012888b0292 0x20d4000818305a6 0x1c011888700aa 0x8e5b78007800a) (w 0x22fa012c14900a9 0x2e0c11482710172 0x8644d986a10636 0x6240c0865d0cb6)) (q (w 0x40c24a80770266 0x231c19881830eda 0x22f41ac8233004a 0x20ec00080050046) (w 0x1c45e8055000e 0x1dc60e8ca8804b 0xcc41ac82330eda 0x60c0818149118e)))) (q (q (q (w 0x9402a88c11076 0x40038023117a 0x116c02f4007800a 0x3012011c007000a) (w 0xe840854025802e 0x2aa429181430dca 0x374174839e805b 0x72a019c5131482)) (q (w 0x3314422403d8aba 0x15e41c872b1096 0x17e26380d50bbd 0xd7a032c25b0475) (w 0x9b411940a584b6 0x2ce13582328163 0x8ca065c25b03f5 0x96c09140d184d2))) (q (q (w 0x35611e823281a7 0x2b2017c25b005d 0xa1c1ed40ad84b6 0x3f40a4801a81c7) (w 0xc4c1f682ec8037 0x66c58780d881f3 0x3fe25780d9824a 0x4b2085c1af02b1)) (q (w 0x3442db410d9572 0x3462c8842d0786 0x45e34c899707f1 0x31fc059837d0041) (w 0x26bc03482d10066 0x189403580628043 0x2fc01e85b88067 0x6b4021403d8432))))))) (q (q (q (q (q (q (w 0xdec1e081728087 0x17a402f40638256 0x2bc23140b3898e 0x9443538581132e) (w 0x34bc28040af9952 0x2be05783290abe 0x1e6c3d287af0f3e 0x95409582d68233)) (q (w 0x17c16482cb0fda 0x52404e405f898e 0x5e43f08126813b 0x313208fc2e50237) (w 0x246c48641218002 0x49e48d8b248247 0x11e07e80fb008d 0x49c02f8531180a))) (q (q (w 0xbd401641298246 0x1ca4589842702ae 0x4a4035808d0162 0x48c093805f0a62) (w 0x1e5c40f88291026 0x3a440e402d819a 0x207c0938c05002e 0xb441783310f2e)) (q (w 0x246c06688151026 0x21c5c1402d935e 0x2c64d78796811b 0xb4074c91b004d) (w 0xb648d8037019a 0xca091c49b0ad1 0x8440e815701b6 0x205440f8b250256)))) (q (q (q (w 0x344096882f1026 0x33401687970002 0x1e5c00080d1024a 0x864d780cd005a) (w 0x20ac22e80170235 0x17c417806d0266 0x406a8729164a 0x209c4098815005a)) (q (w 0x2c401080cd0a62 0xdba010c91b019a 0x3a4010402d87ee 0xd6c0904021819a) (w 0x45c18d4033921a 0x296052802080db 0xcc55c812b0ad1 0x136c04640b188b6))) (q (q (w 0x17dc13f88ad11d2 0x8422d80d31aae 0x440588c3d16de 0x144017408d868e) (w 0xf0c1f6859504aa 0x4ec07e812b1626 0x210401980210bfa 0x53c57a8776805f)) (q (w 0xcc00584bb043a 0x4ac01940519062 0x37c37280568163 0x9fc41e806b0102) (w 0x15e0108831108a 0x104421780190e55 0xf4402b840b0162 0x84418883d0f7e))))) (q (q (q (q (w 0x15ea00cc84b1072 0x32c2c081df00ca 0x183c05683c3069a 0x43c191812b0bb2) (w 0x1f042e384310566 0x4ec02888390032 0x9fc017884b0bfa 0x211442087991076)) (q (w 0xcc052800b1062 0x11a00cc08d0042 0x216c2fe813b010a 0xb5a017c033011a) (w 0x13c2cb80f91902 0x8406983cd03ee 0xd3a023c0330016 0x2c4c12a850d1306))) (q (q (w 0xcc1d880fd0256 0x101c20887d880a3 0x2fb419485810ae6 0x13542af84630586) (w 0x17f413f88bd090a 0x4ec2be8c010e46 0x784017804700a2 0x8401980a50016)) (q (w 0x9d2017c019011a 0x15ec205821f060a 0x10428c8b1b07da 0xb44db813302a2) (w 0x22c0ed82b3081e 0x8400183cd009e 0x4aa023c0330016 0x32e439680579246)))) (q (q (q (w 0x214c11780850062 0x843cd885510ca 0x2c411740658066 0x64052808d008e) (w 0xb6c2bd4081805e 0xe0449182790e8e 0x12413140858786 0x19842bd86810b02)) (q (w 0x37c4b2821f0e0a 0x22dc042806b1932 0xf0c3da88e911ba 0x87c121404984fe) (w 0x248c13c87350af6 0x28a042c3c30702 0x87c2a5857b0b02 0x2140358a2b133e))) (q (q (w 0xcc41e1826f115a 0x2e0c35089310d46 0x2b5c3d1408584fe 0x84024827f010a) (w 0x6040358922810b 0x1e94453807f12ca 0x2e0c350865b010a 0x19413f80490662)) (q (w 0xbc05280470042 0x126040808d0032 0x1894035892310a1 0x1ebc46088f71162) (w 0x11c03280810092 0x840468019005e 0xcc0918019814a 0x11e0918032805f)))))) (q (q (q (q (q (w 0x641d885cd0249 0x152017c02f0066 0x13c421980710386 0xc1e6804f03a6) (w 0x294005802101a6 0x1a52024c0190066 0xcc00c804f8936 0x37200cc049005e)) (q (w 0xe45f68237158a 0x29c0808d910952 0x1c6c143800b1b12 0xbe14c830917fe) (w 0xe600c8033014a 0xe4024c10b0e65 0x1ac200cc0330032 0x15a42fb806308c2))) (q (q (w 0x29401980030016 0x18e12288e88073 0xe469b85f70211 0x22c00c80210022) (w 0xc05280330016 0x2adc00f852280cb 0x8e407685c5034a 0x196c34989971232)) (q (w 0x8e200fc6a10d4e 0x19fc16089b30546 0x254417e801d03ae 0x1e4195832d003e) (w 0x32643b2898500f6 0x232445e88ad126a 0x9fc11484a30fb6 0x355c69b85690bee)))) (q (q (q (w 0x8400c8033019a 0x30f40328011068e 0x172410b86b0803b 0xcc052800b0006) (w 0x7400c8531003f 0x2dc4cb802a80cb 0xa941a483410d32 0x177c26384a5053a)) (q (w 0x18643e285310042 0x2940058019003a 0x9ec0eb402b8066 0x84c512825f0582) (w 0x19ac4d882a480e3 0x214c41880c30182 0x3244d982a480f3 0x1e40c386d10cba))) (q (q (w 0x1e642981bb1062 0x1e40388c5f0d05 0x136c38c83350666 0xfc01588650b06) (w 0x17f409d86190f8a 0x47442a81bb10a6 0x215c42f885b10ba 0xcc00588310f86)) (q (w 0x6400e80650042 0x2dc1bc402b814a 0x12941a4834102b6 0x14c401083b10bbe) (w 0x4ec30c87c1108a 0xcc00588410bfa 0x152c2a786ec80f3 0x1c0a03fc27f09ee))))) (q (q (q (q (w 0x1302040c5ab18be 0x196c4d6836d0186 0x1ee03d81bd0582 0x75c4308931020e) (w 0xce4040854b0ab2 0x160c26d816f0676 0x20e413f80791096 0x210c42288411076)) (q (w 0x1e601087bf107a 0x22fc39f842702b5 0x3262040c0330042 0x109c204873500d6) (w 0xcc010815b0822 0x20601080810452 0x22b44708d0d0e79 0xd0405b85f50102))) (q (q (w 0x129415981d10692 0x2c1d885df098e 0x19403c85310066 0x9fc0528019003a) (w 0xa5a040c0210056 0xea4211841f135a 0x266c01f81430d42 0x34ac4578b830662)) (q (w 0x21645f88f1002a 0x125c07283c505b9 0x135c227866a8117 0x108c32e817b13c2) (w 0x1dbc0768ac9030e 0x152c0f7863f0116 0x1fc27b80710b0a 0x1ac46e87ef007e)))) (q (q (q (w 0x1d1c13f822912fa 0x7fc065403f9a1a 0x30417882ef12e6 0x24644a8829d01d6) (w 0x26cc32186a1063a 0xfc33f86831262 0x22dc4c2832b065a 0x2c0668d4b11ba)) (q (w 0x84114827f0066 0x14f41d488a8807f 0x3dc01f82450662 0x8413f80330016) (w 0x2324031403f8c32 0x2141148083007e 0x9fc04086950c32 0xcc005802107f6))) (q (q (w 0x74032802b00f2 0x2da01fc0a50032 0x177c25283490682 0xcc403640638016) (w 0x1adc03188f700db 0xb1c68680bb0e82 0x230405588eb1162 0x1940158079007e)) (q (w 0xcc052800b0042 0xae00e80190a62 0x744031893d02b5 0x1ed41d884c70566) (w 0x1eac3d6824504fe 0x1e9c3cd87af0f4a 0x14c400e802b0f32 0x6401980a50016)))))))) (q (q (q (q (q (w 0x103c14d401d8042 0x744175402b8566 0x2c001802b03a6 0x11c00e402b8762) (w 0x14c424d847c807f 0xac023c3b108ce 0x14c401f801e80c7 0x18c027401f8032)) (q (w 0x29400c801d007e 0x38a00cc01f0066 0x42c00c801d813e 0x7e00c803302d2) (w 0x7c00c82871801 0x640868d5a8033 0x9745c1401f88b6 0x136c2418087022e))) (q (q (w 0x17dc49a88bd115a 0xd1c00f80110662 0x7e22d802101a6 0xca44f882a901c1) (w 0x184430686b11936 0x254c02d8603130a 0x166c39e82710b66 0x12546868089085a)) (q (w 0x216c45682290256 0x17dc69b8569126a 0x29400583470072 0x7c01980190042) (w 0x13402982ce8073 0x10b41e0840b00d6 0x22f442d86b10256 0x17dc2b4884111d2)))) (q (q (q (w 0xcc052800b0006 0x1b201fc0390032 0x24d445e88ad0452 0x17dc69b884111d2) (w 0x7c01c803f0022 0xd8400c401f8042 0x1140bc81608073 0x14c42ef84a50692)) (q (w 0x2c01588050072 0xae00c8033014a 0xbd401580b10d29 0x7c00c803980d2) (w 0x14c404a811e807f 0x13637283f8808b 0x10b402d872b066e 0x1a5430c87c10256))) (q (q (w 0x20c441d884b1072 0x11400587bf107a 0xfc00f80210056 0x14e05280190066) (w 0x23c4686805b0e8d 0x18e43288b71356 0x1f1402d852f0e59 0x10b4031885510a6)) (q (w 0x14c11786190256 0x7c015803f008a 0xcc052800b0032 0x1cc51540658042) (w 0x16c113873504e2 0x22bc3e9800d0452 0x2f2006c42d0702 0x102a00ac01500b6))))) (q (q (q (q (w 0x2e74035827105be 0x10b400a8229152e 0xd4406340158662 0x18402d81df0946) (w 0x50c09b87d3001a 0x19419880150266 0x1864095842d00c6 0x1142f58053045e)) (q (w 0x294005802b007e 0x7c00c80210066 0xe400acc3d001b 0x9f4661401f8032) (w 0x16c1e287250816 0x186409581790d5e 0x8fc14e8c01042a 0x11419887a3022e))) (q (q (w 0x8a400a802b0f6a 0x294005801f0f5a 0x1e6401980190042 0x3600687a50f36) (w 0x13a00ac0330246 0xac006803301ea 0x3002006c019002a 0x4c05340158936)) (q (w 0x12a42f5805b0c06 0x1acc01785f702ae 0x254c21d82990016 0xcc00c80a517fe) (w 0xcc0068049001a 0x361ad8b248017 0xd6c00540138016 0x2c06689468033)))) (q (q (w 0x23c1b8844a803f 0x10c40f2402b87a2 0x24c0888166805f 0xac01787bc8073) (w 0x33424a80fd00a2 0xae00580330072 0x20740158ad7105d 0x20a4602827f002e)) (q (w 0x840668813103e 0x2c1ad8013003e 0x914059882e803f 0x208440f8829104e) (w 0x8406688151026 0x7c29880130066 0x9c00b06b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,14698537099),(2,67707889606679153330094111),(3,67707446794747742486003743),(4,1855551772463685664),(5,13893058718),(6,1302643),(7,41875570509838856439711522592616702066),(8,942144),(9,1080987069764288544),(10,136904298446878),(11,986406528108871734),(12,13893058743),(13,9335174026811294728306),(14,15033679905),(16,13893058606),(17,67707446794710359090659359),(18,120408737988662),(19,12214255649),(20,626472622171603131809794744434),(22,1121513417150193778),(23,1121514516863148146),(24,1292601819042373664),(25,2031802),(26,16711950518),(27,1843382),(29,1008924524702572689),(30,9187564045424397779089),(32,138550948626493),(33,9335174030111171944562),(35,76473745650166571187519602),(37,15089589791725851959306),(38,1945623765011095584),(42,14362820711),(43,9187537012831181480078),(44,86441406191734919298015257),(46,37782510941170765541081120),(47,9335174021861546049650),(51,2031649),(52,1085496716705767610),(55,1139466787260399632),(58,4868288392391437480103747749535775),(59,616560336185667472946189189151),(61,8377637925548612413358645560205327),(63,747749939867752461023859564586),(72,1032510002922002713037804888090),(75,616560336185667475145749577842),(76,9335174026261740306546),(78,9335174030109829611634),(79,123155906224161),(80,10670751777),(84,34155954793723862473629710),(87,5132066158321991996705743103713312),(90,708167596528753335715554918431),(92,9187564045424599367856),(95,1085497266796888209),(98,52174511276858908223245567086349860904),(102,1523767),(103,264949393471234821048244518918),(107,344406966280479384271084992423451675410546),(108,1121520012877824033),(111,1072086299564922611997035716622),(113,704545),(115,454658618870122673584619625896046252908575),(125,1810641),(126,9335174026811630346354),(127,136904298446881),(129,968387181864444018),(130,8782530966035846037480816169443342),(137,9335174030110165229682),(139,1418702608608747552),(140,42041886280968200050169602117076254750),(141,623997044324487275466978918607),(144,16644522142),(145,16711950451),(146,16711950540),(149,16711868620),(157,14362820694),(162,309519165923766780676683456544),(163,1022662088029581465168818470943),(164,1139547609620996210),(174,139103053611165),(176,8634071641874446803142),(181,10588940040805330313248),(184,1058456975187476648),(187,9335169517713907490961),(188,132505379938511),(189,1837523629186318408),(190,1121516168144322706),(201,1085496716772851885),(202,542281209981927381692559122446),(205,86871620321313),(206,309514329630138465305336471566),(213,986406526230118514),(216,32156604310669429878189600942421055399524454105113),(221,981886977643372571),(224,123709756219537),(227,11142914320168420458531),(230,968374535333167168),(235,14905419600110310195234),(236,92918531571846),(237,9298240006262598221958),(238,99515601338502),(251,9335110967620418527346),(256,1080966175620202557),(259,1621361843598065703),(264,1085496716705276043),(274,1531950),(275,9187564032779745624237),(278,3925101312742167678799194081404364583195639833),(279,9298140915526728638496),(280,123323420671525002857275424),(290,2535581007247792759326507889188896),(291,10604478497),(299,12483551265),(304,1085485721588998279),(307,1017933926738837618),(323,1761313),(332,123155906756641),(333,1139547609016713330),(335,1139547609352339570),(339,11289920815357093109778),(342,1121520564580032626),(346,1017931725836279922),(351,136904298438801),(360,1085496717511106767),(361,120410953375858),(370,1121520566727778418),(379,10551893420373096783894),(389,1121528813467205789),(400,29319808766378283138105373),(402,7896044219950267760687),(411,1072086299564918101250582765585),(414,8296297847301297351307029624668192),(415,842271545871089778),(430,12214599734),(438,1002817873374779577945752330262),(442,16107659376),(464,8043600154838469697559),(472,139104933027954),(494,1630361895557537869),(508,1585335794821455904),(523,7784962898852928110624),(536,118211661160562),(537,1121520017106231398),(565,1139534964968824946),(569,1121520566459342962),(576,10551803340134145040398),(585,986399381619105906),(620,1099002568590942322),(664,1917155),(667,2398324453952106733582),(685,13282196222757367775272),(687,1139547609687883890),(692,1753203),(700,2031731),(702,16107880560),(716,23879015370789649801011222),(726,5829819701717679595542),(733,264946674421302465400494309390),(747,990912328974811250),(751,1139547610090717298),(752,1032495794575179479080858001434),(769,1121528812594897041),(772,4295409710),(781,9334903784441547784225),(787,1139527816330846322),(791,986406525491798130),(803,1860030631871299598),(812,19647258389713345988214801),(813,3383583),(820,708166386865487349836331925536),(830,19647110820272602746191886),(832,3481903),(838,131951059410991),(839,3383607),(841,3383611),(842,9298140915528608497696),(843,391234996908447230999887470623),(855,711649014735487006),(856,80273610948710),(863,3481935),(884,8855364996965891448886),(892,26296350451642499535708185),(901,11585118278274758623261),(913,14631485530),(921,1121520012877856801),(941,554652149332885408491537424398),(959,14362574876),(960,8855364983772758269967),(976,1080977166776803392),(1022,29319661219454985995280398),(1072,226505905635360),(1097,16913186940),(1105,16644751542),(1157,2031830),(1158,2031798),(1165,1499182),(1171,3547457),(1176,3383599),(1192,11806425149669892284448),(1193,1121528812259319953),(1224,19647258394216945615552526),(1227,3514721),(1229,309514329630138468605683433504),(1236,3579082717203525926944),(1238,3383643),(1239,1302574),(1241,3416379),(1253,3416445),(1262,3383631),(1274,19647110820264355939139598),(1282,1116992773347090489),(1284,3481969),(1287,3383659),(1288,94905289007684416478355482),(1317,3416427),(1326,13577366650333239574576),(1347,6715263390866586460175),(1349,1058466873409683661),(1361,13356005721448725102666),(1378,1058460275534569670),(1387,37782510941170765541015584),(1395,13577312604388730609711),(1397,968389382498762887),(1407,96718234826095207838384153),(1426,1491059),(1427,1139544860908806301),(1434,118211594018951),(1468,9298140884736309698590),(1473,11806479192865622065184),(1474,12214992912),(1486,37781330205425513064038426),(1492,819754099772031030),(1504,927828394320977935),(1519,76473561110659443088392348),(1522,15704965226),(1523,96718677547955175890878481),(1530,1491008),(1531,13825917006),(1532,15033876576),(1535,123155906691105),(1536,14362591262),(1538,1753270),(1541,8855274911783164182555),(1544,12215107614),(1545,16912924796),(1547,13825138766),(1549,927828388952268815),(1552,41874373622328765723465496250787741743),(1566,10604142622),(1577,1585329197751590944),(1581,837756402579759239),(1589,2398328957001978265617),(1594,124806650757288),(1609,8633913996085943459883),(1613,98967590600806),(1619,12322780866295170981919),(1623,23878056036510077672480790),(1635,1058466322915647623),(1639,14362820672),(1641,1085496717511073962),(1643,7708172341677700124820318760296474),(1649,12215091228),(1676,23878388113937700028153887),(1677,14631223386),(1681,166029410197518),(1697,12215058456),(1735,36574175444396339576037408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2548303 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xcc60280690255 0x2c94298805e803f 0x45c062402b8066 0x17456b820904e6) (w 0x20845928017103a 0xac602882f0662 0x204c40f801f1926 0x4c01080cd102a)) (q (w 0xd6c01b40138032 0x2c05080130016 0x8c3cb400b819a 0x4e00580cd102a) (w 0x4c00580071879 0x9400240118022 0x2c06688150f2e 0x66008891b0027))) (q (q (w 0x65200fc00b0035 0x674429802185a6 0x1ff409d801f10ca 0x21543d08c1b0002) (w 0x20c442f879b109e 0x7e008800b0032 0x2e0c353899718a5 0x48408c87b50057)) (q (w 0x1e7c3d787a504fe 0x4c00f80070f32 0x7e00580190022 0x213c0dd85bb10a5) (w 0x8409d40398016 0x1e8460d87fd0072 0x217c427885510ba 0x4c005801f000e)))) (q (q (q (w 0x1eca009c0190022 0x9146c787b50232 0x1ebc3d287ad0832 0x1e643d3879b0f3e) (w 0x7c00880190026 0x4e4d780118016 0x4200cc00d0021 0x2bc417401f86b6)) (q (w 0x9fc40e890d1336 0x204c40c86e9002e 0xd6c00580cd102a 0x8600980190022) (w 0x8466740399216 0x1160058c16807f 0x17f4449802b1081 0xfc13f8045015e))) (q (q (w 0x64010813b0072 0xd6c41440138026 0x4600880cd0026 0x334008801f103d) (w 0x1e5c01a80008023 0x26bc48d8011019a 0x20942fb80248003 0xdc0084013819a)) (q (w 0x4409185788033 0x17f424d813a803f 0x484015c85b0043 0x1cac20e8074806b) (w 0x21143cc88351082 0x1a5a01cc0010016 0x12bc09d83290bfa 0xafc27a81490abe))))) (q (q (q (q (w 0x121c323403f8242 0xcc45c185ad0d42 0xfc47440458bfa 0x1cf420e80451802) (w 0x4ec2be85fd110e 0x1a345e080390936 0x7c01a8121057e 0xe6008800b0002)) (q (w 0x4409080211081 0xcbc0b586688043 0x126c09d877f0bfa 0x24432e40458242) (w 0x1e242be8c0b0902 0x4400587810402 0x8401c801f0002 0x1140e08324803f))) (q (q (w 0xd4090801f0936 0x8401c80110002 0x7e0088121002a 0x2c41880b50f35) (w 0x4840158010806b 0xe609180108057 0x221c079807d1321 0x17f413f806f065e)) (q (w 0x4ec2be822f0efe 0x2c04d849b057e 0x8400080110a36 0x11600f81210056) (w 0x1cf431483290cb1 0x17f40a183b10a12 0x48409d8723045e 0x48424d80108093)))) (q (q (q (w 0x13c0248324809f 0x4401c8021008a 0xac090801f0002 0xd6c0088121002a) (w 0x157c02040018032 0x19c00040118652 0x6600e8000802b 0x5400c82bf0e65)) (q (w 0x12bc0cd40198002 0x64000801517fe 0x1822000c00104ae 0x8c0124015819a) (w 0x2c0668007000a 0x4ea003c015000b 0x1442d85fd0946 0x48200ac121095e))) (q (q (w 0x1e00380198936 0x1e003891b1809 0xb4c0aa81cd01cd 0x2844007885c803b) (w 0x1afc00e877902c6 0x62432e86611366 0x213c41880770266 0x33440a81031836)) (q (w 0x216c2fb809d10ca 0x2c00380050002 0xc4429401d8242 0x274432801d006a) (w 0x216c42a80010bee 0x4840058007000a 0x16002885b00aa 0x762b480198032)))))) (q (q (q (q (q (w 0xfc39e8be71125 0x210400e8121057e 0x1d9402c865b0d42 0x142fe885b110e) (w 0x4ec00a80070016 0x334c092401f8032 0x1be410f822911c2 0x10cc00f877f0022)) (q (w 0x210400e80010242 0x1c00285fd0eca 0x1e00a80190276 0x1c34a80430131) (w 0x40028019003a 0x246c3cb40058242 0x1d2a003c005019a 0x13f462d40118946))) (q (q (w 0x45409581ab1516 0x404e800f0d5e 0x3343cb81030242 0x6c2007c2d30016) (w 0x265c350827304ee 0x4cc34c8693173a 0x8a414e8097062e 0x3c29887ad04ce)) (q (w 0x443cf87a70f22 0x3343cb8103000e 0x17dc04e87b50662 0x400587ab0f4a) (w 0x143cd87990242 0xcc413989a8801f 0x9c42c080be802b 0x2f9c5c1861d0e4a)))) (q (q (q (w 0x1b9436e89271396 0x17417e8015045a 0x2de419887a70f22 0x12543da800f0f46) (w 0x1e643d285f7013a 0x1eac005879f0f36 0x48400280070022 0x3004090849b0002)) (q (w 0xc2c04f4005800a 0x140c880e3048e 0x34002c0010242 0x364d78004800f) (w 0x404e803b1841 0x20540198007000a 0x207c00588191026 0x340668013103a))) (q (q (w 0x104405c400d980a 0x1b745c1852104e2 0x1c2c14e85e10d46 0x301404e882f022e) (w 0x1c01980010016 0x13740138815065e 0x4c40e8139103e 0x33400687751026)) (q (w 0xc8464989ae8003 0x207400088270772 0x207c00687750026 0x20644098815000a) (w 0xd6c01b80cd0016 0x161888001800a 0x2003c2250001 0x14153400b867e))))) (q (q (q (q (w 0x361a98000800b 0x2007c3570001 0x124c0004011863e 0x5615680008027) (w 0x200cc61b0001 0x2c9c000401d856a 0x61ba8000803f 0x860e481c70f85)) (q (w 0xcf2011c00d1649 0x8c41398277045a 0x9e35086db004b 0xee465389dd0011) (w 0x14ec57388d08013 0x6c602402b8a72 0x6e486800d0046 0x66c00c862702ed))) (q (q (w 0x6a00cc023048e 0xbcc40c401b801a 0x51c11840318eb2 0x2fdc6098bf90067) (w 0x1a9c4cb86a104fe 0x840158c1112a2 0x1a8435289311412 0x1c00d8bf512a2)) (q (w 0x2a2010c0010532 0x34645fc88250dd2 0x1c000827f00fa 0xbcc3cb402b8062) (w 0x2fd401580358e96 0x20ba010c2990042 0x208440f8751004a 0x350c4648026804b)))) (q (q (q (w 0x942ff8c1317f2 0x1a0435086db1a46 0x27d417b86610cb6 0xf4394402580fa) (w 0xae003827104fa 0x37c35086e50065 0x1eec410802b06d2 0x2fe46a1849501e2)) (q (w 0x1f4012890d1826 0xce6088bf7000e 0xac68d80df0099 0x350c1798821002e) (w 0x1c03e8c1317f2 0x125401a8a050046 0x840198a050062 0x301400d8bf50532))) (q (q (w 0x1d6a00dc00d006e 0x274000827f015e 0x2fdc003807d0046 0x865fa8299121a) (w 0x9617980f10049 0x196c2a88027195d 0x1242013c2f70b32 0x3ac0048389082e)) (q (w 0x346c26d83b9004e 0x1eec4108017104a 0x304c5fc8d43004a 0x2fdc011800717ca) (w 0x2fd414c801b0042 0x3401b8c11180a 0x2b140be4009801e 0x7dc21880fb0916))))))) (q (q (q (q (q (w 0xa7a00bc02301fa 0x8c00b829b0022 0x44006890c8023 0x460068c050012) (w 0x338a00bc00d17e9 0x6e26a84dd003e 0xca42af815d17bd 0x2fe468d801b1352)) (q (w 0x11c24f801704fe 0x1c00683b109b2 0x44298846b0002 0x6e006890d0046) (w 0x177c0a4848b02c1 0x8c23581790226 0x35c59a800a803f 0xa400182d304ce))) (q (q (w 0x11ac00e8179003e 0x24011801b0a62 0x460068c050022 0x4414c80ff0031) (w 0x30141698aea8023 0x341e6801303b6 0x2400180230022 0x102407d85d68033)) (q (w 0x4ac1cd862f0782 0xc01182670016 0x642988c050037 0x5c200cc009001a) (w 0x4c66381dd03b2 0xc1e682d10326 0x6c08d40038046 0x64001853105ca)))) (q (q (q (w 0xe00880090046 0x31ac03580570e79 0x1c2ff82f30a6e 0x132009c00d1a86) (w 0x2a1a00cc27f020a 0x34003806b00ae 0x6c00c835c8037 0x346c00987bb1042)) (q (w 0x1c13f800d1826 0xfe424d881e803f 0x6c08280218dca 0x350c07887bb1042) (w 0x3400f83a11826 0x9fc00480030022 0x304400380170002 0x754002401f801a))) (q (q (w 0xe8c103855b05ce 0x2b9c09e868b0dd6 0x28240c3836d14ba 0x1a84352865b0d1e) (w 0x17fc1798aff0fb6 0x1c13f802301e2 0x12f40a240058b06 0x15640eb8aa30672)) (q (w 0x1fc57382230a8e 0x283c504818706da 0x1a84352865b1262 0x1ec43040258b06) (w 0x207c0eb84db0032 0xdc17e82f90676 0x9fc012836906ce 0x6641087bb000e))))) (q (q (q (q (w 0xce421484e519ad 0x1b140bd8073030a 0x12c1ee867d019e 0x155c2a3854b0ab2) (w 0x1fc52e8ae70456 0x26b450789cb1412 0x1a8435186a51262 0x3bc2c1827f06d2)) (q (w 0x151c573402581da 0x24c452586fb0ada 0xbe4067807f0cfe 0x3bc076802505fa) (w 0x1eec41088250032 0x350c68d8583000a 0xfec0068be51826 0x7c60880070012))) (q (q (w 0x3400b8c050002 0x600186050022 0x2ea2002c6031935 0x8c00a84730c06) (w 0xb41138c748033 0x2c138801d005e 0x17fc10880130d62 0x2e1421d895304c2)) (q (w 0x350c07882f318d6 0x2e011800d000e 0x14c400a84730009 0x31ac5c289530016) (w 0x1c2ff80f105e6 0x16011800d1a86 0x2e01b83f9103d 0x6c01580df0041)))) (q (q (w 0x346c6098495000e 0x4400180051042 0x240068001002e 0x344a980188027) (w 0xcdc372800a802b 0x4c2988015170a 0x346c00287bb1042 0xc00880071826)) (q (w 0x2400680170002 0x34602800d1822 0x228a000c00d121a 0x4143829901b2) (w 0x3014251800f001a 0x6890d001a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h95 h96 h97 h108 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2548303 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4025,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z971 18),(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z330,Z4105,Z330,Z330⟩,Z1192,(R u98 Z2161 98),Z3540⟩,⟨Z541,Z1413,Z2367,Z3830⟩,⟨Z723,(R u98 Z1739 98),Z2753,Z3951⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,Z2026,Z3222⟩,⟨⟨Z383,Z4121,Z383,Z383⟩,Z1247,(R u108 Z2258 108),Z3614⟩,⟨(R Z590 u44 44),Z1478,(R (R Z2459 u47 47) u64 64),Z3895⟩,⟨Z785,(R u34 Z1803 34),Z2802,Z3970⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4059 u115 115),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),Z2053,Z3335⟩,⟨⟨(R u1 Z420 1),Z4137,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1297 18),(R (R Z2299 u47 47) u61 61),Z3686⟩,⟨Z633,Z1532,(R u98 (R u82 Z2583 82) 98),Z3914⟩,⟨Z821,Z1880,Z2922,Z3986⟩⟩,⟨⟨⟨Z282,(R Z4076 u96 96),Z282,Z282⟩,(R (R Z1153 u31 31) u55 55),Z2103,Z3464⟩,⟨⟨Z491,(R Z4153 u115 115),Z491,Z491⟩,(R u59 Z1356 59),Z2337,Z3762⟩,⟨Z664,Z1617,Z2693,Z3932⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),Z2995,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4029,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),(R Z2006 u111 111),(R u59 Z3075 59)⟩,⟨⟨Z334,Z4109,Z334,Z334⟩,Z1200,(R (R Z2192 u44 44) u47 47),Z3555⟩,⟨Z546,Z1430,Z2371,Z3854⟩,⟨(R (R Z748 u31 31) u47 47),Z1746,Z2768,Z3957⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,Z2033,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z395,Z4125,Z395,Z395⟩,Z1264,(R u108 Z2265 108),Z3619⟩,⟨(R u108 Z601 108),Z1500,(R u108 Z2479 108),Z3901⟩,⟨Z790,(R u108 (R u98 Z1827 98) 108),(R (R Z2880 u55 55) u64 64),Z3974⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4063,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),Z2057,Z3351⟩,⟨⟨(R u1 Z426 1),(R Z4141 u115 115),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1316 82),Z2311,Z3706⟩,⟨Z645,Z1536,(R u59 Z2602 59),Z3918⟩,⟨(R u18 (R u1 Z836 1) 18),Z1887,Z2947,Z3993⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4081,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1158,(R Z2114 u97 97),Z3489⟩,⟨⟨(R Z511 u66 66),(R Z4157 u115 115),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u95 Z1368 95),Z2343,Z3794⟩,⟨Z670,(R (R Z1631 u31 31) u64 64),Z2710,Z3936⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),Z3004,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4033,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),Z2011,(R u108 Z3117 108)⟩,⟨⟨Z342,Z4113,Z342,Z342⟩,Z1224,(R (R Z2222 u111 111) u123 123),Z3582⟩,⟨Z556,Z1447,Z2377,Z3868⟩,⟨Z777,Z1764,Z2782,Z3961⟩⟩,⟨⟨⟨Z139,(R Z4050 u96 96),Z139,Z139⟩,Z1048,Z2042,Z3317⟩,⟨⟨Z401,Z4129,Z401,Z401⟩,Z1274,(R u108 Z2269 108),Z3635⟩,⟨Z612,Z1504,(R (R Z2537 u97 97) u115 115),Z3906⟩,⟨Z794,(R u108 (R u98 Z1839 98) 108),Z2897,Z3978⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4068 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z2077,Z3434⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3735⟩,⟨Z651,(R Z1548 u96 96),(R u59 Z2614 59),Z3923⟩,⟨(R u82 (R u65 Z864 65) 82),Z1894,(R (R Z2960 u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨Z307,(R Z4091 u115 115),Z307,Z307⟩,Z1182,(R u34 Z2134 34),Z3496⟩,⟨⟨Z518,Z4161,Z518,Z518⟩,Z1394,Z2357,Z3806⟩,⟨Z703,(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3940⟩,⟨Z934,(R u98 Z1944 98),(R u63 (R u59 Z3023 59) 63),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4038,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1010 82),Z2019,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z347,Z4117,Z347,Z347⟩,(R Z1232 u96 96),(R u108 Z2254 108),Z3595⟩,⟨Z564,(R (R Z1470 u31 31) u61 61),Z2381,Z3877⟩,⟨Z781,Z1781,Z2789,Z3965⟩⟩,⟨⟨⟨Z185,Z4055,Z185,Z185⟩,Z1069,Z2046,Z3323⟩,⟨⟨Z405,Z4133,Z405,Z405⟩,Z1286,(R u108 Z2275 108),Z3661⟩,⟨Z628,Z1513,(R u34 (R u18 Z2557 18) 34),Z3910⟩,⟨Z805,Z1866,(R (R Z2910 u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4072 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),Z2094,Z3451⟩,⟨⟨Z471,Z4149,Z471,Z471⟩,Z1341,Z2331,Z3756⟩,⟨Z657,(R u127 (R u95 Z1597 95) 127),Z2654,Z3928⟩,⟨(R u82 Z901 82),(R Z1903 u97 97),Z2965,Z4003⟩⟩,⟨⟨⟨Z314,Z4099,Z314,Z314⟩,Z1188,(R u108 (R u98 Z2154 98) 108),Z3517⟩,⟨⟨Z530,Z4165,Z530,Z530⟩,Z1406,Z2362,Z3823⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),(R Z3946 u96 96)⟩,⟨Z951,Z1955,(R u63 (R u59 Z3030 59) 63),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4026,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z972 18),(R (R Z1984 u47 47) u55 55),(R u59 Z3042 59)⟩,⟨⟨Z331,Z4106,Z331,Z331⟩,Z1196,Z2170,Z3542⟩,⟨Z543,Z1418,Z2368,Z3831⟩,⟨Z724,(R u98 Z1740 98),Z2755,Z3952⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4043,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1027,Z2028,Z3223⟩,⟨⟨Z385,Z4122,Z385,Z385⟩,Z1254,(R u108 Z2259 108),Z3615⟩,⟨(R Z591 u44 44),Z1479,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3896⟩,⟨Z786,(R u34 Z1811 34),Z2804,Z3971⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4060,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),Z2054,Z3337⟩,⟨⟨(R u1 Z421 1),Z4138,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1299 18),(R (R Z2300 u47 47) u61 61),Z3688⟩,⟨Z634,Z1533,(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨(R Z826 u96 96),Z1881,(R u59 Z2926 59),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z287,(R Z4077 u96 96),Z287,Z287⟩,(R (R Z1154 u31 31) u55 55),Z2106,Z3465⟩,⟨⟨Z497,(R Z4154 u115 115),Z497,Z497⟩,(R u59 Z1357 59),Z2339,Z3763⟩,⟨Z665,(R (R Z1628 u31 31) u64 64),(R Z2696 u115 115),Z3933⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),Z2997,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z982 18),(R (R Z2008 u111 111) u119 119),(R u59 Z3080 59)⟩,⟨⟨Z335,Z4110,Z335,Z335⟩,Z1202,(R u108 Z2198 108),Z3560⟩,⟨Z548,Z1440,Z2374,Z3855⟩,⟨(R (R Z749 u31 31) u47 47),Z1751,Z2778,Z3958⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4047,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,Z2039,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z398,Z4126,Z398,Z398⟩,Z1265,(R u108 Z2266 108),Z3620⟩,⟨(R u108 Z606 108),Z1501,(R (R Z2485 u111 111) u128 128),Z3902⟩,⟨Z791,(R u98 Z1828 98),(R (R Z2881 u55 55) u64 64),(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4064,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1094 18),Z2063,Z3399⟩,⟨⟨(R u65 Z443 65),(R Z4142 u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3719⟩,⟨Z646,Z1545,(R u59 Z2603 59),Z3919⟩,⟨(R u18 (R u1 Z838 1) 18),Z1888,Z2948,Z3994⟩⟩,⟨⟨⟨Z300,Z4083,Z300,Z300⟩,(R u95 Z1163 95),(R Z2115 u97 97),Z3491⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,(R u95 Z1372 95),Z2344,Z3799⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3937⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1938 98),Z3010,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),Z2013,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z344,Z4114,Z344,Z344⟩,Z1227,(R u108 Z2250 108),Z3589⟩,⟨Z557,Z1453,Z2378,Z3873⟩,⟨Z778,Z1765,Z2783,Z3962⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4051,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1059,Z2043,Z3318⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,Z1277,(R u108 Z2270 108),Z3639⟩,⟨Z618,Z1507,(R (R Z2538 u97 97) u115 115),Z3907⟩,⟨Z795,(R u108 (R u98 Z1840 98) 108),(R (R Z2906 u119 119) u128 128),Z3979⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4069 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),Z2088,Z3439⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1331 82),(R (R Z2328 u111 111) u125 125),Z3738⟩,⟨Z652,(R u127 (R u95 Z1592 95) 127),Z2647,Z3924⟩,⟨(R u82 (R u65 Z866 65) 82),Z1898,(R (R Z2961 u123 123) u125 125),Z3998⟩⟩,⟨⟨⟨Z308,Z4093,Z308,Z308⟩,Z1184,(R u108 (R u98 Z2145 98) 108),Z3498⟩,⟨⟨Z519,Z4162,Z519,Z519⟩,Z1400,Z2358,Z3808⟩,⟨Z705,(R u34 Z1714 34),Z2732,Z3943⟩,⟨Z935,(R u98 Z1948 98),(R u63 (R u59 Z3024 59) 63),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4039,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),Z2020,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z353,(R Z4118 u115 115),Z353,Z353⟩,(R Z1233 u96 96),(R u108 Z2255 108),Z3596⟩,⟨Z565,(R (R Z1471 u31 31) u61 61),Z2435,Z3878⟩,⟨Z782,Z1790,Z2793,(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4056,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1070,Z2047,Z3325⟩,⟨⟨Z406,Z4134,Z406,Z406⟩,Z1288,Z2276,Z3670⟩,⟨Z630,Z1515,(R u34 (R u18 Z2560 18) 34),Z3911⟩,⟨Z814,Z1874,(R Z2911 u128 128),Z3983⟩⟩,⟨⟨⟨Z244,(R (R Z4073 u96 96) u115 115),Z244,Z244⟩,Z1129,Z2096,Z3460⟩,⟨⟨Z472,Z4150,Z472,Z472⟩,(R u59 Z1345 59),Z2332,Z3758⟩,⟨Z659,(R u127 (R u95 Z1598 95) 127),Z2671,Z3929⟩,⟨(R u82 Z902 82),Z1905,Z2989,(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z317,Z4101,Z317,Z317⟩,Z1189,(R u108 (R u98 Z2157 98) 108),Z3521⟩,⟨⟨Z531,Z4166,Z531,Z531⟩,Z1407,Z2363,Z3826⟩,⟨Z720,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3947⟩,⟨(R Z966 u115 115),Z1958,(R u63 (R u59 Z3031 59) 63),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4027,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z973 18),Z1997,Z3071⟩,⟨⟨Z332,Z4107,Z332,Z332⟩,Z1197,(R u59 Z2186 59),Z3543⟩,⟨Z544,Z1424,Z2369,Z3832⟩,⟨Z735,(R u98 Z1742 98),Z2756,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4044 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1032,Z2029,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z386,Z4123,Z386,Z386⟩,Z1259,(R u108 Z2261 108),Z3617⟩,⟨Z593,(R u95 Z1484 95),(R (R Z2461 u44 44) u64 64),Z3897⟩,⟨Z787,(R Z1824 u44 44),Z2805,Z3972⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4061,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),Z2055,Z3339⟩,⟨⟨(R u1 Z423 1),Z4139,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),(R (R Z2302 u47 47) u61 61),Z3696⟩,⟨Z639,Z1534,(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨(R Z828 u96 96),Z1882,(R u59 Z2928 59),(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z288,(R Z4078 u96 96),Z288,Z288⟩,(R (R Z1155 u31 31) u55 55),Z2109,Z3467⟩,⟨⟨Z498,(R Z4155 u115 115),Z498,Z498⟩,(R u59 Z1361 59),Z2341,Z3764⟩,⟨Z667,(R (R Z1629 u31 31) u64 64),(R Z2697 u115 115),(R Z3934 u115 115)⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z2998,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z984 18),(R (R Z2009 u111 111) u119 119),(R u108 Z3111 108)⟩,⟨⟨Z336,Z4111,Z336,Z336⟩,Z1212,(R u108 Z2200 108),Z3561⟩,⟨Z551,(R Z1441 u96 96),Z2375,Z3861⟩,⟨(R (R Z750 u31 31) u47 47),Z1752,Z2779,Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,Z2040,(R Z3228 u125 125)⟩,⟨⟨Z399,(R Z4127 u115 115),Z399,Z399⟩,Z1268,(R u108 Z2267 108),Z3632⟩,⟨(R u108 Z607 108),Z1502,Z2488,(R Z3903 u96 96)⟩,⟨Z792,(R u108 (R u98 Z1836 98) 108),(R (R Z2883 u55 55) u64 64),Z3976⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4065 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1103 82),Z2064,Z3424⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),(R Z2324 u111 111),Z3724⟩,⟨Z648,Z1546,(R u59 Z2608 59),Z3920⟩,⟨(R u82 (R u65 Z859 65) 82),Z1892,Z2958,Z3995⟩⟩,⟨⟨⟨Z302,Z4085,Z302,Z302⟩,(R u95 Z1169 95),Z2117,Z3493⟩,⟨⟨Z513,Z4159,Z513,Z513⟩,(R u95 Z1379 95),Z2345,Z3801⟩,⟨Z694,(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3938⟩,⟨Z917,(R u98 Z1942 98),Z3017,Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4035 u96 96),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1008 82),Z2016,Z3177⟩,⟨⟨Z345,Z4115,Z345,Z345⟩,(R Z1229 u96 96),(R u108 Z2252 108),Z3591⟩,⟨Z558,Z1455,Z2379,Z3874⟩,⟨Z779,Z1777,Z2787,Z3963⟩⟩,⟨⟨⟨Z172,Z4053,Z172,Z172⟩,Z1064,Z2044,Z3319⟩,⟨⟨Z403,Z4131,Z403,Z403⟩,Z1280,(R u108 Z2271 108),Z3641⟩,⟨Z621,Z1509,Z2541,Z3908⟩,⟨Z796,(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128),Z3980⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4070 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),Z2091,Z3445⟩,⟨⟨(R u65 Z452 65),Z4147,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1332 82),Z2329,Z3739⟩,⟨Z653,(R u127 (R u95 Z1594 95) 127),Z2652,(R Z3925 u96 96)⟩,⟨(R u18 Z891 18),(R Z1900 u97 97),(R Z2962 u123 123),Z3999⟩⟩,⟨⟨⟨Z309,Z4095,Z309,Z309⟩,Z1185,(R u98 Z2148 98),Z3500⟩,⟨⟨Z522,Z4163,Z522,Z522⟩,Z1401,Z2359,Z3809⟩,⟨Z711,(R u34 Z1715 34),Z2736,Z3944⟩,⟨Z936,(R u98 Z1949 98),(R u63 (R u59 Z3025 59) 63),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4040,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),Z2021,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z378,Z4119,Z378,Z378⟩,Z1235,(R u108 Z2256 108),Z3602⟩,⟨Z579,(R (R Z1473 u31 31) u61 61),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3879⟩,⟨Z783,(R (R Z1795 u97 97) u115 115),Z2794,Z3967⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4057,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1074,Z2051,Z3327⟩,⟨⟨(R u1 Z411 1),(R Z4135 u115 115),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1290 18),Z2285,Z3680⟩,⟨Z631,Z1516,(R u34 (R u18 Z2561 18) 34),(R Z3912 u115 115)⟩,⟨Z816,Z1875,Z2912,Z3984⟩⟩,⟨⟨⟨Z275,(R Z4074 u96 96),Z275,Z275⟩,Z1132,Z2100,Z3462⟩,⟨⟨Z486,Z4151,Z486,Z486⟩,(R u59 Z1350 59),Z2333,Z3759⟩,⟨Z660,(R u127 (R u95 Z1599 95) 127),Z2690,Z3930⟩,⟨(R u82 Z903 82),(R u34 Z1906 34),Z2992,(R Z4006 u115 115)⟩⟩,⟨⟨⟨Z320,Z4103,Z320,Z320⟩,Z1190,(R u108 (R u98 Z2158 98) 108),Z3536⟩,⟨⟨Z536,Z4167,Z536,Z536⟩,Z1411,Z2364,Z3827⟩,⟨Z721,(R u98 Z1736 98),(R Z2751 u125 125),Z3949⟩,⟨(R Z967 u115 115),(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3035 59) 63),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4028 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),(R (R Z2005 u111 111) u119 119),(R u59 Z3073 59)⟩,⟨⟨Z333,(R Z4108 u115 115),Z333,Z333⟩,Z1199,(R u59 Z2190 59),Z3553⟩,⟨Z545,Z1429,Z2370,Z3849⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2762,Z3956⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4045,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1037,Z2031,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z391,Z4124,Z391,Z391⟩,Z1260,(R u108 Z2262 108),Z3618⟩,⟨(R u108 Z595 108),(R u95 Z1487 95),(R u108 Z2472 108),Z3900⟩,⟨Z789,(R u98 Z1826 98),Z2859,Z3973⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4062,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),Z2056,Z3341⟩,⟨⟨(R u1 Z424 1),Z4140,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1305 18),Z2307,Z3703⟩,⟨Z643,Z1535,(R u59 Z2596 59),Z3917⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,Z2946,Z3991⟩⟩,⟨⟨⟨Z289,Z4079,Z289,Z289⟩,(R u95 Z1157 95),(R Z2112 u97 97),Z3488⟩,⟨⟨(R Z509 u66 66),(R Z4156 u115 115),(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1362 u31 31),Z2342,Z3793⟩,⟨Z668,(R (R Z1630 u31 31) u64 64),Z2700,Z3935⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z3003,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),(R (R Z2010 u111 111) u119 119),(R u108 Z3113 108)⟩,⟨⟨Z341,Z4112,Z341,Z341⟩,Z1218,(R u108 Z2205 108),Z3572⟩,⟨Z554,(R Z1442 u96 96),Z2376,Z3866⟩,⟨(R Z772 u111 111),Z1763,Z2781,Z3960⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1046,Z2041,(R Z3229 u128 128)⟩,⟨⟨Z400,Z4128,Z400,Z400⟩,Z1271,(R u108 Z2268 108),Z3633⟩,⟨(R u108 Z611 108),Z1503,Z2499,Z3904⟩,⟨Z793,(R u98 Z1837 98),(R (R Z2884 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4067 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),Z2071,Z3427⟩,⟨⟨(R u65 Z447 65),Z4144,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3733⟩,⟨Z650,(R Z1547 u96 96),(R u59 Z2609 59),Z3922⟩,⟨(R u82 (R u65 Z862 65) 82),Z1893,(R (R Z2959 u123 123) u125 125),Z3996⟩⟩,⟨⟨⟨Z305,Z4088,Z305,Z305⟩,(R Z1178 u119 119),(R u34 Z2125 34),Z3495⟩,⟨⟨Z517,Z4160,Z517,Z517⟩,(R Z1391 u123 123),Z2356,Z3803⟩,⟨Z702,(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3939⟩,⟨Z924,(R u98 Z1943 98),(R u63 (R u59 Z3019 59) 63),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4036,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),Z2017,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z346,Z4116,Z346,Z346⟩,(R Z1230 u96 96),(R u108 Z2253 108),Z3594⟩,⟨Z560,(R (R Z1469 u31 31) u61 61),Z2380,Z3875⟩,⟨Z780,Z1779,Z2788,Z3964⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,Z1065,Z2045,Z3321⟩,⟨⟨Z404,Z4132,Z404,Z404⟩,Z1282,(R u108 Z2273 108),Z3652⟩,⟨Z622,Z1510,(R u34 (R u18 Z2551 18) 34),Z3909⟩,⟨Z797,Z1852,(R (R Z2909 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4071 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1119 82),Z2093,Z3446⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,Z1337,Z2330,Z3741⟩,⟨Z654,(R u127 (R u95 Z1595 95) 127),Z2653,Z3926⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1901 u97 97),(R (R Z2964 u123 123) u125 125),Z4000⟩⟩,⟨⟨⟨Z310,Z4097,Z310,Z310⟩,Z1187,(R u98 Z2151 98),Z3505⟩,⟨⟨Z525,Z4164,Z525,Z525⟩,Z1404,Z2361,Z3813⟩,⟨Z718,(R u34 Z1716 34),(R (R Z2747 u119 119) u125 125),Z3945⟩,⟨Z941,(R u98 Z1950 98),(R u63 (R u59 Z3029 59) 63),(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z2025,Z3220⟩,⟨⟨Z380,Z4120,Z380,Z380⟩,Z1236,(R u108 Z2257 108),Z3613⟩,⟨(R Z588 u44 44),(R u95 Z1474 95),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3881⟩,⟨Z784,(R (R Z1796 u97 97) u115 115),Z2795,Z3969⟩⟩,⟨⟨⟨Z194,Z4058,Z194,Z194⟩,Z1076,Z2052,Z3328⟩,⟨⟨(R u1 Z417 1),Z4136,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),(R (R Z2297 u47 47) u61 61),Z3684⟩,⟨Z632,Z1525,(R u98 (R u82 Z2577 82) 98),Z3913⟩,⟨Z818,Z1877,(R u59 Z2916 59),Z3985⟩⟩,⟨⟨⟨Z277,(R Z4075 u96 96),Z277,Z277⟩,(R (R Z1151 u31 31) u55 55),Z2102,Z3463⟩,⟨⟨Z488,Z4152,Z488,Z488⟩,(R u59 Z1351 59),Z2335,Z3761⟩,⟨Z663,(R (R u95 Z1600 95) u96 96),Z2691,Z3931⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),Z2994,Z4007⟩⟩,⟨⟨⟨Z328,Z4104,Z328,Z328⟩,Z1191,(R u98 Z2160 98),Z3538⟩,⟨Z539,Z1412,Z2365,Z3829⟩,⟨Z722,(R u98 Z1737 98),(R (R Z2752 u119 119) u125 125),Z3950⟩,⟨Z970,(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3036 59) 63),Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
