import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 90119) (lf 12685090997) (lf 121510733373595) (lf 3514795)) (node (lf 954862087250813074) (lf 68723570860061) (lf 66528037642343) (lf 10940039198)) (node (lf 1279072875734867994) (lf 1663051) (lf 133605831098546) (lf 15369420854)) (node (lf 1400875) (lf 7852433491) (lf 3359007) (lf 15369715802))) (node (node (lf 11208351879) (lf 12282388631) (lf 123709890978005) (lf 3252619)) (node (lf 100615582834823) (lf 1581243) (lf 129758144315562) (lf 136350046027806)) (node (lf 88521357582479) (lf 6241755211) (lf 9150688575524852891828) (lf 128655343566906)) (node (lf 11879686315) (lf 48934106587159) (lf 3359023) (lf 15704342629))) (node (node (lf 13624369291) (lf 136901614297257) (lf 9298167940976811344076) (lf 95667712540696)) (node (lf 972865490711134356) (lf 21475369016) (lf 925799) (lf 1335398)) (node (lf 417827) (lf 13893189774) (lf 1121530463204868280) (lf 136352327729216)) (node (lf 132503030849709) (lf 66526963769431) (lf 3408193) (lf 138554169589866))) (node (node (lf 10403094675) (lf 1414163272302936090) (lf 827491) (lf 86871887822876)) (node (lf 120407060603027) (lf 1876173) (lf 16175136944) (lf 123156980039726)) (node (lf 1876141) (lf 102158438020455122562727954) (lf 3187075) (lf 131955220676686)) (node (lf 133602945163411) (lf 136903762043033) (lf 3408215) (lf 133602945163411)))) (node (node (node (lf 1204359) (lf 9002857885867424759956) (lf 120960977551514) (lf 3342691)) (node (lf 17044108140551) (lf 68723839311901) (lf 132506789159081) (lf 105563719991326)) (node (lf 6936696433977169445004) (lf 129206509478091) (lf 112434528969722038816768052) (lf 133053121708086)) (node (lf 90068884478223274941366282) (lf 7852433429) (lf 3490079) (lf 133055537627226))) (node (node (lf 145138219417606) (lf 66524279136309) (lf 139103053766869) (lf 3449251)) (node (lf 118209782145171) (lf 1532087) (lf 110016382146554406048989228) (lf 12215148598)) (node (lf 10671546511) (lf 14832738507) (lf 1693419988130267224) (lf 138550948364346)) (node (lf 11879686285) (lf 1540278906820018198) (lf 3359031) (lf 16242221170))) (node (node (lf 113811198697611) (lf 136901614280857) (lf 9298154428528259072156) (lf 10201096216)) (node (lf 1269787) (lf 12953460897) (lf 876623) (lf 16107462768)) (node (lf 1466531) (lf 7584096335) (lf 1711436585663037500) (lf 14630469699)) (node (lf 132504104607913) (lf 53332287332377) (lf 3547567) (lf 136355683172466))) (node (node (lf 12013723795) (lf 103916399648923) (lf 1876195) (lf 105563585773596)) (node (lf 120407194820755) (lf 56630687883271) (lf 1666395641519816786) (lf 128654538260526)) (node (lf 30239724199943) (lf 133605361361107) (lf 3326211) (lf 119861129461846)) (node (lf 8929061900174174208146) (lf 136904298930377) (lf 3293529) (lf 8929061900174174208146)))) (node (node (node (lf 1335443) (lf 31339772698647) (lf 53332555817037) (lf 3285391)) (node (lf 30238650327059) (lf 139101174472885) (lf 7315742819) (lf 119857371365406)) (node (lf 8117414155484147122316) (lf 120410416439435) (lf 136905641320661) (lf 12482797626)) (node (lf 129204361715851) (lf 14295916693) (lf 3227941) (lf 15033221216))) (node (node (lf 5033517067) (lf 66524279136297) (lf 139103053766813) (lf 3375485)) (node (lf 6715326495144419672198) (lf 1499295) (lf 139104127639757) (lf 12886237248)) (node (lf 106113677893785) (lf 15906480269) (lf 136905641238745) (lf 119859653066816)) (node (lf 15906218125) (lf 118211661586583) (lf 3522871) (lf 15704342630))) (node (node (lf 783713206178758790) (lf 136901614182553) (lf 123709890961569) (lf 123155503644696)) (node (lf 32437673615379) (lf 614467) (lf 647215) (lf 16912769148)) (node (lf 10773348927599370633250) (lf 925793) (lf 139104664527037) (lf 16643981379)) (node (lf 63225610018867) (lf 123709622509781) (lf 3342661) (lf 63225610018867))) (node (node (lf 14161436819) (lf 846779546229620890) (lf 7047274595) (lf 123155772080156)) (node (lf 6862900449933387776138) (lf 118211393151111) (lf 134706483716307) (lf 138550143057966)) (node (lf 100616656707719) (lf 133605361344659) (lf 3514795) (lf 14362132566)) (node (lf 3557187605) (lf 8265118743802991411352) (lf 3490139) (lf 3557187605)))) (node (node (node (lf 2617434119) (lf 1396146674501730326) (lf 68725987057749) (lf 3506547)) (node (lf 118207768879251) (lf 139100905971869) (lf 130307900334283) (lf 10604036126)) (node (lf 157232243359766) (lf 981897982156300426) (lf 139104933028053) (lf 123157785346106)) (node (lf 1417261) (lf 14832803989) (lf 3162407) (lf 136354475212896))) (node (node (lf 10403045515) (lf 101717107974297) (lf 123709890863261) (lf 3383707)) (node (lf 1253401) (lf 175926223011896) (lf 132507057627309) (lf 14630469667)) (node (lf 864779649745649816) (lf 5302214727) (lf 136905574121688) (lf 12885737536)) (node (lf 11879702699) (lf 118761685827734) (lf 3506491) (lf 16912449638))) (node (node (lf 3422773267) (lf 1531963) (lf 15101264032) (lf 131951596797976)) (node (lf 50031738740763) (lf 1679561) (lf 132507057856689) (lf 11677491246)) (node (lf 1417385) (lf 63228026216531) (lf 139104597278908) (lf 123159127523406)) (node (lf 133602945179827) (lf 136904298930391) (lf 3342667) (lf 133602945179827))) (node (node (lf 86321931657363) (lf 35738222026781) (lf 6913024071) (lf 133051376877596)) (node (lf 8043618172539877081226) (lf 14564270279) (lf 134156727894226) (lf 113261912113206)) (node (lf 11879653543) (lf 1089990970954113170) (lf 3178773) (lf 136353804124246)) (node (lf 12416622771) (lf 1558296054712647706) (lf 3375457) (lf 12416622771))))) (node (node (node (node (lf 155655) (lf 16443187381) (lf 120410684874907) (lf 3539297)) (node (lf 954862087519248530) (lf 68723839311925) (lf 13282160193960349040680) (lf 95668115193886)) (node (lf 121506840682651) (lf 58829979639883) (lf 2007157) (lf 12214648886)) (node (lf 32438747504683) (lf 5704933397) (lf 3408159) (lf 14630568026))) (node (node (lf 13355835527) (lf 828762948696850582) (lf 123709890977997) (lf 3375481)) (node (lf 118207768879239) (lf 1581239) (lf 129207784521898) (lf 138549069316126)) (node (lf 10805829783) (lf 7315497035) (lf 9298262528114529304756) (lf 131953878499386)) (node (lf 12684992683) (lf 1540279456911474758) (lf 3457327) (lf 15705350250))) (node (node (lf 13624500363) (lf 136901614297241) (lf 8265136760400524181660) (lf 100065759117336)) (node (lf 7969822190145161576596) (lf 12953559217) (lf 925775) (lf 15704342563)) (node (lf 811043) (lf 13893157006) (lf 2072701) (lf 138551351017536)) (node (lf 132503030849705) (lf 53332287348761) (lf 3440961) (lf 133057014022256))) (node (node (lf 12013707411) (lf 1414162721943142426) (lf 860261) (lf 95667980976156)) (node (lf 102814874558603) (lf 1876181) (lf 132506990739632) (lf 11677769774)) (node (lf 1876149) (lf 120410953392339) (lf 3260675) (lf 133054732320846)) (node (lf 133603213598867) (lf 136904298930389) (lf 3424599) (lf 133603213598867)))) (node (node (node (lf 1335431) (lf 1499191) (lf 120410617757850) (lf 3342697)) (node (lf 30238650343447) (lf 106115557187741) (lf 1080992018976014504) (lf 10603749406)) (node (lf 8117288054694580748428) (lf 113813212455051) (lf 112434676543674628493180980) (lf 136351656640566)) (node (lf 90068884532266470469812234) (lf 14564368595) (lf 3522847) (lf 136354072559706))) (node (node (lf 1138699) (lf 35737953558569) (lf 121510733455517) (lf 3539321)) (node (lf 118208171532423) (lf 1532079) (lf 139104396091627) (lf 12482723875)) (node (lf 123705863954589) (lf 15906480331) (lf 1693419988130267192) (lf 12885450816)) (node (lf 15906250925) (lf 119311441748167) (lf 3408183) (lf 16644874360))) (node (node (lf 113810124955783) (lf 106115288604825) (lf 9298167940976408625308) (lf 113259898847256)) (node (lf 32437673631771) (lf 106115557171377) (lf 876591) (lf 16241680498)) (node (lf 1859747) (lf 794703) (lf 1711436585662906428) (lf 835651)) (node (lf 864788446912544936) (lf 66526426865689) (lf 3178821) (lf 138554706460786))) (node (node (lf 14161207443) (lf 12550824107) (lf 1908965) (lf 113260167282716)) (node (lf 120409073901723) (lf 12027736546106338197510) (lf 1666395641519816754) (lf 131953073193006)) (node (lf 56628540203047) (lf 133605361377491) (lf 3350935) (lf 123159664394326)) (node (lf 8929061901273685835922) (lf 123709622395033) (lf 3359067) (lf 8929061901273685835922)))) (node (node (node (lf 89070240874630) (lf 30239992635415) (lf 68725987057755) (lf 3359091)) (node (lf 30238650327047) (lf 106115557073053) (lf 7315742795) (lf 123155906297886)) (node (lf 8117414157133615890572) (lf 129206509461643) (lf 136905641320629) (lf 113262180548666)) (node (lf 129205167022219) (lf 14832836821) (lf 3260709) (lf 128657893703776))) (node (node (lf 9597722763) (lf 66524279136281) (lf 139103322218709) (lf 3391869)) (node (lf 7895918115861830975622) (lf 1433759) (lf 139104127639725) (lf 13825761358)) (node (lf 123705863938201) (lf 1695823) (lf 136905641238713) (lf 123158187999296)) (node (lf 1433647) (lf 118761685926086) (lf 3359035) (lf 16107044966))) (node (node (lf 927828394254614662) (lf 7084382990303170461848) (lf 15101296856) (lf 15369175064)) (node (lf 50029859659795) (lf 680003) (lf 1974385) (lf 100067235512366)) (node (lf 1384611) (lf 1728595) (lf 139104664395965) (lf 16912449603)) (node (lf 32439284424723) (lf 136903762043093) (lf 3162439) (lf 32439284424723))) (node (node (lf 7748434236364146507923) (lf 1548349) (lf 57731273482279) (lf 10469818396)) (node (lf 8043492070650799079562) (lf 117661570236615) (lf 134706483716275) (lf 102266795671606)) (node (lf 783718705347707014) (lf 981902380739747986) (lf 3547567) (lf 128657222615126)) (node (lf 7852171315) (lf 9150593986187708924056) (lf 3539291) (lf 7852171315)))) (node (node (node (lf 4764917767) (lf 1396146124410372118) (lf 68725987057741) (lf 3539315)) (node (lf 87421443301511) (lf 139100905906333) (lf 130307900137643) (lf 128653464518686)) (node (lf 157232243359766) (lf 1053955576194228362) (lf 139104933028021) (lf 12483076154)) (node (lf 4094009387) (lf 16443416725) (lf 3244331) (lf 138553498501216))) (node (node (lf 11476787339) (lf 136901614297269) (lf 139103322218653) (lf 85772107743256)) (node (lf 10330573028832560988180) (lf 175926223011896) (lf 9298226494919463764140) (lf 14631067738)) (node (lf 1008911880453079192) (lf 113813078204559) (lf 136905574121656) (lf 128655746220096)) (node (lf 97318524510351) (lf 118211594469526) (lf 3522875) (lf 131957099724906))) (node (node (lf 5570256915) (lf 33539064487963) (lf 106993846205060452603936802) (lf 133051108442136)) (node (lf 50031738707987) (lf 1745097) (lf 16175169768) (lf 113261375242286)) (node (lf 1482921) (lf 50033618214931) (lf 139104060407996) (lf 15369617486)) (node (lf 133603213615283) (lf 123709622509721) (lf 3162451) (lf 133603213615283))) (node (node (lf 99516339658901) (lf 68723839311931) (lf 6913024039) (lf 136349911810076)) (node (lf 1286173) (lf 15638012103) (lf 134156727894194) (lf 117659958689846)) (node (lf 12416589993) (lf 1744981) (lf 3424537) (lf 138552827412566)) (node (lf 12685058227) (lf 1558296054712582170) (lf 3408225) (lf 12685058227))))) (node (node (node (node (lf 9518817198302440800262) (lf 12685058197) (lf 120960977617098) (lf 3162467)) (node (lf 1237015) (lf 35738221912093) (lf 136905372803273) (lf 100066161770526)) (node (lf 121508719763613) (lf 99740291179273090748661770) (lf 68727597867123) (lf 128655075131446)) (node (lf 58827831877675) (lf 6241853525) (lf 3440927) (lf 128657491050586))) (node (node (lf 13355901063) (lf 1515577) (lf 139103322218715) (lf 3408249)) (node (lf 118209782161559) (lf 1581231) (lf 1941613) (lf 11677319203)) (node (lf 10805829775) (lf 893005) (lf 9298276040562678857908) (lf 133053390143546)) (node (lf 15906218155) (lf 1540279456911474710) (lf 3277107) (lf 16107044965))) (node (node (lf 112161729912970) (lf 106115288703129) (lf 9298167940976811344028) (lf 102264782405656)) (node (lf 972878684850667668) (lf 12953526449) (lf 925743) (lf 15704809578)) (node (lf 1368227) (lf 113813011087502) (lf 68727329235005) (lf 13825065027)) (node (lf 132504104607919) (lf 66526426882073) (lf 3506497) (lf 136355548954736))) (node (node (lf 14161191059) (lf 12685107379) (lf 893029) (lf 100066027552796)) (node (lf 120407060603019) (lf 125358554317000) (lf 1990771) (lf 15369355310)) (node (lf 1026919682631073954) (lf 133605092925651) (lf 3285391) (lf 136353267253326)) (node (lf 6863008549520194945170) (lf 123709622493337) (lf 3490135) (lf 6863008549520194945170)))) (node (node (node (lf 1204363) (lf 31339772796967) (lf 1810525) (lf 3309933)) (node (lf 47830836387863) (lf 139100906021045) (lf 1117020815994978472) (lf 113260301500446)) (node (lf 8117414157133615939732) (lf 129207314784459) (lf 112434676557187076642734132) (lf 138550679928886)) (node (lf 129204361732267) (lf 14832804051) (lf 3178789) (lf 138553095848026))) (node (node (lf 2885902347) (lf 35737953558553) (lf 139103053766861) (lf 3187075)) (node (lf 118209782210711) (lf 1532063) (lf 132507057873101) (lf 12483584058)) (node (lf 123705863954585) (lf 13758980237) (lf 1693419988130136120) (lf 113262583201856)) (node (lf 12684992653) (lf 119311441748119) (lf 3424567) (lf 16912449637))) (node (node (lf 113811198697607) (lf 136902151184553) (lf 1843297) (lf 117657945423896)) (node (lf 50029859676187) (lf 869298094524989600) (lf 843855) (lf 16644333688)) (node (lf 368681) (lf 925775) (lf 1711436585126035516) (lf 15704342595)) (node (lf 1466419) (lf 66526963769369) (lf 3227973) (lf 138555109113976))) (node (node (lf 12013756563) (lf 12550824091) (lf 1941733) (lf 117658213859356)) (node (lf 120409073868947) (lf 118211393167559) (lf 1666395641519685682) (lf 133052584837166)) (node (lf 56628540137479) (lf 120410953375891) (lf 3449251) (lf 14362124374)) (node (lf 1482805) (lf 136904298930329) (lf 3391835) (lf 1482805)))) (node (node (node (lf 1105927) (lf 1396146674501828646) (lf 53332555816989) (lf 3391859)) (node (lf 47832447049751) (lf 139101174472877) (lf 7315742763) (lf 10604027934)) (node (lf 1302559) (lf 129207314768011) (lf 139104664576213) (lf 117660227125306)) (node (lf 6862972516324592599178) (lf 16443449557) (lf 3309861) (lf 131956428636256))) (node (node (lf 10403029131) (lf 66524816023605) (lf 123709890928797) (lf 3416479)) (node (lf 7896026202252887867526) (lf 864793395251757214) (lf 139104396091597) (lf 14362001443)) (node (lf 123708011454621) (lf 647243) (lf 136905641107641) (lf 12885729344)) (node (lf 3154468903) (lf 972895731106496662) (lf 3391803) (lf 16241279078))) (node (node (lf 1204243) (lf 9150449853405433594008) (lf 123709823844512) (lf 10201382936)) (node (lf 32437673615371) (lf 811075) (lf 7584194665) (lf 102266258800686)) (node (lf 1417379) (lf 50033618231379) (lf 139104597410012) (lf 117661569302606)) (node (lf 63225878470707) (lf 119311441764505) (lf 3342663) (lf 63225878470707))) (node (node (lf 46731190542357) (lf 35738222026805) (lf 7047274567) (lf 128653330300956)) (node (lf 8043618172539944263826) (lf 113263121064070) (lf 134706483585203) (lf 105565330604086)) (node (lf 1384489) (lf 1089988771796639890) (lf 3383707) (lf 131955757547606)) (node (lf 7852204085) (lf 1794139) (lf 3244381) (lf 7852204085)))) (node (node (node (lf 4765048839) (lf 12416639155) (lf 68725987057693) (lf 3309941)) (node (lf 100615985504407) (lf 7084401006900703232156) (lf 129758144512202) (lf 131951999451166)) (node (lf 19193389082) (lf 1053962173263995018) (lf 136905641074869) (lf 15369453626)) (node (lf 7315234859) (lf 9003002018649834406036) (lf 3309867) (lf 835685))) (node (node (lf 13624270987) (lf 136902151184567) (lf 139103053717661) (lf 86871619387416)) (node (lf 101715631349911) (lf 175926223011896) (lf 9298240007367613317292) (lf 15033720928)) (node (lf 319523) (lf 13893189830) (lf 136905573990584) (lf 131954281152576)) (node (lf 11879702671) (lf 1777753) (lf 3350935) (lf 133056611369066))) (node (node (lf 5570453523) (lf 1414163272303001642) (lf 128658163130530) (lf 136349643374616)) (node (lf 50031738707979) (lf 1876169) (lf 132506990739632) (lf 117659421818926)) (node (lf 1876137) (lf 102157552558725185994768402) (lf 1139544861982818492) (lf 13825261646)) (node (lf 133602810945683) (lf 136903762043081) (lf 3342675) (lf 133602810945683))) (node (node (lf 117108525703317) (lf 68723570860085) (lf 6912794663) (lf 138548935098396)) (node (lf 1279072873654468628) (lf 15638143177) (lf 134156727763122) (lf 119858981978166)) (node (lf 15637815465) (lf 5973385299) (lf 3391773) (lf 123159932829786)) (node (lf 12148170901) (lf 1558295504352788506) (lf 3440993) (lf 12148170901))))) (node (node (node (node (lf 1138823) (lf 16443220149) (lf 120960977617050) (lf 3309923)) (node (lf 17044108140563) (lf 68723839311917) (lf 136905372803241) (lf 102265185058846)) (node (lf 121508719730837) (lf 120410416455883) (lf 68727329415253) (lf 131953610063926)) (node (lf 58827831894059) (lf 7852466261) (lf 3473695) (lf 131956025983066))) (node (node (lf 13356032135) (lf 35737953558581) (lf 123709890977949) (lf 3424633)) (node (lf 118208171532435) (lf 1581215) (lf 68726792478765) (lf 11678277678)) (node (lf 10671579279) (lf 7315628109) (lf 2039929) (lf 136351925076026)) (node (lf 12685025453) (lf 1540279456911376406) (lf 3309875) (lf 16108003440))) (node (node (lf 113810124955787) (lf 136902151184565) (lf 9298167940976811278492) (lf 105563317338136)) (node (lf 972878685320454292) (lf 12953526433) (lf 876647) (lf 16107044899)) (node (lf 1400995) (lf 6510207053) (lf 1711436585663037532) (lf 14362001475)) (node (lf 132504104607917) (lf 66526963769429) (lf 3522881) (lf 138554572243056))) (node (node (lf 10403111059) (lf 12685107371) (lf 958565) (lf 102265050841116)) (node (lf 120409073885339) (lf 1630279) (lf 64329148424243) (lf 11677777966)) (node (lf 56628540153895) (lf 118211795902611) (lf 3293443) (lf 138552290541646)) (node (lf 8929061901273753084066) (lf 136903762026649) (lf 3539287) (lf 8929061901273753084066)))) (node (node (node (lf 1335435) (lf 31339772796951) (lf 53332555817045) (lf 3342701)) (node (lf 47832447000599) (lf 139100906021021) (lf 1925227) (lf 117658348077086)) (node (lf 8117414157133615939724) (lf 129207314800843) (lf 139104933028083) (lf 105565599039546)) (node (lf 129205167038635) (lf 16443416787) (lf 3195173) (lf 15369764960))) (node (node (lf 5033385995) (lf 66524816023607) (lf 121510733389981) (lf 3219847)) (node (lf 118209782145159) (lf 1499311) (lf 132507057873069) (lf 12885426211)) (node (lf 123708011454623) (lf 15906611405) (lf 1693419987324829752) (lf 117660629778496)) (node (lf 15906349229) (lf 119311441649815) (lf 3506487) (lf 16913309820))) (node (node (lf 113811198828687) (lf 136902151184537) (lf 193520556802136) (lf 119856968712216)) (node (lf 50031738724379) (lf 581699) (lf 843823) (lf 16912449571)) (node (lf 434221) (lf 794701) (lf 139104664527069) (lf 16107044931)) (node (lf 32439284441139) (lf 12691900403601495457816) (lf 3293509) (lf 32439284441139))) (node (node (lf 14161240211) (lf 12550758555) (lf 2007269) (lf 119857237147676)) (node (lf 120409073868939) (lf 113812943986823) (lf 1666395090623021106) (lf 136351119769646)) (node (lf 88859811084653856798556166) (lf 133605092909203) (lf 3482023) (lf 15369683030)) (node (lf 4094074931) (lf 136903761928345) (lf 3440987) (lf 4094074931)))) (node (node (node (lf 581639) (lf 1396146674501828630) (lf 68725718605853) (lf 3424627)) (node (lf 100615582834835) (lf 139101174472861) (lf 7181459499) (lf 15369224222)) (node (lf 157232243359766) (lf 1053962173398221003) (lf 139104664576181) (lf 119859250413626)) (node (lf 8633859947400709554314) (lf 16443482325) (lf 3326245) (lf 133055940280416))) (node (node (lf 13624254603) (lf 66524816023577) (lf 139103322218701) (lf 3539325)) (node (lf 7896026205551422750854) (lf 1581121) (lf 139104396091565) (lf 14362632278)) (node (lf 123708011454617) (lf 647239) (lf 136904835801273) (lf 15369502784)) (node (lf 166029410254886) (lf 118761685926038) (lf 3440955) (lf 16643981414))) (node (node (lf 1812127763) (lf 9150449853405433495704) (lf 15101296800) (lf 128653061865496)) (node (lf 50029859659787) (lf 1459221260487196738) (lf 925801) (lf 105564793733166)) (node (lf 1482915) (lf 63228026200147) (lf 139104597409980) (lf 119860592590926)) (node (lf 92487031319405306755432466) (lf 123709622509769) (lf 3162443) (lf 92487031319405306755432466))) (node (node (lf 10182981059645553156114) (lf 35738222026797) (lf 7047274535) (lf 131951865233436)) (node (lf 8043618172539944263818) (lf 117661167575174) (lf 133605898215603) (lf 12214362166)) (node (lf 7046766631) (lf 1089990970819895442) (lf 3211529) (lf 133055269191766)) (node (lf 7852236853) (lf 1558296054712647754) (lf 3318163) (lf 7852236853)))) (node (node (node (lf 10134610055) (lf 101717107957911) (lf 105180088500219139439820828) (lf 3342709)) (node (lf 118208171548823) (lf 9298023808194401697964) (lf 129758144512170) (lf 133051511095326)) (node (lf 19193389078) (lf 630859) (lf 9298276040563618513076) (lf 12483084346)) (node (lf 7315365933) (lf 1761367) (lf 3326251) (lf 1876070))) (node (node (lf 11476885643) (lf 101717107875993) (lf 139103053652125) (lf 10939990040)) (node (lf 828750302635278484) (lf 21475369020) (lf 925803) (lf 835619)) (node (lf 352291) (lf 113813011087502) (lf 136904768684216) (lf 133053792796736)) (node (lf 11745452175) (lf 53332287348821) (lf 3375425) (lf 136355146301546))) (node (node (lf 10134659219) (lf 1414163272303001626) (lf 133056209641634) (lf 138548666662936)) (node (lf 102814874558611) (lf 1745101) (lf 16175169712) (lf 119858445107246)) (node (lf 1482925) (lf 102158438002440724053245970) (lf 3162371) (lf 128656685744206)) (node (lf 133603213631667) (lf 119311441666201) (lf 3359063) (lf 133603213631667))) (node (node (lf 117110136348821) (lf 68723570860077) (lf 1908841) (lf 10603487262)) (node (lf 10478164998020038606868) (lf 127557845983430) (lf 1099011914909499570) (lf 123157516910646)) (node (lf 15637881001) (lf 6241820755) (lf 3490077) (lf 14630559834)) (node (lf 16443154611) (lf 121510733439179) (lf 3490145) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d723e7c36b0765 0x1b9a3e8c4c10986 0x1baa3e9c7b3098a 0x1f4e3e984c1099e) (w 0x16fc3eac6390b01 0xd023ecc11b0faf 0xf3432a47db8076 0x1f7e31c85be8fbb)) (q (w 0x19623f0c7d7057d 0x1f8e3e28795079a 0x1423f2c0d90235 0x15cc2e347e78076) (w 0x1e423f4c2c10b8f 0x17123eec7b70fba 0x1fae2c482c10ae2 0x170c3f6c6290c4d))) (q (q (w 0x1fc6160852b0fdf 0x1c623f9c01f0685 0xf7c17247f581b2 0x168631c85a08fef) (w 0x189c3fcc6290bf9 0x1e0c06c871e8ff7 0x1ffe3ea85f88ffb 0x16ca400c6390bf1)) (q (w 0x200e2fc85b38c72 0x189c2b685c30581 0x18a42e148058a5a 0x20261878404900f) (w 0xd0a405c2e70679 0xc2c172480d807a 0x203e01c83408617 0x162a408c3090681)))) (q (q (q (w 0x204e08e858b8ae6 0x19da40ac0210685 0x1f9240bc787082a 0x9e433b4819812a) (w 0x1c641a887229037 0x207e05183b8903b 0x208625f84c70f65 0x4a411c0d90239)) (q (w 0x852412c14903c6 0x9ec15d4827845e 0x20ae10185249053 0x792416c08b023d) (w 0x16cc2df482f83f2 0x9ec15e825d1063 0x1ccc21287429067 0x12ac26d48358e62))) (q (q (w 0x20e609b8456906f 0x13f241dc3e10a7d 0x12ac24e483d8a1e 0x21063eb811e907f) (w 0x9140b24843857e 0x21161f58458848b 0x211e31986350bf5 0x1a0a424c4850a71)) (q (w 0x4a425c2a7054a 0x15d4318484d8d6e 0x214630085fe909f 0x15b42d648538b8a) (w 0x16b642785808adb 0x215631986350b81 0x3940094857857e 0x18e42f5485981c2))))) (q (q (q (q (w 0x16e242ec5f910b7 0x18d42da485f8ae2 0x17c2430c5830b6b 0x216438b485f90be) (w 0x1aec00948638d5a 0x39c06f80e30d77 0x216c31840e390c6 0x2196368801290c7)) (q (w 0x4a358c6b10025 0x1ab400946bd8d7a 0xb9421b84568d5b 0x219e22c83eb07ca) (w 0x21a621b843305c9 0x1022122c24b0489 0x1fda125c42d060e 0x109422b47f787aa))) (q (q (w 0x15be2b785a290d7 0x11b4237829d0aad 0x3d22d1c16102c6 0x16a207ac0f7001a) (w 0x1fbc29640f78c72 0x21be07b85be90db 0x16ba438c1cd04bd 0x21ce2c482190ae2)) (q (w 0x21d6236846f0aa9 0x161443bc6290bc5 0x177a43dc3a710f3 0x21fe311887d8c72) (w 0x4a440c56d0b09 0x8bc3bc46a98d52 0xb92441c72f0df6 0xf043854885885a)))) (q (q (q (w 0x17e2443c6ff0df6 0x18d4319488990fa 0x15c62b885889117 0x177a446c3e10a79) (w 0x8bc3cc488f8fbe 0x462448c6ff0e66 0x15942d2411990f6 0x5922b2c59303ae)) (q (w 0xb5a2c9c76f0d6e 0x11bc2ab46b78b96 0x1b440b2489388da 0x15ac2cb46d18f5e) (w 0x177c1d3456b82a2 0x177e18884088b2f 0xafa3d7c50f0a79 0x11c358489590a6))) (q (q (w 0x1b400948978e5a 0x226e28784fa9133 0x178444ec6350bd9 0x22864408116913f) (w 0x14e208bc58b022d 0x12d426f48a38a1e 0x229e0248342914b 0x20a454c2250a79)) (q (w 0x20e1028399020e 0xd0c19e803d00a1 0xcf419482e4820f 0x21ec08f420588ae) (w 0x1a321ccc6830dba 0x1e0a43dc699099a 0x22b63da88ab86b2 0x22be13d82790cf9)))))) (q (q (q (q (q (w 0x22c638f82790ce5 0x22ce33c82790e49 0x22d633182890de1 0x22de36b84d10e59) (w 0x4a45cc7eb023d 0x13343b848bb8d4e 0x1acc00948bd8eaa 0x11a423784f88d67)) (q (w 0x23061b383b6917f 0x5140b948c387aa 0x131c26087ba828b 0x1a64065867282e7) (w 0x11bc29d48c58e3e 0xbf427048c788d6 0x1eec26586ea9193 0x131425f86e88f77))) (q (q (w 0xf0437747bb8f76 0x132c3c948cb8dba 0x105c3be48cd8dc2 0x1282467c6710f36) (w 0x952468c1a3035e 0xb0212ac25702b6 0x234e2ba82578b7e 0x16dc30bc6290c2d)) (q (w 0x235631c86128b6f 0xd0a46bc2f10685 0x72a46cc2f1009a 0x215415e48db82f6) (w 0x184a46fc54b11bb 0xd443ba4613909e 0x238623684ba909f 0xaf2471c0250685)))) (q (q (q (w 0x20c412f48e58b7e 0x23a6316855e91cf 0x23ae0a880050b1a 0x14b2476c47f0a55) (w 0x141435048ef879a 0x185631a861491e3 0xafa479c4a509b5 0x23c435148f58b7e)) (q (w 0x15842af800491e3 0x158618883408abf 0x13b247bc1c509c1 0x9ec15f48f98a0a) (w 0x23f642b854a91f7 0x16a247fc38d0895 0x240610b88d391a6 0x240e116822f0cb9))) (q (q (w 0x1b5a482c83104c1 0x1bca483c6d3045e 0x15cc2dd4909845a 0x16ee252854c8ae7) (w 0x117a477c23311dd 0x18c222fc14b08d2 0xd343ca490b8b66 0xec01e84a2921b)) (q (w 0x244611782c0921f 0x127a489c3510ec1 0x140c27549158956 0x140c1398558922f) (w 0x246e25585549233 0x13ba48ec22f0d11 0x10a4442491f83aa 0x1d62490c405110b))))) (q (q (q (q (w 0xbb419e49239226 0xaf44378216924b 0x22864508216924f 0x24ae11989298116) (w 0x24b63fb80990769 0xaf2497c1d504bd 0xe5c2ad4807900e 0x176e31685da9263)) (q (w 0x18b42eb49338b96 0x12c02788ba8baf 0x24de187840a926b 0x1d0249cc5190ab1) (w 0xf44172493b8466 0x24f61dd83b705da 0xf5c49fc2ed0771 0xe2c1c684529283))) (q (q (w 0x250449e894385ca 0x251e1b5840a928b 0xb924a4c2ed05c9 0x1084202494b8846) (w 0x253e2118404929b 0xb924a8c2810cd1 0x13c1a049538726 0x1cb4025889692ab)) (q (w 0x255e17c83b6912f 0x136c26f817d0919 0xf441eb82e492b3 0x257617883ba92b7) (w 0x257e1728393080d 0x101a4b0c3e905c9 0xe3417249638652 0x14fc101852292cb)))) (q (q (q (w 0xeac22949678a72 0x25ae210894a92d3 0x11624b6c3c50a59 0x256c229496f8246) (w 0x25ce0fc825292e3 0x14e429e817f0915 0xcfe00f833e92eb 0x116231fc63f0025)) (q (w 0x18c42a6497787b2 0x23a42e545758aea 0x23aa2e5c2d7000a 0x1492474c1cf03a6) (w 0x4a2a9c553040e 0xd343c3415382a6 0x25ee1ca855492f3 0x25f6369822d0c81))) (q (q (w 0x113a22ec46908b9 0xb7c2234895912a 0xdac1db4445888a 0x1b6c1a686ea888f) (w 0x10b4186840892ff 0x207e3fb881e9303 0x101c4c1c39709f1 0x239c15f498586d2)) (q (w 0x261e187833c91cf 0x14f24c4c3c3089d 0xeea4c5c53902fe 0x241c480495792ae) (w 0x240636986d70dde 0x155a2b2c56502a1 0x1ffc227426784ce 0x102a4c7c11b131b))))))) (q (q (q (q (q (q (w 0x23408d496392c6 0x264e31a85829323 0x97c4cac8610239 0xf641db499784f6) (w 0x1014020831a9333 0x220408f431b880e 0xaf24cec2171337 0x21b415e499f8512)) (q (w 0x12ee19784ba9343 0x15d61fb85750bd5 0x268e23f85030a51 0x1f944c9c9930bd9) (w 0xb924d2c0d907f6 0xb024d3c3eb07ca 0xf8c4b049a9846e 0x136c0d584ba92c3))) (q (q (w 0x32c08d49ab89c2 0x26be20983fa935b 0x113a407c041101d 0x26c61fc885d90ba) (w 0xc244d9c4b10939 0x22064408216936b 0x5924dbc4ab0de1 0x25d40fc89b9895e)) (q (w 0x113a4ddc53d1316 0x86a2f1c5e30ff2 0x17fc30085af08fa 0x21e408f47f9812a) (w 0x4624dfc3a5137b 0x174416b49c1812a 0x5e60bc81448ba3 0x26de20989b70fa5)))) (q (q (q (w 0x160431c85f9089e 0x17ec22749c38fca 0x151c4e2c6330c6a 0x270c36a49c78826) (w 0xa3c33149c38d06 0x272620984150de2 0x17e43fc86390b2d 0x14544e386f08b2f)) (q (w 0x165c22747f98a06 0x8841db4597812a 0x14441e984fd138f 0x273622986e09397) (w 0x27324e7c2a91386 0x2b432089cf079a 0xe5c1db8085014a 0x26c24e7c6ef072a))) (q (q (w 0x16f42ee835f136e 0x22404380050ad2 0xedc1ea86411386 0xe7c1bd86a50db2) (w 0x21e36a868301b2 0x21e04380851385 0x21c044c0470681 0x88449e402b8056)) (q (w 0x29432040878dca 0xef41e683b7014b 0x4c04386e10056 0x273c27e81e103be) (w 0x139435389cb0dde 0x26e44ba402b85be 0x20bc29e40879316 0x77c0ed808683bf))))) (q (q (q (q (w 0xf4c27e83b700d2 0x11dc10c40878a22 0x1f9436a41db8a56 0x1a0c0ed89070542) (w 0x16ac4778641013e 0x18cc31a86250b06 0x1b4c25284130a8e 0x1bc404285030dce)) (q (w 0xe5c1db89cd0a2a 0x20042d441db872a 0x22c2d5c217089e 0x18ce42a854c8c4b) (w 0x1b5a400c27b057a 0xab436a88011096 0x1bc420986250d06 0x73425287d30956))) (q (q (w 0xef41ea86410466 0x26de0ed84fd0da6 0xa8436989070b55 0x1f4c25586f10826) (w 0x21404481cd1386 0x162408f45ab876e 0x241c4ce45898c02 0x31a4e1c6d31373)) (q (w 0x7f41ce84450262 0x270c12282a103ca 0x1a0c3e984ab095e 0x16ac1e68641013e) (w 0xedc04280690026 0x13f40e6844d136e 0x1b9404386ef03b6 0x31e36f802b0d4e)))) (q (q (q (w 0x26e2122c13710cd 0x1a0c0588459026e 0x4c04480850da6 0x1b844ad893d00d2) (w 0x76c27e81cd018e 0x1a9c01580870dde 0xae36f82df0dca 0x21e36b827b0da9)) (q (w 0xcf2044c2330a5d 0x1b9a015c02b05ee 0xd4437540c7899a 0xe7630085e483b7) (w 0x1b6a222c1931049 0x1b9c01585ab899a 0x97c485854c8057 0x4c07786d50502))) (q (q (w 0x198c06481cd00da 0x1bc427e86a710b2 0x10142068429072e 0xae252802b0816) (w 0xbd403483130025 0x1fe2214c3b3076e 0x179624c84f9094a 0x273242cc2ad0d05)) (q (w 0x1b7c1cb83950bca 0x27322f2c49909f2 0xe542f289b79196 0x126427c8511072e) (w 0xc5444c84068bcb 0xe541cb84290bca 0x126435384f90a02 0xd2436d402b8056)))))) (q (q (q (q (q (w 0x16c62e485b08bcb 0x961d98025076d 0x17261a080230679 0xcfe4ae82f1067d) (w 0x1a0c42582ad010d 0x21e15180869133 0x1b9c26685c90db5 0x1fe44e649b98056)) (q (w 0x944db8397072a 0x13e41ca8511072e 0x129436f89b90932 0x7e429e402b8056) (w 0x26de140825e8ff3 0x26e44e1c30f0b55 0x189a015c6e70056 0x201e2978627900e))) (q (q (w 0xeca4dcc3bd08a5 0xbda4e5c02505ea 0x17944e6c33d0b92 0x273e3ff811c8bcb) (w 0x111601d84450329 0x114a4e8c3d912e9 0x130437549d387b2 0x1b9417284ad0dce)) (q (w 0xd3436d402b8056 0x1bac1a886e0869b 0x1b9c4e685aa93ab 0x275425682e506ca) (w 0x113a4ebc02b0dca 0x18e42fc89bb1196 0x1bc420983f70bd6 0xe3c27d81db0956)))) (q (q (q (w 0xcac17283650716 0x1a9c4eb83010932 0x1b8401583530dca 0x26ee04a811a83b7) (w 0x12b4375836b0bc9 0x1b7c1b482e50656 0x1b84372802b03b6 0x1796197845283b7)) (q (w 0x1bac1a689690679 0x25a44e6834c92d3 0x76c015832b065e 0x250c015434d8dd6) (w 0xd36372834d03b6 0x76c1a684ad1285 0x1872015c02b0dca 0xb5c28585cf0bee))) (q (q (w 0xd3643b83a483b7 0x87429e450b8bfa 0x144c0ec84fa8dd7 0x17362e682d683b3) (w 0xfda4b4c5f9089d 0x4dc320485d90ba 0x275e36989070466 0x12824ecc50f0aa9)) (q (w 0xc244e649db8fb6 0x253a4efc2e513bb 0x234320494f861a 0x278e06c83fa93c3) (w 0x14922e7c5cf05ad 0x279627c850103fe 0x1b5a4f3c9070579 0x144c27e49e9857e))))) (q (q (q (q (w 0x121c0d08165088a 0xd042e484db09be 0x272a222c3090942 0x11142d549eb87b2) (w 0xb94373802b0d4e 0x1902222c7d30dca 0xef41e683b70132 0x1b94015895893db)) (q (w 0x111622289ef8fa6 0xb5a4f8c1a109bd 0x276c00942d79266 0x944e580690852) (w 0x10a635383d3076e 0x24ce36a82a90da5 0x27a22cbc0d90b2e 0x26bc2cb884b1132))) (q (q (w 0x180431c85c50bd6 0x104c22785ff0bf2 0x85c1d083f68b2f 0x16fc31c85a90bd6) (w 0xb1436986d70582 0xef429e8225043a 0x137c4e683010b2e 0x1b743e981cd0a22)) (q (w 0xe86209802b0dce 0x16aa2cbc3e70a79 0x17c21d0c6e70742 0x217c1fd45a98c02) (w 0x2344067830104be 0x262c33181650daa 0x10f413981fb04ca 0x27642ab840d0726)))) (q (q (q (w 0x73428886e50d4e 0x9941d086f084cb 0x46a132c6e10056 0x18e404a80cd0b02) (w 0xb0409685bf0d06 0x198c16286d704a6 0x114c21a84df08b2 0x7e410e86d3044a)) (q (w 0x25844ba898b0a7a 0x1b9421486dd04ca 0x144427e82df0056 0x3bc2054265888a) (w 0xe4c37581de8743 0x102c202826b00da 0x216436a41df8942 0x1a9c4e181de84d7))) (q (q (w 0xac13286df0dce 0x77e222851109fa 0x17aa132c9f10941 0x25410b44298fbe) (w 0x16064ac87d2888b 0x9aa0efc1df13dd 0x97a135c0cd019e 0x17ae06c844f1006)) (q (w 0x127c24e80430631 0x17fe18989da8be3 0x1b5c48382370149 0x14542198554814b) (w 0x1a9e04a86d28c73 0x1bae22b839308b1 0x152a3efc8690aa9 0x160c08e48039216)))))))) (q (q (q (q (q (q (q (w 0x17b62f6863510b3 0x8b416049c387f2 0x8f611e853c93b7 0x250e0ef86e51285) (w 0x7a222ec14b08b9 0x11bc29041e98292 0x148e23785228a43 0x65a0cac1470329)) (q (w 0x5240f54197828e 0x147e237851e83d7 0x7920f3c14903cd 0x11bc41541e58292) (w 0x149623785249057 0x12f2245c46b0915 0x11ac24644bd88da 0x20be0a4882e891b))) (q (q (w 0x154a49ac0471269 0x4fc0c44553872e 0x120e23184828313 0x62a182c2d10609) (w 0x119c286418b827e 0x142623385088a1b 0x12a20ebc14103ad 0xb4c1b044a988ca)) (q (w 0xd76169835c86c3 0x5ba1afc2d306bd 0xb3c175413d827a 0xbae0a1845a82df) (w 0x81222dc0991185 0x159c002420585b2 0x15a62b480048acf 0x542002c5630009)))) (q (q (q (w 0x163c0a845638b1a 0x163e2c881508b1b 0x15f20a8c59502a1 0x18a42bd457d8c6a) (w 0x15fe300857e8af7 0x174a2c8c62d0c09 0x18b42cc45958c5a 0x1636317858c8b33)) (q (w 0x17322c7c6210b1d 0x184400245cd8c42 0x174e2fb85e8800b 0x173a2b3c5f70acd) (w 0x16f42cf45cf8bee 0x15a62de85688b3f 0x4a0abc1570025 0x51c009414b8296))) (q (q (w 0x5260a48012828f 0x4a0aac1550025 0x1b0400945bd8d02 0x17de36580128bd3) (w 0x4a300c6c90025 0x1b1400946058d9a 0x2e00581648027 0x592007c00f02c9)) (q (w 0xb5417540118022 0x11bc2a9416588c2 0x154e1b1894c85d7 0x16aa102c2e10409) (w 0xb7c37386e513be 0xec45d45ab9286 0x12842e486118682 0x1b9c26686db0612))))) (q (q (q (q (w 0xac4a181df06de 0x16d412f45ab8b56 0x56424684e08c43 0x26da246c8e10356) (w 0x87c4174629819e 0x3c00581488c5b 0x18d621c84568c5f 0x1ba2340c2790579)) (q (w 0x1b9c2d586c1898e 0x1ba426386e68b57 0xdcc03884fa8d8b 0x1b2e19784de8d93) (w 0x2672366c4b50fbd 0x12d44ac46e98116 0x250e15886829187 0x23c34182b10da5))) (q (q (w 0x26de1d2808d129b 0x97a2d3c5670b4d 0x21fc1d249e984f6 0x32c12f487f8a5a) (w 0x27324f8c27913df 0x47c34149f3860e 0x1886310858293eb 0x260a4fbc0cd1375)) (q (w 0xe3c2804983871a 0x2544ce49f989f6 0x27f644f83fc93f7 0xc724ffc11d0d05) (w 0x28061a1833d007a 0x136c27081ab11c1 0x280e143856a91c3 0xafa502c3010681)))) (q (q (q (w 0x26a43204a07916a 0x215c2a64a098dae 0x282e035837290af 0x16fc506c7d50239) (w 0x9ec508c2bd141f 0x1f9250ac0d91427 0x98250bc27b0fc2 0x286606c827b132a)) (q (w 0x14be16087ef0a5d 0x22ea50dc4db08fe 0x287600780110016 0x73450fc35309f9) (w 0x288e06689909443 0x4dc09a86410cc6 0x268e4d184da944b 0xd362c283c50699))) (q (q (w 0x1a9e42582a30d4d 0x198c13d80e70da9 0x289e11b899f057a 0xaf2514c4a50a8d) (w 0x227c1d24a2b8b8e 0xd641e2808d07f2 0x46c2d68546945b 0x24f40428959094a)) (q (w 0x33451686dd1396 0x4bc09b86830c82 0x16ac3768505071a 0x1bc421a866308b2) (w 0x103421086df0866 0xb941c986ef0fa6 0x9ac1fc45ad8dca 0x24f405282bc945b)))))) (q (q (q (q (q (w 0x28b41ac86dd1396 0x18dc31885c710b6 0x16b436b88b50a96 0x16ac3768505071a) (w 0x10cc37884350cc6 0x1bbc20684210dbe 0x29637282e50726 0xfe22d6c08f10fd)) (q (w 0x1b5c135899f0852 0xd641128459058e 0x1a0c3ec899e90ff 0x9ac16381230dae) (w 0x27ac49e8459010a 0x14f4112887f0dba 0xe3420685ab0dda 0x10cc37884210dbe))) (q (q (w 0xe5c1c984350cc6 0x29605286e505ca 0x1b94123824d1439 0x26444c983f890ff) (w 0x4dc3418641019a 0xbdc1a1493d825e 0xc744f5c03d000e 0x139c1fc4a2f939a)) (q (w 0x114a518c54b0c52 0x223c1604a33814a 0xf1411b808d074a 0x4ac36b86410d06) (w 0x2282447c1350266 0x1b540458a3583aa 0xa8432086d313ae 0x275e09b884b0546)))) (q (q (q (w 0x105c47ec28911f9 0xa3c2ac4a378a0a 0x12f60d284bc851f 0x1b5a51cc49d0946) (w 0x2341a64a3b946e 0x4bc3418359144a 0x115a1a6c1370c82 0x8cc2d64a25814a)) (q (w 0x16fc43e89b68b5b 0x8dc2ac8273057a 0xd3451d86d70de2 0x28941ac888f0cc6) (w 0xf941ca86dd0c82 0xb9451983bd07a2 0x1bb437780a50dca 0x2344df488f8b56))) (q (q (w 0x246429649b7878a 0x21f42e38623057a 0x173c3064a258bce 0x28f60cf8a3b8952) (w 0x22ea51fc47909d1 0x172445d4a41807a 0x1eea201c403101e 0x115a4bfc97f1012)) (q (w 0x289a4ebc0c913ae 0x275c36b823710da 0xc6c48d86f10a0a 0x16fc4d4431b880e) (w 0x1b124d4c7d510db 0x19044bf831b1012 0xef41c583e5072a 0xb9444786df1466))))) (q (q (q (q (w 0x1bb437780a50dca 0x32c08e40a58b56 0xb941f18a328637 0x5ba052c0a50dca) (w 0x10222eac5690baa 0x14642aa488f8192 0x275e1878a3892ff 0x14f2513c353076d)) (q (w 0x33c5184a338a06 0x105c1fc4a31882e 0x81c2ad4a39819a 0x81e10385209487) (w 0xeea30bc6170bdd 0x12b44ac4a458046 0x1554103855a948f 0x2926194849c840f))) (q (q (w 0x1b5a50ec6e51439 0xb5c1af4a4b912a 0x10344e4855a85af 0x21dc19b83a286bf) (w 0xcd41fb49c98bde 0xb9219ac3591392 0x25ea4e4c43d087e 0x2936103897b8726)) (q (w 0xee41d9806b06ed 0x152c0cf84a8949f 0x11fc4794a518a8e 0xfe2479c5290a8e) (w 0xbec26d4a5386a6 0x295e16086d694ab 0x296628a836509f1 0x77a52dc51709f5)))) (q (q (q (w 0x297637282e506d2 0x127252fc0e11175 0x2952530c4ad061a 0x250c4834a638956) (w 0x251c072844a9287 0x299e4e2854a94cb 0x29a615e8853089d 0x29462e7860d14a1)) (q (w 0xc5416c82db14c9 0x251a532c36b03be 0x25408f4a6b81ca 0x142e285844e94db) (w 0xeca537c2791129 0xbf441b4a7194aa 0x29d60e6821694e7 0x29c62558a7314e1))) (q (q (w 0x22ea53bc4f10aad 0x1ca53cc0a30132 0x29dc2f84a7b80f2 0x1024037837494ef) (w 0x108c186894f14fb 0x4d422b4a7f85be 0x13f406488709503 0x2341d34a83880e)) (q (w 0x2a1e0428a26950b 0x23ce44587ed11e5 0x28b2544ca7308b1 0x12d41034a2d913a) (w 0xfac4f083a49517 0x2a1c1fc49e1877a 0x2a362558a1a950f 0x10ae217842b05c9))))))) (q (q (q (q (q (q (w 0x1274251832f0979 0x163c2cd8188885f 0x163e25a8554897b 0x22ea2cdc2250581) (w 0x941db8a8f814e 0x2a4e24c84da9523 0xb9254ac4ad0939 0xf4c1724a97890a)) (q (w 0xfc0ca4a9987ba 0x166e2e3859a9537 0x2a761f783e705c9 0x259a54dc26f1535) (w 0x136a54fc2db090a 0x29f42024aa1895a 0x12cc468855a94fb 0x2a8c54d84a29547))) (q (q (w 0x2a8e07084069537 0x26ca552c2970ab5 0xa342ac49b3861a 0x2a6c2044aa78a36) (w 0x2aa621284529537 0x2874555c17b09c1 0x46a556c4db095e 0x8ec29e4a87950e)) (q (w 0x2ac614d855a955f 0x90429f4ab38966 0x13740bd853e956b 0x72a55bc4ab090e) (w 0x10342294ab98342 0xb6c16f80a49577 0x2afe22f849c957b 0x148a560c32913a5)))) (q (q (q (w 0x2872245c48b02b6 0x2252291c2990536 0x3643414ac384f6 0x10545598662958b) (w 0x144c5574ac7881a 0x2b261b88500955f 0x180a565c88513b1 0x22c08d4acd8fd2)) (q (w 0xcbc1958404959f 0x2b4e206888e95a3 0x2ab256ac2830579 0x2ab629c853f0a26) (w 0x276256bc4b70aad 0x221456cc2e5096a 0x1b2427c4adb86d2 0x2b763f485f28d93))) (q (q (w 0x202a56fc3090679 0x2a543e94ae18602 0x28c2571c30908be 0x2b8c54c4a318502) (w 0x2b9606386db0dca 0x216c1d18ae107ed 0x25a64b48ae790fa 0x1b741ac86db077a)) (q (w 0x2ba637680c715ca 0x275c21782df14f9 0x2bae18789cc93af 0x102c064812713fd) (w 0x162c43e83a306a6 0xb9c22786030bf2 0x31c36d833d0682 0x2b9436e83bd13ff))))) (q (q (q (q (w 0x1b6c57486df061e 0x2b9637086c5018e 0x2ba619e82f91399 0x1b12576c38b1011) (w 0xc1c53e4aef95c6 0xf9c18482e495e3 0x15c2ea43e787de 0xfdc1fc801b005e)) (q (w 0x230200dc3a50746 0x208c3418935014e 0xcf41a082ed05ca 0x2a44341402f8dca) (w 0x26bc1fb80d906a6 0x216c01783010626 0x113c30185f90b16 0x65202bc0c70db6))) (q (q (w 0x116c45d45d5834a 0x20b425186410326 0x1724176845f05ca 0x23aa0c9c6e5067a) (w 0x7440b3816d050e 0x25f43128219057a 0x1b9c0428a790c82 0xc4c1fb8353076e)) (q (w 0x35c06981930602 0x1b4c34186d7150e 0x216c15482ad0542 0x1b542e3858b0b62) (w 0x113c02b86030bf2 0x1b6c35286d90dc6 0x1a0a02bc6ed018e 0xc41314193951e)))) (q (q (q (w 0x29442eb84e7060a 0x26941fc831f0d6e 0x29c49a45d781b2 0x1b8c04285d70d06) (w 0x175e06386db0db2 0xd9c1fc89351589 0x222c2eb83b706a6 0xbc2c185b5113a)) (q (w 0xbb4172837b0682 0x1b9406386db067a 0x175e28e853c805f 0x18960e3887f143a) (w 0xec36a82ad00a1 0x117c26084a3005e 0x1bb41a085c90dce 0x1b6c3628ae3091e))) (q (q (w 0x1f54416402f818e 0x29e4320897d04ae 0x31c36d8313076e 0xab434182a90da6) (w 0xee2416c2a10dae 0x1b523f9c2f10fe6 0x29c34189a5105a 0x22ec1b383b7010a)) (q (w 0x1f4c54f82e50fe6 0x2b8c01783010626 0x31c36d86e50d8a 0x14644ba402f8de2) (w 0x12c425582e5105b 0xcf4176845f093a 0x20b616d882c90ff 0x68428c82670329)))))) (q (q (q (q (q (w 0x137c242849f05ca 0x117c3e988370956 0x1b94571887f0626 0x31c36d802f0d8a) (w 0x21fe1c782e4805f 0x295a017cae5005d 0x140c29e8225049e 0x24d625985569183)) (q (w 0x294252bc35910b9 0xd3c36c86e31182 0x295c1e18641091e 0x216c1bd85c70c62) (w 0xc241fb82e50be6 0x1bc454f89cd0602 0xd6406386db0dca 0x1b9c26087d30dda))) (q (q (w 0x146c13346e38dba 0x6841898a1d032a 0x2adc24f849d09be 0x31c36d86e30956) (w 0x2b9401787d308be 0xcf2017c6c50dc2 0xe3c40442678622 0xb7c57846e3872e)) (q (w 0xdb4137840a9183 0xd0401d88bb032a 0x128c0d28a518fe6 0x1b74362830f093a) (w 0x295e36f80c70db6 0x29f429c854f12cd 0x273419e82db05f6 0x1b9422f830f093a)))) (q (q (q (w 0x22144bf82e494fb 0xe7c53e86c092ff 0x1b7c373845f14ae 0x2b9401780c70db6) (w 0x275e18789d6805f 0x102242bc8b510ad 0x47c0c948b58856 0xd4c1dd8085003e)) (q (w 0xd644b4419387ee 0x29f636e88cb14af 0x27d6042812913e9 0x2a1e17284b1040d) (w 0x17f200dc3590035 0x23ce22785fb11e6 0x2a3e3768505077a 0x1bc42558a7312b1))) (q (q (w 0x2a4637786e5151e 0x2b1616d82ed149d 0xc4c571c7db0945 0xd9c4f6805695cb) (w 0xb943788ae51176 0x1fcc4ac84ad0956 0x31c36d86ef0dca 0x2a445628a9108be)) (q (w 0x29f436f80c70db6 0xbc37086df0fa6 0x15e06386db0dda 0x1b724f6c39315d9) (w 0x1b6c18788cb13fe 0x2a3c52849ff818e 0x12bc25586f1061e 0x1b8422f849d0946))))) (q (q (q (q (w 0x15c187802f0dde 0x27fc4ea80c70db6 0xbe01786e100ae 0xf341dc8a790c81) (w 0xc2454a4057877a 0x1024037840293ff 0x113a201c30f1012 0x14142a549cf939e)) (q (w 0x1fee3fd844e94a3 0x110a017c02f0d89 0x32408e4a7985b6 0x2a3e1ac8ae694fb) (w 0x2a461a9849709dd 0x21a54ac2ed03bd 0x187428440878552 0xca44a94aed8b9e))) (q (q (w 0x151c28186c895e7 0x299452f844a95eb 0xcfc20582d905b6 0xdac18781df1012) (w 0x241e48382c0867f 0x297e0fb838715d9 0xeda532c3130681 0x13e257bc36f0152)) (q (w 0x297c2a34af98a22 0x2a541d94a5f8a9a 0x2bee19584da952b 0xc240ef83ab0679) (w 0xf7457ec6e70d82 0x31c36d86e51532 0x12642528af495ff 0x121457484db061e)))) (q (q (q (w 0xb9c56f4af585b6 0xd4c1c583a305ca 0x21f44458af503be 0x1b7437285f90bf6) (w 0x19041f38ae895eb 0x1b743728af51312 0x2bfc06386db0d82 0x275401786e10dce)) (q (w 0x121447043e78de2 0x1fcc3084af585ca 0x2a541b7802b0942 0xfdc18089250c23) (w 0xd4c22785f910b6 0x1b8419f8a950dbe 0x2c061b783b695ff 0xbc3738aff0d81))) (q (q (w 0x2bfe1f380c70db6 0x1b724eec2d913b9 0x29741a986df12d2 0x2774556848503be) (w 0x2bfc36280c70db6 0x275401786e107ce 0x1214189861087cf 0xdbc3f98aad1176)) (q (w 0xef445dc6c5152a 0x25a606386db0dde 0x14f436b859b0be5 0x1444180862507ee) (w 0x27341a984df0dbe 0x77c0158a5d05ca 0x27745568485090e 0x1b1406386db0dca))))))))) (q (q (q (q (q (q (q (q (w 0xf9c37783bd12d2 0xf9e4ea86ef005e 0x155c13982c31495 0x1b9454c84b509be) (w 0x117436442c3877a 0xb7c4ee89f30b37 0x25ec172462585b2 0x1b5a4b4c4ab14e6)) (q (w 0x8941628989159a 0x23241f7853b0c82 0x117427c42c5890a 0x25a4172838b12f7) (w 0x143c16186e50c4a 0x143c16186dd058a 0x1b6a161c0c70db6 0x77a162c0c71176))) (q (q (w 0x13e245dc91b071a 0x22ec22e831d15b6 0x18944e682e513d6 0x1214162850f0dca) (w 0x1b6c161850f0a72 0x1b8437783e7018e 0x2bf2161c9d5005e 0x31c36d802f05b2)) (q (w 0xb941b281de858b 0xc040c943e78dca 0xbe41a1833d007a 0x1b0419f86df07ce) (w 0x17e42c5885b0dce 0x1b84162844f0c06 0xef406386db005e 0x1b5c15489068327)))) (q (q (q (w 0xbf454989e4858b 0x2b9c1a981df05b6 0x1b6c372830f0dbe 0x2ba436083bd018e) (w 0x1b8422785f90dce 0x31c36d89d5005e 0x149c0c986dd077a 0x125412e41938586)) (q (w 0xf9a19fc27b0a9a 0xcf21f3c6110612 0xbb43f983431482 0x1b0454a836f07ce) (w 0xf9e06386db0dce 0x792246c32b0919 0x1a9c08f461183f6 0x9ec2a546a79096))) (q (q (w 0x241e57d88e09177 0x279a246c48d12b1 0x1b5c34188990562 0x36404a89329133) (w 0xc3c08e811f0dbe 0x21c15f4933867a 0xb9c1d380950da6 0x21c49986c0810f)) (q (w 0x1b9c35386d71132 0x171c06386db0de2 0x17e443e86030b16 0x149c46586dd089e) (w 0xbc370819307ce 0x296417240878586 0x256401584b508ba 0x1892015c5270dca))))) (q (q (q (q (w 0x31c36d84b51346 0x15620c9c5271196 0x29bc1398663087a 0x145416286d5057e) (w 0x1a9c36b819305ca 0x162c2e386dd0dca 0x113c2fe87ed0c06 0xae293802b1196)) (q (w 0x255c4b4836b1401 0x180c2c589f50772 0xcf401e8057089e 0xb6437282ed0686) (w 0x15e06386db0056 0x1b6c54689331285 0x1a9c36286d7018e 0x232c22786030b16))) (q (q (w 0x15e02b86dd0a4e 0xbec37388370d81 0xb0c043802b00ae 0xae01786e113aa) (w 0x6a017c32912c9 0x113c2fc887d10b6 0x15e06a811c8037 0x1b6c015840d0805)) (q (w 0xc042e44087818e 0xb0e1b88aa28327 0x1b9c043c0870d81 0x1b8437884130dbe) (w 0xe2c1bb42c58056 0x127c189819487cf 0x12ac563835f093a 0x117c4ea86c106bf)))) (q (q (q (w 0xb1437086df0dce 0x17f606386db0056 0x982312c2df1515 0xc3c54d46a784f2) (w 0xb14015840d0d82 0x117c06386db0bfa 0x122441b45fd8dce 0x156c278852303be)) (q (w 0x10341af84ab1236 0x1b7c4ea84150cc6 0x1b8401582c50bfa 0x21c36280c70db6) (w 0xbbc1a1402b8dce 0x77e1ac83a4810f 0x222162c3590745 0xaa437386d308ea))) (q (q (w 0xe6436a85850fda 0x23437789a5023e 0x2682044c6dd0d06 0xdbc1d9435f8a0a) (w 0xd644df452385da 0x2bbc4ad45fd811a 0xac27285fd0dba 0xef437280c70db6)) (q (w 0x2344d4811e8dc3 0xfa41eb86ef0dba 0x1b7c37086ed0b56 0xe62370c6410056) (w 0x1b7419e808d05ce 0x1b944b083d9060e 0x201244cc683077a 0x226437782370a0a)))))) (q (q (q (q (q (w 0x1b5c0958453077a 0x115c0998641026a 0xbf447087ba900b 0x1bb42d5840305b2) (w 0x1b5c34186e1100a 0x115c09a812b0266 0x31c36d802b08a6 0xd642d646e18de2)) (q (w 0x45442545ad8a0a 0x13fc1a98ae6900b 0x73416085250b7e 0x72c48086d702b6) (w 0x13842578499100a 0x16b437687d309b6 0xac4369808f0466 0x1bc436f840d0112))) (q (q (w 0x190437782fd077a 0x25844ad86dd134e 0xcf418084271402 0x10e4052845905f2) (w 0x1b6c0158abd0dc2 0xea227fc6e5018e 0x9c22d6c3f7113e 0x136c189849b104a)) (q (w 0xd6437687d311c2 0x2344d286d50b5a 0xbb417d82ef0dba 0xd041a1830105ce) (w 0xac05280c70db6 0xddc1da42ef8c82 0xbb40838009003e 0xfdc57083a8876b)))) (q (q (q (w 0x160c2c2889d10ee 0x1b740468359023e 0xac55e84e5076a 0x1a0c36f80c70db6) (w 0xbb43f981068937 0xaf414181d6900b 0x1b4c4be85a5133a 0xd6c06b82a9000a)) (q (w 0x26941fb83fb0daa 0xcf40838301002a 0x31c36d86a50db2 0x1f542df8583113a) (w 0x1a0c320808d023e 0xf1455686ee800b 0xbec1cc87d311c2 0x1b74046800505ce))) (q (q (w 0xbbc24d86ed100a 0x4cc36b86830c82 0x4d408181050256 0x29436f84ff08a2) (w 0x1b842068439084e 0x1bc406386db0056 0xd0418487ba800b 0xac1ec8580802b)) (q (w 0x28b42f041058dca 0x41436e8359058a 0xb64102832f05ce 0x116422b83bd0892) (w 0x31c36d802b157a 0x198c37886df082e 0x12b436042ef800a 0x256c3e981050dce))))) (q (q (q (q (w 0x416372802b07ae 0x2b9c36b85bf140d 0x41436e8359127a 0x31c36d802b077a) (w 0x198c37886df082e 0x2afa082c2ef000a 0xca42f286c509ca 0x41422980050892)) (q (w 0x982082c02b157a 0x298436042ef90be 0x256c3e986e708be 0xd6e27286e50056) (w 0x126e19e830f0f75 0x1eea27fc0a505f2 0x13fc272802b14fe 0xd6c06386db0056))) (q (q (w 0x261c47044ff820a 0x160605282fd05f2 0x13fc2c0842315e1 0x1b6c0158abd06b6) (w 0xd6e08284e5018e 0xbb419e83ff0765 0x108c05280c70db6 0x275c3dd44ff8056)) (q (w 0x114c27f84e508be 0xd6c01580c70db6 0x215c36b45a5820a 0x13943728a9e8bc3) (w 0x4b42e38a088d4b 0x151c3f38637025e 0x295422f84a50946 0xc3c2e4833d0682)))) (q (q (q (w 0x1bbc362850509ca 0x108c05285a50d4a 0xd6c22c8453081a 0x31c36d802b020a) (w 0x49404441058de2 0x19041a1833d0602 0xfa41eb83eb05f2 0x105c2298457077a)) (q (w 0x1b6c55e86df0892 0x1433186f1018e 0x41437685ab05b2 0x160424d40898056) (w 0xb6406386db05f2 0xac08286ed0b56 0x13fc044435b8112 0x126e015835b08a6))) (q (q (w 0x1b942428aad15e9 0x2341cc44ff85b2 0x4bc3208683078a 0x12942f086dd026e) (w 0x1bc419e82e714aa 0xffc22e89e48733 0x13fc3778399061e 0x16ac002849b0fa6)) (q (w 0x116408286ed0112 0x2af41ad8453081a 0xac06386db0dca 0x22617683b2800b) (w 0x494341410586d6 0x190400a835b8bfa 0x1443484570dba 0xac06386db0dca))))))) (q (q (q (q (q (q (w 0xfa44b083d907da 0x561de802b0dca 0x115a1ccc869150d 0xfac32083bd06b6) (w 0xbe41a183d70dba 0xd6e06386db0056 0x21dc1d289e11299 0xd6c20683f70bde)) (q (w 0x190419e83590602 0xf5c1f582f90dba 0x31c36d8abd0732 0xef401580050dca) (w 0x280200ac6ed002a 0x543dd435b85f2 0x277c36240158dbe 0x1b9455e83e907b2))) (q (q (w 0x126e06386db0056 0x1b9405288690c49 0x29624d802b000a 0xb6417c8a731401) (w 0x1b6c00a80a50937 0x236a00ac005018e 0x12dc1ac8541127a 0x136c27086dd0a9e)) (q (w 0x1b7c3768485158a 0x198c434840d08b2 0x1b9400a84530876 0x1b6c3e980050056) (w 0xed436e40a5818e 0x6840e5834d025e 0x137c22f8343093e 0x20dc255848905f6)))) (q (q (q (w 0x21a422c86ed0dbe 0x1455e801508a6 0x1b6c3e9802b0dca 0x1b1405286ef018e) (w 0xb644b4835a802b 0xfec2f68682814b 0xd0c180826b024a 0x1b7c41b82fb067a)) (q (w 0x10ec331840d08b2 0x16ac3e980a508a6 0x31c36d86e5002a 0x1b22135c0050056) (w 0xbb452a845d0a9e 0x294229826b1402 0x542d582d90fa6 0x1b9406386db157a))) (q (q (w 0x1b1200ac02b000a 0x1400a84250806 0x1601580c70db6 0x21a200ac51b0a79) (w 0xae22c845707d2 0x1562052c2c70a7d 0x93429f40c78a2e 0xd36196804484d7)) (q (w 0xee21adc0cf07f1 0x104c56143b585e2 0x13fe0c884a08807 0x1bfa2c0c41514dd) (w 0x8dc38545a58696 0x1786140854c8b57 0x1bf22f7c63311f5 0x1241a04633861e))))) (q (q (q (q (w 0xf3411b8a688cc7 0x1a963f0811c8d07 0x1b0606880d50ad1 0x152a11ac23515a9) (w 0x7d614182bd03ea 0x1b1606980d70acd 0x10d621c843505c9 0x10f449c46d588a6)) (q (w 0x4400786a88daf 0x133438146df8e02 0xd0c0de84e08dc3 0x1b8437c82f905fa) (w 0x133c36984c10e0e 0x130438146e58e06 0x131c38146e78e0e 0x6f426f46ed8e0a))) (q (q (w 0x141420988f28ddf 0x1b7e00586de8de3 0x14c422f8a491235 0x1eee41b84ab12d2) (w 0x133c24f81b90da5 0x1f9e26f870308be 0x104c19a8a570df1 0x258454c86ff0df6)) (q (w 0x1eec38687e7095a 0x1c2437683bd0e02 0x1bc61de86f0866b 0xb141fb83390df1) (w 0x18c443e885b151e 0x1a1219cc3590a8e 0x105c332812b0bfa 0x115c32186fb0672)))) (q (q (q (w 0x1bc437f89a712b6 0xb9438683930a0a 0x1c0425284ad0956 0x1c2437686e5077a) (w 0x1c0419a870b12b2 0x1b8437c43358dca 0xcd437e89870673 0xe2c27c43358dda)) (q (w 0x126426f45fd872a 0xe541c584f9037a 0xcf41a1830905ca 0x1bb419a86e50e02) (w 0x133c36984cd0df2 0xd1219ac6e70e06 0xe2c1b946f18092 0xb141ac89fc8f77))) (q (q (w 0x1a14379870901b2 0xef415982ab0bfa 0x1c0a3f3c33505ce 0x6e426f4805899e) (w 0x1c1c36984ad0942 0xc2438184c1099e 0x172418087e690af 0x117c17b84cf0da6)) (q (w 0x27b437e83350e06 0x1c04372885705ca 0x9ec34147e78df6 0x1c3437a86f30826) (w 0x1b4c4b482a50556 0x1c2c26084cf0e0e 0x2a6438186ff0c86 0x1bf43f3895b0fee)))))) (q (q (q (q (q (w 0x1b9442b82e513da 0x2a1432147e78e02 0x1c044ad89a70df6 0xcd619a82e7077a) (w 0xcd437f84130bd5 0x36412f85b9073a 0x1bd437981cd04f6 0xa9415584fd0d0a)) (q (w 0xe2c1ca83bd0566 0x1c3438086e505ca 0x1b4c260870712d2 0x1bf43f38703099e) (w 0x1c0437282e513da 0x12542a4433590ae 0x12561c9894a873b 0x17ae204806f0809))) (q (q (w 0x1bb2372c2990ab1 0x9ec1af4335866a 0xcd619a833886bf 0x282a3f3c04f0685) (w 0x1c0436f48578716 0x43c03081128dbf 0x69c0d5855a80c3 0x1aa44128ac89133)) (q (w 0x19c40786a8913f 0x23ce066811c9197 0x25d2480c885080d 0x137a245c9670916) (w 0x241415f49338382 0x249e1168926920b 0x79249cc0690291 0x140427c893d83fe)))) (q (q (q (w 0x252e17c82f49287 0x14024a6c3bb076e 0x7fc280496786d6 0x14024bac36b09f2) (w 0x25d61b5897503ca 0xee24afc96312bd 0x25f6178895d0716 0x175625185d50939)) (q (w 0x257e1db895712bd 0x4024c4c30f0945 0x268e12f85b90afe 0x15642ab832f0885) (w 0x16de2db84ec93ab 0x1282276c1d509d9 0x1eaa4ebc301094a 0x75410a49e1918e))) (q (q (w 0x27d61d5834293cf 0x118616a846111d5 0x11b4475c4db0f4d 0xee24fec95f08d6) (w 0x252a503c2fd05f6 0x252e1dd83b70046 0x23d2504c38d06e9 0x28b612e8a0b8b66)) (q (w 0x290617283691201 0x292e47082fb0685 0xbda52bc2fb05ed 0x269c22c4a5d85f2) (w 0x29be24284da94d3 0x29fe24f832b0945 0x19aa542c0950749 0x2a1e389868d0196))))) (q (q (q (q (w 0x1f4a545c4af093d 0x2c2fb4a8d8556 0x1ab2547c7a9001e 0x2a4e38e800f0016) (w 0x2a4a54ac34b0e25 0x3c2de4a938022 0x1a5c00886970016 0x1ccc1a5872c9537)) (q (w 0x1fee3fd852c9547 0x1482556c38d06e5 0x2a5438c45219262 0x2a561a587669263) (w 0x127a55ec4b71265 0xcc402244b38966 0x147e290851e957f 0x19f2290c34b1225))) (q (q (w 0x1e1a489c413082a 0x12ac26e43498692 0x2b561b7894c958f 0x243254aca950f35) (w 0x138a491c9230a42 0xd2c3ab4adb8a66 0x2b9e1a5876495c3 0x244c337841d0f19)) (q (w 0x2bbe28785569227 0x287a2f1c5e303bd 0x2b843be4a1f8a06 0xb6416d844895c3) (w 0x233e48988ce95e3 0x244e1db80250161 0x2bee0e181c11535 0x137257ec18d1515)))) (q (q (q (w 0x13cc22f4aff82f6 0x12ac521891a9607 0x2c1602080f09487 0x2c1e28d828d0aad) (w 0x1a64584c4c70d35 0x2c3658384ab1617 0x1a32587c4871555 0x11f434c4b118696)) (q (w 0x3dc43e8219074e 0x18f4116808f04ae 0x12d454c8a9d0d1e 0x136c34283bd0d2e) (w 0x1382589c4870552 0xa843444b158386 0x14fa589cb13162f 0x121c5898aab9556))) (q (q (w 0x2c2a586cb0d1536 0x146c29c4b13956e 0x2c6e2be81009633 0x9e406782bd0b82) (w 0x22144e486910cc2 0x91c3448559081a 0x146c34b82250402 0x12ac2ab4b1d890a)) (q (w 0x2c6458e853c963f 0x1a1c5898a9b0a36 0x1b344b04b13961a 0x246c58446cd8d2e) (w 0x1a22584c6990a62 0x12d42ab82910b02 0xe4c348866105ca 0x1a4c58488851392)))))))) (q (q (q (q (q (q (q (w 0x12142988a9b0d9a 0x2c343438697090e 0x2c2a298cb13077a 0xbd2298c531106e) (w 0xbd61bb8a4f0012 0x156a366c4130d21 0xd642d64a4f881a 0xf041e286508b5b)) (q (w 0x19741e187989613 0xf343264b099612 0x1c40f44b0d8ed6 0x1de2589c1ff09ea) (w 0x1e62584cb09161a 0xf0c3aa4ae795ce 0x184c2a44b0d8c96 0xecc17d89ca8c27))) (q (q (w 0x156c01a8abe9633 0x24f201ac10d0226 0xedc27c80690442 0x44e4fc85fd06ca) (w 0x1382110c2d91495 0x167c2ec493d890e 0x292e0c084a08bb3 0x116258ec42708ad)) (q (w 0xf5c24a4b2192b6 0x215e1d68856892b 0x12ea1a6c0370699 0x4431744bb88da) (w 0x2a7e16e8a9e8c5f 0x8120a1c14308c1 0x22fc4f2420585be 0xb5e16982d688c3)))) (q (q (q (w 0x2bb2416c2e31059 0xb644f949e588ce 0x2b161ee8ac493e7 0x13ea549c71d1525) (w 0x2912576c9f90a4a 0x240784a45803e 0xa2446f4b23800e 0x2c9e2068406964b)) (q (w 0x19aa594c30f0681 0x11b42f84b2b8696 0x2cbe23482e1165b 0x2cc6235846d09b9) (w 0x127c24e80430329 0x13402485bc9667 0x2cde02688e2966b 0x181259cc28114a1))) (q (q (w 0x1eac005800f0022 0x1eae18785c88c0b 0xeda59dc4b709bd 0x19c0794b3d871e) (w 0x2cfe03380b081e7 0x137a588cb110d25 0x147c56b4b418956 0x10e44ad451f896e)) (q (w 0x3c008814a95af 0x1f0a5a1c4690016 0x1e2a5a2c7c70a0a 0x1c2a5a3c67b082e) (w 0x6ec1a04b498a0a 0x2d361b584f89697 0xe825a7c36b0049 0xbe44a943a1862a))))) (q (q (q (q (w 0x14f24a9c3b70776 0x2c9a5a8c5190726 0x287c2a54b2786a6 0x7242704a1f87f2) (w 0x2d56260869896a7 0x13aa5abc1d5042d 0x10c4a346138c26 0x2154528403f807e)) (q (w 0x16dc1314b59857e 0x102420280c906a6 0x3c00580128b6f 0x51a5adc7a30022) (w 0x1aca5aec0110016 0x1d6c008800f0016 0x24f60e4893c8d67 0x2d7e28c88a505c9))) (q (q (w 0x156425a8b5105c9 0x13842428b5f0aae 0x14ea5a8c52713c2 0x1ec25afc55709b2) (w 0x19ba5b0c4cf0996 0x4744118b638196 0x2d7e5af8b5096cb 0x2d6c0e384cb1439)) (q (w 0x3c0058147122a 0x11bc28d8b430022 0x71c49e82a516be 0xa9450e493d96a2) (w 0x24545ad84cb143b 0x3c0058b43028e 0xa5429389e10022 0x136a148c93d0522)))) (q (q (q (w 0x19d24f0c46b08da 0x97412f81870196 0x2d465b285830b6a 0x121c29d855109c5) (w 0x72614881c9127a 0x2d8a148c50f0a75 0x12dc50e493d81b2 0x132c0e4824d048e)) (q (w 0x91c25584b716b6 0x17a25afc1c9049a 0x133c3cf4b63899e 0x91c5b1800b16cf) (w 0x3a5b1c1c9049a 0x91c1268b6316ce 0xb2c26e4b638392 0x2d7c5b1801108d6))) (q (q (w 0x155c0e48247049a 0x2d7c5b1801108de 0x28740e4824d048e 0x9360e4824d048e) (w 0x137a165c9650049 0x22c3264965838e 0x2b6c2ab4a1d812a 0x93414a81c70392)) (q (w 0x36433041c996be 0x334333424d819e 0x190c04686fa95b7 0x22c32a4b5f943a) (w 0x2c2f4416b82d6 0x2d8e3cf800f0022 0x257a547c011151d 0xbf43e7495f86d6)))))) (q (q (q (q (q (w 0xc4458c47cf85f6 0x2d3c27e80690292 0x1f3c1728af3072e 0x101c4b1895f128e) (w 0x10ec2294b6786d6 0x2dae04a821896d3 0x12ca5b6c0cb159d 0x1f5c4dd44b3831e)) (q (w 0x2dc611682bc96df 0x1c124823b0161 0x264c51c4b73801a 0x13b61ac84ec9473) (w 0x2dd6237846b0a71 0x2dde26884cb0ebd 0x21125bcc069076d 0xbbc1fd4b7b825a))) (q (q (w 0x1dcc25f877485df 0x2dfe55984b716fb 0x116409a88fb0e5d 0x208a5c0c33d05f2) (w 0x16fc3478b838faa 0x109c5c0812b0ed2 0x2e0619e82f908b2 0x171c47d82c90e5d)) (q (w 0x19b4140854d0c6e 0x103452a84a51702 0x138417c845908a6 0x1dbc19e82e505f6) (w 0x2e1620c85ce9703 0x280a5c3c30f1179 0x16fc47d42838506 0x106c20c85d09407)))) (q (q (q (w 0x2e1620d8b849713 0x15225c5c8830581 0x166409e48dd91ba 0x19b200cc0190ac6) (w 0x104c20e87690586 0xc3c2f54b8d881a 0x3942e4884c971f 0x3542af4b918812)) (q (w 0x1cbc13d8a2c9727 0x1bec3bb81d5172b 0x2e661f6853c972f 0x22f45cdc1bf1651) (w 0x1dcc0c08a190ed2 0x115a50cc68f0e5e 0x131c3b84b9d8266 0x286638a8a19173f))) (q (q (w 0xc3c3b480d9135d 0x2e345c84ba18602 0x2e362098769081a 0x1bbc4ac8a550685) (w 0x10745c6866c8ddf 0x2e8425084a50a9a 0x16fc2e0885b1116 0x2e025c6c27b057a)) (q (w 0x15225c0c9cd05b6 0xd4c06c83fd10c6 0x13ec28087690a06 0x2e041808499061e) (w 0x1dac4ee86ef094a 0x9ec3b788bd171a 0x13043b846ef8d1e 0x220c37788638eea))))) (q (q (q (q (w 0x10a44f146ef8e5e 0xc3c2068769057a 0x25845c084530602 0x1dbc5c6876b13ba) (w 0x13043ba88bd04f6 0xc242504b818ee2 0x144454b4b8d895a 0x2e3454e853d0a7e)) (q (w 0x2e04112822d0c9a 0x1dbc26088bd0eea 0x12bc4994b818ee2 0x1dcc5c0868e9723) (w 0x1dcc39786fb0dde 0x97c2d98a028ddf 0x128c187876901b2 0x75413d845f117a))) (q (q (w 0xc342504b818eee 0x2e04397430d895a 0x1a3c5c0c6fb0ee6 0x2aea377cb9f0dde) (w 0x28643774abb877a 0x2e0c47a46ef8e2a 0x15c44114a1984f6 0x2e0e06c825f0b72)) (q (w 0x27e628089f906e5 0xb5a377c2b30ddd 0x287a5d0c31f06fa 0x279250fc88b113a) (w 0x3fc2a583250712 0x1bba07fc41d0a9a 0x91c29e4389854a 0x2e1c25046ef8a26)))) (q (q (q (w 0x153419f84a50ee6 0xd34088433f84f6 0x7940af81fb03fa 0xcfc20682c30812) (w 0x3242e0888b0372 0x32c33680d90ed2 0xafc2df85b304be 0xe240e6872f04f6)) (q (w 0x2e7c5c0433f8e2a 0x16cc12e833f0302 0xe240e682bf0b7e 0x1a3c38a872f04f6) (w 0x19b40658996867f 0x24dc0818808869b 0x40e18784a309ee 0x40c5d1cb9f0ee5))) (q (q (w 0x2e0c3b48b950302 0x1c540e6872f04f6 0x32c4734103917a 0x40c5d2c66d11cf) (w 0x1c54397827b039a 0x19345af89268207 0x2cdc06149278df6 0x10ac07288c9109a)) (q (w 0x128c27b8809126e 0x7f40fc8b950302 0x9ec493876f03ba 0x30e18781cd0e5e) (w 0x1c4072c0e1126d 0xe2438a80c303ca 0x2e0c3b481031746 0xe240e6872f04f6))))))) (q (q (q (q (q (q (w 0x2e6c25140c38e2a 0x22f4061886283fb 0x3fa061c68f067e 0x18c415e81f5045e) (w 0x16e42d9857f0b7e 0x19b4065841d04be 0x9ec37d87470186 0x73434784e50e5e)) (q (w 0x1da2061c7150712 0xd344cb80d9163a 0x1a3c08180c30ed6 0x1c541c481cd0e5e) (w 0x2e040c08b968187 0x1a3c38a80c3173e 0x3fe049855e8187 0x30a081c84116e1))) (q (q (w 0x10744d140c38566 0x30a0fac2810196 0x70c43140c3854a 0xa6414d8592867f) (w 0xe2615f872e869b 0x213a2bfcb3b10c5 0x1dec1a6884d8386 0x220c28188ec909f)) (q (w 0x27642aa84dd0ef2 0x23b624484e089bb 0x16fc42d8a5309f9 0x8943b482c101b2) (w 0x1564104840d0862 0x7042c9851700f6 0x42203dc33f069a 0x9e435241a98352)))) (q (q (q (w 0x19b4065872f0413 0x32c08049278d1e 0x822080c5c10afa 0x2d0422e49a38196) (w 0x1daa529c8831136 0x23bc3bc484f909e 0x213c2ac85030a1e 0x1fb43f287690862)) (q (w 0xb042df85c30faa 0x213e116877b0ed6 0x218a15cc7d90571 0x30c3bd871500f6) (w 0x117203dc68f0e5e 0x15562aa84fb0932 0x14ac3ba84810ee1 0x143c2a8877909ba))) (q (q (w 0x1da420485550a06 0x1da2240c0c901b2 0x283406c84810862 0xaf42df85c30fda) (w 0x294c43144818e5e 0xc3c3b944818902 0x10243b888bd098e 0x283406480d90ed2)) (q (w 0x278c0488ba089bb 0x1da406c87e507f2 0x13742068431089e 0x17143ea885b10a2) (w 0x13943b682bd0b7e 0x15641f789c889bb 0x894441850f0a7a 0x1bec3b7848109ba))))) (q (q (q (q (w 0x23b417244818e5e 0x218c26ec76f096a 0x145428b85518b26 0x218a2aac5590ab6) (w 0x220a476c54f09be 0xef456e82250a7a 0x13f41a989b107f2 0x10c43b480d911da)) (q (w 0x9cc2bf8555081a 0x2e72240c72f0902 0x12043b588ed8876 0x36420487688903) (w 0x4cc43349b18192 0x1c5403d848094a7 0x1ee061877b0d1e 0xcfc1a680c70b25))) (q (q (w 0x213c21d80c79132 0xcfe37d868f0ef6 0x40a1a6c57f0aa9 0x1dec37d834d04e6) (w 0xcfc5af864d0186 0x30c326868f16be 0x20f458441038e2a 0x17e41fc844f06a6)) (q (w 0x1f942c187d5113a 0x10ec3b4876b01b2 0x2d7c081840d0862 0x1a3c397871500f6) (w 0x1c5449380c30ef6 0x40e20a835a80f7 0xcfe06582790571 0x1432240c49709d5)))) (q (q (q (w 0x15643bd450d8702 0x5dc00c455584e6 0x14ac4138b5708ee 0x1ad43b687791106) (w 0x9dc37d877703aa 0x1dc200cc72f04ea 0x15c0a1417788f6 0x86c11580910126)) (q (w 0x140c275817713ce 0x1f5407b88d50aaa 0x1bec3bb81d50b7e 0x15e397827504ee) (w 0x2df20a1c84d0ed5 0x164a0bbc1c11566 0x156428d81770286 0x1dec02b82c11106))) (q (q (w 0x164a02bc72f04e6 0x1dd43b981c31486 0x50e0bb84c30992 0x1dec3b78a5300ad) (w 0x2a443b940578d1e 0x26c43b4830f080e 0x97c12e80c901b2 0x1d542df85b311aa)) (q (w 0x1cbc02b8143057e 0x1bec3bb81d50d1e 0x2e1c3b940578ef6 0x101c1a984ef092e) (w 0x32406c89b10ed2 0x16cc46a8a0d04ba 0x1bec47a877703aa 0x5920a1c7150e5e)))))) (q (q (q (q (q (w 0x16443ba84bf0982 0x164c0ba856309ba 0x13ac00c851b0a32 0x170c07b88d50fda) (w 0x6cc35a876d0b7e 0x9dc37d877703aa 0x66281872f04ea 0x15420bbcb8b0e5d)) (q (w 0x640bb851b0a32 0x9cc2ac855b16fe 0x30c3bd87150286 0x121c54e853e8033) (w 0x620bbc251096a 0x1a3c061871500ae 0x12dc2c9401980f6 0x1a3a0bbc76f02ee))) (q (q (w 0x1bec3bb81d511ce 0x64336872f04f2 0x15a00cc71500f6 0x97c065866d018e) (w 0x1dec15f85bf0b66 0x79202bc68f0e5e 0x1da41a682c30532 0x16fc2d9825f01b2)) (q (w 0x1dec38a8883057a 0x31e0e6872f0186 0x156414c817710c5 0x50c063850f13b2) (w 0x15c5d280c30ef6 0x1a3c39780c30e2a 0x156202bc019039a 0x1572063c1fb03fe)))) (q (q (q (w 0x57c0ff8111157e 0x79c006806d00c6 0x6c455f414383d6 0x3403680630222) (w 0x156c2798b131286 0x9e433681430ab2 0x1c5400c805704e6 0x6639780c30ef6)) (q (w 0x7340ea807b0eed 0x267202bc6fb0e2a 0x1bec3478b5f045a 0x15c00c872f0c9a) (w 0x10c45c187688033 0x121427040638d1e 0x19b4080838880f7 0x18e206868f00c6))) (q (q (w 0xf3a080c0d9141d 0x17e41fc844f06ae 0x208c2c187d5113a 0x5442e987af0eee) (w 0x220c117822b07de 0x1bec35a876d044a 0xb0439780d90172 0x10ec3b4876b0202)) (q (w 0x9d433684311392 0x1dbc031827704f2 0x18e206868f0e5e 0x10c43b481010581) (w 0x18845b64101845a 0x40433682790196 0x15c00c80630c9a 0x30c3bd86fb0e2a))))) (q (w 0x156200cc68f0e5e 0xacc00c40578a1e 0x18e2a785388033 0x175200cc2a50031) (w 0x1dc2061c30f15c6 0x64080c6dd099e 0x33 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1425454),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053922586415644778),(10,1139547609419415733),(12,117660227911766),(13,19109721485375914416294164928947306530),(18,118761685926023),(21,1139547610225057952),(23,1026942225236975816),(26,76472675504789026187223188),(31,1094495120404078731),(43,1139547611231649980),(48,8117414157133615882380),(49,9335174027911947329752),(61,136905372541104),(65,121508719665298),(67,113812943519879),(68,972895731106570441),(82,1121523865061171361),(97,8670987648569691291822),(99,139102986346675),(113,707150362641645626),(114,8670956118424497135763),(121,8043492070650799120522),(122,981886983952629915),(123,3383607),(127,963137299869344482792256454666),(128,14362722390),(129,12765583798204147130397),(130,8966104026902922125513),(131,932353986195079302),(137,1094498968695120058),(139,238046348001302),(140,3247018808625449877526),(158,10847144907794660253702),(162,95668787273862),(163,94018043199622),(164,98416089710726),(165,124804368777350),(168,14905419600110310195234),(169,92918531571846),(170,95117554827398),(171,99515601338502),(178,194620672491619),(181,5608057922228349820951),(183,1468229558850871302),(185,16108044391),(188,97318457368710),(196,10994736874783114616842),(197,10994736881380184383498),(201,13892640843),(202,837765199746654346),(203,1053937981860438154),(212,56826044448500371395133588),(228,139104932995265),(235,11289920815357093109778),(236,1121529913046130869),(237,307044495029306091031446962228),(239,12618090910408166268950),(242,837769598330101906),(244,1089973376486105234),(250,4612122900030191558685),(254,8670987648569691422895),(258,1013423729370775712),(259,9335169527061367455956),(260,292766413452714010),(272,9298244509316563935374),(282,1441220608355999797),(286,1121530462130938039),(290,1139536065151377561),(293,1139531116141191322),(294,711654509138894875),(298,1116998273120780440),(299,27649384504),(306,1085497268340605101),(307,120410416398475),(309,1121523865061171369),(321,123617277192009961460531234),(327,1139544860908806301),(328,1139547611231748280),(348,2398346976348290105366),(353,1094495670428213395),(354,12618090910408166268998),(357,68916926151810173283926151),(363,34458075595187426402336786),(373,136355885326525),(375,27808651491857247890653210),(378,599228873441254880666002768072),(386,12175328513094859710474),(389,8412670174545636294795),(390,1085496717511073962),(397,157234122448925),(410,14564114486),(412,13825916982),(415,2398342472748662759446),(420,1080983763846643791),(429,12765561280206010277917),(430,12470404365078758055954),(431,37783396492985339442847800),(432,12470512453668838203410),(460,626472622208501129055070486728),(462,14020088509751536091179),(464,1058466323049701515),(474,972895730904776839),(499,1089990971155439762),(513,4612122917624928018491),(532,2842945),(533,1026942225773822109),(535,9298240006267967611082),(538,1026944424931295389),(546,11437373169657520209951),(547,1094495120471548054),(557,118211795427475),(558,1917155),(559,1982691),(560,9298276039463033012434),(576,13651113095330942828587),(577,1621357445551800360),(581,623997044361407790160098787528),(582,76171477306278366303314120),(586,8412728729038447386839),(589,9335137988668561154249),(596,13429734148749316948012),(601,1139539913509134509),(605,1135037413930541228),(606,2150183021712667094620374800023562),(630,111829918476942290041921591),(639,1062978718233125003),(644,13724918087124272185396),(645,3579082729849721864214),(646,13724936103172250427444),(655,76473708765689468830515373),(656,16107815009),(657,8966090515553747280019),(658,1135043461982617780),(663,544992735422586936),(664,9335174030106943537182),(681,1013430327111753930),(687,14351864145614343323654),(688,120410415939723),(689,14315123789751604543522),(690,2312442300355490579888528234397714),(691,14942159955973048975366),(692,15089733908562725388294),(693,15089887040847405711394),(694,3449143),(695,3481903),(696,3514655),(697,3547451),(698,37782916774058281973399612),(701,3449113),(702,3416349),(704,3579078226248617910301),(708,28789956630),(709,3547423),(710,14499591230488700059682),(711,1139544862318362829),(712,3187043),(714,3187015),(715,1121530461929537689),(716,3186983),(717,9003105611337204154580),(719,3350827),(720,3383599),(721,1139536612692541596),(722,123157516771382),(723,11326598117525976858630),(724,3514715),(725,9150404751430072582169),(726,34760011924705551143452694),(728,3547447),(729,3383611),(730,3416379),(731,544759813427198308464242081834),(733,1711498158918041660),(734,711649014735487006),(739,3547457),(740,13893189767),(741,247613398103490317664657686534),(742,1787984033285242946),(743,1824012830304206914),(744,1837523629186318402),(747,1121515068766748853),(748,2711851),(749,3187027),(751,990912328437547147),(752,14020088505352482938909),(753,34760196396652087829258262),(754,130307229155533),(756,80273610948710),(757,120960977551507),(758,23287029786),(759,4612172457769041363003),(760,8707921672962785788108),(763,1089951383434608754),(766,133605831155925),(767,129758144356491),(768,1080944184179867760),(770,1116991675178483832),(776,851282596369686674),(777,37783212025555599678210098),(778,3416435),(779,3039579),(786,9335169527061703000269),(787,207262304403512),(788,11585118278274758623261),(790,837771247530205330),(791,1026919683100868776),(793,8670902071378999722038),(794,123708816752797),(796,1139544312227045589),(799,684627416971264024),(817,113813010899083),(832,1441187618846343197),(833,4464548965583463874585),(850,35738154688538),(851,11584848044703789326362),(852,819735405792378934),(854,837749804301860922),(856,864771402066083904),(857,927840490828922958),(859,1747451636638908482),(861,981864992377716826),(862,1008886590141939808),(864,123615100291544634567647238),(866,122407096840658888262115334),(868,9003105606939157643476),(869,132505983885488),(870,8043492053604476100638),(872,1135006073687965820),(874,1026944424595751069),(875,1139547609218121885),(879,819754099772031030),(880,12214460470),(881,1103511116020621519),(882,1139544860908757149),(883,16107618358),(884,252231819058208793),(885,15101239456),(886,15704965174),(887,1121529912375124149),(888,932356186829086859),(981,129207314800775),(983,1139547611231617208),(989,981904030141407378),(999,1094502817254269129),(1000,1687665),(1001,1966254),(1002,3383583),(1003,2629919),(1004,176473696845846),(1005,113813010866315),(1006,1117015863091576921),(1007,9335151509363786260680),(1008,19260776508),(1009,9150666047626010296409),(1010,1288079525166702614),(1011,113812742463647),(1012,29058670648),(1013,19260776504),(1014,3449209),(1015,3088705),(1016,544999333566095416),(1017,118761685901447),(1018,8264979067335235330075),(1019,1026940026482163865),(1020,1121530462130839731),(1021,4464634536726975152184),(1022,981886980193509403),(1023,2892063),(1024,4612172457769041354808),(1025,1418702609883824188),(1026,12214255663),(1027,4464580488581832212536),(1028,1058466873409683663),(1029,13893189703),(1030,113813078196363),(1031,13892804747),(1032,129206509478030),(1033,29058392090),(1034,113812742398087),(1035,8855419025868775497821),(1036,10551947485560669921311),(1037,8855139778499468304443),(1038,131956429242426),(1039,8412683683694915035271),(1040,1966187),(1041,157236270161951),(1042,1094477525801844870),(1043,11437526296992653131814),(1044,1441220604597854264),(1045,1135043461982617785),(1046,1139547611030290645),(1047,837771247731761298),(1048,2629947),(1049,4611978784842518511658),(1050,8154325639884241059904),(1051,139104396075240),(1052,123709823656089),(1053,1121523864993988761),(1054,1139547611231568050),(1055,1139543212648317130),(1056,21542199318),(1057,35738154688534),(1058,123708548317337),(1059,3121505),(1060,1121530463808848073),(1061,12952387614),(1064,3514721),(1065,2892097),(1066,3121473),(1067,119861331779735),(1068,27917541402),(1069,3383643),(1070,3579082731499056414794),(1071,2842939),(1072,2580767),(1074,1134987379708313724),(1075,1139536065151107225),(1076,1139536065151606984),(1077,139103322202272),(1078,226507516026905),(1079,2629943),(1080,1414228693312036890),(1081,1292563883072208918),(1082,16980418780),(1083,3449175),(1084,2810143),(1085,13825720350),(1086,3383639),(1087,1103507267192979656),(1088,1292563883072307222),(1090,1139536064883155144),(1091,9150593984536427307062),(1092,2892119),(1093,3416445),(1094,1121530462063755417),(1095,120960977551387),(1096,9150593972441799458873),(1097,16980418748),(1098,436899747295928380),(1099,7084265876919165763648),(1100,139102986313901),(1101,1139547611231699122),(1102,3416411),(1103,601707171482019217629267410998),(1104,2066283061724846440470),(1105,1139547611231748312),(1106,139104395829424),(1107,113812742463627),(1108,136905573990457),(1109,981847947531182163),(1110,1089990963436904531),(1111,1134992872366907451),(1112,837755299443515453),(1113,8929061886975671803965),(1114,8412701696994047139994),(1115,113262583988288),(1116,35737886253078),(1117,14020088509750529499195),(1118,14362984534),(1119,16309330130),(1120,8929215044004330725581),(1121,9335169526511074648264),(1122,837756402579324955),(1123,16711983288),(1124,132505715417264),(1125,7637771786870221488182),(1126,128657894260832),(1127,1135030266030686301),(1128,129206173802669),(1129,20871389240),(1130,3383667),(1131,118211392684167),(1132,118211392954503),(1133,864792845160399020),(1134,4612208495362153349176),(1135,4612208486566060326968),(1136,1135039612953886924),(1137,113809588076679),(1138,226503757889592),(1140,16616688732438838669006218255830958086),(1141,129757943210096),(1142,139103321694361),(1143,13872496542762679066649),(1144,9298275992726473170974),(1145,157236269932573),(1146,27649384508),(1147,132506721984687),(1148,13651153631026661179442),(1149,175930249584699),(1150,563013731270271005),(1151,9298167940976341516444),(1152,9335079442422691332250),(1153,1116976274834137143),(1154,292766965087682586),(1155,1135039612953886923),(1156,6863008486290155315225),(1157,3121467),(1158,131956428505167),(1159,129207784038539),(1160,175929981149239),(1161,65289927304997658451706002),(1162,1139543212648317098),(1163,1666466560019808306),(1164,139102985822269),(1165,1139544862318485724),(1166,7084261359569871495198),(1167,13651108582383788974135),(1168,9335079442422691348680),(1169,16107962574),(1170,118211393175753),(1172,2066283061724846440473),(1173,4464359791307088150553),(1174,68916704763853643288092819),(1175,11585073225236054728730),(1176,123159128260666),(1177,132506990272685),(1178,1139544861915447469),(1179,1058466323049865370),(1180,98416425255046),(1181,9150449786876590481433),(1182,981870484633411611),(1183,972895730905194646),(1184,1013428127551529110),(1185,8966135548799832473746),(1186,8412728725739107090582),(1187,1094495120404332698),(1188,8412683688093565944007),(1189,968389382431228047),(1190,968389382431228038),(1191,1058469622188753101),(1192,7084252354570109820987),(1193,8412710711340798935190),(1194,113813010899103),(1195,118211594494102),(1196,1117025214578589896),(1197,1026944424662982860),(1198,968389382498336903),(1199,8966144560948835467414),(1200,1121521666642092236),(1201,120410617782426),(1202,132506990420141),(1203,1094498968963571890),(1204,9335137998015148269772),(1205,1026944424931451080),(1206,13872496542762007986201),(1207,123709554942103),(1208,1026944424864309452),(1209,7084382990303103352984),(1210,73450582456316567458594962),(1211,136904298913952),(1212,131956025802831),(1213,134156727959762),(1214,968391031765778567),(1215,76473745632148873740386504),(1216,1139539913039519898),(1217,133605831188693),(1218,1094498968963555482),(1219,129207314800838),(1220,1058470171944542378),(1221,136905573990569),(1222,157786428899416),(1223,3579082729845963309078),(1224,1288077324264357913),(1225,2842911),(1226,21139546138),(1227,4611978784842115702810),(1228,1121520016703504534),(1229,20871110678),(1231,1441220604597829661),(1232,4464634531777360658488),(1233,35738087579677),(1234,3394610777814538117142),(1235,1026944424662892697),(1236,157788039290905),(1237,9298244509318241878237),(1238,1288061931101593622),(1239,12765709902292852490266),(1241,1139539913509396685),(1242,1139539913509298381),(1243,544983389170819097),(1244,15101296729),(1245,1288077325875011610),(1246,23018594326),(1247,396364601467592726),(1248,3247018808627060531226),(1249,414381199000330266),(1250,209463475404888),(1251,972895731106373811),(1252,1139536064882999453),(1253,972895731106562248),(1254,117661637361864),(1255,436899747295649818),(1256,75264635363107906382389448),(1257,136904298954967),(1258,76473561110659443088392348),(1259,129204025663563),(1260,1139547611231781084),(1261,175926222970905),(1262,129206979256525),(1263,8670996653020502679752),(1264,1974501),(1265,12765561280205473407007),(1266,36272091640008665385680948),(1267,11437499272096421175334),(1268,11585118263981107462170),(1269,963884133335498891),(1270,1058466323519676623),(1271,11584825526706189361181),(1272,11584848044704326213661),(1273,120410886234317),(1274,977399330801049742),(1275,10551947485560401289245),(1276,8966135553199758000274),(1277,391843957598208031),(1278,8080642293663725174896),(1279,1085496717980852429),(1280,1053962173465329862),(1281,226507784462395),(1282,13892698187),(1283,128107534688406),(1284,1089992620221554834),(1285,21139824700),(1288,292766964886265882),(1289,4611978784842518355994),(1290,4612095881731566403615),(1291,4612095881731566198806),(1292,562999985562935327),(1293,8892393559566422908984),(1294,963853886832238615),(1295,1032515441575152628765896966170),(1296,134156726722611),(1297,10551947485558790660121),(1298,103674724075314193145274424),(1299,118761685434451),(1300,1711498158918238300),(1301,238048629981240),(1302,292766965087748138),(1303,8634058128876474302664),(1304,940939013525403965817992208413),(1305,136903694680181),(1306,34758794281953104282992662),(1307,4612231017210325770269),(1308,10588994098295986184221),(1309,277331515939669829996165742636),(1310,277331515939669829996165742653),(1311,13651113095330674655303),(1312,76473524235186243397812378),(1313,1139543212648267957),(1314,118211594018951),(1315,9150670557278052655304),(1316,1062978719844114637),(1317,129758144315435),(1318,9335169527061367455961),(1319,139104060145757),(1320,14020088512500852293692),(1322,132506990485703),(1323,128107467563142),(1324,1139544311555875029),(1325,1139544311555596466),(1326,119311374540934),(1327,63140865398124028221031242144504447042),(1328,1085496717980950733),(1329,1139543212648112327),(1330,129206508961931),(1331,4612208489316651565116),(1332,1026944423790117017),(1333,8966104026352293486731),(1334,157236001693727),(1335,136905372827849),(1336,9335137998014275797193),(1337,1139543212648243401),(1338,1396214294534086678),(1339,5132051339918259620950751416254652),(1340,8265136760399987286172),(1341,63475173277808086433841299),(1342,19194404895),(1343,129207784546474),(1344,123709823656093),(1345,777500098112323837167787278395),(1346,12617969311018801094687),(1347,7600896314770914394139),(1348,9335137998014946812064),(1349,1085496717980573866),(1350,1966267),(1351,8929251051358054056050),(1353,837768498281513018),(1354,138553499172988),(1355,9187564044325960188108),(1356,1121521666105204940),(1357,810742502202261534),(1358,1121521666105114777),(1359,9298280542513911234761),(1360,132506923630797),(1361,123159128309824),(1362,1139540462862344349),(1363,1139547609687875765),(1364,139103322202328),(1365,1121528813937426601),(1366,995415378779332754),(1367,1121529912375042229),(1368,1139540462862180509),(1370,1121523865061089449),(1371,9335174030111171870889),(1372,864788446912536744),(1373,15100256345),(1374,139104395583661),(1376,1121520016703463627),(1377,4612122918174683832379),(1378,9187568539678377894089),(1379,1139543212648366256),(1380,1094498968963268755),(1381,76473745663678469782593736),(1382,23689961528),(1383,1288059732078313497),(1384,130306826453197),(1385,120410079993883),(1386,8966086007002491936902),(1387,8412728729038313152669),(1388,626472924476876542457211945160),(1389,6862891406993494630427),(1390,23287308344),(1391,129206509478086),(1392,123159933730906),(1394,129207784562827),(1395,136354475917432),(1396,119311374606538),(1397,1058466323318300872),(1398,9298276039463032750258),(1399,1139547611231781052),(1400,1135028616763613340),(1401,1026942225639629000),(1402,76171514199766513722491084),(1403,1094493471136735379),(1404,1121529913046376658),(1405,8892141388779454971934),(1406,1085496717980590253),(1407,1085497268139139241),(1408,1094493471136465043),(1409,16443531443),(1410,7490215850328657715346),(1411,1139547610761617589),(1413,15704768542),(1414,7896134288640320413774),(1415,136905372410025),(1416,123159128031262),(1417,134704335896755),(1418,132506721837225),(1419,102814940921886),(1420,1049457474863251662),(1421,1878051626175143962),(1423,1139544862318485692),(1424,1026944424528674976),(1425,837756402579759239),(1426,4612208486566060294173),(1427,120406858768467),(1428,129207314800782),(1429,113260167438364),(1430,8671001163217602461900),(1431,129207985979598),(1432,16175112368),(1433,8707921672960638042284),(1434,7637740263321761865758),(1436,114852565094406981989916701),(1437,139104395591853),(1438,1103500670391722134),(1439,6715326496793754263686),(1440,139104396075184),(1441,124806650757288),(1442,9298249016208954138736),(1443,9150566931049000927325),(1444,9150404784419448447030),(1445,932356185419800747),(1446,1099011914909573335),(1447,1094495120471548039),(1448,579421830598381365356782805023),(1449,132506721984681),(1450,10604126238),(1451,11437499272096421175318),(1452,4612231017210392879164),(1453,1053941280395296874),(1454,8412526040113959207050),(1455,963870386016215063),(1456,1916975),(1457,98967590600806),(1458,1288149350664855583),(1459,8966167083895043580058),(1460,139103322177693),(1461,11437373169657520111647),(1463,1445703312832978970),(1464,1441187618913443865),(1465,9187311814154826997899),(1466,16711983320),(1467,15705161775),(1468,972895731106341011),(1469,123708548309145),(1474,14942425704640249831490),(1476,15053106169082507141186),(1478,1085496716705767594),(1479,1058466873409659027),(1480,132506923163821),(1481,963137300016918435382201303046),(1484,1121530462734844057),(1489,15705227350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23240a1c32f05c9 0x3445c9417789be 0x3fe04880fe8363 0x10e40f3c96108b1) (w 0x13ba1a6c45703d7 0x187c0b284eb0a1a 0xd5e2b1856b0b22 0x1a3a1c4c07103c9)) (q (w 0xe4c0bb43cf96be 0x104c06c8a1e82ef 0x404157801888f7 0x364438847a897f) (w 0x130e0c684a088f7 0x13760d081ab0941 0x137c27084b9152d 0x13ce04288428973))) (q (q (w 0x143610182010aad 0x272228cca6112fd 0x1ebc148805705fa 0x153e0be88368523) (w 0x18dc2a8c5c711f5 0x15fe3ea8a028aab 0x2b22244c48905c9 0x5cc3d8459183c2)) (q (w 0x8bc33241739042 0x75e2d381d68b27 0x14b22d3ca6d0d11 0x151631182bd0a8a) (w 0x29b22e9c58b14d9 0x75a2eac5bf0faa 0xb0202cc14100b2 0x2d5434e41d78456)))) (q (q (q (w 0x18861de80c48c3f 0x193604a88811375 0x2a12336c4130a95 0x174c30146b590fa) (w 0x1b762c588f28ba7 0x1bee26884cf0eb9 0x1f123aac0cd131d 0x1dae22783510782)) (q (w 0x14ec1c982fd07e1 0x16ac321453b8a7a 0x24ec32345ab9206 0x23c31e46439206) (w 0x2a2a3b6c39f16be 0x3c5ae476f831e 0x1de6124853c8ee7 0x21364fb84151319))) (q (q (w 0x29b23aac4150ea9 0x1ea4547484f90f2 0x1344262876090c7 0x1b3636686a2898b) (w 0x220633b82890f8d 0x220e33b80cd0f0d 0x98a464c6dd0c6d 0x1742473c21b036a)) (q (w 0x5f40e545d1877e 0x119c23185289207 0x119e13c87e088c7 0x1da63b480950df9) (w 0x151c2a583251479 0x24ee1418b88924f 0x2636003800901f1 0x2fa4c7c0d90de5))))) (q (q (q (q (w 0x16f24cec079012e 0x144c29e49b1812e 0x164c33d4a038492 0x1be411787648b27) (w 0x1b7c1178604941b 0x28f61e08894941f 0x3c00580110c01 0x2a2e255869c94a7)) (q (w 0x2a3e3e084130f09 0x6b614f81ad0215 0x20ba14fc1a71675 0x2a4627c84fb00e2) (w 0x36e06d80dd0acd 0x5f406ec1a10ee5 0x1b7636e85f282fb 0x2a5e3ac81c91219))) (q (q (w 0x27e2559c8230d19 0x15b44734abf8c5e 0x239e2c185850b6a 0x2afe0088b43157d) (w 0x44007800b0d75 0x294e3d38a529593 0x1dea564c7811591 0x19523bdc65f0786)) (q (w 0x18bc44d4ae38786 0x2c262558b328c5f 0x2c760ef88790fc9 0x1492415c6e31055) (w 0xc044d246e38dc6 0x1ca406c878c9667 0xa5614a8934966f 0xedc1dd82f907e5)))) (q (q (q (w 0x2d560ff81e8926b 0x19ca013c0270289 0x1f9433741f583ea 0x51c2514b5d935a) (w 0x19641e1877496db 0x19141e1871496fb 0x2cd60278b3496ff 0x1db25b3c46b16cd)) (q (w 0x57c28f476d8416 0x28ee2328a3a8a3f 0x12e2474c14111d1 0x2cc40bb44b982c2) (w 0x6960d2877282ef 0x1b22598c19d04b9 0x33c3c14b81884a 0x2e0443a4b838ce6))) (q (q (w 0x1c625c0c46f05c6 0x1d8238ac7150782 0x1f463e887b3099a 0x2e1e3b883c50ca9) (w 0x1ef63de84c70f69 0x1f063e084c70f71 0x2e2e3c884cd0eb1 0x1c7a5c9c4cd0ecd)) (q (w 0x19d2390c721098e 0x1e125cac673098e 0x11625cbc783098e 0x104c3c14b9b826a) (w 0x2d2e5a584a0973b 0x216c12f8a2106b5 0x160c4114a218b66 0x2e861b58404973f)))))) (q (q (q (q (q (w 0x289a4f7c28113dd 0x105c59c4ba5877a 0x1c5c47986669673 0x2ea6264875c974f) (w 0x115a5c9cb930f71 0x130438f4bab8876 0x13043c84bad8e46 0x10344044baf8f2a)) (q (w 0xf043ca4bb186a6 0x1c9a5d9c7c50eea 0x24f434847158e2a 0x2e9c3434bb5849a) (w 0x1f1426087b6974f 0x13f41ca8934976f 0xdbc57b81e10152 0x88c0ad8144926b))) (q (q (w 0x17a2371c82b0dc6 0x19b2415c6010982 0x17aa4e2c413138a 0xb92217c30f085e) (w 0x26c2125c2ed0496 0x1034285409d813a 0x142e205840906a6 0x14ba4d8c36509f9)) (q (w 0x10c420344d789ae 0x2ee615787d28a5f 0x26925ddc0490ac1 0x131c39d4a05940a) (w 0x10c3ed4bbd8e72 0x17a426380128087 0x2efe5b080048fb7 0x195a461c8c305c9)))) (q (q (q (w 0xabc5df4bc1898e 0x2f16267871e9787 0x154439c4bc7800a 0x104c22784cf0c06) (w 0x286415886988aa3 0x1426787391793 0x2f2e1548bc70546 0x145e6c4cf0f71)) (q (w 0x17fc3ae4bcb9796 0x2f2c25584cf09a2 0xabc5e180051772 0x24540d1851e9797) (w 0x2f243dc41a39612 0x68c26787390e3e 0xa8c154800508be 0x1ee25e4cbb9177e))) (q (q (w 0x14267871f0aa2 0x295408345518782 0x9cc458855b1392 0x1c7c3ae80d90d4a) (w 0x134434c87390f3e 0x154425582b1099e 0x24545764551800a 0x52c0a381570292)) (q (w 0xa8c2a884be95db 0x15465df82a91772 0x22fc3fb83df148d 0x15441b78af7126a) (w 0x11345df8bc915da 0x25622a8cbcb1772 0xcf416c82e10656 0xabc2a849359402))))) (q (q (q (q (w 0x2f2626787828aa3 0x2f245e5c2af0009 0x122a8c5511793 0x133c5e54bcf899e) (w 0x88c0bc8b4097a3 0x2f4e267873882f3 0x30c3ae4bd5800a 0x1422f84cf09a2)) (q (w 0x2f5e2a882a9177e 0x2f6638f84cd0e25 0x29525ebc2af17ad 0xbe40624bdb894a) (w 0x2d8418a85e8818b 0xdc41578005099e 0x15445eb84070812 0x251c51e84be97bb))) (q (q (w 0x1ee43ae827b061e 0x13445b087390e3e 0x10341518005099e 0x15445eb8bdd0552) (w 0x2ea65d487b0947b 0xcf251ec2af1479 0x2f7e1878bdd94aa 0x1d7425589811482)) (q (w 0x133c2688b610f3e 0x28f42a88bd7000a 0x1d7a4c0c2af1772 0x1d7e5d484c7099a) (w 0x28f6036806f0a01 0x2bb401c8a650df5 0x2f0c5dc8981000a 0x1b8c37d4a4197ae)))) (q (q (q (w 0x100426e46e3800a 0x2d040bd8b431132 0x13f4371851702f2 0x1b4033806f147a) (w 0x2f0c4c08bb91482 0x5e6157855117ae 0x13762da827b08f5 0x25722a8c30712c1)) (q (w 0xdde004897d06ee 0x12c616c84b10fbd 0xcf228ac5151361 0x4e2371c2ed101a) (w 0xf5c46147df8daa 0x11ac48343d187a2 0xf641e8448d891a 0x2564256895a87a3))) (q (q (w 0xf3a406c45307ae 0x2d2c26f43cf8eda 0x2f43d78af08edb 0x29c58049078266) (w 0x26c6003831c9303 0x237a520c123140d 0x2ca2580c2890a0a 0x25cc27d4ba9824a)) (q (w 0x2bd24b9c53d1316 0x1e9c1724af593c2 0x2f8625585f097af 0xc5a321c6430de9) (w 0x7c1dc43178652 0x3641fc4be38046 0x2f9e11688b897cb 0x264c5f24be98116))))))) (q (q (q (q (q (q (w 0x2141a98beb8fca 0xc0c12682ee97db 0xc0e5bb800485df 0x1bec0024b778566) (w 0xbba5f8c2b317df 0xa9418142ef830e 0x2d0c11d82b48607 0x68416481b90a7a)) (q (w 0x128426f848709e2 0xca45508959093a 0x116422482e10bca 0x2bc43af89cb071a) (w 0x1f62550cbf104b2 0x2aca5f9cb710116 0x1d9c3ab872d0afe 0x3642d58a129567))) (q (q (w 0x70c28982529427 0x121403d85390a7e 0x4cc4f084351426 0x11a45964a13855e) (w 0x284e509887a965b 0x284c5fac4cd0e71 0x13343c14a1388b2 0x287a509ca1317ef)) (q (w 0x1344002487190e2 0x13343dc4a139426 0x2a845f88ab31426 0x284e5508459026a) (w 0x2a8616c82db0881 0x137c26d81a11205 0xbc220832f0942 0x272c4f08aa1071a)))) (q (q (q (w 0x2ddc5098aa10566 0x284c54a4903854e 0x13742e088fa9543 0x17042d9887089bb) (w 0x2c4406c88fb0b7e 0x2a6a438c27b081a 0x138426f8487095e 0x284c48188709567)) (q (w 0x21c45098aa290e3 0x21c45098ae090e3 0x240e5fa872c90e3 0x12509cbf70ead) (w 0xcbc4ac4aa3854a 0x2c4615181e495c3 0x2b225bbc6fb1545 0x2ddc4384bf5890e))) (q (q (w 0x2ad62438ab490e3 0x20a2438c8711541 0xdbc0f24aa1845e 0x8c40b3821897ef) (w 0x2fee09b845897f3 0x1f425fec2251051 0x2ff429e487190e2 0x18b25fec54b0a06)) (q (w 0x2fb458c4bff80d2 0x16d423d4bed940e 0x13ec1238bf688f7 0x8f611e853d09f2) (w 0x25625fbc1350699 0xcbc3e883d707b2 0x21c41c9844905c2 0x132459687a29803))))) (q (q (q (q (w 0x300456b84390eb6 0xdbc58847a390e2 0x30064ac87d09623 0x3002601c2b30009) (w 0x1cb2600c32f05c2 0x12561c7591586 0x12840bb8c058372 0xef456187d109a2)) (q (w 0xcbc194875f081a 0x21c41c987a30882 0x13043e3444196ee 0x1e8c54a48718f72) (w 0x9e447244418882 0x250c03485008f47 0x21cc08d48e5876e 0x2a24520883690e7))) (q (q (w 0x20dc5f6887a9287 0x10cc2d187d105ca 0x110412c840d086e 0x29065f8875f1716) (w 0x1104520843b1715 0x1d5c4a189789483 0x250e220878110d2 0x25e441b84f3140d)) (q (w 0x19bc13c89430d22 0x1cc43be88690876 0x110452087810eae 0xb6453c44f38ebe) (w 0x25e660084429287 0x11344a189cb071a 0x13343cf44f389e6 0xa645a14a418eb6)))) (q (q (q (w 0x2e440e18a770be2 0x142558a711682 0x29044e486fb0fa2 0x1d7c2798441087e) (w 0x17c6255895889e7 0x272c570838d0885 0x87c4b9444390d2 0x1174015890709f6)) (q (w 0x2dd43d78869140e 0x13ea10fc50f0a72 0x260422e82b1105e 0x1a6a483c7af0a1e) (w 0x2d44348868d05de 0x20bc13982af000a 0x13ec1b789d5039a 0x103422e89cb14b2))) (q (q (w 0x250c483850f0f5e 0x96422084f3043e 0x13ec1b7862c843f 0x2724503845d1632) (w 0x2dd43d78259043e 0x1104279850f0a72 0x17cc13c8a2a843f 0x2fac1fc86610d12)) (q (w 0xcfc34842ef849a 0x48c17787310cde 0x21a4503802b010a 0x143c29c8b75081a) (w 0xa72015c7af044a 0x2754017820111a2 0x143c12c802b1286 0xe341a987af16ea)))))) (q (q (q (q (q (w 0x272424289228057 0x87c58c802b0876 0x13cc287853916ea 0x2c4427d402b8882) (w 0x21a40b18469117e 0xa76181802a843f 0x110c54482c91681 0x110a177c437165a)) (q (w 0xbbe1778943165e 0x10dc10f846f05c9 0xbbc262421f8866 0xac14e82a5000a) (w 0x29c417242ef8882 0x110e2558b2d14ee 0xa5c22184c50009 0xa94177843f087a))) (q (q (w 0xa7614e84410056 0x91c5a1829508b9 0x143c3d7898b047a 0x110412c802b053a) (w 0x8f61eb88688057 0x250c12c85a31185 0x9642d1823d0726 0x2b8211ec4410056)) (q (w 0x2cb44b442959286 0x8f421f875f053b 0x1cf211ec02b0882 0x8f43e842ef9036) (w 0x87a181c303047b 0x10fc14a421f87ae 0x1e3c3ac890d12d2 0xac12c8303043e)))) (q (q (q (w 0x25e210fc441047a 0x113401583931286 0xa743e8421f843e 0x1104181821f087e) (w 0x33c510421f8056 0xa5644a8730847b 0x23d214ec1c90691 0x19c439980cf1442)) (q (w 0xc0e139850f07b2 0x17e411e88950cd1 0x143c1de8303089e 0x148454b430384e6) (w 0xc0e1ec83030392 0x1df413983bd0529 0x143c1c989d50606 0x87c1ec840d0882))) (q (q (w 0x1d5c3be829d0056 0xe4c20689d50606 0x87c220850f07b2 0x225439b42958056) (w 0x1e3c4498273052e 0xf641ee82951392 0x110401583bd043e 0x28e45d3402b881a)) (q (w 0x1c5c39486670d0e 0xa565bc8912843f 0x11620cbc19704e1 0xac5ec429d95ae) (w 0xe341c989ca8057 0x2fbc155802a8607 0xd2611788b88057 0x17c21c9c11f0d09))))) (q (q (q (q (w 0x2d0c31743d79126 0x272c18182f4887b 0x242c31442f58056 0x242c528443f9672) (w 0x264c1fd444184be 0x45e08b85f28887 0x9aa17ac96b05e9 0x91c2eb426b890e)) (q (w 0x131643a8ad8848f 0xf3e5af83cf0d09 0xf6457489e10aa1 0x148610e882e89e7) (w 0x2afa2a8c1c70971 0x14e429f851302f6 0x1ec53784850356 0x12bc13241ab96ea))) (q (q (w 0x168e4de83a884cb 0x138a2f8c8790751 0x5ee0ac817b0976 0x6aa011c02305fd) (w 0x1b24234886912c2 0x143c2198437084a 0x14e424288688357 0x143c0d583d916ea)) (q (w 0x1a644fd87028357 0xa0438f42ff8ee2 0x25ac22944bb8ce6 0x1c7c0ea82fe8c5b) (w 0x217c1ad42ff8e06 0x46c3f28ada86b7 0x114c36584488c5f 0x1e3e20b8b328ce3)))) (q (q (q (w 0x210a40dc20304a5 0x23ec3e548758512 0xed605783b490f3 0x14fc29e848510fd) (w 0xfde18f83f690ff 0x218e172851d10c5 0x16e1bf805b0b95 0x172e2c2856d16d5)) (q (w 0x1d02449c2f9130d 0x14144b648bf82f2 0x17c62f8811a91a3 0xff2244c489106d) (w 0x213c1d448f586b2 0x241e0e18004909f 0x4e2486c99307f9 0x6ec55c49238566))) (q (q (w 0x6ee1878b290946 0x277a18cc3290631 0x1214517497394de 0x2d0426f84e1096a) (w 0x26060ea89fa92f3 0x2214537848500c5 0x26c4574406396ea 0x264e5008a9914ba)) (q (w 0x67e0cf819d04c1 0x18922d5c5ab0c85 0x75410d4625886e 0x26c625b8a6e8c87) (w 0x2ac228cc4ab0a31 0x243441149bd896e 0x2c3ed4a0781b2 0x146c510c011001e)))))))) (q (q (q (q (q (q (q (w 0x14fc29c84b7161e 0x28ae4f0883709b6 0x278425b84ab1441 0x1f6a510ca2b090e) (w 0x3c0058773122a 0x121c4f08b430022 0x7045df400b9456 0x684577845f122a)) (q (w 0x2884005829f09be 0x3e1ac83f88017 0xab45b980f3032d 0xe34155897912a6) (w 0x12d425584d913aa 0x2c1c03189c910d2 0x28ac24289e1154e 0x14f410081f902be))) (q (q (w 0x2ef2008c00b0a36 0x1f543908b950f46 0x2efa079c531023e 0x21407981978566) (w 0x27241c6897912a6 0x8940af855900c6 0x136428d853d0402 0x278424284b505ca)) (q (w 0x28ac00580110956 0x2c28d853d0a1a 0x2d7431787168017 0x121c57f85408023) (w 0x3ce263879280c7 0x1d7c37d8afd0db5 0x143414f8b428c5f 0x117c55b87af15de)))) (q (q (q (w 0x1e4e005875f0956 0x146428684850a81 0x246c03183190d66 0x18e255849d0eb6) (w 0x1acc24381c3158d 0x24540c880630a36 0x1bec36d87930c5e 0x1cb2031c00b0ebe)) (q (w 0x17640c44319941a 0x66c0188321060a 0x98c12f8be507fa 0x186c30c85730b52) (w 0x287a0cdc0d909de 0x3345674305882e 0x143615580048643 0x1466422843508ad))) (q (q (w 0x14fa2ecc413089d 0x1eba317c5391036 0x4b443346db953a 0x1e4e0f785648eb7) (w 0x14623d1ca9d0a81 0xaac00c45198266 0x136c23f87f08033 0xcbc26c87a28fe3)) (q (w 0x1366553851b160e 0x101a00cc0190201 0xfea080c4f504da 0x21a2136c54d0926) (w 0xca419e44f594aa 0x9842528a4a8f47 0x1ada40dc2810bc2 0xbe45794867869e))))) (q (q (q (q (w 0xfea4bcc3410686 0x103421287871106 0x28362c1889d13ab 0x10162028b05080d) (w 0x1d603a837f01f9 0x3f64e983d905e9 0x8fe11c823f14a5 0xdfe393822f0e1d)) (q (w 0x198433789e30ccd 0x1e1c06c8722943f 0x222c1ce825c9443 0x21844f7439d8b6a) (w 0x28ae4b4806293df 0x28be5ab886f1051 0xe9c1d4837d06c1 0x1e5c28c88b286c3))) (q (q (w 0xf141e082bd0cb6 0x1cfc12c87a9045e 0x1f24005887886fb 0xdf61de873f06fa) (w 0x68a1d4c4ad12e5 0xf0450d479788be 0x1426787b490f3 0x2d0251cc2b312e7)) (q (w 0x68648a8b090342 0x1e22520c4c10f69 0x28e434f80d91652 0x132e26580049497) (w 0x1f2c252827b0a99 0x1034218833d14aa 0xc3c33c8409116a 0x4743c480c90196)))) (q (q (q (w 0x28e434f87a91046 0x170444585bf0faa 0xc4c0c884a28f13 0x2541be83a68323) (w 0x1c242c28877056e 0x4741a182e7055e 0xade51c869f1496 0x22cc3e586d707ad)) (q (w 0x8b45f9882904e6 0x17dc172845b0cb6 0xadc3bb82f105da 0xd0c22f89ff0322) (w 0x1e243d482af0e12 0x1ef45258a410f86 0x25cc51c869f0e4a 0x27245378796856f))) (q (q (w 0x19e413984ab0ab6 0x23ec4d182bf0f96 0x1c9451c869f0f52 0x2a7c243886286fb) (w 0x2a7429f853d15fa 0x8bc32d87c908be 0x9ec4148b71044a 0x1c245c68b410f96)) (q (w 0xdf415781bd037e 0x1ea43de8789056e 0xade52087c30e4a 0x1ed20dcc1b91681) (w 0xade15b8763099a 0xadc39f82a512e5 0xdf62558aa4856f 0x1ba21ebc54f1681)))))) (q (q (q (q (q (w 0xfac1cc454f845a 0x254427439987ca 0x102447f840a87cb 0xafc42a866c8bef) (w 0x1ee443a86728cb7 0x2df43ca46798e72 0x1ce442186988daf 0x1c9636686928e13)) (q (w 0x1a1239fc2af0de9 0x23c1d34763823a 0x21e04389de8eef 0x20523c4c9ef1359) (w 0x1e32013c145004e 0x97c1fd8a1f0502 0x2d942c185b5113a 0x126c4344797927a))) (q (q (w 0x278422c886b08ae 0x2f94273866c8f53 0x16d444e888b04be 0x104c41180d90b06) (w 0x1ed621688c089cf 0x113a3dec4871629 0xd8c48047c98782 0xf6c22947cb85b6)) (q (w 0x1f541178256902b 0x69623681a484af 0x9a427c89909bd 0xd4c35a485582e2) (w 0x276050809c8d6b 0x18a27cc50f09f1 0x11a45c040638392 0x12c617084b088d3)))) (q (q (q (w 0x26aa171c2e30f95 0x27844ac47cb93c2 0x21ae4f589cc90c7 0x2b82181c2db0605) (w 0x5fc0bd487585b2 0x5fe0ae848882f7 0xeda09fc13f0979 0x724515407180e2)) (q (w 0xe661f683988913 0x16a083c007020d 0x2dd4245405b85a6 0x5e629381788917) (w 0x1c2170c2e110e9 0x92426c407180d2 0x13661f08b4e897b 0xe9243ac0951085))) (q (q (w 0xf043fd4899944a 0x15641978aee9167 0x23fe48e86849183 0xaf4480c8530f91) (w 0x1fea48ec6890d26 0x38c33349598466 0xfd4206841d0812 0x10765ff84fc81c7)) (q (w 0x2b60568365076d 0x136a4d5c7e116c9 0x29fc25684df02fa 0x193c04586fc82fb) (w 0x6b60d6810c93d7 0x27be32282370e4d 0x287e1b780710a01 0x28961b781e30a01))))) (q (q (q (q (w 0x1bca47fc8ff0d41 0x8bc3e2437f86fe 0x2f82515c7070e7a 0xe542924a3982fa) (w 0x15c0d789d88a4b 0x290613d8bf2835f 0x1d9a525c57f0239 0x29043994a778826)) (q (w 0x199c14487289483 0x145c37248af915e 0x29e6436865e8dcb 0x1eda53bca770ead) (w 0x230a544c765099a 0x28242054a958a1e 0x9ec2f74a098812 0x222c51484a08bdf))) (q (q (w 0x56420985fb032a 0x51428187430bb2 0x88c27e883d055e 0xaa40f080a9077a) (w 0x1ccc1b7800915ee 0x6fc5c641458e62 0x28a61598bce8bf7 0x69624e81a50945)) (q (w 0x1034209891b0e85 0x1cf42608738952f 0x2ac626087b8954b 0x2ade38180950d31) (w 0x14fa535c31514d5 0x22241d14ac392c2 0x19c0a585008747 0xc541db84071272)))) (q (q (q (w 0x965d0836b004a 0x2aca18ac0950be1 0x13cc31645f195f6 0xdbc22e85008c5b) (w 0x2cd4265450183c2 0xd0c19489489113 0x1a624a4c6970682 0x287c59a4ab3899e)) (q (w 0x287e22e8ab3000a 0x140634d85011111 0x1a2234dcb250d11 0x10fa444c2a3146e) (w 0xa2458b443f83aa 0xa8447f4a378d0e 0x2b1c150869a958f 0x1034342843f0d0e))) (q (q (w 0x1984351896b0d22 0x21a447886a1086a 0x1a84444869f0d2e 0x21a4351896b0d22) (w 0x1a7c34b84350cc2 0xca424e8b0a8d37 0x117c1cb82e5065e 0x90c5cc48898d2e)) (q (w 0x1334574868c958f 0x1a6434b83d915e6 0x1dbc343468d8d36 0x216c4458a311616) (w 0x2a6c2df85c10b66 0x14f4112823b057a 0x1a44444868d156a 0x1a6c22f869f12d6))))))) (q (q (q (q (q (q (w 0x198415186890512 0x1a5c43486a3086a 0x2b66260869c959f 0x212a567c699159e) (w 0x143256dc699099e 0x2bfe34c8ae1899e 0x16cc2df88a90d01 0x2bfc343824d125e)) (q (w 0x1a24444868d0512 0x1a6c567868515b6 0x1a8c4b586910d3e 0x1a5c21a866110d2) (w 0x144c3bc81388d03 0x133c002884b0be2 0x1a0434b84350d32 0x23f434445f188a2))) (q (q (w 0x121c54d840d0aa2 0x14f429f85030a26 0x21a421a86610d46 0x1a0422e898308a2) (w 0x1a222a8c6970be2 0x2c942718a9b038e 0x89428185330a26 0xac50f89488d1b)) (q (w 0x15440bd868d0d92 0x11744c182e5065e 0x25ac20684510be2 0x10d433088690d46) (w 0x21ea0bdc6810d2e 0xb7c2cd845193be 0x5ec4bb868112d6 0x1a5c0bd81e70d2e)))) (q (q (q (w 0x166e1408a368aa3 0x1a5c28884511615 0x1a040bd89770aa2 0x11462cd854c82f7) (w 0x11420a1c14310c5 0x10d433086a3081a 0x21a40bd8863094a 0xa0411e44518d2e)) (q (w 0x11443188aff0d0e 0x1a8c4b58691081a 0x1a5c43484350cc2 0xe5c0a144518d02) (w 0x50e34b817b08a2 0x1304545417b8c3e 0x19da228c6991616 0x2eb413c88b10982))) (q (q (w 0x2f5c260879e8aa3 0x166e21b843310d2 0x195451180cd0885 0x1a643c186730ee2) (w 0x220c2f689d48887 0xbca2f6c4250876 0x195a179c31714c6 0x194c263886914c6)) (q (w 0x1c822f8c6550cb2 0x71449146818556 0x138441b8b61000a 0x1ea44f0886905f6) (w 0xe7c212843b05e6 0xacc34e468d8172 0xc0434687d30bda 0x17b43ad869c8d1b))))) (q (q (q (q (w 0x9e434045ed8f4e 0xfec2f985c7057e 0x2e545de80cd000a 0x20dc2288b61172e) (w 0x4b443482fb14aa 0xbcc3d489e1026e 0xe7c34685f10bda 0xc04212843b081a)) (q (w 0xbec41b8ba285e7 0x11464f0886905da 0x22f45f0802b08bd 0x134c1798451062e) (w 0x17c218bc425086e 0x17b618b83010bda 0x26ec2a882a90e05 0x17cc2e3858b057e))) (q (q (w 0x1a6455280cd07f6 0x1dc432a8b7b048a 0x17b426087830ce6 0xc04212843b081a) (w 0x166c16e87d105da 0xacc2214551862e 0x2e605c87d30982 0x154405c82f30ee9)) (q (w 0xc5c3e8859b05da 0x109421d840d0602 0x91412b8aa48173 0x1c1c4e083c50be2) (w 0x1f0c45182af0f8a 0x220c47989c306b2 0x19dc3c387750d3a 0xb9c212843b081a)))) (q (q (q (w 0xd0402782fb05da 0x1f4417c87d30172 0x2a9212bc59b05ba 0x27045c382450692) (w 0xabc3db8703156e 0x3344e188ad1146 0x1e0c33987710d32 0xbe402782570982)) (q (w 0xd0416e82ed05f6 0x10343e887d30b36 0x2e417384250876 0x95e0de8004848b) (w 0x295c270883716c2 0x17242288341073e 0x13d205cc2450172 0x2e43af84ab165e))) (q (q (w 0x21ea05cc425048a 0x192a122cbd91356 0xf145c382dd899a 0x2dec15785ab1436) (w 0x155c139828d048a 0x7145a189030a2e 0x2d045448b91117a 0x21a40bf81ab0056)) (q (w 0x12ac5f08b2f08be 0x10ec37d875f000a 0x5fe21284370866 0x1a6406686dd07f5) (w 0xfea122c7830ce6 0x33e06782bf0852 0x49412284cf04ad 0xd0c5a083010f52)))))) (q (q (q (q (q (w 0x10340bf8a01067a 0x2e421284370876 0x1a7450688f282ff 0x91426086770f0e) (w 0x1f9c212843b081a 0x2e419e83010fa6 0x1efa05cc17f0fa2 0x5fe39d87051222)) (q (w 0x199a122c22f0fe1 0x24f438b80cd049a 0x45e08b83f8849b 0x13b2146c50f1315) (w 0x18542da892f1232 0xc5e4c786fc85e7 0x10a635083c50c79 0x1dc0b785950af1))) (q (q (w 0x15ec05d838303e2 0x47c4db858500ba 0x22c3748017078a 0xef42ec40178466) (w 0x21dc19b83a680ef 0x2456a40bb8b0a 0x7c62728a9e82df 0xb9219bc2df0751)) (q (w 0x80421e438380f6 0x15c3d7828d16ea 0xd941ea83b6851b 0x10ce548853c8753) (w 0x10f64f6889305c9 0x1fdc1ef83e1148d 0x28c35843df8e6e 0x2b8438740a38132)))) (q (q (q (w 0x23cc2c1888b0bc2 0x1cc41db81210d12 0x154c206838d0cd2 0x2c843a184530daa) (w 0x12b4255895b05ca 0xd0439b84a1094a 0x6fc5e741218e72 0x48609087390682)) (q (w 0x72a221c80304c1 0x24da0e5cb4107ae 0x1cb444b837101d2 0xccc15988b688a3) (w 0x134002445188a2 0x1ce4267890309db 0x15461b58a4489eb 0x154e01c80e10d61))) (q (q (w 0x154c2bcc9371205 0x1245e7457b89ea 0xdc435885959206 0x15e22bdc4f50af6) (w 0x13d42ca86b106e2 0x18c40d87428b2b 0x113c3e483bd0e82 0x25ac5ed85e08b37)) (q (w 0x166c3998835130e 0x16d444585f9154a 0x103418d85830faa 0x14c199830f1012) (w 0x1ac41b880ed0e1e 0x19a42ca80c90072 0xfd427a87370af6 0x14e39c84510d12))))) (q (q (q (q (w 0x14c397836b0af1 0x1d0c1408a6688a3 0x253c442840d0e66 0xef421e88931012) (w 0x13f4223894b0a06 0x3b403680670e1e 0xe42a986b10cd2 0xdac27a873708a2)) (q (w 0x142029c0530e5e 0x13d435880a70556 0x256c29186d488a3 0x6b22a9c1bf171a) (w 0x144c0de83830d96 0x23bc3a0850f0a22 0x1cdc2a987330276 0xb5a0d6c5030c8e))) (q (q (w 0x15f4081834f00ea 0x36408d8583113a 0x1ccc2fd8b2080eb 0x6b4334813900ea) (w 0xe7c39a873709ca 0x16143f6864700aa 0x1cc438780d90236 0x14481868900a6)) (q (w 0x1bd422884cf154a 0x24e402f80a909fa 0x1ce404280a70146 0x17e27a86b106de) (w 0x2a5c3a183951529 0x484399844f0bb2 0x2a9403ac3bd0e6e 0x17e41dd82ed076e)))) (q (q (q (w 0xeec19d811b0faa 0x13d4358836f1296 0x1c3c029873101b2 0xfcc29a81448153) (w 0x40e1b781e109fa 0x4840a2c4c10e79 0x1cc27e839b0206 0x2a404586f503c2)) (q (w 0xbb41db87390c8e 0x17c4a583bb0676 0x14c27a86b106de 0x1cc1ef8aa480e7) (w 0x1ac41b7805f076e 0x13c5ea407389ea 0x17c4a580730d12 0x2b8427a86b106de))) (q (q (w 0x124481405f8e72 0x17e403a873c80e7 0x1ccc08e87d506a2 0x154c0a240758d12) (w 0x13c029873701ea 0xbe419d80750556 0x5bc1db83bb009e 0x17c03780670192)) (q (w 0x1cc427a80730d62 0x1ce45e7873900a6 0x17e0d7828c809f 0x1be2558a4917c1) (w 0x1b6c3d789610a75 0x3641fe40738a1e 0xa8c5e8873880eb 0x195c26386548153))))))))) (q (q (q (q (q (q (q (q (w 0x40e00f88e281eb 0x2d82090c50f1181 0xabc00285c90612 0x6b624287d2828b) (w 0x7a428881bd85ca 0x2a7429f853d03fe 0x88c4638009028a 0xaa412182af0142)) (q (w 0x5c41578026828b 0x21541114027828a 0x51612180a1055e 0x114c09983290891) (w 0x13e457c85c908b2 0x5145818b1316aa 0x241218b9907da 0x114c19481bc828b))) (q (q (w 0x277c5b041718a7e 0xabc002817107d2 0x5c6288846f0b92 0x8e22c80230fbd) (w 0x21c22e821d13f1 0x5c429a85330046 0x514151846f0a22 0x21c4bd40238012)) (q (w 0x21e00483730046 0x8c1f489df12f5 0x10d20b8c00906e6 0x11642298139035a) (w 0x21c02681710a72 0x21e01181450546 0x114c017852109f9 0xb6c1f1853d0b92)))) (q (q (q (w 0x8e0118009010e 0x21e41487d70fc9 0x1e04368808d044a 0x194c463869708d2) (w 0x58c0ae81610e3a 0x12fc05481450046 0xadc0c988f48047 0x4742c1889d097e)) (q (w 0x8c34c878301b2 0x2f141578005099e 0xed2011c2af000a 0xac4011414587b2) (w 0x108457a4023828a 0x13cc229800b13e6 0xaa40118bb90f56 0x2d82011c2a3028a))) (q (q (w 0xabc00285c9061e 0x1a6450c8782828b 0xb7c244899282bb 0xccc005849b07e2) (w 0x133c0ae416393c2 0x58c5e28bcd02e3 0x9c00281450562 0xa8c15480a9055e)) (q (w 0x1e5c28040278046 0x42c0e688cf043e 0x14dc4c680810446 0x136c4ec82a903b2) (w 0xcac19683e708ba 0x4ec180830715be 0xd4c017804b0042 0x172454c83e107ba))))) (q (q (q (q (w 0xbc44ae897d11ae 0x278401383b5015e 0x2ee401182a30012 0x8e18984fe8043) (w 0x9e0358067126d 0x1512017c2e707c9 0x12e2f3887d0b8e 0x20630882eb09f9)) (q (w 0x14f20a2c8531051 0xd9428883b7083a 0x24940c9c2e502c7 0x6520d6ca990626) (w 0x12b413284df1696 0x2aaa0cacb8d0612 0x22c3f241bd890e 0x7a6571879083b3))) (q (q (w 0xada10ec2af0e15 0x25ac22b421f8556 0x69c2ad4223908a 0x72e2558b410396) (w 0x86210fc21f12e5 0x167c307428d8466 0x1dda0c4c1890952 0x27242ae42b7878a)) (q (w 0x2ee05d811e85d7 0xc3c178804d0689 0x225420c886685f3 0xc8c0c4432984f6) (w 0x17bc1fd819d0062 0x62647d85bf10b6 0x218a195c13714d1 0x2032196c2d9096a)))) (q (q (q (w 0x130432c433b85c2 0xf6407a86550676 0x2a0a19dc65312b6 0xd1610f850306d6) (w 0x33e13d8417019d 0x16aa134c2690ab5 0x2b8432a43958542 0x191c2d588288737)) (q (w 0xf9e267864087bf 0x171c32283df054a 0x191c20688ba87bf 0x133c00282a508a6) (w 0x197c19d83df0c6e 0xf7e1cd86450caa 0x13f403481230161 0xdac2238b4f1642))) (q (q (w 0xfc619d86530846 0xa042f0823d0c61 0x218c21a84a50c76 0x193c206839b0c8a) (w 0x87c229850307e2 0x197432f83df0a0a 0x18fa1f9c6530676 0xfcc20cc5230dc6)) (q (w 0x114c1f8802b0fe6 0xf7c2818505043e 0xf7e32e865f0676 0x179422480ad0271) (w 0x1b8c431843512d6 0xa8c3298af70c7e 0xf7c19d83b508b2 0x2b45ac821e815b)))))) (q (q (q (q (q (w 0xa8c323827b0cba 0xe6c322865f07be 0x114c32a82dd081a 0xe6e4e980ad8676) (w 0x4e21efc1230c79 0xac213833b014a 0xac22383df022a 0xbd42428a9f08b2)) (q (w 0x2b419d86530736 0xbd620c8a9e814b 0xe6e1cb838d09f9 0x18f44cf80cd0fb1) (w 0x21416381230c8e 0xe5c4cc853d044a 0xcec22c8453071a 0x7144aa8138819b))) (q (q (w 0xb943388ac107ce 0x10d4327863b019a 0x11643f982f50c5a 0x195405680a508a6) (w 0x29632f833b0ca6 0xcec056c0b908a5 0x130432a40a5814a 0x71621d8454819b)) (q (w 0x29605280cd0cb1 0x87a066c27b17f9 0x2a640c941218242 0xb1e4b3821e8327) (w 0x87a16ec2dd0ca9 0x22c05242f588f6 0x10dc25a855c814b 0xf7e4ca82628677)))) (q (q (q (w 0x26621f3c425080d 0xf9434543f186a6 0x2faa167c2cf05a6 0xb92179c2f3081a) (w 0x7243778247153e 0xfce41e821e848f 0x52052c0a51439 0x5b447440159532)) (q (w 0x5bc10f441982ce 0x2274445826c82df 0x1d5c50c871284db 0x1220ec4d10ece) (w 0x3644f444378f7a 0x115613d84e688a3 0x87a1b5c36b043d 0x145c10f41dd83ba))) (q (q (w 0x11be27d821e88d3 0x87a23dc4fd043d 0x13dc10f44fb904a 0x13c6278821e89ef) (w 0x87a27ec50f043d 0xda410f436586ca 0xdd6272837486d3 0x87a1bcc4e506f1)) (q (w 0xdbc10f437186e2 0x13fe288821e86df 0x87a0f1c1e3043d 0x251c10f41e183c2) (w 0x117e272845e8a03 0x87a287c985043d 0x276410f446188c2 0x144e31c821e8a23))))) (q (q (q (q (w 0x87a103c4e5040d 0x260c10f451794b2 0x14ce57b821e8a43 0x293229acaaf043d) (w 0x17f410f453789ca 0x148e291821e8a77 0x2b12082c105043d 0xb0c10f454589ca)) (q (w 0x154e4ba821e8587 0x87a245c4e50915 0x226c10f455d913e 0x15ee5a7821e8af3) (w 0x147a2becb4d043d 0x13945a2451f89ca 0x166e577821e8b2b 0x87a089c113043d))) (q (q (w 0xfc10f459f94b6 0x1726565821e807f 0x87a2f0cb67043d 0x1f3c10f45e592be) (w 0x15e02b821e8bdb 0x87a2f8c7af043d 0x164410f42918522 0x145628a821e8b23)) (q (w 0x87a0d1c4e50345 0x13941bb45f395da 0x17ee51e821e86ef 0x87a015c02b043d) (w 0x2e8410f45fd91ca 0x8f611e821e8c1f 0x87a308c4e50c49 0x13e410f4625957e)))) (q (q (q (w 0x6ae0d5821e89f3 0x87a262c4c5043d 0x40410f46398db6 0xc16182821e8203) (w 0xe6231dc4e50f69 0x136410f439989ca 0x18fe57c821e89b3 0x87a272c4e51411)) (q (w 0x9410f41af835e 0x1906372821e804b 0x87a329ca6b043d 0x137410f4671944a) (w 0x1ce039821e89bb 0x87a029c053043d 0x6b410f40818102 0x17e02f821e835b))) (q (q (w 0x87a0b1c163043d 0xea410f4447888e 0x10ce219821e8753 0x87a027c04f043d) (w 0xe6c10f45518aa2 0x64e0c9821e8737 0x1c8a10fca03043d 0x8bc580468d85de)) (q (w 0xd6e1ad86288d2f 0x18a612e890b0a91 0x18603080f9021d 0x3e614082ad0de5) (w 0x87a036c06d08f5 0xa74540410f87da 0x133c369429d826a 0x1bca34dc7030556))))))) (q (q (q (q (q (q (w 0x4ac342869b142a 0x109c38686fd08b2 0x16ac37a83350876 0x1a7e19a84528d37) (w 0xcd434f8b9b0d35 0x1a7e25285ee8d37 0x1a6c1558a6f0de6 0x103421a84cf0da6)) (q (w 0x1bd45b4870d08a6 0xcd438081350266 0xcd422c86e70e06 0x1b2611288b88d37) (w 0x6f60de84850c5d 0x22ca2f6c5ed09b5 0x1b2e393871906fe 0x1b46459834b0631))) (q (q (w 0x1b4439988910fe1 0x295422e898715ce 0x155c28185ed0032 0x82c26f81c7034e) (w 0x2214212840d096e 0x132c39d46d182c2 0x1b4e46688b3045e 0x140c36984cb0f7d)) (q (w 0x3740d389150aae 0x5640af81c70382 0x109420684b702c2 0x12dc105801909be) (w 0x58444285ed0da2 0x56625b884f096e 0x69c4bf848509c5 0x5640d7859b085a)))) (q (q (q (w 0x22120acc4b702c2 0x213a0afc1611362 0x147a0afc15f096e 0x5660ac815f053e) (w 0x27220afc4b712c9 0x12dc0b089bd14de 0xa7e55e8bbe82c3 0x91626782450e71)) (q (w 0x914271c4cf0f6d 0xa7c5a081c1000a 0xa6c2ab850302c2 0x58625b8965096e) (w 0x1432122c9330009 0xa7e38f84b316c2 0x133c0028afd0d01 0x91214fc45f053e))) (q (q (w 0x24ba259c4b7099e 0x1ce413c851f9416 0x5842598b830ce6 0x57e14f815902be) (w 0x1cb414fc6270a55 0xa7a259c3190eca 0x166c431429f845e 0x156c0ac815f1286)) (q (w 0x58425b8b3b034e 0x56625b884f0172 0x195403188a51539 0x1e7c117822d0f6e) (w 0x586157870282bf 0xacc17f415f82be 0x5643de8b63154e 0x57c27c82af0e06))))) (q (q (q (q (w 0x5dc54c83830716 0x132c22e879f114a 0x57e3d884c900c6 0x5de04582b30d31) (w 0x85c5ab81cd0b3d 0x1ec4265845d02ee 0x103455381610e3e 0x171407b8851089e)) (q (w 0x18c1de82c10b7e 0x7040e18b630992 0x132c0e4873902be 0x8b40b041778f62) (w 0x132c0b981c90e72 0x2e0c47a41618f62 0x1314180871f0532 0x2a9c19d87830ee2))) (q (q (w 0xf641f183e915d2 0x216c05c896109e6 0xb040bb85bf0f22 0x1324031879f02c2) (w 0x70c5b1851b0ebe 0x72439c815f0382 0x5863d884cb02e6 0x1604339829905d5)) (q (w 0x12d44f9871f0f06 0x2a741f084bd0f22 0x58432a83ed07de 0x70c0e08b630a36) (w 0x18c39c83bd02be 0x5cc3af879f0392 0x57e3d884cb0992 0x22141b58a710dcd)))) (q (q (q (w 0x1a42f241618e02 0x5de2a982c70bf6 0x1c2c37f83950ff5 0xef43fb8a9912b6) (w 0x1c040bb857d0a06 0x101c206896308ba 0x237c37a41a786d6 0x2f4489812f01f2)) (q (w 0x118456181e7044a 0x1a6c21286650e1a 0x41437c834b0dfe 0x258c172840d034e) (w 0xdac2f0850f080e 0xb1c0f1857d0a06 0x2f6380845d02ee 0x108c568826912c5))) (q (q (w 0xdac1ec895b08c2 0x15f207cc53b058e 0x1c040bb82c70202 0x1aa41d080bc8203) (w 0x17944b18a990af6 0x5dc16381e306d6 0x1f543b1412f8e02 0xef422785f901d6)) (q (w 0x324077855d0af6 0x5dc1b58461025e 0x69e290840d0e02 0x254c2c580850235) (w 0x69c227842d0c06 0x15ec1de80f90dfe 0x3bc075855d0d0a 0x1034380817706d6)))))) (q (q (q (q (q (w 0x17940b080bc81d7 0x148409784610e02 0x32407540bd86d6 0x15ea05ec101017a) (w 0xcd422340eb866a 0x10407586a900ce 0x3ae1b5860f080e 0x3ac38084950b49)) (q (w 0x29c1c940ef8df2 0xc442f2814b010a 0x180c2c580bd0802 0x1c0424a86ff089e) (w 0x3bc075840d077a 0x3a434240a78aa2 0x324407811d0296 0x25e42a880a70a02))) (q (q (w 0x113c301858b017a 0xef438084950dfe 0x29e07780eb081a 0xdac22e88cb126d) (w 0x29c223857b017a 0x29cc42440a78672 0x2f625585c909fa 0x88c09b89a30de9)) (q (w 0x29c08a83cf0e02 0x1bfc379869b0cca 0x2c343ac40eb8696 0x3e611782ba81df) (w 0x40645789510e85 0x2732097c6310199 0x240407c41618602 0x11ac26088ea834f)))) (q (q (q (w 0x279a0f1c79f08da 0xf0426b426981ee 0x2bc1bb42eb845e 0xbfe5598004815f) (w 0x2c2a19dc06b166a 0x27604e833b14ca 0x274059c1030165 0xcec1a1409d80d6)) (q (w 0xcf204ec09d0762 0xc2e0f186e30616 0x243219dc2af00a1 0xc4c2f4438b81b2) (w 0x1f921c9c4cf16c2 0x3cc3c8438b8716 0xd0c01e833a81e7 0xf619e83ad076a))) (q (q (w 0xcee398838b0e1d 0x2ce01e806b0165 0x52c0a389890fb5 0x28603580b30142) (w 0x1c7c0ae891b1799 0x142678b610fa6 0x2ab405482a9055e 0x2840358373071e)) (q (w 0x10408540a1807a 0x61c35340a9806e 0x1cc43c287170cde 0x160c2da889d07fa) (w 0xcea059c011049a 0x2cc08882731086 0xdc02082af000a 0xd4c04283010626))))) (q (q (q (q (w 0xe44556809d0546 0xf405082a906e6 0x1bc4083403780d6 0xde0508037007b) (w 0x28401b83110079 0xb9c1a985a2806f 0x27404282a9097e 0x2da01bc0370762)) (q (w 0xde01b806b0206 0xf608088af0e1d 0x1063c384c10f05 0x42a04ec3c110b9) (w 0x7c3ed40a18262 0xdc1d8834300d6 0x14415586ac8167 0xcf435d8301140e))) (q (q (w 0xdc1d88353130e 0x1ac059801f0b7a 0x2ce01b83b10686 0xdc05983b1020d) (w 0xdc1d880b3114e 0x115c4b587ba806f 0x2d40968b7b08b2 0x25ba059c1e300d6)) (q (w 0x2ca080c037075a 0xac401b81010206 0xac401b40b3806e 0x41e1ff8aac8203) (w 0x1205ac1030169 0xec43f381038726 0x2d401b806b0156 0xdca055c10100d6)))) (q (q (q (w 0x189205ac2df060e 0xde40aa815302ae 0x26c035830f0626 0x78c01b80ab013e) (w 0x1efc20a809c8217 0x233426587850cea 0x27422e8432813b 0xab415981230152)) (q (w 0xdcc18e8391071e 0x2cc1a9885706f2 0x41c08080190602 0xdc055809f016a) (w 0x4a04ec10b00d6 0xc4403582b30996 0x2ac085809b013a 0x4a41a0409b806e))) (q (q (w 0x22401bc09b006e 0x26e01b83b28113 0x27622f890f16c1 0x1f405080810211) (w 0x11745c682e5035a 0xe4019809d0bfa 0xa8409882a30076 0x1f4c002834103c6)) (q (w 0x2c401b8089054a 0xce1518007016e 0x1c01982a50205 0xebc1ea830a8067) (w 0x1c05880b70066 0x121c41d40338546 0xce0198b7680fb 0xb92040c1e302f9)))))))) (q (q (q (q (q (q (q (w 0x78c3fb409d83c6 0x2a60f189448143 0x24b2055c1e31109 0x78c40f40b183c6) (w 0x2d60f1895a8167 0x2582080c1e313a1 0x78c4d3410383c6 0x42e0f18a98820f)) (q (w 0x10aa088c1e312d1 0x78c54e412383c6 0x54e0f186d48253 0x2bca0aac1e31241) (w 0x78c4a9415783c6 0x61e0f185e482fb 0xa420d6c1e30595 0x78c0f5429183c6))) (q (q (w 0xb2e0f1834c83d7 0x22d216fc1e30ee5 0x78c46142e583c6 0xc2e0f183d0860f) (w 0x2032125c1e30495 0x78c4b5433b83c6 0xdce0f18ad6869b 0x10d21bcc1e31641)) (q (w 0x78c312438b83c6 0xe4e0f1887e8723 0x18e21cac1e30a31 0x78c5fb43a183c6) (w 0x3760f180dc875b 0x122207ec1e301f9 0x78c1cc43af83c6 0xec60f1862c8733)))) (q (q (q (w 0xcda1c1c1e30705 0x78c51c433783c6 0x1ce0f180728767 0x10f2111c1e30445) (w 0x78c12343d183c6 0x64e0f18192848f 0xcaa0f3c1e303cd 0x78c00a432b83c6)) (q (w 0xa760f1829c802b 0x5da1eac1e312e1 0x78c24a417783c6 0x2f60f180bc87c7) (w 0x11ea0f1c08f0519 0x175407c428d8a06 0xcfe04a833e87d3 0x2c6a1f7c35307e5))) (q (q (w 0xff620b8bb50502 0x1a2a1d5c3ab14b9 0x96c22244018566 0x10ae152872a84b7) (w 0x10b616982d5123d 0x1d616982d100e9 0xc3c40489250245 0xacc16742d186d6)) (q (w 0x2b7403a42cf8e8e 0xb4e388872b0d16 0x654078806702f9 0xb4449b8809101e) (w 0x13343a2443386d6 0xaac16987490866 0x1d2c16782b3054a 0x7f618781fc859f))))) (q (q (q (q (w 0x7f43a480750801 0x18642d484cd0e8a 0xb3c22f874b085a 0x1d4155871080eb) (w 0x7f626786d880eb 0x1d2a03ac74b00ea 0xb4e15582cf83fa 0x75424f84a50c25)) (q (w 0x14f428184ff08be 0x6342eb82de8803 0x14fc242809d0802 0x1d411282d504f6) (w 0x1cac09482d30e22 0x1ef41d78753054a 0x1d44117842a831b 0x10aa0c6c075031a))) (q (q (w 0x1d40c68649045a 0x12b4184876c80eb 0x1d2c266874500ea 0x1d2a03ac74b03fa) (w 0x1d603a874d098e 0xc3c0aa88930209 0x13043a5410586d6 0x130a03ac0750e9e)) (q (w 0x1eac0bc4155895e 0x2ad429a8b42831b 0x163c08541fd84ca 0x332169c4fd00be) (w 0x40c229407780ee 0x1bdc15782ce85ab 0xac169407580ea 0xb4e3f5811c859f)))) (q (q (q (w 0x272200c51d0139 0x17ac078442b86c6 0xc3c280442d8812 0x5f6215817c886b) (w 0x10ae37d84370fa1 0x100c16089090c89 0x10f62ec86030b8e 0x1d4208840f03b5)) (q (w 0x944a780b483b7 0xd941db402586d6 0x11860d987d2881f 0x17641df8509124d) (w 0x160c3ea888b0bf2 0x1f1a235c0750826 0x1bc52142918522 0x7a60f4877080df))) (q (q (w 0x1e443dc81f50d31 0x1be03783b283eb 0xf7a1d9c2bf0e79 0x1cf21efc4a30302) (w 0x1f4c18d8467054a 0x3b439180e90d3a 0x111a070c0e10cee 0x25643ca40e987c2)) (q (w 0xef41ee83e30f8a 0x148c3e840ed881a 0x140c1cb809d01da 0x264034865908f6) (w 0x3842038963030e 0x24dc0b940ed86e2 0x1e541a587610637 0x152a1a5c37101c2)))))) (q (q (q (q (q (w 0x222c23d83e38a06 0x26b43c48583039a 0x94a236c281012a 0x262c0ee82a716f6) (w 0xeca0eec47b0a7a 0x152c31b85c7054e 0x11b434e81dd0a06 0xd3433b87c70502)) (q (w 0xd2c21383e70206 0x384203840d12c6 0x3b43ba872306e2 0x174c3b541dd8e0e) (w 0xdc40708407081a 0x3b43ca87750d3a 0xa063ff87c884a7 0xf9c33b846d0f8d))) (q (q (w 0x1a74391840d084e 0xdc4070840704a6 0x1f4a076c0ed0eea 0x77407682538566) (w 0x3b65468bb90e0e 0x210a0eec60b0905 0xbb4058434b84f6 0x25431089be8163)) (q (w 0xdb43ba806506a6 0x19603582b30d3a 0x26fc1de84530dad 0x8944fd406b8eea) (w 0x2541a9806b00ca 0xdb43ba82b30d3a 0xffc40583e480cb 0xdb43ba835300ca)))) (q (q (q (w 0x1c8c0ea82b30d3a 0xaac157870701da 0xbe017898680cb 0x38418d80650fa5) (w 0x8b40458a2e80cb 0x26b443089f080d7 0x3b603287d081c3 0xeda159c9db0e0d)) (q (w 0x1dd404c836f07b6 0xece31a81068637 0xadc0f1847d002d 0x7ac1b987c50eea) (w 0x21dc22b833301f6 0x29408f85850ada 0x1f4422c83b30cb2 0xae200bc2530d3a))) (q (q (w 0x1dd413d8237011a 0x7ac1b987c70f8a 0xa8c39e84570876 0x1c1c1548a210e46) (w 0x3b4129869d002e 0x1c8a07dc65908b2 0x3b43c382a9142a 0xa8c39e82530d3a)) (q (w 0x7ae3e380170e0e 0x7ac21d829b0ab1 0x1c1c4ce823f044a 0x3020f5c0fb002e) (w 0x8e404b80790a4a 0x1c1c4ce88ed03d6 0x267412180fb002e 0x5e00b870701f6))))) (q (q (q (q (w 0x25e1298a4b0d39 0x25c3e3843b035d 0xaa452987231442 0x1a74076823b0482) (w 0x5c09a873d04a6 0x1c1c05288b8812f 0x4cc129869d012e 0x89400b81350e7a)) (q (w 0xaa451082d2812f 0x3b4112809704aa 0x1cf409982530d3a 0xb4a04bc017026a) (w 0x288432c87c5046e 0x30607682530d3a 0x1a94139827b0521 0x3b43918a210182))) (q (q (w 0x1cf409982530d3a 0xaa404b8017026a 0x1cf45f38658812f 0x1c1c060c0a5026a) (w 0x1a7400b8133012e 0x2064391409784a6 0xb4c34e40fb8f0e 0x28ac29641af844a)) (q (w 0x2eac08685950516 0x162c31180fb01be 0xd6454285e710fa 0x41c3ba87c50872) (w 0x1e1c1de83db07da 0x1c1c129869d01da 0x4cc03c80971772 0x1c1c060813308b2)))) (q (q (q (w 0x94c34e80171772 0x1c8c5108a34802f 0x3c55d81de812f 0x21dc2c1889d0f0e) (w 0x5c441811b0b0a 0x306129869d01da 0xaac04b82a51455 0x1a74076820b0a4e)) (q (w 0x2e44e940df84a6 0x3043ba80df0f8a 0x37e15587228183 0x1e1c06087c71462) (w 0x222c44e85b50cee 0x5c441811b0b06 0x1f4c129869d01da 0x29405c88148183))) (q (q (w 0x1a7406080950eea 0xfc43e240fb84a6 0x105c0ea843f06b6 0x2143c387c701be) (w 0x1f4c07d80950eea 0x30407680170cee 0x1a92060c2530d3a 0xa8c39e80df8d1a)) (q (w 0x5c44180c10e0e 0xaa4129869d01da 0x37a060c0c10e0e 0x1a7400b88830552) (w 0x37e39e80ed04a6 0xa142df81d70ac9 0x228415c87d503de 0x28ac04a89f7067e))))))) (q (q (q (q (q (q (w 0x1cf43d286c70e0e 0x1dd441c80df81be 0x15422983db07da 0x5c44186770f0e) (w 0x30407682530d3a 0x55c57487d081f7 0x37a086c39f07d6 0x220c33b878700aa)) (q (w 0x30418d80ed0d3a 0xae206fc01704a6 0x14f43838225012a 0x23242a54157958e) (w 0x1f1c44081570a06 0x103444186770f0e 0x6bc2f84157821a 0x43444180df02ae))) (q (q (w 0x30407d831b0e7a 0x3b4129869d002e 0x81207dcbfb01bf 0x41c4e087d105ce) (w 0x4dc38380fb077a 0x220c18d80df0546 0x3b4129869d002e 0xa943e940c18182)) (q (w 0x1f4c15782b281bf 0x2f443d940fb8e7a 0x1f542df80fa821b 0x1e1c08687070642) (w 0x19dc06080df0cb2 0x94c00b80ed0d3a 0x2a140e683ee802f 0x9cc1de872304be)))) (q (q (q (w 0x13f402b805f051e 0x103440b84130f8e 0x21dc2c185b50f0e 0xb0439e40c18b0a) (w 0x16fc2f88225049e 0x11aa07dc9bb0faa 0x183430e84a9029e 0xc7c52f85cf0926)) (q (w 0xefc07d87c7135e 0x30422783bd0dae 0x1f5444e888b0bf2 0x1e1c3d289bb0b06) (w 0x1d429387750f2a 0x1c1c00b80ed0183 0x3ee129869d1772 0x10343e382970069))) (q (q (w 0x1f542fc844f0bb2 0x1e442686771376 0x2ecc42686770262 0x1e1c00b879501f6) (w 0x1dd45dc870701da 0x6a201ac2530d3a 0xa4c05f82cd00ce 0x19dc0988079006a)) (q (w 0x1e5407d8bb3109a 0x1c1c0768787002e 0x94c34e87751772 0x17640f981da806b) (w 0x1fb42fc852d089e 0x193403cc5850faa 0xd411280bf9376 0x3ec5d987c50f4a))))) (q (q (q (q (w 0x3b43c380170f2a 0x1a743ba8bb90e0e 0x28ac05f403584a6 0x4363e287070f4a) (w 0xd432c8233017d 0x3ec3e28bb3021a 0x3b43c387a50eea 0x5c3ca82530d3a)) (q (w 0x228201acbb90e0e 0x1c8a03cc11b00f2 0x73427d81f704be 0x14b4281847b03b6) (w 0x160c2c285b50fda 0xdbc3d2800d0012 0x1e5420987c5006a 0x4740768787002e))) (q (q (w 0x1a7205fc2530d3a 0x5c3ca8253139e 0x18419880a081f7 0xa8404c8131076e) (w 0x8cc14b855b0cb2 0x104c05f87c71456 0x3407d840d102e 0x1e5412980ed0f0e)) (q (w 0xd41b78707002e 0xeda030cbb90f8a 0xef43f180bf8132 0xd41b7801700c2) (w 0x227418f83fa80c3 0x46c08b858305ae 0x19643e383c90826 0x214034809907e6)))) (q (q (q (w 0x1e9402a83bd076e 0x1e54129869d0f0e 0xd41b7839f002e 0x1cf202ac06101da) (w 0x15c139829717e6 0x113c2ec840d0f8e 0x1d543ea86770bf2 0x2fa034c08b0236)) (q (w 0x154034865907c2 0x1c1c01a836f00c2 0x1a7407687871772 0x5e00b879504a6) (w 0x15a201ac0750acd 0x1d42e6405580ea 0x1a603a86b680c3 0x297a05fc0750abd))) (q (q (w 0x1d44f240fb80ea 0x4c603a86c4821b 0x1b0200dc0750035 0x1d451d413780ea) (w 0x55e03a8b84829f 0x3fa0d4c0751711 0x1d40d840ff80ea 0x6c603a8926835f)) (q (w 0x36a02cc07500b1 0x1d42e840db80ea 0x7be03a886683d7 0x24ea0f9c0750651) (w 0x1d420c41f780ea 0x11ec2d88a7480eb 0x12102c5030c06 0x124300423991b2)))))) (w 0x8fe08a824c8477 0x1582019c00d0065 0x133c33940398072 0x483)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1425454),(5,9335174030109896728768),(7,12765664863547799822362),(8,10552519497145680912406),(9,1053922586415644778),(10,9335174015815440072885),(11,1080944732324888602),(12,14362787926),(13,2332729673507802052770283804803106),(16,136903090692231),(17,1062978718568669323),(18,8670983145520625279090),(19,1058466322848080019),(21,995415378846400626),(23,71032472508556705922474015),(25,869281600038428811),(26,1823976541990764550),(27,14161666199),(28,120410416046219),(30,1135012671697158205),(31,986406527370879090),(32,16107913306),(33,13892935819),(37,103670001262959567227592760),(39,8670938094126087684160),(41,8670956108524597166144),(42,1841990940500246534),(43,1139547609687883890),(44,34456525915544701768908806),(45,247616118444883903609112182790),(47,1139547609688113266),(48,218259769688140),(49,1139547611097399374),(50,1080984320984899696),(52,213311967363148),(53,37783174906860529969782809),(54,1098993768202395762),(55,9335137998015014060238),(56,118761685672083),(57,76473745564587181741637746),(58,255045873415242229076319330314),(59,63145470000320874737957369572219166779),(60,164715609117155299606559870837244756705302),(61,136905372541104),(62,9187564034427402395801),(64,1085496717980836020),(65,121508719665298),(67,37782289463144991978414102),(68,972895730905194647),(75,4868318102952823195198354429829142),(77,972895730905170071),(78,14228750536),(80,119311441690777),(81,7932964726946336424000),(82,1013393482733314071),(83,986406528108871734),(84,1013428127551553686),(85,139103053766856),(86,16980386008),(87,8043748803868984664179),(88,64987511369154562693996691),(89,968386083359498375),(90,123709622509772),(92,16980386013),(93,396364601266266134),(94,9335174030111171895410),(95,1751918947952836614),(96,41377089701773414897772038017914232858),(97,8670987648569691291822),(98,7416487435122425118868),(99,139102986346675),(102,940931153109909574209830920251),(103,4612095886679771406365),(109,14942272559708702466054),(110,98967926169768),(111,1966273),(112,2398342469450127876118),(113,542278794823679445675146977338),(114,8670956118424497135763),(116,9187464955233519714418),(117,542273958972736937284570701847),(118,131956093378672),(119,8265105228602035347534),(121,15705309280),(122,15704719384),(123,3383607),(124,1441218405574606903),(125,7707625170669437038700102800842828),(126,1121520016703471816),(127,14351814606019314769930),(128,9187577558972931694792),(129,136904298930380),(130,9335110967620418527346),(131,123709622419609),(133,136903762043084),(134,4427745561524495286324),(135,1121520014421336178),(136,1139543212648243404),(137,1017931727581429874),(139,3394610782210705539094),(140,3247018808625449877526),(144,1139547608681250930),(145,121510733349021),(148,136903761952921),(151,1020159315624173911803374870587),(152,14942272545964605792262),(155,15089702383366206349318),(158,10847144907794660253702),(159,262473513392659557448776220682),(161,8892344074953620176926),(162,1589839392301080632),(163,94018043199622),(164,98416089710726),(165,124804368777350),(167,4132561623150076985388),(168,14905419600110310195234),(169,123709555277981),(170,1085496716369977517),(171,1824026575273467997),(172,139104395567159),(174,8043492053604811415611),(175,139104932937830),(176,117661637345355),(177,9187451444438664429682),(178,194620672491619),(181,5608057922228349820951),(183,968387179649851506),(184,8043492053602328338479),(185,1966314),(187,8338914727845095194738),(188,100614307520609),(189,1013431425616298014),(190,8154447287109207785622),(191,11807033228537447759978),(195,986406526230118514),(196,20771459326486016481161409988254851098),(197,10994736881380184383498),(198,8670956116773618786401),(200,1058470171138973835),(201,9187446934790850691186),(202,8892389103253648261258),(203,1917087),(205,19109802617489906538005272892369387551),(207,1414190210337841178),(208,9335137998015013798062),(209,626472622171607639805522198643),(210,1058470170803470504),(211,36573585126071831024336951),(212,1837537374155579485),(213,9335174030110500823154),(214,8154433776310325674119),(215,14351832620417824284678),(216,940872213068901052624753360980),(220,1139543212647899307),(221,71032730817082911465283752),(222,75264524574542227446349976),(226,1139534415279685789),(228,139104932995265),(229,9335137998014611194030),(235,175926222970921),(236,10551947470167238500377),(237,307044495029306098179413598260),(238,1837530227665584168),(239,12618090910408166268950),(240,100617327632498),(241,11437526309087280939033),(242,837769598330101906),(243,136904298823840),(244,1008923974476546137),(245,15052993577442018517068),(247,213311967469652),(248,9298280541962477576307),(249,117270416639050752291512379),(250,76170591488721169762705458),(251,309515236545922655257369051170),(254,616566986015743308827255562354),(258,106695451740485815003176982),(259,9335169523761758765171),(260,292766413452714010),(270,136351186878518),(271,1121515066619011186),(272,9298244509316563935374),(273,123709756276889),(282,1441220608355999797),(284,118211392626734),(285,72543186917134474973069424),(286,1022612221130992629449635618845),(287,981886983817388059),(288,10469367836),(290,132506990256174),(291,9187564034978500583605),(293,76472638732920062094139546),(297,1966239),(299,11879440430),(301,767549120744280908782603853851),(306,132506923385005),(307,120410416398475),(308,15237528551280588808230),(309,1121528812863496361),(310,126035128862779262621941786),(320,1292599620019126359),(321,123617277192009961460531234),(326,115460667252850),(330,65289927304997659861041304),(334,123709488111773),(335,4464634540573453680695),(347,12618117929805699014681),(348,2398346976348290105366),(353,990912325082046578),(354,12618090910408166268998),(355,1017933926738837618),(357,136904298463389),(359,76473745654661374050680946),(360,8670956121173276205170),(361,35737886253082),(362,136904298954956),(366,13825671192),(367,98967590625448),(368,136355616891085),(369,1139531116678127770),(370,986399382491603098),(373,4464621025927757307959),(375,8855301932278463569979),(377,567633027192194490825643574447325862641686),(378,1032479775902164654429017956383),(380,8670956121173276352647),(383,11678236702),(385,121510465020110),(386,1032495794575179479080858001434),(387,1139547061341552840),(389,1139543211977154775),(390,1085496717511073962),(394,3210102802481504575514),(395,8043618185727237677083),(396,9150512907648506642489),(405,123708749914265),(406,139104865886413),(410,14564114486),(411,9187564045424532250829),(412,13825916982),(413,9150670557277851451607),(415,26296534919090934823247901),(418,777492843671939859775008243771),(420,544971292730974230),(421,562985691508891670),(422,123709890977992),(427,4125806661722910743014263376384913609589063714),(429,37782326473739374294351901),(430,12470404365078758055954),(431,37783396492985339442847800),(432,846853145309220564801958363154),(434,118211795902578),(436,120410819158130),(437,120410953375858),(439,118211661160562),(440,120410684416114),(441,1013431426757615773),(442,963886882650996851),(443,8043748803866770071667),(444,123709488201888),(446,9335137998014611202205),(447,9150449853955188408377),(449,1121528812595151024),(452,950361788171845811),(453,123709890822301),(456,8043744285425212391538),(457,9187564034978970435768),(458,15100780697),(460,9335110970919087186035),(461,121510330515570),(462,126035128903319903525101618),(464,9335174009766783688818),(465,1589819052812550214),(468,968391028141899890),(469,119311173214342),(470,136904298733725),(471,9335174030111171772494),(472,9187564039927309656264),(474,972895730905047175),(487,963870386419859479),(488,1058466323519627468),(490,123709823836364),(491,139104396075177),(495,71032730740440344408875034),(497,1711502556964552764),(498,391858252256043039),(499,1139534415481421978),(500,4464503914743447609375),(505,1139547609016713330),(507,1558296054712647757),(510,1032507885051049904115563323421),(512,1121531011081502901),(513,4612122917624928018491),(514,66499000698567076326113426),(519,972895731307430002),(526,76170370343981557553160223),(532,9150296712869919252510),(533,16711794857),(534,66499000662538279307149450),(535,76171182131347190535807123),(537,596758131408097943981997146226),(538,8670956121173276180594),(539,136905372278830),(542,460568706347327129583469920321),(544,309521584070553912365539541018),(545,37783211921946417352228890),(546,11437373169657520209951),(547,986407080079573106),(552,94905288935630121780789279),(554,37783175050993310903001119),(557,118211795427475),(558,1917155),(559,1859699),(560,1966127),(561,206716307021912),(563,157784281145373),(564,139104664068210),(567,134155586650226),(573,134154512908402),(576,13651113095330942828587),(581,76171514195253017416630387),(582,9298276038364058181832),(589,9335137988668561154249),(600,1139544861915750605),(601,614080526249628212967766605884),(604,1121528812594921645),(605,837755300987322429),(607,14362820694),(610,76473745654662473360932978),(613,1425515),(619,544997683224911928),(620,9187464955233519591538),(622,37783138157505163483897887),(625,16643981359),(626,8080637785666051260531),(627,37783175050993310567456799),(630,113809051148334),(632,134705409843314),(633,9187564039927309738191),(634,105562713940032),(635,124808731189362),(636,1139547610090717298),(637,842271545871089778),(638,139104933027954),(639,136905641074802),(640,986406529451376754),(645,66196141802114400809312278),(646,1531950),(648,1139547610761887858),(649,1139540463198052466),(650,1139528917520367730),(651,1139534964968824946),(655,4243043903918284660762),(663,1139531116342124698),(664,9335174030106943537182),(665,972895729294139506),(667,9335169523761758806131),(669,124259378307186),(674,9187460451637516640371),(679,292764215704543257),(682,209465354231867),(688,120410415939723),(689,14315123789751604543522),(693,15089887040847405711394),(694,3449143),(695,3481903),(696,3514655),(697,3547451),(698,37782916774058281973399612),(700,1139547610090455154),(703,157788307726395),(708,28789956630),(709,3547423),(710,14499591230488700059682),(712,1017933924591100018),(713,9150404801458388541468),(715,1121530461929537689),(716,3186983),(717,1139547610761625714),(720,3383599),(723,10552402388157576249399),(724,3514715),(725,1116998272919207993),(726,34760011924705551143452694),(728,3547447),(729,3383611),(730,3416379),(731,544759813427198308464242081834),(733,1711498158918041660),(734,711649014735487006),(739,3547457),(741,10588822942266880737311),(746,176477455179807),(747,1121515068766748853),(748,1585335794821455960),(749,3187027),(751,990912328437547147),(753,34760196396652087829258262),(756,80273610948710),(757,120960977551507),(759,563009333223759931),(761,74962293205176722878677106),(763,76170591763467142023053466),(767,129758144356491),(770,1116991675178483832),(775,990912328974811250),(776,9335169526510873321587),(778,3416435),(779,3039579),(783,16107421726),(788,37783211994004011390222378),(791,75264192533143952200892568),(793,8670902071378999722038),(797,9335038907277064642675),(799,1121520566325100658),(800,1139531664151781490),(801,11437499272096353927190),(806,3209985700644520189978),(809,8670956121169920614514),(813,4612208489316584267836),(817,113813010899083),(822,14020088509750865256508),(824,1017931725836279922),(828,9298023790046821474326),(833,4464548965583463874585),(843,37783396492987538466070557),(845,123707273224246),(847,1067421837338091579),(850,35738154688538),(852,819735405792378934),(854,837749804301860922),(856,864771402066083904),(857,927840490828922958),(858,15237960912789815353375),(861,981864992377716826),(862,1008886590141939808),(868,101709187899414),(869,5030592236878516465518603496251450),(870,9298140884736309698590),(879,819754099772031030),(880,12214460470),(881,118211393167499),(883,16107618358),(885,15101239456),(886,15704965174),(893,1687599),(900,864777996719325206),(906,9150593984536695742522),(912,15704997946),(914,9298167939323516395550),(927,105564860842038),(943,1917134),(948,8043744286519219970071),(951,1085496717980688557),(956,1121530462130839705),(957,9298122867041077305433),(964,4611951758295274070038),(967,61357597441320861768589334),(969,2312442301262406305528384630046738),(977,121509928083654),(980,1139543211977072800),(981,129207314800775),(992,16913350780),(996,1585333595798208599),(997,1135039612953886941),(1000,1966286),(1001,1966254),(1002,3383583),(1005,128652659474566),(1006,1117015863091576921),(1008,19260776508),(1010,1288079525166702614),(1012,29058670648),(1014,3449209),(1015,3088705),(1016,8892393559568301957176),(1017,118761685901447),(1018,8264979067335235330075),(1020,1121530462130839731),(1021,4464634536726975152184),(1022,981886980193509403),(1023,2892063),(1024,4612172457769041354808),(1026,12214255663),(1027,4464580488581832212536),(1031,13892804747),(1032,129206509478030),(1033,29058392090),(1036,10551947485560669921311),(1037,7708093146764150929878369727389722),(1038,131956429242426),(1040,1966187),(1041,157236270161951),(1043,11437526296992653131814),(1044,1441220604597854264),(1045,131951194357894),(1046,1139547611030290645),(1047,837771247731761298),(1048,2629947),(1049,4611978784842518511658),(1051,139104396075240),(1055,1139543212648317130),(1056,21542199318),(1059,3121505),(1064,3514721),(1068,27917541402),(1069,3383643),(1071,2842939),(1072,2580767),(1073,136355617013960),(1074,1134987379708313724),(1077,117661637345419),(1078,226507516026905),(1079,2629943),(1080,16913399932),(1081,2066283055127776673814),(1082,391848905736118303),(1083,3449175),(1084,72846488039973085749190712),(1085,13825720350),(1086,3383639),(1091,9150593984536427307062),(1093,3416445),(1094,1121530462063755417),(1095,120960977551387),(1096,9150593972441799458873),(1098,436899747295928380),(1100,5131994359914411246737367526473750),(1102,3416411),(1104,2066283061724846440470),(1109,981847947531182163),(1112,837755299443515453),(1113,4464634536726975143992),(1115,113262583988288),(1116,35737886253078),(1119,9150449852302700060736),(1122,837756402579324955),(1128,113643639274792352479641625),(1129,20871389240),(1130,3383667),(1133,864792845160399020),(1134,4612208495362153349176),(1135,4612208486566060326968),(1136,1135039612953886924),(1139,86742604520875811462660118),(1144,9298275992726473170974),(1145,157236269932573),(1147,132506721984687),(1148,13651153631026661179442),(1149,175930249584699),(1151,9150449851754554531870),(1153,13825998912),(1154,292766965087682586),(1155,132503030800430),(1160,175929981149239),(1162,1139543212648317098),(1163,1666466560019808306),(1166,4543735167950094162212434165039134),(1170,118211393175753),(1172,2066283061724846440473),(1173,4464359791307088150553),(1175,11585073225236054728730),(1176,123159128260666),(1177,132506990272685),(1178,9150670556727625769158),(1179,1058466323049865370),(1183,972895730905194646),(1184,1013428127551529110),(1190,968389382431228038),(1195,118211594494102),(1206,13872496542762007986201),(1216,4243142982560129671199),(1219,129207314800838),(1220,1058470171944542378),(1224,1288077324264357913),(1227,4611978784842115702810),(1228,1121520016703504534),(1229,20871110678),(1232,4464634531777360658488),(1233,35738087579677),(1234,3394610777814538117142),(1236,157788039290905),(1239,12765709902292852490266),(1241,1139539913509396685),(1242,1139539913509298381),(1244,15101296729),(1245,1288077325875011610),(1248,3247018808627060531226),(1250,4612208489316584456252),(1251,972895731106373811),(1253,972895731106562248),(1254,117661637361864),(1257,136904298954967),(1259,129204025663563),(1261,175926222970905),(1262,129206979256525),(1265,12765561280205473407007),(1267,11437499272096421175334),(1269,8043600154838469697559),(1271,9150422813657874776121),(1273,120410886234317),(1274,977399330801049742),(1277,391843957598208031),(1278,8080642293663725174896),(1279,1085496717980852429),(1280,1053962173465329862),(1282,62567150454755190760529942),(1287,74960116241692341310070841),(1288,292766964886265882),(1289,14631419994),(1290,4612095881731566403615),(1291,4612095881731566198806),(1292,562999985562935327),(1293,8892393559566422908984),(1296,8855419042361449373723),(1299,118761685434451),(1300,1302631),(1302,292766965087748138),(1303,37783174906860530037088278),(1304,940939013525403965817992208413),(1305,136903694680181),(1311,13651113095330674655303),(1312,4543735157975533664551676160458777),(1313,1139543212648267957),(1319,139104060145757),(1320,14020088512500852293692),(1323,128107467563142),(1328,1085496717980950733),(1334,157236001693727),(1335,136905372827849),(1336,9335137998014275797193),(1339,9298140911124588765262),(1340,15201252107413974097985),(1341,63475173277808086433841299),(1342,19194404895),(1343,129207784546474),(1346,12617969311018801094687),(1347,7600896314770914394139),(1348,16644685944),(1351,9298212975316300472413),(1353,837768498281513018),(1360,11806479223652350386231),(1361,1581102),(1362,16107700288),(1364,139103322202328),(1368,16912449649),(1369,10603585566),(1371,819742000445841431),(1372,864788446912536744),(1374,139104395583661),(1380,981883686357368922),(1382,23689961528),(1385,120410079993883),(1388,131951999377438),(1389,12953305118),(1394,129207784562827),(1396,119311374606538),(1397,1058466323318300872),(1400,1135028616763613340),(1402,9298280541963685626060),(1405,8892141388779454971934),(1406,1085496717980590253),(1411,1139547610761617589),(1413,15704768542),(1420,1049457474863251662),(1421,1878051626175143962),(1422,34759975017706603835285526),(1423,1139544862318485692),(1425,837756402579759239),(1427,120406858768467),(1428,129207314800782),(1429,113260167438364),(1432,11585046203638290464813),(1433,7489792475123534782486),(1435,9298140900131283918875),(1438,1103500670391722134),(1439,6715326496793754263686),(1440,139104396075184),(1441,124806650757288),(1443,9150566931049000927325),(1444,9150404784419448447030),(1445,8707921662516351344815),(1449,132506721984681),(1451,11437499272096421175318),(1453,1053941280395296874),(1456,1916975),(1457,98967590600806),(1461,11437373169657520111647),(1462,8670987639219748421766),(1463,1445703312832978970),(1464,1441187618913443865),(1467,1687745),(1471,7896044216647773003834),(1473,981870487519322139),(1477,15034073184),(1478,1085496716705767594),(1479,1058466873409659027),(1480,132506923163821),(1481,16913121404),(1482,15704752156),(1483,15705260122),(1486,981853445089402973),(1487,228704525967391),(1490,118207567044691),(1492,1058466322848161951),(1494,16107651130),(1495,16107962464),(1496,1058466322847604819),(1498,981871590654828571),(1499,16644964472),(1500,1966263),(1501,120410416210059),(1502,15705047104),(1503,1917102),(1504,128653061840920),(1505,1917111),(1506,12482723887),(1507,12483674170),(1508,14631231578),(1509,1499182),(1510,16912449583),(1511,1425511),(1513,12885426223),(1515,1080980472493310064),(1516,13825949754),(1518,1085497266461556937),(1519,8892393622247378116809),(1521,118761685377159),(1524,35737819144217),(1525,3394610782212584628246),(1529,2398346975798534291481),(1530,75264524651112766155096154),(1532,11437526317883373985814),(1537,1302574),(1538,11879669806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfc12089a31789 0x1282120c00517a6 0x133c5b087b90d3e 0x1402182a9178a) (w 0x10c02987ca8087 0x12452b82410862 0xa8c003833d0682 0x103428082b10552)) (q (w 0x1f4a021c3110812 0xe402185610092 0x15840248bbe8073 0x10c22f8ae48087) (w 0x19ea01cc0390087 0x247435040499346 0x133c3c8424191fe 0x9361d5833c8487))) (q (q (w 0x6455983e50dcd 0x11c13382e706a6 0xe45dd80050ac2 0x9c404180c484ab) (w 0xb2409c82b511b6 0x1384572826509ee 0x99c17d825511c2 0xc441ba824d08b2)) (q (w 0xd34213803b1776 0x177c21284230842 0xe4003800d016e 0x2d82041c561008e) (w 0x2eec0028083126e 0xc442ef834d124a 0xc4402185008107 0xbfc1f287048087)))) (q (q (q (w 0x2eec19e82e70996 0xe400c8561008e 0xc4420583530086 0x221c1d187c8816f) (w 0xb9c52b85390e16 0xbfc00c833d005e 0x2b94278832f07a2 0x103405b803b0942)) (q (w 0x139420583530812 0x11c0418043001a 0xc4401c8bbb0ac2 0xbc37f4007800e) (w 0xd4c05b82ff000e 0x20c02180190816 0xe41888561008e 0x2d82003c80f1776))) (q (q (w 0x2db201cc0050186 0x1c0a58007171e 0xdac203403b8bd6 0x11e33881768087) (w 0x20e25685ff0329 0x193a05bc12d0445 0x2a1a062c65f08a2 0x2e4a096c8c5099a)) (q (w 0x24120cacbd90bde 0x4b64818bd9025a 0x25a0cac1951205 0x1c8a111c22d0116) (w 0xa2126ca210a3e 0x123c267813f0002 0x1b1c3d2858d0aee 0x16d430a826306ae))))) (q (q (q (q (w 0x8ac117811d0b06 0x28840ea86c70f4a 0x9ec13b82750446 0x6391848f049a) (w 0xa613f819f0a99 0x21441d28b27089d 0x9562df85c510fa 0xea133c7d5023d)) (q (w 0xa163d58275861e 0x178a0d2cb430349 0x217c007428b8826 0x11cc275428f84c2) (w 0x2e4c2668b9c8523 0x8bc386429394ee 0xa6e0ea892a852f 0xaae497883101f1))) (q (q (w 0xb4a159c0ff023d 0x5540024297852e 0x1cc406c870e82ab 0x3961b680e48593) (w 0x19520b1c3d302c5 0x11ea166c005099e 0x1b2101c20303f2 0x185c47c406d86de)) (q (w 0x13fc23d42d787f2 0x2244a042ff86ca 0x5be04c816e8113 0xc461dc89f50775) (w 0x2f3a18dcb611545 0x6d45514321854a 0x22ca0dac2630436 0x4a102c44f040a)))) (q (q (q (w 0xedc1dc836d05e2 0x28cc0d84013800e 0x3dc2df817e8653 0xc6c293820b16ae) (w 0xcbe26681e882ff 0x20a20e0c1c10009 0x11e40cd43319082 0x5142ec419b862a)) (q (w 0x1e43f68462828b 0xc563f280d90b0a 0x18ac0ef88d10f19 0x28fc16241df8bce) (w 0x104c1ac85050036 0x17642fc88d510fa 0xb161b4863e8037 0xa2e38b828b0e51))) (q (q (w 0xd5e1ac841317d5 0xda6002841d116d 0x1df2145c28b0e31 0x25432143758fea) (w 0xe8e5368702873f 0x6c4e2827b0d5d 0x160a00dc3c10a0a 0x25458e42f385e6)) (q (w 0x1edc26387be8767 0x25426387048777 0x1ca21e4cb0b156e 0xfae3c6870d1032) (w 0x81610286b50bf1 0x16a140c2811031 0xe9c5428219003a 0x12c20d80d501ee)))))) (q (q (q (q (q (w 0x2a840d382b90b7e 0x2c7a02dc22f04f6 0x15320d3c4690532 0x1be210cc7c9108e) (w 0x16a075c09501d6 0x172c536405b8782 0xfbe242838a8533 0xaaa1f8c4671045)) (q (w 0x2a843b343ff84f6 0x1cb438987650df2 0xd944e385148817 0x106e3d18a008833) (w 0x107638c87150bb1 0x1072210c86d0c89 0xf415c441d959a 0x2540434423847e))) (q (q (w 0x23ec3f78528884b 0x10e628284db08fe 0x10e425285550a91 0x12fa21cc50504f6) (w 0x15ac0f5443b87d2 0x8ee026823a887f 0x9e42ad84311655 0x1672231c4ab04e6)) (q (w 0x55c3034035806a 0x101c1a984ef02ca 0x53a0abc48f081a 0x17bc1c3819d833a) (w 0xd1c0ab88950a96 0x16cc46a888b04ba 0x147c2df85c10192 0x9ec0ea848f11f6)))) (q (q (q (w 0x15602a81a882af 0xa121a3c0ab0509 0xd4c0174387881a 0x81e2558206805f) (w 0x1563d086c300a9 0x10fa203ca6d097d 0x18dc2a68325094e 0x1c1404a817e887f)) (q (w 0xd7c4c0870c82ff 0x8143e444698782 0x68a102c0950782 0x218a235c45f055e) (w 0xce2103c20705b6 0x4b2235c75f08d6 0x1bc08a8b8b08c6 0x24c422f89150302))) (q (q (w 0xb7c0e18b40825b 0x1bc09684311486 0x56422f81a3122a 0x2452096c75f08d6) (w 0x6e622f81a30372 0x16a44f1840d040d 0x60406c82630b72 0x20fc2558301122a)) (q (w 0x1c82103c1d508be 0x6e45e144638372 0xb4a235c1b90dda 0x11ce06c846d845e) (w 0x11ac0dc83bb172e 0x1343ed446b88c6 0x92c297834306da 0x32406582e3172a))))) (q (q (q (q (w 0x92e22f8039000e 0x8bc0bf84bf05a6 0x1204131417f8dda 0xb02171c5b50c2a) (w 0x156428182e30b82 0xaac13988b10862 0xb8e263822f03aa 0xd4c04a83c11131)) (q (w 0x231429784bf0862 0x131c17180c90496 0xabc376822f02fe 0xeec22f81150072) (w 0x4b40dc846308d6 0x2074096c1b901e6 0x1b9c239804082ff 0x5fc5db87d3055e))) (q (q (w 0x8ec594417f825a 0x2c4055406580ca 0xbe4415803b06da 0x135c17587dd097e) (w 0x1b9c11780650982 0x26cc5db87d3031a 0x1f44187800708be 0x5cc096817f175e)) (q (w 0x1b8420540ab825a 0x18dc11785c7055e 0x1bec0028a5111be 0x2e4c13d8a890a0a) (w 0x1bec5e540b197b2 0x1e740ab8702825b 0x3dc4134157899a 0x12cc2df81d508ee)))) (q (q (q (w 0x55c205875d0df2 0x9ec0588293025a 0x2e4c5448b8b0a0a 0x2c626980ab17b2) (w 0x1f3413d84e70f15 0x2b4c2a641578e4e 0x17042d9888b04c2 0x12940c088fb0b7e)) (q (w 0x5fe187849d0946 0x1c9c3e6827b02ae 0x222c0d8415788be 0x1fec1e382c10b82) (w 0x134c20982af06fe 0x133c00285050e36 0xbe435641b98e3e 0xe92125c00701ca))) (q (q (w 0x254365804b1762 0xdfc37984bf0e2a 0x38c34b86668097 0x1bcc02582f90496) (w 0x6e438b830f031a 0x1c7c28284cf000a 0x2c40ab848f0e52 0xabc14b404b8156)) (q (w 0x1ee459b84cf000a 0x2ac05881570373 0x12fc00d8bc8852f 0x6e1998179015e) (w 0xa7c2df847704d1 0x1e0c37e822f1542 0x6c22a827b0a0a 0x2ac0588157052e))))))) (q (q (q (q (q (q (w 0x324155401b8096 0xdb40728937007a 0x11a425f82f9028e 0x12fa057c007045e) (w 0x10341728219124a 0x98406484090bee 0x9ec2a486370ae6 0x604057870d1692)) (q (w 0x127425184a5031a 0x6c5308039061e 0x2ac22f81570096 0xabc37f401b8162) (w 0x133c1ba800507fe 0x1c643cc879b0f22 0x9ec0bf80ab0036 0x2c400d87190f36))) (q (q (w 0x10200dc0ab08be 0x1c415404b88aa 0x1f44057c42f0f56 0x117c5d688710096) (w 0x6c5d7801b0156 0x12e05587c10037 0x152055c01b0775 0x3540688093073a)) (q (w 0xffc51788df0b82 0x1bb40ea822f1542 0x9ec05585051786 0x3cc00d87210096) (w 0x444056401b8036 0x6c1dd804b8c22 0x195202acbb70f9a 0x6a055c673072a)))) (q (q (q (w 0x2945ab404b8096 0x2c4157870c8163 0x29e41ca872901ee 0x2c61ca865f046e) (w 0x2c439489a30cf9 0x12c3dc84cf000a 0x2aa025c01b00aa 0xd4c1f340b19782)) (q (w 0x32406c83a5172e 0x26a44c8808d10fa 0x2e422983bd10da 0x41c25f80f5011b) (w 0x2e4229832d0616 0x12c02a801b0e42 0x712025c04b0f82 0x34633983990266))) (q (q (w 0x1c1a07ac3d11551 0xe5415786590446 0x3d43e98bad05de 0x1f440b9845f136a) (w 0x55e5dc86e68267 0x5e65d680d90536 0x4cc26080d10ca9 0x3460b98bad04f2)) (q (w 0x5e406882ab02ad 0x26d407a804101b2 0x5cc5d687d108be 0x15400d804b10e2) (w 0x15621382748097 0x1432e806b0439 0x1edc26787270096 0x3441ca804881a3))))) (q (q (q (q (w 0x12fa068c01b0e4e 0x151c4b6840d0676 0x17042e1888b0fda 0x19143f884a50582) (w 0xdfa099c50513de 0x129446e4157855e 0xe5401e81570fe2 0x1c7c26780050266)) (q (w 0x344282801b0a86 0x26e421c41338096 0x1704445854b081a 0x55e13d850511f6) (w 0x34400d804b0266 0x12fa099c3bb01a3 0x55c390417987b6 0x12c00d80d10266))) (q (q (w 0x4ce15786e681a3 0x55e3e98bb7045e 0x17d406c80cb083d 0x13540a78061033e) (w 0xc9c2d987ed0a56 0xe142df85c308ca 0xd7c41488df11ba 0x2eb413d882102ae)) (q (w 0x12c0688bb70a0a 0x1cfa00dc01b089a 0x68c1878731040e 0x117c4818bbd107e) (w 0x2a9400d87430e1e 0xf9425f404b8036 0xcf449286f505ce 0xd4c27a82e5117e)))) (q (q (q (w 0x24dc594830f0cd2 0x1c3c06482c90196 0x18600d8bbd1206 0x4fa068c8130c35) (w 0x26bc29580310462 0x16d444e87ed04c6 0x11c408e85830b0a 0x9f413f80d109d6)) (q (w 0xabc37a81d50882 0x141438787350826 0x1ce42678005098e 0x16cc31885468063) (w 0x7542db8263081a 0x604252818d0dea 0x1cc418784a3093a 0x1c3c22f80610062))) (q (q (w 0x240c3a0804b0a0a 0x19a2018c01b177a 0xb2406587ab00aa 0xdcc04440618e1e) (w 0x12fc065c33b0716 0x28c4274866906b2 0x16d444e86151116 0x21643a085050e1e)) (q (w 0xc439980610096 0x6c5528903177a 0xa4191814e81a3 0x10341e5854713c6) (w 0xef41ca84530c8e 0x1fb451885290cd2 0x16142da889d1116 0x11c408e85050b06)))))) (q (q (q (q (q (w 0x1d04025870f01a2 0x18439c84c1098e 0x240c5de80310e66 0x60422140d18036) (w 0x154251840d007a 0x1cc43d5830f050a 0xc4399806101a2 0x150c2828903177a)) (q (w 0x6c38787410096 0x59c413401b88be 0x12e05587908063 0x218a030c46d0de5) (w 0xbb418340d194e2 0x4fe22e8517126a 0x10642f986e30139 0x20c0888533076a))) (q (q (w 0xbec4314157827e 0x444207809c82ff 0x4fc188808305da 0x12ac0bf8836831b) (w 0x34625580d082ff 0xe1c3e441c586d6 0x3d64f980f4840f 0xdbc04c807114f5)) (q (w 0x866408809c80e3 0xd0210ec3950841 0x85a110c221091a 0x158a111cbf90f26) (w 0x24c07f80590062 0xc606b80d30446 0x152a02cc57f0235 0x11742818025081a)))) (q (q (q (w 0x97c0e682c708f6 0x961b585b51116 0x69c5a081c31525 0xc3c5a58b408463) (w 0xabc0308231047e 0x1c9c00d84ab157a 0x143908bd9175a 0xc2030c71f099e)) (q (w 0x16bc15d8235050e 0xd4c1fb40318b8a 0x21407f83b700d2 0x17642c483bd078e) (w 0x1c6c06587190826 0x1415786f30d56 0x2f64390871f099e 0x21442d48727175a))) (q (q (w 0x35c0188571080e 0x1aac38d8717047e 0x133c00282af0de6 0x1ab2018c7270e3e) (w 0x24dc5948371009a 0x2f640648031000e 0x1c7c26780050e42 0x1742b682228063)) (q (w 0x228408b8585050e 0x284202ec11b0572 0x2e942ec4069807a 0x1f5444e85f907f2) (w 0x474111c4130b06 0x1c6c209805d010a 0x1c6202ec7270d56 0x87202ec05d0196))))) (q (q (q (q (w 0x12fc20e89bb0faa 0xc4379806900ba 0x133c00282af06fe 0x2eb45ec87210e3e) (w 0x6c03087290e4e 0x237c281806c80bb 0xf407880e300db 0x1ca4168843505f2)) (q (w 0x81a071c30f000e 0x38c25f89bb0ffe 0xf421d40e3822a 0x1c643d580550866) (w 0xc402e871701c6 0x1ca415786f306fe 0x1c84267800500c2 0x1c9c38f8bad17b2))) (q (q (w 0x1812018c01b022a 0xd1a02ec1a707ae 0x174024406197ba 0xeec26780051722) (w 0x1263db87cd176e 0x17e41398a4f0f91 0x36408e87d50fc2 0x12ac3c18791097e)) (q (w 0x145b084cf02ae 0x1765dc812d055e 0x126c5b084ab10c5 0xabc5dc8453000a) (w 0x176096805d0172 0xac52183d71685 0xc62015c75f00de 0x286c071c22f0dc2)))) (q (q (q (w 0x24cc01584bf0782 0x1bec5c584ab000a 0xf5c507402b8ebe 0x1bf41f88593034e) (w 0x4fc55e80f1845e 0x6c018805d0056 0x2d040e18ac882af 0x70e06c823f034e)) (q (w 0xac09f815705a6 0x2af400d803100ba 0x1bfc5b789108057 0x12ac0e180f110f2) (w 0x2af400d803100ba 0xc52078c02b097e 0x1bb41e483c1045e 0x12fc07880f3172e))) (q (q (w 0xc402e81150056 0x17408a82b50036 0xc1a015c01b0062 0x144c056883705fa) (w 0xc7457440ad8956 0x126c196830b10d6 0x2e4056875f08a6 0x2f5a015c01b0056)) (q (w 0xd041a1830905da 0x12423986e681e3 0xac02080310036 0x6c018804900ba) (w 0xac0dc80488057 0x952015c01b0062 0x21e425f405d8192 0x12ac0568b8b038a)))))))) (q (q (q (q (q (q (q (w 0x1243af812d01c6 0x4b600d802b0062 0x18618784ab00c1 0x14b40f283530519) (w 0x18ac16186411132 0xcfc3f4840d172a 0x12fc1e483c1040a 0x2f0c3768177045e)) (q (w 0x2c209fc45d022a 0x27cc046833f020e 0x5dc554822f097e 0x4fc15780f30dda) (w 0x4b4030845d0072 0x6c01580310092 0x1941758132811b 0x41425f80f5175e))) (q (q (w 0x2343e887d302e6 0x6c01580310092 0x19f4064820880cb 0x26ea046c2d1086a) (w 0x1c3411780f904b6 0x171c2c585b1055e 0x1c32058c2070c06 0x154157803d07d2)) (q (w 0x12fc058879b0f56 0x1f042678005011a 0xac03287b91726 0xae018801b0092) (w 0x284c15780e31429 0xac2a18a8906d2 0x13743c540498062 0xc4015801b0f32)))) (q (q (q (w 0x19626e86fc80ab 0x24fc04e408d845e 0x3d61d480b18142 0x20c198808513d6) (w 0x23441485c105ea 0xbb410c408d84f6 0x224450a412d8752 0x154157808d0efa)) (q (w 0xc40158171000a 0x23600d8049022a 0x1bb455082f50b81 0xeec5cb80f31786) (w 0xac13d801b011a 0x100c37e408d8062 0x16a099c3c1045e 0x1ae43bf86fd0ed2))) (q (q (w 0x16e1e08133028a 0x1df437f88910849 0x1402a82af00b6 0x454018802b02e2) (w 0x2e7a02ac08d097e 0xe5433d8b471636 0x1c2c06c8bf30cba 0x17ca02dc27b0f16)) (q (w 0x218c22d84990cc6 0x6b422481130272 0xcec05a83790112 0x33a046c0830196) (w 0x114c3328af102c2 0x16ac083822f072a 0xff433240cb8a86 0x17041e78095072a))))) (q (q (q (q (w 0x4540658829010e 0x32c1f486fc8197 0x20c02d808d097e 0x9ec2a1801b055e) (w 0xc40158171000a 0x1260248055022a 0xac0248a19172d 0x286402040498062)) (q (w 0x12601580310092 0x101418683030895 0xdac006803f0ca6 0x11ec20683e2801b) (w 0x85c06481cd0086 0x268201fc36b0572 0x2c8c1de8123068a 0x61c2238957129a))) (q (q (w 0xdac053803f010a 0x16cc07b827b022a 0x20a42e0888b0b7e 0x8bc206806c807f) (w 0xbe4053860f0be6 0x10e1878007086a 0x15608d80c90a15 0x12fc3ea80eb023d)) (q (w 0x38c414803f0b7e 0x2a2437d8005055e 0x6c02480310056 0x103434f84da807f) (w 0xcf4142843314ae 0xc401f830f0f56 0x45400d80490056 0x11c21d86ec807f)))) (q (q (q (w 0x1c02687db0b22 0xeec3af82210072 0x150c00d803f08ba 0x124018802b04f6) (w 0x12fc53e8434807f 0x17143ea8851040e 0xabc3738aa10b7e 0x6c0158031175e)) (q (w 0x1f445db81730fa6 0x92023c049007e 0x170421d84350192 0x11c15786e71542) (w 0x1f443e98173176e 0xac13d8049007e 0x1e2012c01b0062 0x28c32385ab079a))) (q (q (w 0x1cd4027818d010a 0x1cc416489030046 0xabc37a84ab0e82 0x6c39c84cf000a) (w 0x76c294402b804a 0x17e411484750f92 0x1f5418a89c10fda 0x20641e080950b0a)) (q (w 0xabc37a802b097e 0x1cd400d84cf000a 0x1cc439c87410e1e 0xae01287430592) (w 0x1d0c01580ad0e65 0x2812015c0250036 0x4b432340318826 0xc4042808b0622)))))) (q (q (q (q (q (w 0xa0425f403f809e 0x1415786f5007e 0x1c3c2098903099e 0x191a01fc7310e72) (w 0x114c15b8449072a 0x273457482e705b6 0x11f40f14047867a 0xef408389c10c8e)) (q (w 0xc041fd840d08a6 0x22742b68877008e 0x1bd440c85830b0a 0x1404682af097e) (w 0x1ccc4818083099e 0x4540158543007e 0x1cc439c87410e1e 0xae00d80250592))) (q (q (w 0xfe1a083090151 0x2ef4012802b1549 0x14c594402b804a 0xac012801b1206) (w 0x153200dc025177a 0x64a012c3fb13ae 0x137c27084ad090a 0x11e25585108057)) (q (w 0x272a024c1f10139 0x7c2026c36307a6 0x1a7c537404f87ba 0x2c62029c40d0246) (w 0x223202dc53f0726 0x13640a5406d8a06 0x1563ff805480f3 0x152051c4ff0b2d)))) (q (q (q (w 0x15618782070782 0x77a053c8e7023d 0xf141198b570b62 0x1e2433783950c9e) (w 0x1ea404a81d50f1a 0x30651080c08153 0x8fa065c41706b5 0xe041ae40e3875a)) (q (w 0xf7a075c4ef09d6 0x44e187845f03aa 0x1bec26780c30ff9 0x2232091c45f000a) (w 0x42c04e824f167a 0x1bec26789ff0caa 0x12fc0458085009e 0x1422f81a1012a))) (q (q (w 0x4b606f82a50636 0x104c0508a2705ad 0x1e0c32a87b90f6e 0x1bec26780c313fe) (w 0x25404584bf025a 0x6840ea8005010a 0xa9409180df08be 0x75409180a70636)) (q (w 0x29e15280050636 0x1bec04180f50599 0x21404a808b097e 0x10d43fe4123800a) (w 0x4b606486fb099e 0x1ff4017c02f126d 0x4b425f86fb099e 0xa9405380050192))))) (q (q (q (q (w 0x454219412d8636 0x9ac0e38b628267 0x58c1c1810b048e 0x26401985e8827f) (w 0xbd400f87dd0976 0x45411185d90062 0x46c3ea85f90b06 0x20c09f81330f06)) (q (w 0x48c09686fb099e 0xc6c05382a5000a 0x5fc1dc401f81be 0xcc01b80d08067) (w 0x7c3dc80338222 0x1bec04184cf027e 0x37c18d82a5000a 0x9940d2401f814e))) (q (q (w 0xf443db824704d6 0x43201bc055061e 0xefc18f81b104fa 0x17644d7841305ea) (w 0x134c29381c9179a 0x17e42c1888b113a 0x1ee202ac11b0faa 0x1054209867306fa)) (q (w 0x1543db8281081a 0x7c25f80370f06 0x1bec26780830f3a 0x37c0538123025a) (w 0xa94002831b091e 0xa8c1528005100a 0x7c1908790803f 0xde1528bc6803f)))) (q (q (q (w 0x26c058401f803e 0x15604e82ed0142 0x26600f829d047d 0xd3417d88f700a1) (w 0x1eac5948987050a 0x7c06f8b77000e 0xc843814051822a 0xcac15180a50137)) (q (w 0x2a425f40a1803e 0x38c04c878b026a 0xa8c06c823f062e 0x7540da4099803e) (w 0x1994518870c814f 0xa8c14e83d50172 0x114c206800e8153 0x1bf40548335097e))) (q (q (w 0x2274445856d014e 0x46c2c185850b6a 0x264151801f0142 0x27fc06f8051006e) (w 0xe6a04cc0df08be 0x2e42248365052a 0xa8c14e83d5016a 0x103459940a18656)) (q (w 0x116422b878315d2 0x29e05281350642 0x444574878f1799 0x5844d240a988a6) (w 0x2a420680b915e2 0x1426787830ce6 0x29405080a7054a 0x20c1958037022a))))))) (q (q (q (q (q (q (w 0x37c028801f0132 0x7e5bb82a30136 0xde052809502f1 0xa9c56d801f0635) (w 0x9840c08024803f 0x1e0c38f84bb1706 0x146085805a804b 0x16e2bc838909f1)) (q (w 0x14aa04cc32f01dd 0x75428289e70522 0xc3c003842c8137 0x114c24287ca8143) (w 0xad2053c4f30762 0x6fc00240a98366 0x2d657d80048163 0x12068cafd0009))) (q (q (w 0x6cc0d140df9696 0x30e0d980c281c7 0x12077c1b31571 0x6cc0e5410d8322) (w 0x8e01180048223 0xe208ac2f90009 0x8ec00240398366 0x23604680048247)) (q (w 0x12096c24b0009 0x121404e40058086 0x7c00d861e8087 0x9dc06d81508267) (w 0x98c0f6816d02ce 0x16cc05a89e704ba 0x24442df8b4101ee 0x1a5433f80610d22)))) (q (q (q (w 0x60443d81d50d12 0x1a1c22f80e3093e 0x6c47f86990d42 0x4cc255820b003e) (w 0x69c05a8b4081b7 0x105413c8b1a816b 0x133c05a8661176a 0x18434889110b82)) (q (w 0x7c34486930d0e 0x1a8409980db10f6 0x18600f801b0d32 0x12740c084a50c51) (w 0x237a05ac30f0946 0x36e351827b0e4a 0x23c406d80b510f5 0x1a8c13d81d508be))) (q (q (w 0x23fc03086890d0e 0x36e00f801b0416 0x214400282070031 0x1a8441485c5099e) (w 0x1a24343827b11fe 0x1a64349801f0036 0x1c2002c01f0036 0x8c0cf85f30192)) (q (w 0x1294192814f0cc2 0x222c2a6823d0fe6 0xf1c281868f0b66 0x9042df85c1077a) (w 0x20a40a2817111be 0x1a4434e88ff091e 0x9ec35086830c7a 0x53a011c6890d26))))) (q (q (q (q (w 0x1c940114071864a 0x1a7434386a3000a 0x36c43d801f0036 0x82c34c80610982) (w 0x94c002c01f0036 0x18660180048047 0x36e030801f17a5 0x90a019c0830065)) (q (w 0x82c019801910f2 0x36c11780610956 0x138c03086fb0046 0x28a4002403380c2) (w 0x2d4336878281c7 0x117c0ea85050136 0x324206881a816b 0xb4421a860f0ce6))) (q (q (w 0x27c07a4133861e 0x4cc3c185d90fba 0x1e0a04fc0190106 0x27c1e08207028a) (w 0x1fb442884cf016a 0x3dc2d988d51116 0x16fc2e085c30b8a 0x2f345e28aa104f6)) (q (w 0xcc002820b00c2 0x8e06d822f0046 0x8e01186fb00c1 0xce0f18477100d) (w 0x140118a290f21 0x1407187b6800b 0x2e429b8452800b 0x1a6456c84ab015a)))) (q (q (q (w 0x7c219808c8047 0x2bc42528bde80c3 0x114c206817b0a9a 0x21ec3518395020e) (w 0x18f42148032811b 0x20c0308019011a 0x235444587ed0136 0x170c43d869d01ee)) (q (w 0x2a8426085bf0b82 0x1401186a304f6 0x23fc34486990d0e 0x133c105801f0036) (w 0x8e00f801b0d32 0x44423040339806 0x1400f80330172 0x10342dd8a1a80c3))) (q (q (w 0x4ac22c8457077a 0xb841e88448811b 0x26e22c84570dd6 0x2ea43c184170049) (w 0x222c04686730136 0x16fc2e085b310b6 0x1ee4117827b1542 0x133c37d871f0e72)) (q (w 0x7c03082530066 0x1a82002c023000a 0x7c00d80051806 0x1600287b7099e) (w 0x128a011c01f1549 0x15141878b290162 0x26d4085882d013a 0x10c4447402588be)))))) (q (q (q (q (q (w 0x46a019c30f0226 0x1ff43c188ab05e6 0x6404a86730066 0x1861058005004a) (w 0x19dc0198001012d 0x25407080610982 0x9400c8bad03aa 0x9610580050fa2)) (q (w 0xd4400b812301e1 0x4140b1804101b2 0x2ebc01287d1175a 0x13b41a04017800a) (w 0xce18784310076 0xae4206827300ad 0xcc02087fd17d6 0x19cc0e683f306a6))) (q (q (w 0x2eb4002833f13f6 0x1952019c0950fa2 0xcc112822d0742 0x288415c4033800a) (w 0x15c02f827307a2 0xec21880c08077 0x2545d6833f0cee 0x1f444ee820b0032)) (q (w 0xe8432c403b800a 0x130401d8225045a 0x5c00c89dd0066 0x82c3e8861f004a) (w 0x147a00bc023000a 0x300c00b40259706 0xce00f85a6802f 0x5a01dc01f0151)))) (q (q (q (w 0x26d416a401788c2 0x5c00280b90fa2 0x2e402f405788be 0x15c27e84b10206) (w 0xb9200bc017000a 0xbb402080c9061e 0x16cc1dc8451125e 0x19542df808507c2)) (q (w 0x1ac4148a2f0032 0x7d43dc89fb04f6 0x75400b80050416 0x187c3e8801f154a) (w 0x9340c0898880af 0x13043e3827b1066 0x75422f801700ae 0x1f4400f8aa5103a))) (q (q (w 0x1ff428f40578c3e 0x7c552827b0982 0x15c05780011562 0x7c55287d10c3e) (w 0x300c40e845f002e 0x11443dc405788c2 0x160c00085b50982 0x75400b811b1142)) (q (w 0x122a000c04101b2 0x15144cc8101071e 0x21404a80370032 0x82c057861f0002) (w 0x1402b845f002e 0x300c3e88bad0046 0x15e09582ca8003 0x1952000c4610001))))) (q (q (q (q (w 0x254045801901d2 0x19ca02fc20b010a 0x52c08d80e508ce 0x1c21a81150192) (w 0xbc064805880c3 0x130402f80610032 0x48c594402f8416 0x14057802f01da)) (q (w 0x21c4000861f0fa2 0x1374020402f802e 0x2ebc30f8871005e 0x400b881d0046) (w 0x111c00c402388c2 0x82c0428095006e 0x2a945d680230696 0x21c4000861f003e))) (q (q (w 0x13c453f402f802e 0x266407a81010162 0x29400c8089007e 0x82c0428095006e) (w 0x10450b80050002 0x1f4430f8871005e 0x5c00f8bad154a 0x82c00f80a90046)) (q (w 0x8b40a240019806 0x62308000802f 0x8e19989b5075d 0x11429e82010211) (w 0x147403f845b0276 0x43404e8a930d5a 0xbe00f89ff01a2 0x42c0c980550379)))) (q (q (q (w 0x5f201bc01f02c6 0x2842fb86ad00ce 0x1c187812d022a 0xbc4059403f94c2) (w 0x11622d86ad0083 0x8b42118b3f005d 0x1fcc3568367076e 0x114322808b086e)) (q (w 0x27fc086810b013a 0x1a1c00f870f0416 0x8c38f84cf007e 0x137a017c001000a) (w 0xfe256830901be 0x117c011804f005d 0x7ba017c0050002 0xc042d682e9017e))) (q (q (w 0x1c7c38d86ab139a 0xf440f88aea808b 0x91202cc45f0046 0x186549805f895e) (w 0x7c406b80d30089 0xd641de83bf022e 0x16438b828b0826 0xfc0178019012a)) (q (w 0x1c7c3948687099e 0x117c011820b0e32 0xeda017c0050002 0xd8c2518147004e) (w 0x9e003830f022a 0x11622d804110c9 0x2cdc32f822d1251 0x7c3a186a3008a))))))))) (q (q (q (q (q (q (q (w 0x19e11c86b0808b 0x1aec35e84550b79 0x19e22d80670082 0x16cc20985bf025d) (w 0x1ac32880c50c9e 0x53c2d98b3080ff 0xaf440085bf069e 0x1b3431e827b045a)) (q (w 0xca2044c6890d26 0x160c450888b044a 0x191c20981d90116 0x1cd439987310592) (w 0x2240ea807f003e 0xdec013804500ce 0x7c027810b013a 0x75401184d3091e))) (q (q (w 0x14000803f005e 0x66a022c45f021a 0x1ee43c68b3706b2 0x1cc2033c1d50d46) (w 0x114203fc73306ae 0x15d2044c81910c2 0x128c24f8301094a 0x1a2404a807e811b)) (q (w 0x14fc28e8bf480ff 0x12432781290a7a 0x894044864f0252 0x75404a806b145e) (w 0x16fc31880768093 0x1de2dc85b310a2 0x134c2f7834f0339 0x4a41e785e2812f)))) (q (q (q (w 0x25a04dc019077a 0x26c0f8809d06f6 0x1c94348807704ba 0x9ec06880490d26) (w 0x6402c806700fe 0x82c00f803f008a 0x117c0118333091e 0xbc0ea80050002)) (q (w 0x1ce40ae87b8808b 0xbc02284cf0072 0x422f8023003e 0x53a017cc03000a) (w 0x196c2f783250a0e 0x104c03b825d0306 0x1ee43c181d504f6 0xe438f87390f22))) (q (q (w 0x117c011802f099e 0x4269848f003e 0xb6c1c1402f800a 0x20c5948aeb04ae) (w 0x10dc10f83908073 0xc041de877b02aa 0x1163c689e3089e 0x4a405180430a7d)) (q (w 0x15ac0f581188087 0x21cc0e7827708fa 0x12604a864d0572 0x89411680430cbd) (w 0x75c02284110092 0x1f5444e85bf0bf2 0x1e341f58b370b06 0x1a8c367879b0f72))))) (q (q (q (q (w 0x7c39487430f5a 0x82c00c80050002 0x10c1288060808b 0x140008129043e) (w 0x1245bf843c8093 0x7c38c870f0e2e 0x1d45b540498416 0x3540cc80f7088a)) (q (w 0x20a415c8ac90b7e 0x87c021822504a2 0x25413d877f0252 0x193c2ea8b7080b3) (w 0x1a443c1827b00b2 0x53c07d40598e62 0xd541a780290bb2 0x2fac2da888b0bf2))) (q (q (w 0xb242c187d5012a 0x7c39a80330d12 0x642698527091e 0x140008083006e) (w 0xe42014c4130416 0x10c128803380be 0x512030c129043e 0x137431e822d0786)) (q (w 0x300c00c802900c2 0x82c04180370072 0x1942014c0050002 0x21c52082250086) (w 0x1ccc3498375012a 0x11402480590052 0xebc00f8c030072 0x20c01b80190666)))) (q (q (q (w 0x82c0028001005e 0x14c09385f68053 0xebc18782851652 0x1c42a640458666) (w 0x17041df81991116 0x94441481450722 0x4a410f8043044a 0x126209827b09a6)) (q (w 0x12432a81e9002d 0x1ce43c880450f06 0x2f3405484cf0e3e 0xdc1d780190052) (w 0x82c00f802f0106 0xccc0028001091e 0xec40dd807a802f 0x15c40084029886e))) (q (q (w 0x24bc0a185b9012a 0x1c3a008cbb515e2 0xbe11f801f00d2 0x228400c80851331) (w 0x89401781d50022 0x8fc1cb838d0a7a 0x50c0a9809d007a 0x114c1d7820b03e2)) (q (w 0xa4199803f0206 0x14000801708be 0x18ba008cc03003e 0xca017c13907de) (w 0xdc01c802f021e 0x79c22980111806 0x7c01f84370206 0x400b80050416)))))) (q (q (q (q (q (w 0x133c0b887388023 0x2f14019cbcd005f 0x140008023003e 0x116008845f0186) (w 0x2f1426780250e71 0x30c0228057007a 0x4400f845f0046 0x960028001002e)) (q (w 0xe6c004882f0a79 0xd0c22482f709fe 0x2ea4092805715e2 0x79c1d780a908a6) (w 0x9404180370206 0x7c19980170022 0x2600280010416 0x46139851b163d))) (q (q (w 0x2d0412e890701ba 0x27200bc9150302 0x9608581f1009a 0xf648a8c051681) (w 0x274243851d0d65 0x4a429e81f10a7e 0x14745b140458c96 0x7c429f809d090e)) (q (w 0x133405d83bd0a7a 0x2545178225008a 0x945c9801900d6 0x2f64481887b007a) (w 0x3440048005003e 0x422f8a610416 0xf600f8902804b 0xa4c5c9807708a1)))) (q (q (q (w 0xf45c5887b1426 0x1bc0028bd903aa 0x24000845f004a 0x37400882be804b) (w 0x16cc5a085bf120e 0x28ba008c915002e 0x9200bc22d011e 0x5bc03c40259806)) (q (w 0x3605e8177001a 0xf615d886f0889 0x5b41b081370bb9 0x3dc43e8b6b08fa) (w 0x25415d82b90b7e 0x12b460284de808b 0x175415d4049861a 0x640248043044a))) (q (q (w 0x9ec601887b001a 0x82c00080bd1726 0x7c4818005004a 0x142006c00917b2) (w 0x30145a1830d0406 0xdac215802b0382 0x1745f9402b82ee 0xf3c05d864b16e2)) (q (w 0x3401580190132 0x82c05e8b9304f6 0x2f6400f89031716 0x40128c0310f6) (w 0x1f82006c009000a 0x642cd881904e6 0xae10582cf0956 0x160c414820f0235))))) (q (q (q (q (w 0x1dc17a825f0b82 0xac5c9829304f6 0x21ec0068a1301b2 0x7c5c5890317b2) (w 0x40128c030012 0x2437d400d800a 0x13c07e400d801a 0x7c0048902804b)) (q (w 0x75400880248057 0xe54325402588be 0x13605584cd0cd6 0x2dc43d80950f11) (w 0x132028c2dd009a 0x14450983590196 0x2e4c0128019002e 0xac5ec81d50022))) (q (q (w 0x2400080050416 0x2437d845f001a 0x5e0d580468023 0x652012c00917b1) (w 0x3f42068a6f094a 0x5c00f83d908a6 0x144116803c8057 0x1f541d1403d84f6)) (q (w 0x82c15d80450b7e 0x8b402182dc808b 0x5040e98045044a 0x9ec1fa8049007a) (w 0x300c43d80171726 0x2fcc182804c807b 0x206406c81cd0b06 0x6401e8a130112)))) (q (q (q (w 0x21ec5c9827b0056 0x2400f8c031206 0x3400880170416 0x1bec01280050002) (w 0x4a43bc40018012 0x41b687da800b 0x3600081728013 0x400f801b1615)) (q (w 0x45b040119806 0x5403940118022 0x7e40fd80c70242 0x14c200ac57900b6) (w 0xf8432b40179806 0x2d5c222808b0032 0x2ef446981d50416 0x13340318721003e))) (q (q (w 0x11740af84c7002a 0x82c00680110002 0x45b08159002e 0x5a012c00d0022) (w 0x6431d87850766 0x8b432b83e10252 0x18c1de8015004a 0x1c843af84cd098e)) (q (w 0x11745de8b6102be 0x564000820b003e 0x2c2a00ac011001a 0x244fe40179806) (w 0x2e5c11c80c9000e 0x16cc2288019125e 0x16fc0428b0b0792 0x82c4148a2f1806))))))) (q (q (q (q (q (q (w 0x1d7c5b0800d09a6 0x2ef400a87c104f6 0x439081d5003e 0x2141de80128013) (w 0xe7c10d81f30032 0x1f5407b82b3172e 0x147c2df80d501b2 0x9ec3af820b11f6)) (q (w 0x4e36187a103aa 0x4c2df821104cd 0x1b400c401391f6 0x15c43188a6d0a92) (w 0x125c12e85b90b66 0x960ea820b0922 0x3ac0d4843f074d 0x7430a887709ce))) (q (q (w 0x160c2c2858b0006 0x16642ed811f027a 0x28b2001c5630ad6 0xa00ec27b030a) (w 0x265a001c1d50422 0x86a015c093035e 0x158c001802b1336 0x1e7432a8025003a)) (q (w 0x2d8400984c70d7e 0x89c11281d504f6 0x2400b822b045a 0x7c5de87210022) (w 0x45b080150f82 0x332001c00101e6 0x18c41ec89d3081a 0x2242d980190b7e)))) (q (q (q (w 0x5c004c20b08a2 0x1f0400880a7172e 0x2d8400f8bbd002a 0x43af872103aa) (w 0x2bd2001c00d0006 0x82c0bb82c513e6 0xc22e8015001a 0x4e00880010ebe)) (q (w 0x1dc06c818904c1 0x134c0098b97151e 0x1c8400a87c104f6 0x2d84008801f177a) (w 0x1f9200bc00d0002 0x160c2288829041e 0x104c13680770b82 0x131c0098b970ffa))) (q (q (w 0x543e0827b002e 0x7c0008bbd0e42 0xe6c25c40138022 0x2d6c00bc4530382) (w 0x10dc32b810f07da 0xfb400b8b62803b 0x742638655021e 0x3640048bf3039a)) (q (w 0x3cc0538437172e 0x9ec3af8b610026 0x2ef439080150f82 0x44006801f0002) (w 0x40cb40038006 0x600080031616 0x1b9a001c28303b9 0x1aa2004cbcb0002))))) (q (q (q (q (w 0x2141bb83b706ce 0xcd401386fd0062 0xa3c0c0808c801b 0x1bf418b83590826) (w 0x9ec00684bf1652 0x43437a86f30e1a 0xcd40f8809d08be 0xfc0008333075e)) (q (w 0x36004801f0036 0x2c427386330945 0x1c3413d845f001a 0x6c199803f075e) (w 0x1bd437980090d0a 0x3600086ff003e 0x3401b803900c9 0x1c3437986f50dfe))) (q (q (w 0x6c199803f075e 0x4004801f0d0a 0x33c4468160801b 0x2bc422482490a3a) (w 0x34401486df0dfa 0xebc38686f30dea 0x199422984370666 0xfc08184590272)) (q (w 0x2400f86850036 0x46000800d0d36 0x117c087805f0dbd 0x10dc22c81390022) (w 0xfc006869b0206 0x2400f86850036 0x1bb2004cc030002 0x272004c0090002)))) (q (q (q (w 0x36027810b0bae 0x1184004cbcb0011 0x6c55980088023 0x44024013803e) (w 0x4c15880158012 0x5e01d80088027 0x6e0f0837107e5 0x6c0a5814908dd)) (q (w 0x6e27e8021000e 0x2200ecbc50011 0x117c0088023179a 0x30c00e802f0026) (w 0x2d8422f8009003e 0x20c1d740238012 0x9600980110666 0x14ec1d5841b0989))) (q (q (w 0x126c012845d09f2 0x8400f800b0036 0x2e0088013002e 0xf44061830f03f9) (w 0x4400b80130012 0x4c019801c8027 0x44004801f0106 0x245b080230016)) (q (w 0xce2004c0150562 0x1bec5e580090002 0x2612c80018012 0x1eda005c2a10001) (w 0x63c00040119222 0x5627d80008027 0x200bc0e70001 0x240c5401b84e2)))))) (q (q (q (q (q (w 0x7615480008013 0x200fc50d0001 0x9bc0004021855a 0x9658380008047) (w 0xa62000c76f0001 0x2f4c00f4027845e 0xae230801e8053 0xbe0e882270429)) (q (w 0x448a83d705bd 0x7c5b0802b08be 0xce128807c8063 0x25432a80378032) (w 0xee267801e8073 0x1e0a001c0030a55 0x59449b86070262 0x235447c84eb06a6))) (q (q (w 0x22e416985bf0426 0x1bec24781690582 0x8bc28284cf0d7e 0xdb45f18146807b) (w 0x2624594800707a2 0xc07c4007926e 0xe11785bf0c46 0x104c2b1828711bd)) (q (w 0x35c045804b01fe 0x47408f88f3005e 0x9c00c80070f06 0x117c37d89ff007a) (w 0xc07b87d5045e 0x1afc3ce87b90a0a 0x1e269801f099e 0x1edc39c8b6302ea)))) (q (q (q (w 0x4018801f099e 0x2acc005802b08be 0x2d8400f8805003e 0xdc0b54027803e) (w 0x245c2a0402f812a 0x1954304812902ca 0x1ce4384854f0506 0x1afc10b822516a6)) (q (w 0x185424381750f3a 0x47c2c2856d0b06 0x22e45a98738806f 0x121c0178037041a) (w 0x22c01c402f803e 0x6dc0c0801a806f 0x734005870904e6 0x161c2b6856f0436))) (q (q (w 0xbc01b811f0b0a 0x7c01d87b916c6 0x204000848f0062 0x2acc22f802b004e) (w 0x2d8400f4027803e 0x7c4028027005f 0x3bc2eb8382804f 0x27fc094824902b6)) (q (w 0xc622f801f0df6 0x195201cc1f10801 0x1ce434c8be90062 0x3600680188063) (w 0xc400d81ff0ff1 0x1a645f486550252 0x7c37d89ff0e72 0x21d4006401b88be))))) (q (q (q (q (w 0x195400d824904e6 0x7c37d89ff17d2 0x1ce434c802708be 0x12006c00b0056) (w 0x92002c1290072 0xac013800d0956 0x168401e81b6801b 0x6e11782c10b7e)) (q (w 0x24c01680350011 0xb4c00d814d0122 0x16fc3ea8007023e 0x123c015801f0582) (w 0x1edc11786990d7e 0x1ee40058739001a 0x24540778b40800f 0x56c22f801f000e))) (q (q (w 0x133c005802b004e 0xec3814007803e 0x3a003c02f000e 0x5c025878303ee) (w 0x75c35286790512 0x1e7435f80c913b6 0x160c44e87390f72 0x42004c7d50b7e)) (q (w 0x16fc5f48655000a 0x2c39c811d0faa 0x7c268875d13fe 0x1622f80070192) (w 0x62001c5050005 0x1edc01b80330012 0x1f545f486550006 0x1e7435f84d3023a)))) (q (q (q (w 0x5d406487390f72 0x4005800516c6 0x7c267800708be 0xe559801e8003) (w 0x118400f88050002 0x8c48a4001803e 0x1c00f846108be 0x7400f8b610002)) (q (w 0x1bec00f40018042 0x1c0c5f48654800b 0x7400f84cf1566 0x1e00580210052) (w 0x1eda004c6c90085 0x5417f400d8692 0x128402080550626 0x2d8c00984af171a))) (q (q (w 0xf84019821f099e 0xac0008007003e 0xcdc04a8008801f 0x14003800f0032) (w 0x2014000802b0052 0x2600f8ab3003e 0x3600f84cf0019 0x3d416c84ad10c5)) (q (w 0x4003800d010a 0xac00f8029100a 0x32000c0050012 0x640148805012a) (w 0xc004801f0002 0x2c010802f003a 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h95 h97 h115 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1325 82),Z2311,Z3763⟩,⟨(R Z509 u66 66),Z1510,Z2652,Z3962⟩,⟨(R (R Z695 u6 6) u16 16),Z1852,(R (R Z2964 u123 123) u125 125),Z4043⟩,⟨Z1023,(R u34 Z2125 34),Z3460,Z4126⟩⟩,⟨⟨(R u65 Z126 65),(R u95 Z1379 95),Z2356,Z3854⟩,⟨Z546,(R u127 (R u95 Z1583 95) 127),(R (R Z2750 u119 119) u125 125),Z3979⟩,⟨Z755,(R u34 Z1910 34),Z3015,Z4060⟩,⟨(R u82 Z1103 82),Z2174,Z3536,Z4143⟩⟩,⟨⟨(R u65 Z238 65),Z1429,Z2376,Z3922⟩,⟨(R Z613 u68 68),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u63 (R u55 Z2811 55) 63),(R Z4006 u115 115)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3123 u128 128),Z4077⟩,⟨Z1212,Z2229,Z3615,Z4161⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3940⟩,⟨Z651,(R u98 Z1740 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4025⟩,⟨(R u82 Z912 82),Z2089,Z3318,Z4110⟩,⟨Z1277,Z2259,Z3718,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1337,(R (R Z2326 u111 111) u125 125),Z3774⟩,⟨Z517,Z1516,Z2692,Z3966⟩,⟨Z718,Z1881,Z2989,Z4047⟩,⟨Z1046,(R u34 Z2137 34),Z3465,Z4130⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1398,Z2361,Z3861⟩,⟨Z554,(R u127 (R u95 Z1592 95) 127),Z2776,Z3984⟩,⟨(R u95 Z767 95),(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),Z4064⟩,⟨(R u82 Z1114 82),(R (R Z2196 u47 47) u59 59),Z3572,Z4148⟩⟩,⟨⟨Z342,Z1436,Z2380,Z3926⟩,⟨Z618,(R u95 Z1640 95),(R u63 (R u55 Z2820 55) 63),Z4010⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 Z2019 40),(R (R Z3199 u61 61) u64 64),Z4083⟩,⟨Z1226,Z2236,Z3620,Z4165⟩⟩,⟨⟨(R u65 Z446 65),Z1479,(R u98 (R u82 Z2577 82) 98),Z3946⟩,⟨Z657,Z1766,(R (R Z2933 u59 59) u61 61),Z4029⟩,⟨Z934,Z2096,Z3327,Z4114⟩,⟨Z1286,Z2266,Z3730,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1349,Z2331,Z3823⟩,⟨Z524,Z1539,(R u55 Z2701 55),Z3971⟩,⟨Z722,Z1893,Z2994,Z4051⟩,⟨Z1065,(R u98 Z2152 98),Z3491,(R Z4135 u115 115)⟩⟩,⟨⟨(R u1 Z213 1),Z1403,Z2365,Z3873⟩,⟨Z559,(R u127 (R u95 Z1598 95) 127),Z2787,Z3988⟩,⟨Z815,(R u98 Z1950 98),Z3111,Z4069⟩,⟨(R u82 Z1121 82),Z2211,Z3579,(R Z4153 u115 115)⟩⟩,⟨⟨(R Z347 u72 72),Z1440,Z2474,Z3931⟩,⟨Z630,(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2826 55) 63),Z4016⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u8 Z2031 8) 40),Z3221,Z4099⟩,⟨Z1239,Z2250,Z3641,Z1239⟩⟩,⟨⟨(R u65 Z452 65),(R Z1498 u125 125),(R u55 Z2595 55),Z3952⟩,⟨Z665,Z1790,Z2946,Z4033⟩,⟨Z951,Z2109,Z3337,(R Z4118 u115 115)⟩,⟨(R u18 Z1296 18),Z2271,Z3739,(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1366 u31 31) u59 59),Z2341,Z3840⟩,⟨Z542,Z1545,Z2732,(R Z3975 u115 115)⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R Z1900 u97 97),Z3003,Z4056⟩,⟨Z1076,(R u98 Z2161 98),Z3498,Z4139⟩⟩,⟨⟨(R u65 Z231 65),Z1423,Z2370,Z3881⟩,⟨Z565,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2795,Z3997⟩,⟨(R Z824 u72 72),(R u55 Z1970 55),(R (R Z3118 u123 123) u128 128),(R Z4073 u115 115)⟩,⟨(R u95 Z1157 95),(R (R Z2221 u111 111) u123 123),Z3595,(R Z4157 u115 115)⟩⟩,⟨⟨(R u1 Z423 1),Z1447,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3936⟩,⟨Z634,(R u98 Z1735 98),Z2898,Z4020⟩,⟨(R u82 Z906 82),Z2076,(R (R Z3226 u125 125) u128 128),Z4105⟩,⟨Z1265,Z2255,Z3670,Z1265⟩⟩,⟨⟨Z486,Z1503,(R u55 Z2606 55),Z3958⟩,⟨Z670,(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z4038⟩,⟨(R u82 Z997 82),(R Z2116 u97 97),Z3412,Z4122⟩,⟨(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3758,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1329 82),Z2320,Z3764⟩,⟨(R Z510 u66 66),Z1513,(R Z2670 u36 36),Z3963⟩,⟨Z701,Z1866,Z2965,(R Z4044 u115 115)⟩,⟨Z1025,(R u34 Z2126 34),Z3462,(R Z4127 u115 115)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1391 u123 123),Z2357,Z3858⟩,⟨Z547,(R u127 (R u95 Z1586 95) 127),(R (R Z2752 u119 119) u125 125),Z3980⟩,⟨(R u95 Z756 95),(R u34 Z1911 34),Z3016,Z4061⟩,⟨(R u82 Z1107 82),(R (R Z2191 u47 47) u59 59),Z3540,Z4144⟩⟩,⟨⟨(R u65 Z239 65),Z1430,Z2377,Z3923⟩,⟨Z614,(R u95 Z1634 95),(R u63 (R u55 Z2814 55) 63),Z4007⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3177,Z4078⟩,⟨Z1215,Z2230,Z3616,Z4162⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3943⟩,⟨Z652,(R u98 Z1742 98),(R (R Z2911 u104 104) u128 128),Z4026⟩,⟨(R u82 Z914 82),Z2091,Z3323,Z4111⟩,⟨Z1280,Z2261,Z3719,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1341,(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨Z518,Z1529,(R Z2696 u115 115),Z3967⟩,⟨Z719,Z1882,Z2990,Z4048⟩,⟨Z1048,(R u98 Z2145 98),Z3467,Z4131⟩⟩,⟨⟨Z194,Z1399,Z2362,Z3864⟩,⟨Z556,(R u127 (R u95 Z1594 95) 127),Z2781,Z3985⟩,⟨Z807,(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),Z4065⟩,⟨(R u82 Z1115 82),Z2198,Z3574,Z4150⟩⟩,⟨⟨Z344,Z1437,Z2381,Z3928⟩,⟨Z621,Z1643,(R u63 (R u55 Z2821 55) 63),Z4012⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u8 Z2020 8) 40),(R (R Z3200 u61 61) u64 64),(R Z4091 u115 115)⟩,⟨(R Z1229 u72 72),Z2239,Z3632,Z4166⟩⟩,⟨⟨(R u65 Z447 65),(R u95 Z1484 95),(R u98 (R u82 Z2583 82) 98),Z3949⟩,⟨Z660,(R Z1769 u36 36),(R (R Z2934 u59 59) u61 61),Z4030⟩,⟨Z935,Z2102,Z3328,Z4115⟩,⟨Z1287,Z2267,Z3733,Z1287⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1355,Z2332,Z3833⟩,⟨Z529,Z1540,(R u55 Z2703 55),Z3972⟩,⟨Z723,Z1894,Z2995,Z4053⟩,⟨Z1069,(R u98 Z2154 98),Z3493,Z4136⟩⟩,⟨⟨(R u65 Z221 65),Z1404,Z2367,Z3874⟩,⟨Z560,(R u127 (R u95 Z1599 95) 127),Z2788,Z3994⟩,⟨Z816,Z1958,Z3112,Z4070⟩,⟨Z1129,(R (R Z2217 u111 111) u123 123),Z3589,(R Z4154 u115 115)⟩⟩,⟨⟨(R Z348 u72 72),Z1441,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3933⟩,⟨Z631,(R u34 (R u1 Z1668 1) 34),Z2859,Z4017⟩,⟨(R u82 Z901 82),Z2064,Z3222,Z4101⟩,⟨Z1247,Z2252,Z3642,Z1247⟩⟩,⟨⟨Z455,Z1500,Z2598,(R Z3955 u115 115)⟩,⟨Z666,(R (R Z1793 u97 97) u115 115),Z2947,Z4034⟩,⟨(R Z966 u115 115),(R Z2112 u97 97),Z3339,Z4119⟩,⟨(R u18 Z1297 18),Z2275,Z3741,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1367 u31 31) u59 59),Z2343,Z3841⟩,⟨Z543,Z1546,Z2736,Z3976⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z1901 u97 97),Z3004,Z4057⟩,⟨(R u18 Z1081 18),(R u98 Z2163 98),Z3521,Z4140⟩⟩,⟨⟨(R u65 Z232 65),Z1424,Z2371,Z3918⟩,⟨(R Z588 u16 16),(R (R (R Z1628 u24 24) u31 31) u64 64),Z2804,Z3998⟩,⟨(R Z828 u72 72),Z1997,(R (R Z3119 u123 123) u128 128),Z4074⟩,⟨Z1158,(R (R Z2222 u111 111) u123 123),Z3596,Z4158⟩⟩,⟨⟨(R u1 Z424 1),Z1453,Z2511,Z3937⟩,⟨Z637,(R u98 Z1736 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4022⟩,⟨(R u82 Z907 82),Z2077,(R (R Z3227 u125 125) u128 128),Z4107⟩,⟨Z1268,Z2256,Z3697,Z1268⟩⟩,⟨⟨Z497,Z1504,(R u55 Z2607 55),Z3959⟩,⟨Z671,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z4039⟩,⟨(R u82 Z1007 82),Z2117,Z3434,Z4123⟩,⟨(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3759,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1331 82),(R (R Z2323 u111 111) u125 125),Z3765⟩,⟨Z512,Z1514,Z2690,Z3964⟩,⟨Z713,Z1875,Z2966,Z4045⟩,⟨Z1032,(R u34 Z2128 34),Z3463,Z4128⟩⟩,⟨⟨(R u65 Z129 65),Z1394,Z2358,Z3859⟩,⟨Z548,(R u127 (R u95 Z1588 95) 127),Z2753,Z3981⟩,⟨(R u95 Z758 95),(R u40 (R u34 Z1917 34) 40),Z3017,Z4062⟩,⟨(R u82 Z1109 82),(R (R Z2193 u47 47) u59 59),Z3559,Z4145⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1432,Z2378,Z3924⟩,⟨(R Z615 u68 68),(R u95 Z1637 95),(R u63 (R u55 Z2815 55) 63),Z4008⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2010 u111 111) u119 119),Z3196,Z4079⟩,⟨Z1217,Z2233,Z3618,Z4163⟩⟩,⟨⟨(R u65 Z441 65),(R u95 Z1474 95),(R u34 (R u18 Z2560 18) 34),Z3944⟩,⟨Z653,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2912,Z4027⟩,⟨(R u82 (R Z916 u66 66) 82),Z2093,Z3324,Z4112⟩,⟨Z1282,Z2262,Z3722,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1343,Z2329,Z3816⟩,⟨Z519,Z1533,(R Z2697 u115 115),Z3969⟩,⟨Z720,Z1886,Z2991,Z4049⟩,⟨Z1053,(R u98 Z2148 98),Z3488,Z4132⟩⟩,⟨⟨(R u1 Z211 1),Z1400,Z2363,Z3866⟩,⟨Z557,(R u127 (R u95 Z1595 95) 127),Z2782,Z3986⟩,⟨Z810,(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64),Z4067⟩,⟨(R u82 Z1119 82),Z2200,Z3575,Z4151⟩⟩,⟨⟨Z345,Z1438,Z2435,Z3929⟩,⟨Z622,(R Z1658 u128 128),(R u63 (R u55 Z2823 55) 63),Z4014⟩,⟨(R u18 Z890 18),(R u40 (R u8 Z2021 8) 40),(R (R Z3201 u61 61) u64 64),Z4093⟩,⟨Z1235,Z2242,Z3635,Z4167⟩⟩,⟨⟨(R u65 Z449 65),(R u95 Z1485 95),(R u98 (R u82 Z2586 82) 98),Z3950⟩,⟨Z663,Z1777,(R (R Z2935 u59 59) u61 61),Z4031⟩,⟨Z937,Z2103,Z3333,Z4116⟩,⟨Z1288,Z2268,Z3735,Z1288⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1363 u31 31) u59 59),Z2333,Z3835⟩,⟨Z531,Z1541,(R u55 Z2704 55),Z3973⟩,⟨Z724,Z1898,Z2997,Z4054⟩,⟨Z1070,(R u98 Z2157 98),Z3495,Z4137⟩⟩,⟨⟨(R u65 Z225 65),Z1407,Z2368,Z3875⟩,⟨Z562,(R u95 Z1600 95),Z2793,Z3995⟩,⟨Z819,(R u55 (R u40 Z1961 40) 55),Z3113,Z4071⟩,⟨(R u55 Z1142 55),(R Z2218 u111 111),Z3591,(R Z4155 u115 115)⟩⟩,⟨⟨Z406,Z1443,(R (R Z2484 u111 111) u128 128),(R Z3934 u115 115)⟩,⟨Z632,(R u34 (R u1 Z1669 1) 34),(R u55 Z2860 55),Z4018⟩,⟨(R u82 Z902 82),Z2065,(R (R Z3224 u125 125) u128 128),Z4103⟩,⟨Z1248,Z2253,Z3651,Z1248⟩⟩,⟨⟨Z472,Z1501,(R u55 Z2600 55),Z3956⟩,⟨Z667,(R (R Z1795 u97 97) u115 115),Z2948,Z4035⟩,⟨Z970,(R Z2114 u97 97),Z3341,Z4120⟩,⟨(R u18 Z1303 18),Z2276,Z3745,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u95 Z1368 95),Z2345,Z3848⟩,⟨Z544,Z1547,(R (R Z2747 u119 119) u125 125),Z3977⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R Z1903 u97 97),Z3007,Z4058⟩,⟨(R u18 Z1083 18),Z2166,Z3524,(R Z4141 u115 115)⟩⟩,⟨⟨(R u65 Z233 65),Z1427,Z2374,Z3919⟩,⟨Z597,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2805,Z4000⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3120 u123 123) u128 128),Z4075⟩,⟨(R u95 Z1163 95),Z2223,Z3613,Z4159⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1469 u31 31) u61 61),(R (R Z2537 u97 97) u115 115),Z3938⟩,⟨Z638,(R u98 Z1737 98),(R (R Z2907 u119 119) u128 128),Z4023⟩,⟨(R u82 Z909 82),Z2086,(R Z3229 u128 128),(R Z4108 u115 115)⟩,⟨Z1271,Z2257,Z3706,Z1271⟩⟩,⟨⟨Z498,Z1507,(R u55 Z2613 55),Z3960⟩,⟨(R (R Z693 u6 6) u16 16),(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),Z4040⟩,⟨(R u82 Z1009 82),(R u34 Z2119 34),Z3452,Z4124⟩,⟨(R u82 Z1322 82),(R (R Z2302 u47 47) u61 61),Z3760,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3773⟩,⟨Z513,Z1515,Z2691,Z3965⟩,⟨Z716,Z1880,Z2971,Z4046⟩,⟨Z1038,(R u34 Z2131 34),Z3464,Z4129⟩⟩,⟨⟨(R u65 Z130 65),Z1395,Z2359,Z3860⟩,⟨Z551,(R u127 (R u95 Z1589 95) 127),Z2762,Z3982⟩,⟨(R u95 Z764 95),(R u34 Z1922 34),Z3071,Z4063⟩,⟨(R u82 Z1113 82),(R (R Z2195 u47 47) u59 59),Z3560,Z4146⟩⟩,⟨⟨Z341,Z1433,Z2379,Z3925⟩,⟨(R Z617 u68 68),(R u95 Z1638 95),(R u63 (R u55 Z2817 55) 63),Z4009⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 Z2013 40),(R (R Z3198 u61 61) u64 64),Z4081⟩,⟨Z1223,Z2235,Z3619,Z4164⟩⟩,⟨⟨(R u65 Z443 65),(R u95 Z1475 95),(R u34 (R u18 Z2561 18) 34),Z3945⟩,⟨Z654,Z1746,Z2922,(R Z4028 u115 115)⟩,⟨Z926,Z2094,Z3325,Z4113⟩,⟨Z1283,Z2265,Z3724,Z1283⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1344,Z2330,Z3817⟩,⟨Z522,Z1536,Z2700,Z3970⟩,⟨Z721,Z1892,Z2992,Z4050⟩,⟨Z1058,(R u98 Z2151 98),Z3489,Z4134⟩⟩,⟨⟨(R u1 Z212 1),Z1401,Z2364,Z3868⟩,⟨Z558,(R u127 (R u95 Z1597 95) 127),Z2783,Z3987⟩,⟨Z813,(R u98 Z1948 98),(R (R Z3096 u59 59) u64 64),Z4068⟩,⟨(R u82 Z1120 82),Z2205,Z3578,Z4152⟩⟩,⟨⟨Z346,Z1439,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3930⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2824 55) 63),Z4015⟩,⟨(R u18 Z894 18),(R u40 (R u8 Z2026 8) 40),Z3220,Z4095⟩,⟨Z1236,(R Z2247 u36 36),Z3639,Z1236⟩⟩,⟨⟨(R u65 Z450 65),(R u95 Z1487 95),(R u98 (R u82 Z2587 82) 98),Z3951⟩,⟨Z664,Z1779,(R (R Z2938 u59 59) u61 61),Z4032⟩,⟨Z940,Z2106,Z3335,Z4117⟩,⟨(R u18 Z1293 18),Z2269,Z3737,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z1364 u31 31) u59 59),Z2339,Z3837⟩,⟨Z541,Z1542,(R u55 Z2713 55),Z3974⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R Z1899 u97 97),Z2998,Z4055⟩,⟨Z1072,(R u98 Z2160 98),Z3496,Z4138⟩⟩,⟨⟨(R u65 Z227 65),Z1413,Z2369,Z3879⟩,⟨Z564,Z1606,Z2794,Z3996⟩,⟨Z822,(R u55 (R u40 Z1964 40) 55),Z3117,Z4072⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R (R Z2219 u111 111) u123 123),Z3593,(R Z4156 u115 115)⟩⟩,⟨⟨(R u1 Z417 1),Z1445,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3935⟩,⟨Z633,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u55 (R u40 Z2865 40) 55),Z4019⟩,⟨(R u82 Z903 82),Z2070,(R (R Z3225 u125 125) u128 128),Z4104⟩,⟨Z1260,Z2254,Z3661,Z1260⟩⟩,⟨⟨(R Z484 u2 2),Z1502,(R u55 Z2601 55),Z3957⟩,⟨Z668,(R (R Z1796 u97 97) u115 115),Z2958,Z4036⟩,⟨(R u18 Z974 18),(R Z2115 u97 97),Z3352,Z4121⟩,⟨(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3756,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1370,Z2351,Z3849⟩,⟨Z545,Z1548,(R (R Z2748 u119 119) u125 125),Z3978⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u40 (R u34 Z1906 34) 40),Z3013,(R Z4059 u115 115)⟩,⟨(R u18 Z1094 18),Z2170,Z3525,(R Z4142 u115 115)⟩⟩,⟨⟨(R u65 Z237 65),Z1428,Z2375,Z3921⟩,⟨(R Z612 u68 68),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u63 (R u55 Z2808 55) 63),(R Z4005 u115 115)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2006 u104 104) u111 111),(R (R Z3122 u123 123) u128 128),Z4076⟩,⟨(R u95 Z1169 95),Z2224,Z3614,Z4160⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1470 u31 31) u61 61),(R (R Z2538 u97 97) u115 115),Z3939⟩,⟨Z650,(R u98 Z1739 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4024⟩,⟨(R u82 Z910 82),Z2088,Z3317,Z4109⟩,⟨Z1274,Z2258,Z3716,Z1274⟩⟩,⟨⟨Z504,Z1509,Z2647,Z3961⟩,⟨(R Z694 u16 16),(R (R Z1850 u68 68) u104 104),(R Z2963 u125 125),Z4041⟩,⟨(R u82 Z1011 82),(R u34 Z2122 34),Z3456,Z4125⟩,⟨(R u82 Z1323 82),Z2307,Z3762,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
