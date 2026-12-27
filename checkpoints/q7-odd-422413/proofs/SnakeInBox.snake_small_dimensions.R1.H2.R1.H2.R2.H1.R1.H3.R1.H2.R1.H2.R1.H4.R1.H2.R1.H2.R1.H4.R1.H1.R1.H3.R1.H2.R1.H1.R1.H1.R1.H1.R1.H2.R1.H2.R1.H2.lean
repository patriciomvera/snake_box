import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2453231 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96768768655502) (lf 118211661586583) (lf 3506487)) (node (lf 2080497671) (lf 12416639129) (lf 139103053766869) (lf 3309941)) (node (lf 118209782161559) (lf 1745101) (lf 138554573168844) (lf 133051376877596)) (node (lf 53328528793629) (lf 1712209) (lf 2072701) (lf 138550948364346))) (node (node (lf 11208302727) (lf 11289668611578869858322) (lf 66526963769429) (lf 3178821)) (node (lf 7674638256168252850316) (lf 103366643826858) (lf 1585320401323098144) (lf 3539325)) (node (lf 7969822186296669536392) (lf 5436416009) (lf 135806129692851) (lf 16912449566)) (node (lf 106113677893785) (lf 102157552558725185994768402) (lf 3187075) (lf 16241279043))) (node (node (lf 1138699) (lf 2007219) (lf 51133398212635) (lf 3293529)) (node (lf 10403111059) (lf 12685107357) (lf 128108608413863) (lf 16107307024)) (node (lf 120407060603019) (lf 6107537483) (lf 16712114419) (lf 1425475)) (node (lf 100067236438150) (lf 1744981) (lf 3277077) (lf 136354072559706))) (node (node (lf 13624369291) (lf 135801968320663) (lf 990912328639266970) (lf 3342691)) (node (lf 14295441557) (lf 106115557105825) (lf 136355549880520) (lf 133051108442136)) (node (lf 6936696433977169445004) (lf 15906480331) (lf 16577781943) (lf 12214640694)) (node (lf 12550758539) (lf 16443482325) (lf 3309861) (lf 16913318012)))) (node (node (node (lf 9799024774) (lf 35737416572945) (lf 9076798002144061571222) (lf 3440955)) (node (lf 95667109314694) (lf 136901614297241) (lf 139103053766813) (lf 3408249)) (node (lf 963870385950048390) (lf 4899528711) (lf 132506789224625) (lf 12214255646)) (node (lf 35736342749201) (lf 5436416017) (lf 1711436585662906428) (lf 12885688384))) (node (node (lf 13355835527) (lf 12282388627) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 1543675923) (lf 1548349) (lf 1594329250314862626) (lf 9663922192)) (node (lf 32437673631771) (lf 14027399367) (lf 1108019665061036210) (lf 12885426211)) (node (lf 319523) (lf 133605092925651) (lf 3326211) (lf 14362083414))) (node (node (lf 2885804043) (lf 1548437) (lf 1558295504352788506) (lf 3490139)) (node (lf 14161240211) (lf 16980123837) (lf 1108013067185963174) (lf 85772107743256)) (node (lf 837755303000948874) (lf 14698504331) (lf 139104933028053) (lf 1425509)) (node (lf 3825541159) (lf 6241853525) (lf 3244315) (lf 1966176))) (node (node (lf 9887797121271134789642) (lf 9076626847213796245654) (lf 53332555817037) (lf 3342697)) (node (lf 30238650343447) (lf 106115490054304) (lf 15235375275) (lf 10469269532)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 1693419988130267224) (lf 136351656640566)) (node (lf 3020251149) (lf 47834326425623) (lf 3309863) (lf 136355683172466)))) (node (node (node (lf 2617319431) (lf 132503030849681) (lf 1777753) (lf 3350935)) (node (lf 82209907429036952849072140) (lf 136902151184537) (lf 995415378645057692) (lf 3539321)) (node (lf 84122774184073) (lf 127008023044231) (lf 132506990543024) (lf 14362001438)) (node (lf 53328528777241) (lf 132505178546321) (lf 139104597410012) (lf 133053792796736))) (node (node (lf 7305658333200028598407) (lf 16308920467) (lf 119311441666201) (lf 3162451)) (node (lf 5570224147) (lf 68723570860077) (lf 860261) (lf 102264245534736)) (node (lf 32437673615379) (lf 14564335817) (lf 2007157) (lf 1884195)) (node (lf 368675) (lf 133604958691475) (lf 3547567) (lf 133055269191766))) (node (node (lf 9597722763) (lf 31339772796951) (lf 121510733373595) (lf 3375457)) (node (lf 46731190542357) (lf 35738222010417) (lf 1908841) (lf 102264782405656)) (node (lf 981886983751221386) (lf 7315497035) (lf 16712130803) (lf 16644423800)) (node (lf 7046832169) (lf 7852433429) (lf 3408159) (lf 1884261))) (node (node (lf 112160656171146) (lf 35737953558569) (lf 68725987057749) (lf 3342701)) (node (lf 47830836371475) (lf 581699) (lf 15839346858) (lf 105563585773596)) (node (lf 1288047087694594070) (lf 663627) (lf 136905775456473) (lf 117660227125306)) (node (lf 4094009357) (lf 1540278906820018198) (lf 3326251) (lf 4094009357)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 66526963769431) (lf 3473729)) (node (lf 114909770817673) (lf 1414163272302936090) (lf 53332555800609) (lf 3391869)) (node (lf 119309428007049) (lf 5436416071) (lf 1666395641519816786) (lf 1884190)) (node (lf 53328528744465) (lf 63228026200147) (lf 1139544861982818492) (lf 14630469699))) (node (node (lf 9740205152083657170950) (lf 133603213598867) (lf 1117012018962530504) (lf 3408215)) (node (lf 10134659219) (lf 68723570745373) (lf 128108608643271) (lf 119856431841296)) (node (lf 85232590957988797898440714) (lf 14564270217) (lf 68727597867093) (lf 16912449571)) (node (lf 100617059360903) (lf 133605361344659) (lf 3178765) (lf 14630559834))) (node (node (lf 10403045515) (lf 1396146674501730326) (lf 999920078253867210) (lf 3514795)) (node (lf 117108257235091) (lf 1441187618913386528) (lf 136904835915977) (lf 119856968712216)) (node (lf 85835946946058649289785356) (lf 7315628109) (lf 16577880295) (lf 12214362166)) (node (lf 1342096881098178570) (lf 14295916693) (lf 3522847) (lf 16912449637))) (node (node (lf 17043571204103) (lf 35737953443865) (lf 68725987057693) (lf 3391859)) (node (lf 100615582834835) (lf 630857) (lf 16980517101) (lf 10469769244)) (node (lf 1318945) (lf 614471) (lf 1121531563521933496) (lf 15436562490)) (node (lf 97318524477583) (lf 122610110881943) (lf 3309875) (lf 97318524477583))))) (node (node (node (node (lf 1138823) (lf 96218677297294) (lf 122609976533143) (lf 3522871)) (node (lf 96216999387275) (lf 16711622839) (lf 121510733455517) (lf 3342709)) (node (lf 118209782145171) (lf 14228750536) (lf 132507057856721) (lf 136349911810076)) (node (lf 18144022437905) (lf 6510223437) (lf 68727329235005) (lf 12885450816))) (node (node (lf 13355786375) (lf 11289920813158002606098) (lf 53332287332377) (lf 3195205)) (node (lf 7674638256168252850312) (lf 103366643826842) (lf 1585320401323032608) (lf 3383707)) (node (lf 7969822190145161576584) (lf 7047159881) (lf 134706483716307) (lf 1425443)) (node (lf 106113677893777) (lf 102158438002440724053245970) (lf 3195139) (lf 16643981379))) (node (node (lf 1006739467) (lf 1548473) (lf 1558296054712647754) (lf 3359067)) (node (lf 12013723795) (lf 16980091067) (lf 135805190037671) (lf 133050571571216)) (node (lf 120409073885339) (lf 6107521035) (lf 139104664576213) (lf 14362722390)) (node (lf 126455515504774) (lf 5973385299) (lf 3375385) (lf 138553095848026))) (node (node (lf 13624500363) (lf 828762948696850582) (lf 999919527894007962) (lf 3211625)) (node (lf 14295474325) (lf 106115288670369) (lf 15906660555) (lf 136349643374616)) (node (lf 8117288054694580748428) (lf 13758980237) (lf 16577650871) (lf 15436529718)) (node (lf 102266259726474) (lf 14832803989) (lf 3326245) (lf 16242311282)))) (node (node (node (lf 1105927) (lf 1369121227708629008) (lf 9076770979996205891734) (lf 3473723)) (node (lf 1187857) (lf 12953526425) (lf 139103053717661) (lf 3424633)) (node (lf 1253401) (lf 5839052807) (lf 132506990739664) (lf 12482723870)) (node (lf 53328528793617) (lf 6510223377) (lf 1711436585126035516) (lf 12885729344))) (node (node (lf 11208417415) (lf 16308953267) (lf 136903762043093) (lf 3342661)) (node (lf 1812111379) (lf 35738222026797) (lf 16309346531) (lf 9663963152)) (node (lf 50029859676187) (lf 14564270279) (lf 1108019665060905138) (lf 14362001443)) (node (lf 352291) (lf 118211795902611) (lf 3350935) (lf 14362124374))) (node (node (lf 5033287691) (lf 2007229) (lf 122610379350227) (lf 3539291)) (node (lf 14161436819) (lf 139101174472861) (lf 1044962122311188646) (lf 10200793112)) (node (lf 981870491076804746) (lf 119860459298954) (lf 16980582645) (lf 1884334)) (node (lf 2751782921) (lf 7852466261) (lf 3391773) (lf 16241279072))) (node (node (lf 86321394720907) (lf 1107986675685179542) (lf 68725987057755) (lf 3178861)) (node (lf 47830836387863) (lf 106115489988768) (lf 15839543498) (lf 11678220316)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 1693419988130267192) (lf 138550679928886)) (node (lf 7315234859) (lf 1540279456911474758) (lf 3326247) (lf 138554706460786)))) (node (node (node (lf 4764803079) (lf 132504104607889) (lf 53332287348821) (lf 3375425)) (node (lf 82209907429036952849072136) (lf 1531963) (lf 1135028616360984732) (lf 3187075)) (node (lf 101715094462601) (lf 117661167575174) (lf 132506722107568) (lf 14630469662)) (node (lf 35736342732817) (lf 114912656949392) (lf 139104597409980) (lf 136352327729216))) (node (node (lf 13745036271623) (lf 102816619585683) (lf 136903762043033) (lf 3277139)) (node (lf 3422773267) (lf 68723570860061) (lf 893029) (lf 105562780467216)) (node (lf 32437673615371) (lf 15638077641) (lf 68727597867123) (lf 1966115)) (node (lf 1315106069726691362) (lf 133605361377491) (lf 3383707) (lf 136353804124246))) (node (node (lf 10403029131) (lf 11437233557518980268054) (lf 122610245066955) (lf 3408225)) (node (lf 1243039678253408274) (lf 35738222010401) (lf 1621353596925313064) (lf 105563317338136)) (node (lf 1286173) (lf 6241787981) (lf 16712130791) (lf 16912859260)) (node (lf 3825541129) (lf 14564368595) (lf 3440927) (lf 1966181))) (node (node (lf 1171471) (lf 35737953558553) (lf 53332555767837) (lf 3285391)) (node (lf 30238650327047) (lf 614467) (lf 15168258218) (lf 10469531676)) (node (lf 1288047087694594062) (lf 663623) (lf 136905641238745) (lf 119859250413626)) (node (lf 7315365933) (lf 122610110882003) (lf 3211569) (lf 7315365933)))) (node (node (node (lf 2617434119) (lf 32439284424723) (lf 53332287348761) (lf 3506497)) (node (lf 114910844690577) (lf 1414162721943142426) (lf 53332555735073) (lf 3416479)) (node (lf 6789122479188201341064) (lf 4899528713) (lf 1666395641519816754) (lf 1966110)) (node (lf 53330676293657) (lf 63228026216531) (lf 2023647) (lf 786499))) (node (node (lf 84122371432583) (lf 1515699) (lf 977398781112287384) (lf 3424599)) (node (lf 10403094675) (lf 12953559227) (lf 128108608643239) (lf 9664462864)) (node (lf 102814874558611) (lf 15638012041) (lf 13724936101522781798484) (lf 12215238710)) (node (lf 127005875364007) (lf 981902380739747986) (lf 3457297) (lf 15436824666))) (node (node (lf 11476787339) (lf 1396146124410372118) (lf 8191345281055680184474) (lf 3539297)) (node (lf 14295408787) (lf 1441187618644951072) (lf 136905372803273) (lf 10201333784)) (node (lf 85837127663781805736280084) (lf 6241755149) (lf 16577880279) (lf 117659958689846)) (node (lf 102816082649227) (lf 14832836821) (lf 3178789) (lf 1966310))) (node (node (lf 1140973575) (lf 66524816023593) (lf 68725718556701) (lf 3424627)) (node (lf 118207768879251) (lf 11953940565911115726914) (lf 16175177933) (lf 10469810204)) (node (lf 18144022470681) (lf 614415) (lf 1121531563521802424) (lf 16107651130)) (node (lf 96768768688294) (lf 135804250415303) (lf 3359031) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 9076798002144061571270) (lf 3359035)) (node (lf 96216999387271) (lf 106115288719513) (lf 139103053766861) (lf 3252619)) (node (lf 118209782145159) (lf 1630279) (lf 132507057856689) (lf 138548935098396)) (node (lf 35736342749209) (lf 5436448785) (lf 1711436585663037532) (lf 117660629778496))) (node (node (lf 10134610055) (lf 11289920815357025861650) (lf 66526963769417) (lf 3227973)) (node (lf 7674638256168252833928) (lf 103366643761306) (lf 1585320401054597152) (lf 83572547584016)) (node (lf 7969822190145161560200) (lf 5973286921) (lf 135805995344051) (lf 12214255651)) (node (lf 106113677861009) (lf 102158438020455122562727954) (lf 3227907) (lf 16912449603))) (node (node (lf 1812045835) (lf 1515669) (lf 1558296054712647706) (lf 3391835)) (node (lf 14161207443) (lf 139100906021021) (lf 127008828350631) (lf 136349106503696)) (node (lf 120409073868947) (lf 14698520779) (lf 16980549875) (lf 14631157850)) (node (lf 126456052375686) (lf 6241820755) (lf 3490073) (lf 827488))) (node (node (lf 7453250302387237781643) (lf 1107986675685277862) (lf 1810525) (lf 3228009)) (node (lf 1237015) (lf 869298094524989600) (lf 15906660523) (lf 138548666662936)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 2039929) (lf 16107618358)) (node (lf 3288703019) (lf 9003002018649834406036) (lf 3162407) (lf 16644964472)))) (node (node (node (lf 1006706695) (lf 106114751783057) (lf 9076798002144061472918) (lf 3506491)) (node (lf 44533509398541) (lf 16711688377) (lf 139103053652125) (lf 3449251)) (node (lf 84628054252200188107210772) (lf 127008023060679) (lf 132506990739632) (lf 12885426206)) (node (lf 53330676293663) (lf 53331750363153) (lf 139104664527069) (lf 15436611648))) (node (node (lf 13355901063) (lf 12550824083) (lf 119311441764505) (lf 3359055)) (node (lf 3422724115) (lf 35738222026781) (lf 16242229475) (lf 11678122000)) (node (lf 50029725442067) (lf 15638012103) (lf 1099011914909499570) (lf 14630469667)) (node (lf 417827) (lf 133605361361107) (lf 3449251) (lf 15436791894))) (node (node (lf 2885902347) (lf 2007189) (lf 122610379350171) (lf 3244381)) (node (lf 7748434236364146507923) (lf 16980091037) (lf 1108013067185733798) (lf 11678187544)) (node (lf 981886983818403986) (lf 1679437) (lf 16712114389) (lf 1966254)) (node (lf 3825606697) (lf 5973385237) (lf 3490077) (lf 16643981408))) (node (node (lf 112710479126669) (lf 1107986125593821334) (lf 53332555816989) (lf 3244397)) (node (lf 47832447000599) (lf 106115221553312) (lf 15839543466) (lf 100066027552796)) (node (lf 17044242358287) (lf 15906480269) (lf 1693419988130136120) (lf 105565599039546)) (node (lf 3288702989) (lf 1540279456911474710) (lf 3244331) (lf 138555109113976)))) (node (node (node (lf 1543626759) (lf 105564995960976) (lf 66526426882133) (lf 3408193)) (node (lf 88520417992841) (lf 1414163272303001642) (lf 14967070935) (lf 3219847)) (node (lf 119307280507017) (lf 126457260597382) (lf 1990771) (lf 786462)) (node (lf 53328528777233) (lf 1728595) (lf 139104597278908) (lf 138551351017536))) (node (node (lf 40133852274697) (lf 133603213631667) (lf 136903762026649) (lf 3342675)) (node (lf 5570256915) (lf 68723839311917) (lf 958565) (lf 9664225296)) (node (lf 50029859659787) (lf 14027399305) (lf 66528306159701) (lf 16241279011)) (node (lf 1368103) (lf 120410953375891) (lf 3178761) (lf 138552827412566))) (node (node (lf 11476770955) (lf 1396146674501828646) (lf 122610245066907) (lf 3440993)) (node (lf 1243039678521843730) (lf 1441187618913452080) (lf 136905372803303) (lf 10201096216)) (node (lf 33537319477275) (lf 7315529805) (lf 16712130775) (lf 102266795671606)) (node (lf 7046897705) (lf 14832804051) (lf 3473695) (lf 16241279077))) (node (node (lf 17043571204107) (lf 66524816023607) (lf 68725987057741) (lf 3482023)) (node (lf 47830836371463) (lf 680003) (lf 1941613) (lf 117658213859356)) (node (lf 1288047087694561294) (lf 5436399631) (lf 136904835801273) (lf 12483035194)) (node (lf 97318524510375) (lf 119311441748167) (lf 3162419) (lf 97318524510375)))) (node (node (node (lf 4765048839) (lf 63225878470707) (lf 66526426882121) (lf 3522881)) (node (lf 6493974569610265067656) (lf 103916399583387) (lf 53332287299617) (lf 3441021)) (node (lf 7969714099905612644488) (lf 5973352521) (lf 1666395641519685682) (lf 16241279006)) (node (lf 53330676293649) (lf 63227757748243) (lf 2015454) (lf 1884227))) (node (node (lf 110511187435657) (lf 1548467) (lf 1117012018828214424) (lf 3490135)) (node (lf 12013707411) (lf 106115557187741) (lf 135805324288199) (lf 9664503824)) (node (lf 120407060603027) (lf 8560262142083443769480) (lf 13724936103172250566740) (lf 12483674170)) (node (lf 127005338427527) (lf 1089988771796639890) (lf 3522833) (lf 16107913306))) (node (node (lf 13624270987) (lf 135802102669491) (lf 999920078253867162) (lf 3162467)) (node (lf 10537345173) (lf 106115557171377) (lf 131957033582792) (lf 15436283928)) (node (lf 85837127663781805736280076) (lf 14027432139) (lf 16577880247) (lf 119858981978166)) (node (lf 12550791339) (lf 16443449557) (lf 3195173) (lf 16242229362))) (node (node (lf 2080514063) (lf 66524816023577) (lf 68725718491165) (lf 3506547)) (node (lf 100615582834823) (lf 1679561) (lf 16980484301) (lf 15436316700)) (node (lf 18144022470673) (lf 581647) (lf 1121531562716496056) (lf 133053390143546)) (node (lf 792729753094504590) (lf 122609976631495) (lf 3408183) (lf 792729753094504590))))) (node (node (node (node (lf 1204363) (lf 35737416605713) (lf 8191327264458147414166) (lf 3391803)) (node (lf 79174434898054) (lf 136902151184567) (lf 121510733389981) (lf 3375481)) (node (lf 963853893275631750) (lf 5839069255) (lf 132507057660081) (lf 1425438)) (node (lf 53328528793625) (lf 6510223433) (lf 1711436585663037500) (lf 119859653066816))) (node (node (lf 11208351879) (lf 12550856883) (lf 66526963769369) (lf 3260741)) (node (lf 1204243) (lf 102816283967642) (lf 1859683) (lf 85771570872336)) (node (lf 1269787) (lf 7047028745) (lf 1108019665061036242) (lf 12482723875)) (node (lf 88521156264080) (lf 120410953392339) (lf 3293443) (lf 119861129461846))) (node (node (lf 1812062219) (lf 2007225) (lf 1558296054712582170) (lf 3440987)) (node (lf 12013756563) (lf 12953559197) (lf 1108013067185963206) (lf 138548129792016)) (node (lf 120409073868939) (lf 13758980235) (lf 16443662549) (lf 1425504)) (node (lf 3288670247) (lf 7852433491) (lf 3522841) (lf 1884256))) (node (node (lf 24740957921293) (lf 1107986675685277846) (lf 53332555817045) (lf 3309929)) (node (lf 17044108140563) (lf 106115490054320) (lf 15906463915) (lf 10469228572)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 66528305946681) (lf 133053121708086)) (node (lf 4094009387) (lf 1761367) (lf 3211559) (lf 16913399932)))) (node (node (node (lf 1543577607) (lf 132504104607919) (lf 9076798001593970114710) (lf 3522875)) (node (lf 44533509398537) (lf 16711622809) (lf 1135028616763703500) (lf 3506553)) (node (lf 84628054252200188107210760) (lf 127007083520135) (lf 1085497268139327664) (lf 548894)) (node (lf 35736342732825) (lf 132505178579089) (lf 139104127525053) (lf 16107700288))) (node (node (lf 13356032135) (lf 16308986035) (lf 136903762043081) (lf 3457359)) (node (lf 5570207763) (lf 68723839311931) (lf 827491) (lf 100065222246416)) (node (lf 50031738724379) (lf 13490512009) (lf 1108019114164240562) (lf 786467)) (node (lf 811043) (lf 120410819158163) (lf 3514795) (lf 16107880534))) (node (node (lf 5033517067) (lf 1499191) (lf 121510733439179) (lf 3318163)) (node (lf 15944596496403) (lf 1581121) (lf 1108012517094375590) (lf 100065759117336)) (node (lf 981886983818403978) (lf 5436448843) (lf 16980549845) (lf 16241770610)) (node (lf 3288670217) (lf 6241820693) (lf 3359007) (lf 16912449632))) (node (node (lf 112159850864778) (lf 1515577) (lf 68725718605853) (lf 3309933)) (node (lf 30238650327059) (lf 869298094524989600) (lf 129757540335786) (lf 102265050841116)) (node (lf 10551681742394114621454) (lf 8707854109071898132620) (lf 1693419987324829752) (lf 12482797626)) (node (lf 7315267629) (lf 1540279456911376406) (lf 3309867) (lf 7315267629)))) (node (node (node (lf 2617368583) (lf 131954281685136) (lf 53332287348809) (lf 3440961)) (node (lf 114909770817679) (lf 1414163272303001626) (lf 14967062742) (lf 3375485)) (node (lf 119307280490633) (lf 1646665) (lf 64329148424243) (lf 827422)) (node (lf 53330676293661) (lf 63227757764691) (lf 139104060407996) (lf 14362001475))) (node (node (lf 9740205152083120300038) (lf 133602945163411) (lf 136903761928345) (lf 3359063)) (node (lf 5570453523) (lf 68723839311901) (lf 135805324288227) (lf 117657408552976)) (node (lf 50031738740763) (lf 15638143177) (lf 68727329415253) (lf 16643981347)) (node (lf 1324080283297005574) (lf 133605092909203) (lf 3260681) (lf 14630518874))) (node (node (lf 13624254603) (lf 1396146674501828630) (lf 122610245001371) (lf 3490145)) (node (lf 86321931657363) (lf 1441187618913452064) (lf 132506789404873) (lf 117657945423896)) (node (lf 51129505521691) (lf 5436448781) (lf 16712130743) (lf 105565330604086)) (node (lf 1400875) (lf 16443416787) (lf 3490079) (lf 16643981413))) (node (node (lf 1140973579) (lf 66524279136281) (lf 53332555702301) (lf 3359091)) (node (lf 47832447049751) (lf 811075) (lf 1639370194458083372) (lf 119857237147676)) (node (lf 1288046537603203086) (lf 663567) (lf 1121531563521933528) (lf 12483076154)) (node (lf 97318524510351) (lf 122610110881991) (lf 3277107) (lf 97318524510351)))) (node (node (node (lf 9597689991) (lf 63225610002451) (lf 66526426882073) (lf 3547567)) (node (lf 7674566190327676371080) (lf 102816351084699) (lf 1585320401323098192) (lf 3506557)) (node (lf 7969822190145161576596) (lf 7047094345) (lf 1666395090623021106) (lf 16643981342)) (node (lf 88521223381137) (lf 63228026183699) (lf 3162371) (lf 1966147))) (node (node (lf 109960827576454) (lf 1466517) (lf 1794139) (lf 3539287)) (node (lf 14161191059) (lf 139101174472891) (lf 135805324288167) (lf 15436218384)) (node (lf 102814874558603) (lf 1663051) (lf 139104933028083) (lf 12886327360)) (node (lf 127005875298439) (lf 1089990970819895442) (lf 3178773) (lf 133055537627226))) (node (node (lf 11476885643) (lf 100617327796375) (lf 999920078253801626) (lf 3309923)) (node (lf 117108525703317) (lf 106115557171361) (lf 136355080093896) (lf 16107372568)) (node (lf 121506840682651) (lf 14832738507) (lf 16577781975) (lf 12214599734)) (node (lf 11745452171) (lf 14564368533) (lf 3227941) (lf 16644882552))) (node (node (lf 2080497675) (lf 12953526455) (lf 105180088500219139439820828) (lf 3539315)) (node (lf 118207768879239) (lf 1745097) (lf 139104396091597) (lf 16107405340)) (node (lf 35736342749213) (lf 1504246260973486094) (lf 1121530463204868280) (lf 136351925076026)) (node (lf 96768768688270) (lf 122609976631447) (lf 3424567) (lf 96768768688270))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173a3f7c3310605 0x1fc630985cf8d46 0x109c36e47f382e2 0x1fde3f882d88feb) (w 0x1f943e484270dbd 0x1fee09b81708ff3 0xb6c30ec5b10c39 0x1f7c3fa87c68ffb)) (q (w 0xb6c2d7861a8feb 0x1a3434547ff8bae 0x10f2401c6171003 0x12ac26348058662) (w 0x20262188302900f 0x1a2c405c68d0ca9 0x15b4406c4a50d17 0x20460c684a4901f))) (q (q (w 0x5d4409c5cf0ca1 0x205e3518686902b 0x181240cc6a30ca1 0x205c2fd46058d46) (w 0x206e0ee82a0902f 0x176240ec35d0fdd 0x77410145d98b62 0x3f40dc826a903f)) (q (w 0x1ef423686fe9043 0x209615686fe9047 0x209e38381dd0e15 0x1032414c0e504cd) (w 0x4dc0b9482b81fe 0x6340c486ba905b 0x8e611c8008905f 0x176c2fac6930be9)))) (q (q (q (w 0x952111c1b30446 0xabc16a483184ea 0x7fc02e84f09067 0x61c0748174906b) (w 0x20e63028612906f 0x63415782d7052a 0x20f627c850a9077 0xbec32686850c49)) (q (w 0x6ec264447f88fe 0x20fe27c84ea8c9b 0x210616c87f102e9 0x210e2e086730c4d) (w 0x211634c869b0ca5 0x1a5a423c55f0b39 0x196432b48498b66 0x128c425c61b0caf))) (q (q (w 0x18be33a862e909b 0x128a2d6c5ad0bfd 0x1a6c30a45ff9026 0x504004484f8d32) (w 0x1a8c3214851827a 0x1832429c6510c87 0x1a6c30348558b5e 0x192242bc5d10c0f)) (q (w 0x21443b9485590aa 0x4ec09f800890b3 0x1a5a42cc85910b7 0x210c069485d8c86) (w 0x16ac31540d385f6 0x202621688089087 0x101242fc1bb03f5 0xb62430c3b30ab6))))) (q (q (q (q (w 0x1c0a648639096 0x1a8c2fd414d829e 0x219640b8258829f 0x184a433c8030ad9) (w 0x158c1334869829e 0x21b610c829690d7 0x18ea437c5af0c01 0x21ce2e988718d1a)) (q (w 0x1a8c31b487587de 0x174a43bc6870c6f 0x9d43d948798b5a 0x9b243dc7850eb6) (w 0x1214181487d8376 0x1d6c20c876890ff 0x18dc32848818ebe 0x1a6634d86989107))) (q (q (w 0x175a442c2910249 0x10cc2bd45af8b5e 0x1e2413a87cc8baf 0xaec3b848878ebe) (w 0x222e31082fa9113 0x16ae0d985ab0bc5 0x16722f1c2fb0c56 0x14fc2bd488d8aba)) (q (w 0x22462a0857a911f 0x1022449c05f0541 0x7740fd4895876a 0x22660ee84f0912f) (w 0x17f244dc20f05cd 0x12ac276489d8c0e 0x18b6351862c913f 0x18e4450c69b0c89)))) (q (q (q (w 0x2296255852e9147 0x1f9a0b7c87902dd 0x1752453c7e109aa 0x13543d648a98c5e) (w 0x13543a648ab8f5e 0x8f413248ad8e96 0x22c643a8174915f 0x22ba459c7070e86)) (q (w 0x6ec26648af8376 0x22de0dd8202916b 0x22e615782ad0e09 0x22ee3bc82ad0df9) (w 0x22f637582b70ea5 0x1c6a45fc7ff02e9 0x1eda460c71909aa 0x1022461c6f90256))) (q (q (w 0x137a462c42d0756 0x231e288850d0666 0x1de438c81290df9 0xaec11382a09193) (w 0xcc419b85129197 0x1d0c20c8750919b 0x1f3c23787b6919f 0x1a3433d48d18df2)) (q (w 0x15402d809c8cf7 0x1a8e35186768d1b 0x17f2469c84f05ad 0x212433b48d58d36) (w 0x157c2ad87dc9093 0x1eb42ac87b091af 0x90c15148d991ae 0x1a6434448db8476)))))) (q (q (q (q (q (w 0x237e41c829691bb 0x1a4c2cf48e185ae 0x2396268856a91c7 0x15b229ac5350ad9) (w 0x14cc38f48e7884e 0x19e634d867891d3 0x146a475c6a30d0d 0x8642d9c5b30cee)) (q (w 0xce401f46778c26 0x1f7c2af87b291db 0x154c2aa87ac91df 0x23a439048ef91de) (w 0x16842cf800091d3 0xa5444e825a8b3f 0x96440b856e8b43 0x23ce15482d691e3))) (q (q (w 0x23d613982750dc5 0x1cfa47bc8390531 0x183a47cc73b04ea 0x13d42c545b18b62) (w 0x239e13b88e68c1f 0xa5c47dc6050d2d 0x23fe03084f291fb 0x23f42c4490180be)) (q (w 0x1444199839291fb 0x17427949038a1a 0x13e4276490580b6 0x6d40eb8202920f) (w 0x242e01782009213 0x952486c1dd03fd 0x13e42c8490f913a 0x244e13a870c9223)))) (q (q (q (w 0x12b248ac21d0a3d 0x12b248bc5530aa2 0x21fa48cc55d0ac2 0x5bc12b487f8902) (w 0x101a0b7c27701d2 0x117248dc80901f6 0x92c2c8491d828a 0x87414b491f8b2e)) (q (w 0x248e1eb83bc9243 0x142a492c4d70a15 0x1a4c318492789ea 0xe84494c6210c63) (w 0x13442b7492b85f6 0x24be15f8594925b 0x1bc2498c2770f25 0x21942b549338566))) (q (q (w 0x24d61ed830290cb 0x191249bc4df0a15 0x91c2be48d591aa 0x107c2b649398aee) (w 0x24f610c82a69277 0xbaa49fc4dd0aed 0x18824a0c2ed0486 0x188617d800111c6)) (q (w 0x1642471c235054d 0x16c414b494387ba 0x251e1958312928b 0x1022431c8630941) (w 0x20aa4a4c3b30ab6 0xf84293482b9012 0x223e2a8888e9297 0x2536207832b0811))))) (q (q (q (q (w 0x11724a7c8130941 0x5c24a8c46306be 0x8a4133495381d6 0x255e34d85d092ab) (w 0x62414b885702e5 0x157c2564959855e 0x235412b495b8ab6 0x23561cd821d088a)) (q (w 0xd0e1a083430c41 0x257619983290999 0x254c4afc8570531 0x21e40ba49618252) (w 0xadc16b496384ae 0x219e43382d692cb 0x12924b3c4d50a25 0xba24b4c3ef1106))) (q (q (w 0x255c322496b8342 0x4dc22387fb0c8b 0x25b62a9857892af 0x15bc10284d10a25) (w 0xa824b7c27d05b6 0x12924b8c2410496 0x25d60b989739026 0x5c24bbc07d0716)) (q (w 0x106c43a49798252 0xd2a4bdc95301d6 0x111a4bec303074e 0x214c250497f88d6) (w 0x196433e4853888a 0x13aa4c0c6490a32 0x904297498389fa 0x8ac29449858a4e)))) (q (q (q (w 0x26262a38526930f 0x21bc31e498b8956 0x2636151873c90df 0x95a4c7c2a90549) (w 0x26460b8887990f2 0x12824c9c4f90ea5 0x5d231dc63b1016 0x5c2405c3ed10e6)) (q (w 0x21d40b8499592e6 0x1924cbc0f710eb 0x784471499980d6 0x26761c384a49337) (w 0x1baa4cfc43f092d 0x11b43a989a1858a 0x18ac17d49a388d6 0x269608f86cc8c57))) (q (q (w 0x17ea4d3c1010d99 0x213c2c545fb9032 0x26a61c084a29033 0x26ae24f88450b09) (w 0xbb231ec6590c79 0xc5420249ad8516 0x196c30e8964935f 0x180e30f86029363)) (q (w 0x26ce202802d0811 0x12824dac2af0e7d 0xacc14b49b19362 0x1d2c2ac898a936f) (w 0x26be4d989ae9317 0x26e6251881302e5 0x262c18184fb0fb5 0x12ac2ac89849317))))))) (q (q (q (q (q (q (w 0x5c24c5c98b1377 0x193c34049bd81ee 0x14ee17d853b0c52 0x1ab436682131359) (w 0x6340c581870e7e 0x21c41f6468182f2 0xb413649bf8caa 0x78c27949c1899e)) (q (w 0x261e2a089869387 0xc4a312c62505f5 0x131c4e2c4c9005e 0x272626a8576938f) (w 0x133a4e1c34b1385 0xc18989cb8382 0x8ac11789c3139b 0xea41eb85290956))) (q (q (w 0x1d3427d8303075a 0x262e3a584ab1316 0x262e4c585590e95 0x16224e1c53f0b21) (w 0x4dc22349cf8a62 0x18a631482fa93a3 0x17ae17d88430bd5 0x127c421c68b0ad1)) (q (w 0x165c2c984650a62 0x27561c7851093a7 0x109c20480fb0d99 0x268439e49d78822) (w 0xbea4d0c1370256 0x10ac4d749299252 0x1cfc10986ac93b3 0x19224edc18d0316)))) (q (q (q (w 0x51c23146498cb2 0x277e075870693bb 0x1c1a4f0c0f704ad 0x37c1f249e38256) (w 0x279e240859093cb 0x13b427580630695 0x23e413e89a693d3 0x200c16b49a78e7e)) (q (w 0x1d4a4f6c56f13d7 0x27be232846b0b22 0x27b24f8c2a905cd 0x27b639f88f9032e) (w 0x233c4f9c4d10ad1 0x16724fac751138e 0x26ec3a549f78ab2 0x27ee47d858893f3))) (q (q (w 0x5ca4fec4d50a15 0xac13249ff80fa 0x1f43564a0184ce 0xa1e143857a9407) (w 0x272245ac5611169 0x6ac0ec49c98aa6 0x134e25884d283b3 0x89229ec4b50a79)) (q (w 0x6b41104225835a 0x13de25984f68443 0xe821d2c2f50749 0xbd41d143a185ea) (w 0x6de0d481b68747 0x23120d7c1af0951 0x154444844a981f6 0x88e0d68222918b))))) (q (q (q (q (w 0xd0a16ec2dd115d 0x169c000434385e6 0x16a62d480008b4f 0x22d1c5a30001) (w 0x176c0d940018b4a 0x176e2ee81b28b4b 0x6ca2eec5df0365 0x188c17d41b38bc2)) (q (w 0xbee31382fa8bbf 0x16ea2e5c69b0b95 0x19642e245bb8cea 0x173632c85cc8b8b) (w 0x171a2dec61f0b79 0x1a4c32e45c78c3e 0x179634985e48bc3 0x176a2d1c6950b45))) (q (q (w 0x1a542ef45db8d2a 0x187e34286648bbf 0x1772000c6850001 0x1a1431245dd8d0a) (w 0x16de33985b68c47 0x190217dc67305f5 0x193c2d346258c9e 0x189e32786288b4f)) (q (w 0x16a22f8c6110be1 0xbdc0d745a98c22 0x158416e41af895e 0x12be0bd896085bb) (w 0x25ea308c18b12ed 0x10543134629830e 0xc441dd4415883a 0xa5a20ec0cb0012)))) (q (q (q (w 0x4bc4db46418c0e 0x196615682d68c9f 0x9b232ec36b0a21 0x19140b941c38386) (w 0x19ce2d385f88ccb 0x19d62b6887707d9 0x26f2320c6410ba1 0xf544a546858256)) (q (w 0x14a41eb852e8d27 0x1a6e0b987068d2b 0x5d407a80f10b51 0x252e15a85aa915f) (w 0x25862c5885d088d 0x25de159846f025e 0xeea4bdc81905b1 0x81416c49b78196))) (q (q (w 0xb6c401856e940b 0x1444285820509a2 0x281e14582e89007 0x864504c3950a55) (w 0x13d4102897a9417 0x25ee26a850b0a26 0x1cf24f8c26f13e1 0xb5c37582af0286)) (q (w 0x14c4293496592ca 0x283e1cf8342941b 0xfb2508c445088e 0x107c07584451146) (w 0x3b433a4a138736 0x285632284448ceb 0x269250bc21d1321 0x1cfc13789a704fa)))))) (q (q (q (q (q (w 0x269e0138008934b 0x19d2414c2191051 0x13e44f4467584ee 0x286e2b0859c9433) (w 0x287627b86270cdd 0x176c50fc66309a5 0x30403080089443 0x10244d9845908ba)) (q (w 0x2004309896e9447 0x22512c5d30b9e 0x246e48d8a2781fe 0x1642514c6990b0d) (w 0x260422145498a92 0x28ae014840e9303 0x20042b484d10a15 0x28be2218a2d8c8e))) (q (q (w 0x13aa518c9a10e0d 0x78c2764a3386be 0x27bc2cb85231346 0xd7451749a388ca) (w 0x12ac3a54a2f867e 0xd1c4d18a2e946b 0xe5451a89e909d6 0x1d143a8898b13f2)) (q (w 0x28cc4f449a38e9e 0x14c44c58a351222 0x268e3a787531346 0x27be27f854513dd) (w 0xe8a517c19710c5 0x268c3a643a39252 0x28d6232891e9347 0xdcc24f4a3789f2)))) (q (q (q (w 0x2284438865307d6 0x220c1f54a398c8e 0x110c1b88379093e 0x1d3451b88839472) (w 0x28e63a387430736 0x1d3451dc4f9123d 0x7542694a3d88ca 0x29064ed8706947f)) (q (w 0x9244d24a438a22 0x84c26885930ade 0x144428586ad0a62 0x127c1c0838b145a) (w 0x191c45088010ca6 0x28c42c94a458e9a 0x1a8c28c8a318a62 0x13ac24f84a70ca2))) (q (q (w 0x110c222833f06e2 0xf8c10989a4948f 0x28ec1b283030726 0x15b4268850d0a16) (w 0xf8e27c87510ad2 0x13e432a88011462 0x12841c08a429463 0x65c34d4a43893e)) (q (w 0xb1415f86eb0e7e 0x164c0eb829b0e7a 0xdec298851709e2 0x200422383e3067e) (w 0x195451885d90b62 0x29145238a430cb6 0x28e451e874d09f2 0xf8e3a887530e8e))))) (q (q (q (q (w 0x268a34dc39b1105 0xf8e3a2874707c6 0x268e245848d0605 0x1cfc1658a318b2e) (w 0x28e60c0818d0dd6 0x9342c94a438e0e 0xb6416d82a9134a 0x1ab410282130e7e)) (q (w 0x128c1c0838b0a22 0x290e27c8a42934b 0x4ac4d08a310dd5 0x29161bd81729463) (w 0x1d3427c8a31088e 0x1944321865b0bb2 0x28c43834a498e0e 0x184c1b88643088e))) (q (q (w 0x290c52489a50946 0x1d1451e874d09f2 0x110a4d2c751119e 0x12ac1ca84eb067e) (w 0x26941f14a3193f2 0x250a1f1c7530e8e 0x404134494387b6 0x90c11e82c913da)) (q (w 0x278c22342698552 0x274c2988371145a 0x269628584d10b26 0x269421c895b04d1) (w 0x13ac28584bb09a2 0x12341af83650dd6 0x250c181891f087a 0x1d443a389930e96)))) (q (q (q (w 0xf8c3a684110ea6 0x1d4c3a68a370e8a 0xf8e0cd82d684d3 0x1cfc165828b12d5) (w 0x247c2488707031a 0x101406283be92b7 0xbfc4ad4993881a 0x1d4c13484f905fa)) (q (w 0x256e3a884270d9a 0x16142c481f309ed 0x5cc00a8a10934b 0x13de33684f693c7) (w 0x157c4f6c4d7098d 0x157c49b4a11861a 0x16142688926947b 0x90415149278ad2))) (q (q (w 0x4dc09385930e7a 0x1ab438389ff1342 0x196c28585d90722 0x256c13484a309ae) (w 0x256e3a984f9087e 0x124404d81a10429 0x135c48f850d0a16 0x128c52482fd05fe)) (q (w 0x1d2c21f895b02f2 0x13e43a884270d9a 0x1994223409b8ea6 0x67c37587070256) (w 0x142c35684d704d2 0x12741b883770716 0x1d4c27c809b0702 0x1b343a5874d087e)))))))) (q (q (q (q (q (q (q (w 0x1c1a04dc751084e 0x129c28d42158d02 0x4dc4f187fa8ccb 0x2686522897e92b7) (w 0x27a432f834d0c4d 0x86428d84a7035e 0x1cf44d081270546 0x13d4154870712b6)) (q (w 0x1a8c34c85850b12 0x194432985d90c86 0x1d2410a84a30cb6 0x14cc21f87230e82) (w 0x16a407982209343 0x5d44ad851b026a 0x176432186a302e6 0x1c1c4d286a10d2e))) (q (q (w 0x197c0d78981073e 0x189c315866d0bee 0xddc1c1862305f6 0x1d043a4849d06e2) (w 0x26c29989a10e46 0x1d4421084250e9a 0x127608081c08137 0xc344ae840b0056)) (q (w 0x143428589db1492 0x1d2c2af870709f2 0x135c51c8a488bef 0x1d2c27c87070bee) (w 0x9a40bc8a488bef 0xe5421f85f70862 0x13e43288643148e 0x17de3a9809b0e9a)))) (q (q (q (w 0xb2c4adc21305d5 0x1cfc35686eb12bb 0x5e40cd81990322 0x1c1c50181749343) (w 0x102c28580e50722 0x1d2c2af830d09ae 0x17643a984f91492 0x201449249e38cb6)) (q (w 0x26844f18943087a 0x291c1ca85f70d9a 0x13e404d86510c86 0x17de3a5874d0ea6) (w 0x5e428584d704d1 0x13e424f84a10702 0x1d3421f87530bee 0x26c34d87430e96))) (q (q (w 0x7542ef8a1e84d3 0x110c2b4856d0732 0x1a5c34e86431002 0x188c1cc84428bef) (w 0x269427a866d145a 0xe1c1c185f70b0a 0x17de299838106e2 0x19c426982f91349)) (q (w 0x7cc0ea85ab0cd2 0x16142c485690ada 0x194c32a86991002 0x14cc2fb82f9893e) (w 0x1c8c3a0874904d2 0x26e04d874d0ea2 0x11ac134ca3b0ea5 0x26e3a6809b08ca))))) (q (q (q (q (w 0x1d2c2fbc4ab1421 0x20163a7898b0ce3 0x268619683290a15 0xcce28883330a19) (w 0x14a4123824d0241 0x133c0f18021045e 0xedc004831101fe 0x13ac4f489f9068e)) (q (w 0x20143a5889f0956 0x233c2ad8411087e 0x109c366809b0e9e 0x1cfa4f1c74d0ea2) (w 0x84c2894a0385b6 0x9c010809e943f 0xe2c0bc84cf0d5a 0x2424f84a10622))) (q (q (w 0xd1c1b1835d0ca6 0x12ac51884eb1142 0xea41db83030e96 0x278c402855b13f2) (w 0x19c43a6809b0e9e 0x8604d874d0e9e 0xe5404d89f90e9d 0x278c01087431106)) (q (w 0xd1e25584ea8043 0x156c2a183a90a4d 0x19c62ac880686c7 0x1d2c4f784ab1431) (w 0x26c3a6874f087e 0x86010846b0ea6 0x1b3204dc30d0999 0xe92402c96b13be)))) (q (q (q (w 0x2c61f583ef0162 0x15644c584d7100d 0xbbe52082ee874b 0x1a042528377115d) (w 0x1042ec86550e0e 0xfac004863f10e2 0x261431583950772 0xe9418b8305061e)) (q (w 0x1c8c3a087491316 0x12ac2ac88cf0e86 0xe1c49480b09107 0xeb44fc496b86e6) (w 0xc3c00449df8606 0x135c4c288070772 0xd1c031834513be 0x1d4c23a8883113e))) (q (q (w 0x11942ac84ab1476 0x278e23282689107 0x27be2b48a3f0ad9 0xabc16d82510441) (w 0x28b610282130e7e 0x94440289b50441 0x26324dac2a904de 0x259615482af12ca)) (q (w 0x259439f81a305d5 0x28b41548219136a 0x1ab41f583ef073a 0x1bac1b9838b0936) (w 0x854252496588f2 0x146c2c38965131b 0x18dc35186990cae 0x1a1c344868f0c3a)))))) (q (q (q (q (q (w 0x17e40d789ef0d22 0x177c31386630cbe 0x14cc23a87410e92 0x138c230496589ea) (w 0x158439e89f50286 0x201439f88f9055e 0x161c2b682a904de 0x194c32a86991002)) (q (w 0x13d446787430ea2 0xfbc1ca88cf131a 0x26d6467874307d6 0x9bc16982ef0e7d) (w 0x12942b682a902f2 0x1a6432a86870b0e 0x26d431c88710c6e 0x259418b8387060e))) (q (q (w 0x233c3a1846509ea 0x1bac3a8874f0a66 0x1d1444189e308f2 0x146a169c0210e96) (w 0x187435182d9145a 0x6bc39f86910d0e 0x197c2fc82130ad2 0x1ab42688205073a)) (q (w 0x14441f583ef0c4e 0xe1c1c5849b0a16 0x1d043a4838106e6 0x2632177c53308ea) (w 0x198c4f7868f0cae 0x14cc3a087490bbe 0x27d410c86648937 0x201447c856104ce)))) (q (q (q (w 0x9bc07287430552 0x1d4429988cf0ada 0x1cfc16388048bf3 0x143410285f905b2) (w 0x15a42b684d104de 0x195430e86a31002 0x1d0c252865b0ca2 0x8543a88533119e)) (q (w 0x126c18b830707de 0x11d4467874305de 0x11e437587510e9e 0x1d2c3a2888313c6) (w 0x27ba177c2d30042 0x129224dc5df0cc6 0x142c28683811482 0x1954343856909a2))) (q (q (w 0xb4c17788710c6e 0x220c3a789e30a66 0x1d143a588cf0ea2 0x11c413442d38042) (w 0x99a169c46505a6 0x864128873b0ac2 0x94613780e50a3a 0xe82169c2d30e99)) (q (w 0x2de28d8519016e 0x13aa177c3b313f1 0x16722efc4fb068a 0x1d2c2af85f9892a) (w 0xb4c01086638e8a 0x199610982ec85a7 0x134441e48058346 0xecc2ad8a229107))))) (q (q (q (q (w 0x1a644d248f9892a 0x188c24d866d0d12 0x187c33646238a66 0x1a6434389a513de) (w 0xe5c1f586390c6e 0xdcc1c383830c46 0xbe629982f90a66 0x1c8c3a0874904d2)) (q (w 0xb4c3a1874d0ea2 0x218c164873e84d3 0xfb230fc2050552 0x1dc2d4425184a2) (w 0x19c1ce809100f6 0x75433485ab04a2 0x164c298856d13de 0x1a8c400861f13a6))) (q (q (w 0x19540ca85bd0c6e 0x127c356865b0ca2 0x20f410283810722 0xc5c26b83330dd6) (w 0x1d4c27c887f0912 0x1d043a482f90e96 0x843a287510e46 0x9a4169874d0e86)) (q (w 0x7542d5866880cf 0x15a42b689ef03e6 0x1a6434385850b12 0xe541f586390c6e) (w 0x1de1c383731376 0x21c432a82150941 0xe0c03b853912d6 0x1d4439187410e92)))) (q (q (q (w 0x1d3451d87530e86 0x1d2c033874f05a6 0xc5c51040778042 0x15b44fa81f303aa) (w 0x1d242c285890ad2 0x1ee3a587510e46 0x135c1a3834513bd 0x7ce2ac8807074a)) (q (w 0xfac03d83951419 0x195431b86991002 0x1d4c24f86510ca6 0x15643a18a3b00ee) (w 0x1d2c0f983050956 0xb4c3a680670e9e 0x1ab203bc0210e8a 0x5e402a805b013e))) (q (q (w 0x127c25080090716 0x19541978329061e 0xd1c27988711316 0xe541dc844f07d6) (w 0x268203dc3050956 0x1ec4dd421589f2 0x1d0c3a581f300ee 0x19c3a782d30e9a)) (q (w 0x8433180210e8a 0x1de42284a080cf 0x87447e407b8b12 0x51c375873d0566) (w 0x1cec23181270282 0x26cc00481010692 0x125420889d70812 0x7ce29984270d9a))))))) (q (q (q (q (q (q (w 0x6bc4d28849016d 0x222c32f866f0c62 0x127426642518c4e 0xc3426b882b081a) (w 0x9441a6830304d3 0x1d043a481f3074e 0x108420c84250822 0x109c3668745092a)) (q (w 0x7ce3a7855f0a66 0x946313866f1349 0x1d2a17cc929016d 0x233c16982ef03e6) (w 0x1d4403380210e8a 0x21fc242826883e7 0x9a624a855f1476 0x11742cb829d03c5))) (q (q (w 0x268448d840685a7 0xb4e24a82d310fe 0xd24169844f123d 0x12b427584ed068a) (w 0x233c20884f904d2 0x1d4403384270d9a 0x7cc3a980210e8a 0x101410a887e84d3)) (q (w 0x9a41d9855b11f2 0x125420881f30ea6 0x19c0108745119e 0x139426340218e9a) (w 0x7ce2f481b680cf 0x856267832d0991 0x1282134c2bf0549 0xab451742d3937e)))) (q (q (q (w 0xe962c6852685df 0x12ac1a3835f13d1 0x157c188840c889f 0xa9c11e82a4893b) (w 0x187e4d084048a73 0x20f2311c5ff02e1 0x187c331c331066e 0x8bc294461f89f2)) (q (w 0x148c2c946698a8a 0x19b609f82a48a47 0xef2291c52313d1 0x21b2337c45f0192) (w 0x1bae22e852b024e 0x1cf61a580070775 0xbfc2af830d1325 0x1a6440089268ea3))) (q (q (w 0x27a426b84ac9057 0x992467c4f9107a 0x20f247cc55d046a 0x1d343a588fd89ae) (w 0x8601087469237 0x249e24384830605 0x1624137853112d9 0x194c30e869905ae)) (q (w 0x25ec1c084a30cb6 0x17742f681d89253 0x24a626a89288bdb 0x128c4b2c8450b15) (w 0x7024b5c4790566 0xbe26484c7005e 0x25ee136823b04d5 0xb6a4c5c4110af5))))) (q (q (q (q (w 0x154c2ce498d84de 0x10bc21583029327 0x26fe4c98020936b 0x274e2a984d51271) (w 0x277e01089d78e9a 0x278e263832b138d 0x15e439f861d1319 0x12941ee82130cb6)) (q (w 0xe04198881d0726 0x1434285820513b6 0x1d1c010834509c6 0x10d4181498d8822) (w 0x3ac36689f5886e 0x142c4ed84fb1166 0xe041b9837712ce 0x283626a84110e86))) (q (q (w 0x25b4511c24104cd 0x3dc366873b0512 0x28b62a980e501d6 0x118409386811329) (w 0x1cfc14685788d03 0x195428c88110a62 0xfb431c88710cf2 0x154c5168681072a)) (q (w 0x10443a784950e86 0x129c4c68a0d09aa 0x154c3a384d513c6 0x277c3a684950042) (w 0x1a063838745137e 0x1d2a4c6c29105d9 0xddc45946818d02 0x1b343a180eb06e6)))) (q (q (q (w 0x24e421b8411136a 0x1cfc49488bd124e 0x1ab41b589db0426 0xe041c5850b0a26) (w 0x13542a984650ea6 0xa3450148b38042 0x23342bc820504de 0xdac2c283030a62)) (q (w 0x22f61ed846509ea 0x1fbe1ed83650fdd 0x142c28989db1179 0x194c30e86990fde) (w 0x274c208849f0cb6 0x1d4c2a984d51166 0x24e2459c02108ca 0x22cc3a548bd89b6))) (q (q (w 0x26fe27d850a9167 0x1a043a388b30e99 0x2442459c7450e0e 0x19bc22c49db8a96) (w 0x154c2a585768cdf 0x277e010887f09b2 0x1d2a48dc7ef1235 0x1a0443f891b13be)) (q (w 0xb5a340c7451166 0xabc16c4745855e 0x152c14185789167 0x260e1a289829237) (w 0x277e2a582c30b29 0x280e0c380eb12d1 0x1d2a506c4d1098d 0x1c1a4ebc02113ae)))))) (q (q (q (q (q (w 0x1143104a2d80fa 0xdfc04880330636 0xe641cf8a2d0126 0x1d043a4897f0886) (w 0x6644da834d0e46 0x1a6c3a184330d9a 0x196c2de80210e9e 0x127c32886430c5a)) (q (w 0x275c208868108d6 0xc6e1cc8a0e808b 0xd0a40ec81d09d5 0x146428f85370166) (w 0x129c40e43438636 0xd418d84450686 0x1141bd80930066 0x6642de86430d46))) (q (q (w 0x127c356865b0ca2 0x14341c0838f040a 0x1c8c3a484fb0a16 0x10ac4da874d09aa) (w 0x1a6c3a184330d9a 0x1d3c340846b0822 0x26d2019c9d70042 0xabc4314035937e)) (q (w 0xc6e4568020808b 0x1d3441e87ef13b5 0x1d4c18d89d70042 0xb44a340338066) (w 0x1d2c01987468687 0x278c1fa89f88067 0x16221fac8070956 0xee4297442b91a6)))) (q (q (q (w 0x1a0615789288b7b 0xa8a356c0e902e1 0xfd43a546cd846a 0x8601080330aa2) (w 0x1504019c22f0a55 0x8618d802087eb 0x275a18dc5411391 0xb1424840218042)) (q (w 0x1c8e29f89c30b26 0x1d1e29389b70a51 0x178a3a4c4fb0605 0x176c2f9474b838e) (w 0x1524181420b8416 0x92c151454990fe 0x1d36493845e8be7 0x1d4e329882b0ca9))) (q (q (w 0x250c21c48078942 0x33240ec4f90cc6 0x14cc2c4482b81b2 0x234e34584a0915b) (w 0x95a4dbc2ff0921 0x3dc0ba49bf8a2e 0x275e1af89349387 0xc0a4cdc1471335)) (q (w 0x250e27c86631286 0x10e23fec7fd0cb5 0x1fea4fcc2fd0602 0x10642524a0f81ee) (w 0x28c61e983be945b 0x19f2421c8430949 0x13fc48f467d8c7a 0x28fe1cd83ec9473))))) (q (q (q (q (w 0xa62520c53310cd 0x152c2bd4a4390aa 0x291e2a58594948b 0x164a524c0e912c5) (w 0xdac2854a4b8a8a 0x91c1744a4d8606 0x25964b284a0949f 0x1ea528c5570b39)) (q (w 0x65403d4a5388f2 0x1dc2c2407b88f2 0x295e097844494ab 0x296601580c50011) (w 0x1292022c46b0089 0x296e13e87fd8ffa 0x178a52ec1db0549 0x7340f68357079a))) (q (q (w 0x1c221e6c15d02b6 0x11e44d84a5f831a 0xadc23c88629363 0x298e13e876894c3) (w 0x22ca532c1dd054d 0x162a533c46b109a 0x75c0ff4a698566 0x206640c88b294d7)) (q (w 0x20c536c1df03fd 0x29c610886ae94df 0x29ce09881330b51 0xb6253ac46d05dd) (w 0x141c2764a7782fe 0x21643764a7983fe 0xaa415b82a508d6 0x14cc16c87550ea6)))) (q (q (q (w 0x196c3b5861d1166 0x29e41c584a5107a 0x83c3578757033a 0x1d7c0ff82050422) (w 0x29ee235875e94f3 0xcc43b2883d0ed6 0x1a6c3af4a7d866e 0x19c43b3841114fa)) (q (w 0x29f619b832b0ec6 0x84424f838b0d5d 0x1cec20888cd0ea6 0x20f43b585330ebe) (w 0x19c43b383310eca 0x1d4e19b832b0ec6 0x1d5437681430549 0x24a434082a9056e))) (q (q (w 0x7d43ae87570336 0x1d6c4668a7d041e 0x27d421784cd0d9e 0x1d7c3a987690aa6) (w 0x1cec3b1832b05fa 0xcc43b2883d0ed6 0x1f440a4753866e 0x1c2453ec4a501d6)) (q (w 0x1d5c357819b0716 0x1d6c466820f0422 0x27d421786cf0ebe 0x1cec3b282fd0822) (w 0xe2c406849a94ff 0x1d7c23a8471033a 0x83c10887570d5e 0xc5c20887610eb2))))))))) (q (q (q (q (q (q (q (q (w 0x1da429987530e76 0x1d9441e876b14fe 0x1d8c33887670662 0x1d9428983370656) (w 0x70224dc331066e 0x201a0e0c02703f2 0xbaa0fcc53308d6 0x1bb41098753858e)) (q (w 0x6340c086af0eae 0x1c24403c1790316 0x129c506480d83f2 0x1d7a506c5190ad2) (w 0x20362088769101a 0x1d8c3ad84d50069 0x1d7c23584110d36 0x118201ac767101a))) (q (q (w 0xc0c09383db07a6 0x1abc27d84e30c22 0x1354108850b098e 0x166c24d841112ce) (w 0x1cec3b187090ebe 0x11840938610901b 0x131c10884e30d5e 0x1d7c2cd85130a16)) (q (w 0x29fe39d87630e12 0x146c3aa84e71279 0x6bc09984610a22 0x178445781270422) (w 0x222c31581730d5e 0x11d41c383770716 0x1a8c32b84a1094a 0x1a44343868f0bb2)))) (q (q (q (w 0xf4c53f84d10ad2 0x10e429983c107b6 0x201c39d880d0ed2 0x12543af875b0e12) (w 0x1c943ac80350eba 0x1d9c24d84110ec2 0x1254406881c806b 0x20363088a70900f)) (q (w 0x1bb4384812b0e76 0x104451c848d0ebe 0x28cc488493d9286 0x29c626a8573095a) (w 0x1444403893d0eb9 0xd601a876b09f2 0x20f427c8a711285 0x142c2b8859c900f))) (q (q (w 0x24f6235869a8ae3 0x13ec4da875f0eb6 0x1044403876b0ae2 0x1d5a2b8c0350ece) (w 0x6640cd86af143e 0x24f43ad88090d9e 0x1a74400856909a2 0x104423581f90b0a)) (q (w 0x13e43b5875f0a66 0x7e63b384f509f6 0xabc35782130ead 0xe641288221071a) (w 0x6bc28c851b073e 0x269433585e10bea 0x16243af849f06aa 0x1a6432b8a7b0b0a))))) (q (q (q (q (w 0x1a1c344868f0d46 0x1d843ac85330ad2 0x142c26887670822 0x15c43b481f90a22) (w 0x207451e859c8443 0x1da40fc82210ed6 0x7e601a849b0ae2 0xabc22e81270531)) (q (w 0xc0c3aa83db07a6 0x13b42ef81d703ba 0x83c3ab859d096e 0x1cec3b1849b0a22) (w 0x167425f81fa8443 0x11941e9845909ce 0x13ec28285850606 0x16c434c822109ea))) (q (q (w 0x14cc2b486910d12 0x1cec3b1849b0822 0x21fc51c422189a2 0x6f453c42519286) (w 0x138c27384cb0382 0xc0c1ed83d308b2 0x884289850b09f6 0x1d9c20887630e76)) (q (w 0x1d74128876b006a 0x264c3b4849b03f2 0x149a01ac0350ec6 0xc0c0e0c3dd07a6) (w 0x7e62ac84ab0bbe 0x144444f81f50e75 0x133c0e0830309f6 0xd43b185590956)))) (q (q (q (w 0x80201ac7650936 0x18443844221810a 0x104422f8251824e 0xe7e09b8610871b) (w 0x1c22032c1df00c9 0xe3425bc75d073e 0xe3c35787ef0822 0x22643aa87650ebe)) (q (w 0x1cec01a836706ba 0x13340fa850c871b 0x10e424a84b68a17 0x166c278850b09aa) (w 0x1d7c44c8755071a 0xe3c1b3835d0d5e 0xd424d84110602 0xe3639d87650ec6))) (q (q (w 0x11e43ab87530dd9 0x1c2432b849f1022 0x8042b480970d1e 0x1d9c26884bb0a66) (w 0xe0427583470a1a 0x1d9439d82110ec6 0x25c2818066812f 0x1182033c7650ec6)) (q (w 0x11e43ae86ed027a 0x14cc4d5809788d6 0x20c04287670012 0x13cc0ff84f50956) (w 0x1d8c1c0806709e2 0x19e3b2873b0422 0x6343aa80970d01 0x1d5c15080090e12)))))) (q (q (q (q (q (w 0xa34121823b0106 0x14340de84e503fe 0x13544b684c7099a 0x1dac10880670ed2) (w 0x166c488875f0726 0x1d8c01a87ef0822 0xf4c1ee873b0eca 0x19e24d838d0606)) (q (w 0x1d6a04bc2af1159 0x16743b3855f0d36 0x1d8c208846b13ee 0xf743b289110ed6) (w 0x1fbc24d838d0606 0x11643ae875f006a 0xc0c1e980350fde 0x19e033849b071a))) (q (q (w 0x25aa25bc2110725 0x51437687550302 0x6f40048709027a 0x143427a84e30996) (w 0x1bb2265c2110692 0x240b9813d0302 0x1cc04285d90e12 0x12fc2b482010d22)) (q (w 0x1da429984cb09a2 0x8441a4859d1326 0x1d943b1845d024e 0x14cc4f944cb8e76) (w 0x139c3b4850d0a07 0x1cc36781ff086a 0x142e208817312a6 0x15c61be816d12d1)))) (q (q (q (w 0x10d43b485331419 0xdfc07583e90d9e 0x2004285857102ea 0x19542ec862d0d46) (w 0xcfc252865b0ca2 0x1d6c2cd873b0422 0xe4c2658709092a 0xf74488876b0ebe)) (q (w 0x1d943b181f90ece 0xe3418183d300ce 0xd41c087ef0936 0xb1c0b243e98822) (w 0x6040c686ed0eae 0x115c38483e902f2 0x10443af83930996 0x19c1e983df0702))) (q (q (w 0x1dac3b181f90ece 0xc0c1ee87651222 0xd43f7849b071a 0x17425b81fe83f3) (w 0x19c0fc834b03be 0x126c3b2873b071a 0x7741524035806a 0x7e625581c080cf)) (q (w 0xe3625d85090401 0x7e21efc23d0b29 0x90c08d41f98ab2 0x12de07588b087d3) (w 0x22cc15485970ed5 0x129432d861d05b2 0x1abc3ab8755033a 0xe3c102820f1132))))) (q (q (q (q (w 0x14341c087ef06ba 0x1cec20884fb13fa 0x1d943b184d50ebe 0xe0450187088997) (w 0xe2c501450b8ebe 0x144c10886af0e12 0x26d4367875b0a16 0x13543af84cb13ea)) (q (w 0x1d8c01a83050822 0xa92265c73b0eca 0xaa43aa81dd04a2 0x196c30e82d91166) (w 0x1abc1c5819d094a 0x81410782110eae 0x20f43b5851304a3 0x142e39d87650822))) (q (q (w 0x202418980291215 0x14cc2b6827d0d9e 0xd420881f90ece 0xc0c26587690ec6) (w 0x1d9439d82110936 0x1dac20888110d16 0xc0c1ed83dd1222 0x126c1c983810eca)) (q (w 0xaa40bc82ea8ae3 0x1a6432b8587094a 0x161a2f0c6890d1e 0x5e415484a5108a) (w 0x15b413782ed05ce 0x1d5c28684f50bc2 0x7e43b385330ae2 0x132c3b487630822)))) (q (q (q (w 0xf6c1ee89110ed6 0xe4c10883810606 0x1d9439d849b0a16 0xabc520450b8e12) (w 0x17861fb859c8ae3 0x13041008029128e 0x1dac2858251097a 0xc0c1ed83dd1222)) (q (w 0x1d8c01a849b0822 0x1442128c73b0eca 0xfec2f0449b89f6 0x132c01a825113f2) (w 0x8bc15040358ebe 0x13b41b0834a84a3 0x61c3af43fb89e6 0xb1c50344bd8e12))) (q (q (w 0x142e16382e88997 0x2ee0b380bb02d5 0xc0a2f0c501068d 0x7e44f1866b866e) (w 0x8e42de46818956 0x150429446898012 0xa8239dc22f0d37 0x5ca3a9c2a5018e)) (q (w 0x65437348078256 0x22c643f845c903b 0x23c2485c21d0a35 0x131c26784d1036a) (w 0x23ae4758518934b 0x11724d5c35d0725 0xb624f9c30307b6 0x28c420648f791ee))))))) (q (q (q (q (q (q (w 0x280e061800893f3 0x103c204832b0629 0x2612518c3b5141b 0x76c29c4a3d8766) (w 0x27ce4a889f294e3 0xb6253cc1bb04d5 0xa5a53dc2ad0326 0x122437a490f921e)) (q (w 0x2a06186830294ff 0x16542c9836b0921 0x2a1610e851c9507 0x1032543c21d04a9) (w 0x133a544c337065a 0x27ca545c0270052 0x27ce2078409061a 0x27741de83d508bd))) (q (q (w 0x237646e858693bb 0x1d22546c5330f85 0x33c0ad4749919a 0x19ac2bc40cf825a) (w 0x8f42c9412d8476 0x8ec2bc466b89fa 0x14a4335812c951f 0x19ae2a881c10a7e)) (q (w 0x19ac548c23b0af5 0x19ae2a8853f0a52 0xd86276836109e5 0xfb226ec33709b9) (w 0x62c3594a9381ee 0x1c4254ac7890e1a 0x13745474a97830e 0x272a26ec5510a52)))) (q (q (q (w 0x251e0f18003128e 0x1dec38d81290dfd 0x2a6623c84a0951f 0x1c6c54988731379) (w 0x5e43b28a8f1156 0x133c01680230236 0x251c0ef8009037a 0x8f4117823f02d2)) (q (w 0xdb417e85750876 0xd1c2f084f313c6 0x1d1c22984550896 0xe5433589f707e6) (w 0x104429485270196 0x8e26e85510382 0xfcc3a385df0259 0x149c0e080230b3a))) (q (q (w 0xd2a011c5510a52 0x3dc4b1412d939a 0x14a40118a908383 0x77c10140238aa2) (w 0x1b0c106879086db 0x137602c808687e7 0x7fc0fd8059134d 0x251e15287530aeb)) (q (w 0x14a246ec8dd0ad5 0xe2c25149a7848e 0x234e469856c939b 0x1322548c2150625) (w 0x90c1504a9b8956 0x11b43824a9d8476 0x109c36c4a9f88d6 0x11b43774aa18f82))))) (q (q (q (q (w 0x13e42864aa38eea 0x2a9e2ad859c954b 0x2aa62b181b904d9 0x214a555c38b0949) (w 0x11e43e14aad88d6 0x28fa54fca9f0dee 0x1a64307463b8c76 0x2abe117881a8c1f)) (q (w 0xfea558c1dd1539 0x7742794ab383ba 0x28262988a08956b 0xba2468ca9f11a1) (w 0x80255bc2bb1562 0x2255cca8b037a 0x1c5255dc0850106 0xac1004abd833a))) (q (q (w 0x2b065018abf804a 0x2b0e2cd826b04ca 0x268c1b2887f0921 0x11ac38a4ac587c2) (w 0xd240a0845e958f 0xc9400880389593 0x2b2e18083928073 0x92c4b8805f0545)) (q (w 0xf408e4acd8482 0x164c5628596959f 0x2b4626a850c958b 0x13e42a582c30b25) (w 0x2b563f7883c95a7 0x90c56bc4f90b25 0xe8a56cc54b0afe 0xd5c068831d0836)))) (q (q (q (w 0x56c25184a1043a 0xa5c52b80cf02ba 0x181432185cb0cae 0xb5c30986150c36) (w 0x1c4c37382ad025e 0x2444232887f1346 0x1b2c38487150336 0xa3414782830e1a)) (q (w 0x152c38b870f04de 0xaa456b40cf89b6 0x192c2d882970e2f 0x1b9c1cd812f14ae) (w 0x119443f89a30e26 0x1c7410e89110e3a 0x15542a887090e22 0x136c067857b0aae))) (q (q (w 0x2b4c385854b15b2 0x2b662b98910819f 0x1c3453a82050a21 0xc0c27f85930592) (w 0x1fbc1ed87130dce 0x1c5456c887f1346 0x2b4c38584db0ae6 0x33a2b9c0cf0822)) (q (w 0x33e4ed857315aa 0x13822b9c3910605 0x2af435449db866e 0x2af6235871294eb) (w 0x2b4e19b832b0ce1 0x26124f9c49513e5 0x18c1a58301083a 0x262220ec4ab0ab2)))))) (q (q (q (q (q (w 0x2b661818ad5875a 0x24187841d068a 0x18c25585590462 0xc4c00283ba883b) (w 0xc441db800895b7 0xc0c1a28ada95bb 0x27a41dc800895bf 0x2b7456f82fd061e)) (q (w 0x18c20e852f0d2a 0x1076255855909ce 0x2b7e1dc83490011 0x13e438d473d8e7a) (w 0xc3c39e898495c3 0xd842ac82ff061a 0x2b6439ec4ab083a 0x1564255841d06c2))) (q (q (w 0x26261d4898895b3 0x2b641a580030626 0x10741b0873d0606 0x262220ec4ab0ab2) (w 0x21aa39ec4ab0ab2 0x1384017822b134e 0x13ec4c284010ab2 0x77c189873d0606)) (q (w 0x13cc1a385590006 0x2612017c4ab083a 0x1006255855915ba 0x12ac2ac8adb1309) (w 0x8bc10081e28e7b 0x13cc1a385e10a0a 0x12ac34a83011516 0x130439e8ae10ab2)))) (q (q (q (w 0xbc20089c70626 0x10741a384ab0ab2 0x10062ac8ad4805f 0x100418185df0e35) (w 0x1c1a017c02f0956 0x12ac20e84f303be 0x10761dc89848803 0x107c33a82670e11)) (q (w 0x296405f81210d96 0x261412383950196 0x2420e87470a62 0xcbc10a87110802) (w 0xbfc195830d061e 0x12ac2ac871f005e 0x8ac0118541005f 0xbc34d802f0956))) (q (q (w 0xc0a017c4ab0ab2 0x178205fc4fb09ae 0x151405f84e105fa 0x14a434a8541061f) (w 0x77c1a389cb0456 0x12ac2ac800300c6 0x22200c02f0ce2 0x78c065841d837a)) (q (w 0x150439d85270a52 0x6f40f145e18ab2 0x14a4065822f0012 0xc3a33ac5590a4e) (w 0x139c2f086750a8e 0x19c42558559099e 0x110a187c401005e 0x106438a4443958e))))) (q (q (q (q (w 0x110c32388010ad2 0x2b7c1db87130e22 0xe5438381bd0012 0x14c42a289850e42) (w 0x133c2f086750e3e 0x19c426884ab0ab2 0xd1c19f8401005e 0x2b84276430f861e)) (q (w 0x13b21a3c4ab061e 0xc3c200c3610a02 0x5a2221c3470956 0x6f4004805700c2) (w 0x1c4c4bb86e7025a 0x149c38583a9075a 0x8ac117823d047e 0x2fc34986950a8e))) (q (q (w 0xd1c390844309ae 0xbc3388559099e 0x13d4279833f06c2 0x4b6255830f09da) (w 0x156405f82310d29 0xc3c276802f0ce2 0x4b2017c12d0956 0x1514280412d8462)) (q (w 0xd84017812d0a52 0x1564255830f09da 0x106420f86da805f 0x1b8c20d87cc825b) (w 0x109c36b412d825a 0x109c365430f8f52 0x4b418787b2868f 0x110e1208264861f)))) (q (q (q (w 0x1f2a2f0c8490b0d 0x7ea33ac6e10836 0x192452b405b80b6 0x77c41a469b872a) (w 0x16e02d82008e77 0x1d2239ec02f0e39 0x1d1e2be857907ba 0x29d2356c17b0d59)) (q (w 0x7744b84749905e 0x20d62a68302905f 0x492424c18b0ebd 0x153c181497781ba) (w 0x212642487089313 0x272e17e83010875 0x246a430c49510c1 0x1d2454a491b8aae))) (q (q (w 0x132e0d084ca8e93 0x279a01cc1cb0071 0x156c51e41cb8a86 0xa1e2ab828693cf) (w 0xe8a51ec1051551 0x158c0e143a385ea 0x29860cb8a608387 0x233a340c5590d01)) (q (w 0x149425648cf85fa 0x60438245258986 0x945154a758f9e 0x2a560dc897a9457) (w 0x52600180050291 0x2712554c46508b9 0x271633885590956 0x1a9a563c38b0d8d)))))))) (q (q (q (q (q (q (q (w 0x9fc1734ad58716 0x2b6e18a840c95b3 0x231a56ec4a50e29 0x8f41314adf8376) (w 0x17c2ba4ae3804a 0x132410a84e095cb 0x13ac03181e295cf 0x3442f1406389da)) (q (w 0x78e125857881a3 0x288e2ab8a230af1 0xdb253cc56114f1 0xacc4564ae98376) (w 0x2a4654884ce95d7 0x1f2c3db8a3f0f51 0x1ec429987b495db 0x2bc651d879495df))) (q (q (w 0x1622579c1dd128d 0xebc230485d90ba 0x2bde06082a295eb 0x1432435c10110d5) (w 0x14cc3f14af989ca 0x14cc3b44afb8fce 0xa94030814a95fb 0xecc2934aff8ea6)) (q (w 0x15742954b018ab6 0x2c1610881fe9607 0x80a583c227054d 0x8d41504b09810a) (w 0x2c3606082a69617 0x8d447c802b04cd 0x103c195893491f3 0x11e438a432b8812)))) (q (q (q (w 0x86415482a0881f 0x2bfe2288afe961f 0x2c46013802504d5 0xa82589c1b90405) (w 0x6ec1324b158466 0x2c661ca8aa8962f 0x28262228a090b11 0x211625088451159)) (q (w 0x17e258dc1450ae9 0x3b44784b1d8ab6 0x95a478c277083e 0x178428d4b1f843a) (w 0x2c8624a83128bc3 0xb64591c84f1159 0x2ae62cd8ab8964b 0x178a593c1d30bc5))) (q (q (w 0x8a41324b298826 0x2cb609486f69657 0xb24597c54b15ad 0x2cce33d85d29663) (w 0x14fc2bc4b358a36 0xe3c1814b378aa2 0x2cb609b8b2c9673 0x7ea59dc2bf0541)) (q (w 0x1d6a59ec1b503ae 0x1b5a59fc6d71492 0x1b9a5a0c0f701d2 0x1bba5a1c12f026e) (w 0x3ac3b84b458256 0x1d6a5a3c6d10e16 0x2d065a086cf01d6 0x2d260c181870d75))))) (q (q (q (q (w 0xba25a5c427093d 0xcac22e4b4d8592 0x2d3e24a83b312a2 0xcc6194833110c1) (w 0x1ab25a8c0f704b1 0x5fc38a4b538252 0x2d5e1a284f096ab 0x2d66139818505ad)) (q (w 0x2c5a513c0fb144d 0x2bdc0044b5b8b36 0x99c015824b159a 0x9042cd824704ca) (w 0x2b4426a8746959b 0x2a161cd8a8496bb 0x162425085311315 0x2d7e10682ea9317))) (q (q (w 0x111a581c2351605 0xc3c52d4b619486 0x296e36b87a90f66 0x1ea45b1c18d0e21) (w 0x11c43134b658f0a 0xf8e13e83e296cf 0x2da623a84710c55 0x26725b5c34909e5)) (q (w 0x11d45b3499d884a 0x6fc07e826a96cf 0x2dbe0e381b696db 0x161a5b8c01b036d) (w 0x4ec0044b7389ea 0x1ec4577890a96eb 0x213e42782d49217 0xc4a536c90514d9)))) (q (q (q (w 0x85610a84cf1516 0xd24041806b00c9 0x62c38840658282 0x2dde23c86f49517) (w 0x18525bcc4ab0f59 0x1a8c17c4a299452 0x1084212846b08ea 0xb5c520842b0c26)) (q (w 0x2dee5bc852885f3 0x2dec5bec5590f59 0x2e06099859e96ff 0x1eba4b6c4d512d9) (w 0x27d440883810936 0x21ec102857b0822 0x195c0c6883b05b2 0x184c5ac86d70c1a))) (q (q (w 0x1e1415782950c0a 0x264c3d6449b8eb6 0x166c3c2883b10f6 0x5d25c2c7a91707) (w 0x29cc0798259002e 0x173c0a786050532 0x10ac212861316d2 0x1ecc43d886705ae)) (q (w 0x1d6c39587ab0f2e 0x2e1e3c2818d055e 0x75c5bd85310a82 0x13de2ee84f696f7) (w 0x161c2c481ef08ea 0x1a5c24d82d90a62 0x181413782710c26 0x1ec410e82951076)))))) (q (q (q (q (q (w 0x1cac3d5818d16f6 0x75c3c282af0eb6 0x1ea22eec7110f52 0x15445bf8531170e) (w 0x2dee2ee81d70e22 0x2dec3d8821d1709 0x75c388875b0bba 0x81441945dd8ee2)) (q (w 0x1a84194861d0a26 0xc0c05f85870ce2 0x13ec29486950a62 0xabc44f84ab09ea) (w 0x1e1443d87af0f5a 0x12ac2a080228d2b 0x1a565be86950f5a 0x6c0d78a730cc1))) (q (q (w 0x20c458f82971216 0x1e5c0a786050d46 0x87415785810e56 0xd6450e490b8f62) (w 0x161c0f783c90646 0x20cc2b6856b115a 0x242c30986870d2e 0x1e5c3d9887b15de)) (q (w 0x1e1415785810f56 0x147a485c75b0f62 0x129c31a83a18742 0x6c07784c914e6) (w 0x95458f8297036a 0x184c0a786050d46 0x24a416b847108d6 0x135410e82af031a)))) (q (q (q (w 0x1ec439587970f52 0x2d5a5bdc7ad0f5e 0x27d43d38b5789f6 0x1354494857d08d6) (w 0x1ea4157818d0f5e 0x2dec13782730dae 0x1d6c3c287ad1216 0x154c48549298e22)) (q (w 0x1a54485c9290f5a 0x17763b885dd0e22 0x1eb234ac18d0f51 0x2174222492993ee) (w 0x14bc29483950a62 0x1ea409b846b0956 0x166c38887a70f5a 0x240ef84f290bb))) (q (q (w 0x2ae41dc845388a6 0x1ebc255820f0a5e 0x24a42cd885d0f5a 0x226a42ec5dd0ee2) (w 0x1eb43d784ab134e 0x217415489290b36 0x2284504485d8bba 0x1cc5354a098d32)) (q (w 0x802535c1730532 0x68c4a04b7b80e6 0x6ca5bec07d0d6e 0x16c45354b7f96ce) (w 0xdec4bf4b858bb2 0x18342d78649105a 0x1eba5c3c137052e 0x2a40694b89841e))))) (q (q (q (q (w 0x5c418e853706aa 0x12842c4858b02b6 0x1a842e685af0946 0xa5c5c2860d0cb6) (w 0x132c37a812908f2 0x34e3d587970216 0x25e441b8b7d0de9 0xa5459e825a86ab)) (q (w 0x17442e986070b5a 0x34c36b8b4106aa 0x2e243d4875b043a 0x2cfa069c7b10ee2) (w 0x68c13786b700fa 0x87417582e70996 0x2e243b8875b0f62 0x34c15482b30dea))) (q (q (w 0x17c40ec40d38ee2 0x34c38843558c56 0x75c0da85a081a7 0x34a29bc1ff0402) (w 0x1b5a069c5dd10ba 0x6040c386f50996 0x17c642b81768b43 0x1c4406985a10f51)) (q (w 0xa342bd40d38bba 0x217623787a68bbb 0x11c41928a730c55 0x129404980f308ea) (w 0x1f41c588410946 0x1e5c0cf87a90d6e 0x16ec3ad872b0f56 0xb6430d86570c32)))) (q (q (q (w 0x4a437a8785055e 0x8ec1978976967f 0x14144f18671138a 0x1eb43d7889f0956) (w 0x75c59f89290b36 0xa5c09486f5052a 0x81416c86130c0a 0xcbe10c8785055e)) (q (w 0x1b5c5a0827304ad 0xb64309814f065e 0x1e1415782190eb6 0x34c3c28695040a) (w 0x75c485432f8ee2 0x184c3028295065e 0x864102869505b2 0x1dc43c282af01a6))) (q (q (w 0x114c4c2432f8e22 0x1eb42558ab90462 0x2e1c3d389290b36 0x1e1415780d30432) (w 0x154443d44538ee2 0x114e22987a89253 0x1e124e2c3290a25 0x1c4419784530d2a)) (q (w 0x1ea45c1849a865f 0x90411d890b03ae 0x1dc40698219065e 0x3cc2cf432f8e22) (w 0x126e0eb81fc88a7 0x2a400a831d0c41 0x16241ab804307a2 0x5cc0b884a10946))))))) (q (q (q (q (q (w 0x195c34b815d02b6 0x183430285cd0b5e 0xacc0948479052e 0x9bc16382e6802b) (w 0x2e2429b807312c6 0x1bd42658b410eb6 0x1eac39585a1002a 0x2df44b140a98f2e)) (q (w 0xaa45c482e704de 0x132c5a0875b0152 0x1cac2d080150dea 0x86438887970f56) (w 0x1ea4197877101a6 0x8f411d889a8153 0x173c3028a6a81a7 0x2a427c87b482b7))) (q (q (w 0x165c19989a2865f 0x151456b435789f2 0x239629888e48a6f 0x144a485c2cd0a6d) (w 0x1eba19ac33b066a 0xb342a28593065e 0x1eba197c0a90f6a 0x27fc35b4a6b8422)) (q (w 0xb6430985cf14d6 0x1e141028129055a 0x1dc4388832f0dea 0x2cfe199887e94d7) (w 0x14420e2c0270389 0x13e44888b7d86ca 0x14fc2a8857b13ea 0x184a5c1c26f10f6)))) (q (q (q (w 0x1ed45c182d702b6 0x1bd409482ad0152 0x14aa0adc7850ee2 0x56c3d74b838896) (w 0x56e5358711065e 0xcbe05482cd0f69 0x128410d84230745 0x16b4328844504ae)) (q (w 0x174c2e7834f1142 0x1fec4ab86230ba2 0x268c3d38317026e 0x15142ca84650912) (w 0xcbc28a87710f56 0x2d0405487b50f52 0x1d6c3c286d704e6 0x2d6210dc15b0e22))) (q (q (w 0x4a435685cf0c26 0x1b5c10d86f5055a 0x1e143ad877102b6 0x1cc24d415b8e22) (w 0xcbe01e80a28437 0x14f21d1ca3b0f5d 0x17942d243c7878e 0xe8e1d187b48847)) (q (w 0x15f21abc2cd06ad 0x2a41d1449b93ea 0x14f659e82948747 0x1dc410e815b0f61) (w 0xd3c310415b8eb6 0x3cc02585e58786 0x111425084a301de 0x195c3fd882d13a2))))) (q (q (q (q (w 0xa5c30685af0c92 0x1e9c18b87a9026e 0x1eac3cb84891346 0x29ae23287110e56) (w 0x196a46fc12911bd 0x10c2cf4945928a 0x25e40b980ef01e6 0x5740f685a50252)) (q (w 0xa5c30685cd0b5e 0x1e5c16c82d704e2 0x1e143ad872b0f56 0x1bd446f812908ca) (w 0x10e388875b14d6 0x3bc07980490bc9 0x274422284a10946 0x195c0b881730536))) (q (q (w 0x186c2e786050c86 0x27420aec1370c26 0x124025829b10aa 0x5cc07780f30b3e) (w 0x10a2024c13702e2 0x194422284a10732 0x1242e885cf1142 0x6cc312888f0f62)) (q (w 0x9d413884370b4a 0x1eac3cb826f10f6 0xc5c085875b0e56 0xcba025c785026e) (w 0x1adc3d7819f0722 0x12403985a50412 0x1cac3d5879702e6 0xd52024c205026e)))) (q (q (q (w 0x128c02783c3069e 0xa6c4e884450942 0x173c30388a10ca2 0x12c16d80490ba2) (w 0xc5c3d4813702ba 0x1bd424489a30f4e 0x1e5c02182ab055a 0x1e143ad872b0f56)) (q (w 0x1d2a021c4650e22 0x94c25082ab0786 0x2d6416d834f088a 0x188c45085ad0ca2) (w 0x17442e985cf02ba 0x1ea409b87fb12ae 0x12244d187a7062e 0x119439587ab0f2e))) (q (w 0x19045a9404984e6 0x12437a82ad0252 0xe8c02186d71682 0x1ed43ad877102b6) (w 0x1a5438887850152 0x21c7850e22 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(10,20771215915279992755492794126762762269),(16,174),(17,1121530463943147702),(23,16309346334),(25,1108019665060905147),(26,14564114486),(28,1188999232510689289),(33,7896071256942939856982),(34,309514329630174497402702397472),(45,96768768655499),(49,129757540204718),(50,986384536198848651),(51,103366643802266),(59,1715924790516842528),(61,37783211944479808718872593),(75,114852565094406981989965883),(77,9076843046386672410790),(84,7896044233145682206806),(88,846853145309220565352855535686),(91,916177787583101432530488442964),(93,8117414157133615882380),(95,1085497817962438868),(103,139104932995102),(104,16616891588724640494861850376637980693),(105,132504104624303),(150,136349643120727),(164,102265051635847),(166,119859250954395),(167,3383607),(183,299598114081900267279946555406),(215,2900067),(217,1819509227992186914),(219,161630893957126),(224,26296202859679909463449614),(225,69521167552049472674644102),(226,126456052375695),(229,1139544312226996437),(236,163830185680906),(241,1121531562716274872),(249,222104033484806),(252,133606166700245),(261,3689569515315591921680),(266,9076838540038198575247),(269,792729752825061391),(272,792729752825897095),(273,34458075451054093767082002),(274,1378164162030886930),(284,1094477525801844870),(296,133603280773290),(308,1139516821147566234),(323,1121530462130938039),(361,29319845722928921511723030),(366,8523265060698026549423),(375,29319845722916825340444701),(380,11419330894642318083404831811721506229119512674336),(381,14794739153262386675778),(391,136353804386393),(397,1121529914053157080),(405,74357129256082150528745622),(408,1094495120404390089),(409,132506990485680),(410,132504641470601),(417,119311374540951),(419,684613670324084766),(427,139104395591837),(432,15168282794),(433,1139544311555875029),(438,96218408665227),(454,72846377854976078946623630),(463,3579078226248215027729),(464,7505328435577908255056601729613842),(465,8117531265019256627286),(466,76473634983214577146896594),(483,1675407239156768851),(486,212523165492200682788326650029407069528578917757329434),(495,139104597278899),(497,11806461196059701379097),(500,6973589919925296857224),(505,8929021365024385925136),(506,1121531563454644411),(509,124259445063818),(512,138554573078698),(519,68725718106141),(522,122408203798455938494070850),(526,1040427732398391434),(529,1328616868608802850),(533,37783211921949166198521888),(545,1108020210857074854),(551,1094504467327066330),(553,963137299869344482792256454666),(575,2028478672963555933725056765018140),(589,9187586561772730384537),(590,8523395679932774531207),(596,9076798001594171072659),(599,26296350451642499535708185),(603,26599578080260235488075790),(606,100059182276633),(613,12953297049),(617,197919140020264),(622,85221816000646),(635,4021840609815814275106),(641,13873000950870357991512),(645,106115221422237),(657,76473524271214491130757308),(658,135804921208999),(666,13872496542212319518776),(667,139104530342076),(668,12550750362),(669,307044495029306091031447011394),(670,94907170881825260075106343),(676,9335174027361318961352),(696,309521584070535900715809177632),(697,1085484072456257681),(698,792729753094414482),(719,14351864145614343323654),(720,7896075711607856177183),(721,14499438098204019736582),(722,1747451633954258978),(723,14942159955973048975366),(724,15089733908562725388294),(725,1842027226129039394),(726,3449143),(727,3514655),(728,3547451),(729,1860050425496748082),(731,3285257),(733,3481873),(734,9076892583234062663827),(738,3514649),(739,3547417),(741,3416349),(743,3383583),(747,9187586568370538348697),(748,3547423),(749,1769969632091111458),(750,1121531563521802433),(751,132506319544525),(752,37783212025555599678210098),(753,247613398103517356856353030178),(757,10884029409635961733186),(758,3689546996767699255306),(760,1418650926796947470),(761,134702725218458),(762,3186995),(763,1094507216106086601),(764,16510574807),(765,2892087),(767,1292586425543950368),(769,3547447),(770,3383611),(771,3416379),(775,1878131345130750012),(776,436897544447148049),(782,3547457),(783,76473634974199130816659657),(784,2028448957264014187361744988487686),(785,29319845686869884500394006),(787,14942313105852063088706),(788,3579060201952221806617),(789,15052993570294320398402),(790,3383631),(791,3481935),(792,3187027),(795,3383639),(797,284755528881373903497283764246),(798,3514711),(801,3383643),(802,2842911),(804,3514715),(806,9076843046387410460847),(807,11585118278274758623261),(811,3514721),(812,11806208973589243494429),(814,1085489020191482032),(817,139104395927753),(818,1085473625417711761),(820,1139545961964257467),(821,139104933011682),(822,846779545692643467),(823,73148203431966121018425546),(824,133606233923782),(825,11326598117525976858630),(826,1089954680358510679),(827,1445753894462185570),(828,3416435),(829,3449203),(830,3039575),(832,1094501717608415436),(834,86441553801710807428620317),(836,74357904041853441945976966),(837,3088737),(838,6494024117452704669832),(841,1108019114164330709),(844,3416445),(845,15828256725347812728861),(849,3383667),(854,10551785325185745502233),(870,1094478076094898330),(885,52177188911508635928551162068634927163),(907,139104597450813),(913,626472924476854018960980017339),(925,129754184671371),(926,15503081502),(930,11806479192865622130720),(931,75264709154592749119799472),(932,12886081569),(934,8191340768109532520602),(936,73148535482366097423524041),(937,103366643761299),(1015,14832836817),(1016,2629919),(1017,1445673074652561430),(1018,136354878128217),(1019,1292568831210160160),(1020,136355549216857),(1021,10551947470165694996502),(1022,29319698112935438443741216),(1023,1292568830941724704),(1024,3449209),(1025,596758433233301074223644999712),(1026,1085473625417687185),(1027,10551947455322220896270),(1028,119311441690777),(1029,26599578134303431016497166),(1030,4888511378155776765862036155654170),(1031,36574286124865180886564896),(1032,12986944725439260139551),(1033,2892063),(1034,1589788262728384526),(1035,3088695),(1036,309517654212968340240143351840),(1037,103366643826863),(1038,702614870398582801),(1039,102816082608270),(1040,9076626847213594812551),(1041,1080983767806124125),(1042,1080949676838461499),(1043,11476090910),(1044,1107986675684237335),(1045,64383048328715367900954771),(1046,10551947470165694996494),(1047,16443203759),(1048,11437526296992653131814),(1049,11806479192865622130736),(1050,136905641001160),(1051,10551974489564368805902),(1052,2629947),(1053,309514328670813196232205615135),(1054,139104396050640),(1055,139104396001482),(1056,19647258394216945615552526),(1057,36574286156395326617550880),(1058,309521584070576447957808676896),(1059,15503966423),(1060,100059182276625),(1061,2892097),(1062,1445708812874547232),(1063,1715907196183052336),(1064,120407060603014),(1065,29319845736440270149648410),(1066,2842939),(1067,2580767),(1068,707150362641645626),(1069,102814874558598),(1070,8043744255183340355613),(1071,1040432131049119914),(1072,1094495120471548102),(1073,29319845722916825407553568),(1074,36574286156372784414244886),(1075,36574286084320138514333728),(1076,2629943),(1077,968375087236792473),(1078,1414228693312036890),(1079,2810167),(1080,3449175),(1081,2810143),(1082,26599578080260235488083990),(1083,3088727),(1084,1292563883072307222),(1085,9150548936445525671993),(1086,9076838516396282732694),(1087,139103053766856),(1088,1117010367546597430),(1089,139104395853929),(1090,75263602133733207933354120),(1091,1116998272918749241),(1092,963876435813646394),(1093,14315123807345938333762),(1094,16309272759),(1095,1139547611231617208),(1096,1121531563454693560),(1097,846779546229497995),(1098,74357129247075501364920467),(1099,102816149790886),(1100,129755929600175),(1101,1085473625686343855),(1102,2580791),(1103,133606502359210),(1105,2842967),(1106,1108019114499784882),(1107,138555177115772),(1108,2744607),(1109,136904835776598),(1110,14020088512500852293692),(1111,8296213655892576140887563882840074),(1112,9335052420824927109274),(1113,11806479192865622065184),(1114,1044962120432017583),(1115,1040432130981970062),(1116,1134992872366907451),(1117,1035930179346112573),(1118,1121531563320475849),(1119,19647110820264355939139598),(1120,16712015902),(1121,981870487116439579),(1122,136905506881720),(1123,1117025214578606256),(1124,126456320720923),(1125,106115422937258),(1126,132505715417264),(1127,9335142504912639361225),(1128,138553096110173),(1129,36574286124867380446691360),(1130,2332704912893443004169322554933270),(1131,16577650802),(1132,16576823382),(1133,12550873242),(1134,37783396497499936803749944),(1136,19647258443769736931311642),(1137,1094477526070542490),(1138,1693488165703065656),(1139,13872496542762679066649),(1140,1135043453391888414),(1141,1697920838911410258),(1142,119306676412550),(1143,16576872534),(1144,4464580488031405129753),(1145,1441255788969918496),(1146,1116976274834137143),(1147,19647258443765338347929626),(1148,9076892561791237152903),(1149,3121467),(1150,1139543212379734217),(1151,124256223715467),(1152,15167873163),(1153,1085497266260017296),(1154,15167774859),(1155,139104396001450),(1156,96216797241383),(1157,139104530342045),(1158,102816149790862),(1159,18136064262251954405949466),(1160,139104597450972),(1161,864757652734271518),(1162,13651108582383788974135),(1163,16712130787),(1164,16577749175),(1165,139104932921527),(1166,8191345281055680061587),(1167,16980476124),(1168,11585073225236054728730),(1169,1103514963975757970),(1170,1085497268072218825),(1171,121510733349021),(1172,74660135442699059968262201),(1173,2028463815567242959403672777801746),(1174,1693481561116835896),(1175,1139544860908855483),(1176,9150449786876590481433),(1177,7084252354570109820987),(1178,121510599164104),(1179,9150670557827942711496),(1180,136905708339416),(1181,13872496542762007986201),(1182,4612203985716957085783),(1183,75264709168105197135397064),(1184,12953452704),(1185,139104395927756),(1186,1589803657770450970),(1187,846779546095444138),(1188,8966117539351138853014),(1189,123617277192009961460531234),(1190,9076798001593970139286),(1191,1292586425544015904),(1192,999919527894032538),(1193,10551929440923711389721),(1194,1107986675685048467),(1196,309504657042854804172140847118),(1197,1085473625686147217),(1198,9335137974920840192145),(1199,1292566082363932698),(1200,37782916774058281436413978),(1201,16926990841650492131688462),(1202,37782916796576830268604448),(1203,1121528813870252208),(1204,29319698144468883111936022),(1205,37782916796570231252451357),(1206,1121530463808970936),(1207,7626978365443625745080110658355225),(1208,16443203754),(1209,1292586425275514912),(1210,29319698112917294823981070),(1211,7969822190145430036616),(1212,10551803340134145040406),(1213,135252212498582),(1214,7933050323380293140618),(1215,12765709902292852490266),(1216,35063091961364546388115530),(1217,139103389311181),(1218,135256239522002),(1219,1121531563454775479),(1220,139104664256712),(1221,63145469824532484641910563800802099232),(1222,1121502421899804825),(1223,102815746965565),(1224,16926990841650492131721238),(1225,16711999710),(1226,29319698112917294823981078),(1227,26599578080272879938953242),(1228,61057026490673648194666635),(1229,1094495118525128843),(1230,1585333595798052896),(1231,14967029851),(1232,132506990485703),(1233,139103053611165),(1234,4990044759108075033841701747089430),(1235,1108019114164035762),(1236,1585381974309830688),(1237,114912589840528),(1238,106114684551321),(1239,74357424408491479600349384),(1240,37782510927659966457446429),(1241,9076798002144061571207),(1242,136903762043084),(1243,995415378108162204),(1244,29319845686869884500393998),(1245,16309346514),(1246,10551929453568162258970),(1247,93696068076206599713513494),(1248,74357461319975881103687815),(1249,10551929453568162258958),(1250,1085495067035623600),(1251,9076843046387410714824),(1252,1121530463808970968),(1253,119311374590104),(1254,1585320401322639377),(1255,1711502556964552764),(1257,136905372786904),(1258,1085497266327126161),(1259,121510599155912),(1260,616568496988527867829474181320),(1261,136355549880537),(1262,4908892835657731691631724427624587),(1263,139104932823227),(1264,11437373169657520209951),(1265,9076843046387410739414),(1266,73752592536779443454320793),(1267,133605831172311),(1268,129757540466892),(1269,1697892797673570336),(1270,9076883578784056942790),(1271,13873572905823675023432),(1272,106114683740217),(1273,74357461288468278045524118),(1274,136903761952921),(1275,16309346526),(1276,4990071992580751785762063203352722),(1277,1418702609883824188),(1278,1121528814205984976),(1279,1288047087694594065),(1280,1107986675685277831),(1281,98416425255046),(1282,1441249191900184608),(1283,106115489857689),(1284,8458373944670886119360754182750234),(1285,1108019665059864627),(1286,74357424408490929508499590),(1287,86441553801713007995387935),(1288,1085494518957662409),(1289,299616249518986732073845473305),(1290,1292583676697788442),(1291,284744042757759830836367278102),(1292,1139543212044271820),(1293,15503966391),(1294,32946918311657541894422572),(1295,1085495067505336465),(1296,3874266655027114606626),(1297,1121523862913605782),(1298,710650428004830577800832614425),(1299,118207768879242),(1300,1445724207648178236),(1301,9076798001593969664135),(1302,12987052816778589241376),(1303,29319845722916825407553565),(1304,609136020754375711680917299334),(1305,129757540491469),(1306,16980475997),(1307,16980516957),(1308,139104395952333),(1309,16980517084),(1310,968374537145409671),(1311,12618090910408166268950),(1312,309521584070535900715876286496),(1313,1562782060006162458),(1314,1139547611432943800),(1315,139104932823228),(1316,16926990841650492131713038),(1317,139104530301116),(1318,8892375600151817486536),(1319,134703127953568),(1320,16711925943),(1321,37783211944479808718897181),(1322,37783211994024354570240032),(1323,12765561280206010277917),(1324,116009685147786),(1325,614082942625095550971297529888),(1326,846779546028163211),(1327,819708462857895969),(1328,4612122915974116933661),(1329,9150404751430072582169),(1330,102816284008602),(1331,309514329630138468605683433504),(1332,14020088505352482938909),(1334,124256626532491),(1335,96768768483467),(1336,102816082509963),(1337,123615100291544634567647238),(1338,1134992876326101023),(1339,11806208974138462429213),(1340,1040432681274695830),(1341,11806208973588706598929),(1342,240186967199489069562191880209),(1343,9335047917225567240220),(1344,1040449725651321031),(1345,9335151499467107565724),(1346,111829918476942290041921591),(1347,11437499272096421175334),(1348,9076847545038497456278),(1349,963823652342865937),(1350,9298140864396686942298),(1351,131953878859803),(1352,9076838540038198575238),(1353,12617969311018801094687),(1354,1107986125392363655),(1355,963823652342865945),(1356,12987070831177165439005),(1357,1108019114567065766),(1358,12550873258),(1359,1135026963334570077),(1360,9150566928848098377817),(1361,837755298839748666),(1362,139104396050608),(1363,16309272791),(1364,999919527893614685),(1365,1585320401054203921),(1366,37782510941183411468107802),(1367,133603280773295),(1368,12550873263),(1369,1017933375103950986),(1370,124258371461295),(1371,106115422871712),(1372,8523413698176957669511),(1373,96217066512527),(1374,981853444753825822),(1375,96768768532615),(1376,806241102067851402),(1377,67404403669590202182320266),(1378,1139540462124204220),(1379,1134986279256858705),(1380,999920078253432971),(1381,117112015749264),(1382,134705141211319),(1383,65289410570967669760229521),(1384,1121528814205984944),(1385,133606166700233),(1386,702640713217220636),(1387,139104597450940),(1388,106115490046128),(1389,609136020754362200885390655622),(1390,1585315452715008030),(1391,74962293209700666021634215),(1392,16980484126),(1393,6973698022810101866631),(1394,792729752087707787),(1395,9150693078025170075814),(1396,1040432130981740683),(1397,114852565094406981989916701),(1398,103372086783084842814472214),(1399,9298249001915302977622),(1400,1085488469361262656),(1401,103366643810479),(1402,8117553797862142460051),(1403,846779546229465235),(1404,1085495068780265643),(1405,1135040163111444597),(1406,9150404784419448447030),(1407,66800641758581733673107611),(1408,1099011914909573335),(1409,1099011913835569335),(1410,1085463728873414798),(1411,102816619511962),(1412,788223404419457159),(1413,1094478076094898346),(1414,842270998262898835),(1415,102815746203699),(1416,1107986675684991111),(1417,824254950485901447),(1418,846779546565165203),(1419,9076838516946374115503),(1420,999919524135018579),(1421,8080516174183870578843),(1422,16309248215),(1423,11437499272096421175318),(1424,1004423126850265222),(1425,11843372711803125203004),(1426,309521584070553915114385702944),(1427,2028448957264014187374391117234185),(1428,16617317561422626556932412917332377634),(1429,1107986675685179539),(1430,981870484633411611),(1431,139104932995260),(1432,139104932995265),(1433,3039519),(1434,1292596872448065586),(1435,1139547611231748280),(1436,1085484072456224913),(1437,1139516821147631786),(1438,96768767647783),(1439,9335137998564434337968),(1440,963870386016215063),(1441,85768014356507),(1442,6862891406993494630427),(1443,963872585039691799),(1444,79167052046361),(1445,12987052816778924785689),(1446,139101174431904),(1447,9076892579385503334550),(1448,11437373169657520111647),(1449,10551803352778528759833),(1450,52780920479773),(1451,132505849667754),(1452,11806208974138932191257),(1453,8523400165938068603055),(1454,9187586566722344648880),(1455,869298093920878737),(1456,27808651491857247890653210),(1457,963823652343128097),(1458,117660629778465),(1459,122408351372412926619615298),(1460,123315045737123898500644930),(1461,124259512172683),(1462,9076838516946373910663),(1463,161631497936902),(1464,161630893957143),(1465,1711498158918238268),(1466,842259452384067718),(1467,7895909093815544946774),(1468,133605898240086),(1469,96768768655375),(1470,1085497267401105584),(1471,2535548817784198423396313706332194),(1472,963137300016918435382201303046),(1473,74357941011904984335999154),(1474,1072109273213833035960054702106),(1476,963876435009069142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2453231,get4 s2453231 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2453231 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1652024c5311221 0x1814490404b8a7e 0x26a4288404f8c26 0x2d4c53f87a682b7) (w 0x128432d85d90ff6 0x1d6c36b8b41061e 0xb9a0aec7a908ca 0x16840ae82c90516)) (q (w 0x1ed402183a31712 0x1c443d487710152 0x57459887ae82bb 0x10e02180a90f6a) (w 0x204427a838113f9 0x15f429884110b0e 0x1eb43d788ab12da 0x14c420889c88153))) (q (q (w 0x13d41c085871022 0x1ebc4558ad10a26 0x1d1c568415d8f5a 0x23bc3d687af1156) (w 0x10c3a141ed8aca 0x23341b583028087 0x176441642538a22 0xd3e0988b80865f)) (q (w 0x127a1aac0ef08a5 0xa341744399884a 0xf0e23585888747 0x147a214c4ab0cd5) (w 0x1a0c0d7851b078e 0x14a447284c8878f 0xf1a229c5590956 0x13e428843c78cc2)))) (q (q (q (w 0x17365a087108b43 0x2822129c3db04a5 0x114a2f2c46b026e 0x114e02187ad0376) (w 0x6ec2558215116d 0x86441d81d70f5a 0x185c400855d08a6 0x1ea4157818d05ae)) (q (w 0x1c443d980430ee2 0x6ba10ac7b50e86 0xbe42128b670cbe 0x1c440c6842b1482) (w 0x1e5c10a87b115de 0x1ed415787a90f56 0x2a4210ac7b30ee2 0x6ec53c80fd0956))) (q (q (w 0x9bc021855d0f5a 0x1d0c3d9827d0dae 0x8145c242f9842a 0x4dc4568b250d42) (w 0x114e0c682af08d6 0x18960218a1b0f59 0x129c27884f50bc1 0x280c1a48a9103be)) (q (w 0x29e45ad80fd0432 0x166c3d387ad0376 0x1ea4021862508a6 0x1ecc3d88771055e) (w 0xbe457787110e86 0x854137827d0dae 0x179210ac7b50f66 0x261a17cc13710da))))) (q (q (q (q (w 0xe3c2b944538aae 0x1a6432b80a8871f 0xb6414186150c36 0x1ed415787a9040a) (w 0x10c10a85570ee2 0x1a6432b815c8153 0xabc3d486150c36 0xb5c13781ec82bb)) (q (w 0x1ed415780a902ba 0x2a638882150ee2 0x29e4132805b1581 0xa0c021415d8376) (w 0x2d8c054878483db 0x1642054c7a90f0a 0x296c2988205167e 0x125c4018381101e))) (q (q (w 0x167427c8281061e 0x9bc3d980430f52 0x1fec4148296842b 0xb6430985cf0c0a) (w 0xaa45254573826e 0x1cec561459189f2 0x2e0c3d345e595be 0x16442b9822b0a8a)) (q (w 0x28ec021859d0ee2 0x186c32b89cc8ae7 0x241a2c8c7a905b2 0x2d6c13284ad03ea) (w 0x164415485930482 0x1adc51d84650ae6 0x13e42f282050422 0x1c4410a80430b3a)))) (q (q (q (w 0x8542b087ac842b 0x90c2c942158086 0x8543d74573848e 0x1bd210ac0a90f0a) (w 0x11944d1841105de 0x152c51d84db0af6 0x155c3b882051236 0x177c2a445918086)) (q (w 0x11b444787a7095a 0x3944ca86230822 0x1bd4114812904ce 0x2b140dc82cd0012) (w 0x1cec19983811586 0x13e42c8815d0b42 0x10c2ab87710b3a 0x85438887af03da))) (q (q (w 0x2a605487850f52 0x1d0a0f6c0f90011 0xcdc4d140a98152 0x12e4478b370096) (w 0x48210ac4651221 0xe444924591807a 0x135c1c885128bcb 0x189606e81648c47)) (q (w 0x1e143d48b630151 0x8f412182648153 0x1a0e3a3850c8c83 0x142c021827f0151) (w 0x14cc38246958152 0x9d416b472b8e02 0x19ce33982248e8f 0x1d2e3f6846b0f81)))))) (q (q (q (q (q (w 0x15b2414c07d1385 0x160e34382d70b06 0x129228ec39b0a39 0x76c33648a1958e) (w 0x20862cd88208cdb 0x4e2455c1b5103d 0x5ca000c0010b92 0x166c4c541398fe2)) (q (w 0x173c32885d10d32 0xbc417a83f08b93 0x246e0ee802091bf 0x1cc0da82010041) (w 0x2cc3394957840a 0xef423040b3835a 0xef62ba8020835b 0xb6a339c1fb0041))) (q (q (w 0x21e44de49878412 0xbc38c498b81ee 0x27460ee85389353 0x2c2252dc3770949) (w 0x11e43734a6b83ba 0x105c1c3896894ff 0x8444b34307860e 0x270a561c78f1583)) (q (w 0x10643624b0980e6 0x28b24e6c9cd0942 0x28b2592c70315aa 0x2c9423c87ed158e) (w 0xcec01f49cd939a 0x2cde1c586c0964b 0x15e41ed83370875 0x298c3674b538af6)))) (q (q (q (w 0x24c43694a6391ea 0x3b436548f591ea 0x2802498c3e71682 0xa3c2bd4a018b36) (w 0x253a5b1c59b0a96 0x1b02342c68508da 0x2b342c9494f89f2 0xa041334acd8586)) (q (w 0x21cc4e14b818b36 0x2e161c085a09707 0x2e1e36282750d5d 0x1ae25c4c34909e1) (w 0x1c825c5c6c708d6 0x1640a54abd957a 0x11dc239862a971b 0x2e3e1138b8088ef))) (q (q (w 0x15a25c8c4891475 0x1e3a5c9c4b50962 0x8ac25648839106 0x2e5e26a857c972b) (w 0x2e663d380f70eb9 0x52e00180050295 0x2da25cdc1450011 0x4dc3aa494b9296)) (q (w 0x2e7e0368162973b 0x2e8624180df02c5 0xe625d1ca7316d1 0xa3c4484399870e) (w 0x275627d89d49123 0x2e9613a84190add 0x2e9e10e839b0a3d 0x1ccc3e9879f0bc5))))) (q (q (q (q (w 0x166c11d85288bc7 0x175e2cd85d69753 0x5ca5d5c1810de1 0x62c3534bad8252) (w 0x92c2944baf8302 0x10e25d8c59b047a 0x29d43904bb387a6 0x2ede15d8a06976b)) (q (w 0x1aa2332c1a50cc9 0x25e240ecbaf103a 0x183c2884baf8302 0x2ee60d082ea8c1f) (w 0x20725ddc2bb05cd 0x5f437c4bbd8996 0x2efe32b84a282fb 0x1e3a342c1810d09))) (q (q (w 0x1b4a5e0c6df0336 0x1b2a5e1c18d030e 0x1b220cdc18d0336 0x1b9a5e2c1870302) (w 0x6465e286cb0322 0x2f163e081370efd 0x1a925e3c4270efd 0x128c1c586c5084e)) (q (w 0x9fc1744bc98942 0x1b9421387ec9797 0x2f1e5e386d0979b 0x2f3e18784951541) (w 0x234424a8b770f69 0x2f4623c870296ef 0x1294250846b158d 0x2f5620d8aaa97a7)))) (q (q (q (w 0x2f5e3f384790dfd 0x2f665e4846b1799 0x2f4a5e8cbd10fd9 0x1fe42504bd997b2) (w 0x62c0cc86ca97b7 0x1aa40c386a48333 0x106c36e41998332 0x1ecc577858897bb)) (q (w 0x68c4ad4bdf8f6a 0x18e27c806297c3 0x2f8e51f88730ff5 0x2aaa34ac1a30d29) (w 0x2f245ec8b8b1542 0x1e0409b87c29543 0x2f661b2848e9717 0x40c5f2c1050011))) (q (q (w 0x2fa61c586c297cf 0x1bbc5f5c12b0ee5 0x255607c895497db 0x11e45f7c2b31089) (w 0x25e43fd86f697e3 0x14cc20c807a97e7 0x1f7437e86bf0f5a 0x11e456a407b8fc2)) (q (w 0x106c3d74bf5958e 0x93c4984bf78dbe 0x1a5634a80a89263 0x2b8a511c2831445) (w 0x30c57b4ae3804e 0x2d3e2ad8b4e95ef 0x13da50ec4b31439 0x157c4f944f78966))))))) (q (q (q (q (q (q (w 0x560c0801493e7 0x149a57fcaff0549 0x23e2293c4ab0ab2 0x158432648f98aba) (w 0xfd62a883f48c9b 0x26c20aec56102b9 0xbfc56549b1832e 0x28ac01489f89597)) (q (w 0x27e613f8b4c8053 0xa82515c0eb12f1 0x5ec37f425d84ba 0x237c3cb4b4d8e36) (w 0x2fee119800897f3 0x1dc63b884190ee9 0x1bfa5feca1b0fb5 0x2ffe36f871b1456))) (q (q (w 0x2ff4010827f1135 0x1ee03d87c69803 0x1f343f68bd112c9 0x161c23c872a92cb) (w 0x12dc36e4c038b16 0x195c252837706e6 0x1c643d68c030d3e 0x1f8427a81790f8e)) (q (w 0x5e446384f512ca 0x300418782e10552 0x300450d82c717fa 0xaa403d8964980b) (w 0x1ee50d88c709ea 0x16c1318ae303d9 0xcd401f49658402 0x484130859c807f)))) (q (q (q (w 0x10444b281b9007e 0x684069824900f6 0xb840108c05034a 0x2ff40bc8c0105be) (w 0x1ee03e86be807f 0x1c52130c2dd1795 0x5f640e86bb02fa 0x9864a082610fb5)) (q (w 0x8216fc27f0a15 0x2502130c03f04c2 0xcd601082e1841e 0x1c6201fc03f04c2) (w 0x1de436e86fd1456 0x2ffc3bd42618f5a 0x10643da450b8f5e 0x223401f49658f9e))) (q (q (w 0x195c0ba8adc807f 0x2b76348868f0bb2 0x1be2571cb4d0dbd 0x158c2ce4bcb82f6) (w 0x1eea01fc03f17fb 0xecc22c4bff88d6 0x301609482969803 0x11bc5754c078566)) (q (w 0x302614282ec95d7 0xb9a605c2c915b1 0x10643e44c0d841a 0x1dfa607c7e50f5e) (w 0x25e437e4c118ee2 0x83c6054c138e32 0x286c01f87db0042 0x30560fa8400807f))))) (q (q (q (q (w 0x1c3244ac1031129 0x27725e1cbc30336 0x40c0e149dd8692 0x63438d41c38466) (w 0x11ac03b83c2982f 0x3066236863a80ef 0xb4a5fdcbfb0545 0x118c22f839508ca)) (q (w 0x2eae5d5870c85a7 0x106405485630811 0x3040044c1b8822 0x2dae0ef8b6a983b) (w 0x58260fc3a90a55 0x8cc1534c21833e 0x158c5064c2383ba 0x65c0c686e6984b))) (q (q (w 0x122422e4bab9756 0x1e340c68718984f 0x47c476811a9853 0x30ae5ba8baa91db) (w 0x16f2616c4890e05 0x1c7a11bc55d046e 0xf4c56d45bd831a 0x2c1a1e9c3bf05fe)) (q (w 0x20c5824adb83c2 0x70e0e18008960f 0x84617cc230011 0xf4c5064adb95b6) (w 0x261e13d898687a7 0x1c643bc839f0d7d 0x5d2618c0a90832 0x1c6432d85d900f6)))) (q (q (q (w 0x39408087f517a6 0x2c1c618856307a6 0x12b401081df120e 0x1c56d87db007e) (w 0xabc03b43d3911a 0x10643c687e10a66 0x2b6c01f80a90ef2 0x28e41a547f58fba)) (q (w 0xd2a56dc4f909d6 0x13ac56d8bd386be 0xf4c3fa84f915b7 0xf4e5fe84ad0fb6) (w 0xf4a3fac2af0855 0x2fea1e9c7bb111a 0x27746174a5d94ba 0x158c44a49dd9846))) (q (q (w 0x163e2c78b3e912b 0x842ce856313b9 0x119452a49dd87a6 0x2956275845f09ea) (w 0x199c0d788eb13dd 0xc0c18b8b670cbe 0x1e743e88009075e 0xabc4228533072a)) (q (w 0xabc4228aa90ef2 0x14cc52a83490ef2 0x1e3425687dd0bbe 0x1f6c1e989dd0fc2) (w 0x2dac0044317807e 0x104420c80a9112a 0xf4c01f8021062e 0xf7a18bc9dd095a)))))) (q (q (q (q (q (w 0x28ec18b43df8482 0xab414c48eb8fb6 0x22ec464829894ab 0x241c0eb87790f1a) (w 0x1224250865b0b62 0x2a420c88eb08ca 0x277418b859d0ac6 0xf4c3ed803f095a)) (q (w 0x11e43784317911a 0x2acc0e143d38f2a 0xe6c55641c39202 0x111c60187c291d7) (w 0x1d4c19f84f50552 0x840ee84f309da 0x194432986430d32 0x2409d8a9f0942))) (q (q (w 0x27762568901024e 0x70c4ee84190f59 0x21120e1c317095a 0x2e6c0e149dd8832) (w 0x70e25683171202 0x2a7e2568901062d 0x23ae3c888eb0f29 0xa6413d81e50445)) (q (w 0x18742d882d7052e 0x128442284b50cb6 0x114157846b00ee 0x49c3bc88eb0fc2) (w 0x93c3dd80a9014e 0xfc0e18a9f0012 0x3240608c25062e 0x11618b8a9f0012)))) (q (q (q (w 0x307460d80c902a1 0xc5c01f8a9f008a 0xf4c5f740458386 0x1db43c887950de2) (w 0x1bf415b8a5291d7 0x88c0f2829894a7 0x196c13d80150b62 0x1e8439a871d0efa)) (q (w 0xadc54c8a611362 0x294c25a872b0a66 0x29c09e88eb0fc2 0x12b448081270012) (w 0x2a444a80088447 0x240411184110832 0xfc12781c3008a 0x2b6a022c4ad062e))) (q (q (w 0x12b418b84f91202 0x28ea0e1c7db008a 0x70c27c84eb08a2 0xc5c3ed84ad008a) (w 0x31c064852e808b 0x11644680448387 0x88e5d5813f1855 0x11213dc693091d)) (q (w 0x2ce2022c03f1852 0x1a345d080a1007a 0x844583806b0106 0x181c15782f8862f) (w 0xa6002802885f3 0x28c22a1c543183d 0xc52346c5630206 0xed448e432d865a))))) (q (q (q (q (w 0x173649885cc8d27 0x10aa395c817163d 0x218244ac2b70a66 0x227449048619502) (w 0x23d43ab489d963e 0x24c603e86a691d7 0x1b1a518c1370889 0x2b2c5ec4a5380fa)) (q (w 0x1b6c5a487149503 0x6343c341998332 0xb1c1d14a9f8e26 0x2aa630e88b28747) (w 0x1bc4369817b0e19 0x2b6e0c286c8955b 0x1fca59cc07d106d 0x282259fcb5901d2))) (q (q (w 0xbfc2474a0990da 0x2a7c3db4b9b85fa 0x12ac1b5827a9743 0x183c329427b889e) (w 0xe2c53384a3040a 0x183e15787150d52 0xf842d8886d0a55 0x162c24786a107aa)) (q (w 0x21b623284f506d6 0x184c30a86051411 0x21b428882051166 0x1194540860f026e) (w 0x17fc4ff460f855e 0xd9432e4a098716 0x21b4329815a8cbb 0x4dc23282af05f2)))) (q (q (q (w 0x1eec0c6860f0422 0x1c643e380210f1a 0x28c20adc55b04f6 0x1aba17cc1371486) (w 0x24da307c2c717c2 0x2502436c36506d6 0x34c2954a438426 0x197424783d507c2)) (q (w 0x56c2ad8021041e 0x156c13d87e082b7 0x9ec3ed415b82b6 0x17720adc15b0ab6) (w 0x5fc56d45dd8ab6 0x1e245aa86f894cf 0x8441004a819756 0x188e108862295b7))) (q (q (w 0x4725aac2110665 0xcca5ecc0d701f6 0xd8c2484bef89f2 0xd8e22784ab06d6) (w 0x1f225fdc15b0f8e 0x2ff64d187c70bee 0x26da5fdc15b17f6 0x8644a249b785fa)) (q (w 0x2b142a184a30552 0x21b449b84910702 0x26dc2ad846509f2 0x56c1b18b430fb6) (w 0x25160ad83630f76 0x19443218a310f79 0xffc11f812117b6 0x14a411d833b072a)))))))) (q (q (q (q (q (q (q (w 0xc342c686710a4e 0x113c255802f0bee 0x122c181855b08ca 0x2fec5538945091a) (w 0x242c3ed402f82b6 0xbc0ad8bfb128a 0x21b41ea8490805f 0x13e422789b7135e)) (q (w 0xd8c3ed433b8ab6 0xcee0ad833b1217 0x148a4a2c15b17fa 0x13e4181861f059a) (w 0x148e245848d0ab6 0x2f0c11d803d12ed 0x12ac2c685290e92 0x1f6c0bc855b089e))) (q (q (w 0x251419d85231346 0x2d5219dc15b005e 0x2ff4540452389f2 0x25da4a2c15b005e) (w 0x113c255858d1752 0x8401e85230fb6 0x122c18189451786 0xcec3a48a81091a)) (q (w 0xbe0ad802f02f2 0xd8c49f84f90ae5 0x156c29f888f136e 0x136c26c87da8677) (w 0x14fc2bb833b1346 0xbe0ad855b005e 0x2b1219dc8570535 0xd8c27c89370592)))) (q (q (q (w 0x242c4db815b005e 0x2d7c0cc458d82b6 0xe9249fcbdb02f2 0x28c422784ab072a) (w 0x194432189a90fb6 0x156c23287c9127e 0xb2c29b84cb02b6 0x14dc3de802102b6)) (q (w 0xbc0ad858d0596 0x113e5a18296874b 0x17722c6c2cb0a6d 0x56c01783a50a7e) (w 0x26dc1b1886c805f 0xbc1ed8491074b 0x12344a145dd82b6 0x1776017815b0bba))) (q (q (w 0x242a412c8250f1d 0x1f6a436c15b0bba 0x2b4c3ed490b94f2 0xbc1ed8809087a) (w 0x56c436848d0bba 0x17765e084a0887b 0x2d0c2278a0b0889 0x1944321865b0b62)) (q (w 0x14ac34d860c888b 0x13c40eb823d0532 0x1be409782a90a7e 0xbe4067444f8ab6) (w 0x75c11e852b072a 0xaa429f855b09e2 0xbe422285dc85f3 0x14fc208855b089e))))) (q (q (q (q (w 0x1eec16482a90866 0x1244541836b06be 0x14fc1ed846506c6 0x268c017843d02b6) (w 0x56c017843d085e 0x1b2c0c786e6805f 0x8820adcaad14ce 0x17c5ba4221837a)) (q (w 0x1c2a17ccb0b0d9a 0x1db43ba843d831a 0xc440de84ce888b 0x156c13d8778889f) (w 0xaa44a3427b805e 0x22622eec2d7040a 0xca34dc36b06be 0x1a6c24783d507c2))) (q (q (w 0xce010827b0ab6 0x9ee1ea83e11605 0x1dea1fac3d507e9 0xe960178033074a) (w 0x8f42c984f90ef5 0xe9424883e10a86 0xe9601780330ab6 0x822a1c5f70ef5)) (q (w 0x128c1c586b10a46 0x81416d861b0cae 0x6343bd877517de 0x9d41d289a30e16) (w 0x1d5401984650eda 0xe9601787750efe 0xbc01983630ef1 0x148c2c6877a8a47)))) (q (q (q (w 0xe960178033074a 0xbc1d284290ef1 0xd8c01943a58066 0x24dc1618ac486c7) (w 0x10a601989b709f2 0x1f6a2c6c5dd05b5 0xd8e1b183a50852 0x65e37f81970f91)) (q (w 0x1d7a214c5bd0f99 0xb1455745bd94be 0xcc1b183a50042 0x19a4272857286c7) (w 0x14fc1618a828bbb 0xcc1b183a507ea 0x19ac2728a9c87eb 0x122c39182c50096))) (q (q (w 0xe941b183f5091a 0xbc2a1404b8066 0xbc29189a30ef2 0xdac566402f8066) (w 0xcc025827b0922 0x2c2c2ee88f884f7 0x2a9c13d82c505f2 0x12c019855b005e)) (q (w 0x2bac47d864e805f 0xa5c47d88ac8067 0xdec1b889b88097 0x5cc1bb84a284f7) (w 0x192c32185d90ca2 0x2213dc27b088e 0x158c1368a3d0206 0x9bc10c88e085f3)))))) (q (q (q (q (q (w 0xd8e0dd8a7904da 0x97c00480250405 0x9458943718466 0xfd60ff8020874b) (w 0x12465a085cd0e11 0xfc2291c20f0041 0x7140ff454390e6 0x1fec5a241c583f6)) (q (w 0x1f40ba45cd82e2 0xa601280288bbb 0x193e14184430af5 0x4e6094813914f5) (w 0x19a61c184690945 0x1292335c4950d19 0x63438e468d8cae 0xa0c221896c8d37))) (q (q (w 0xc00381068d9b 0xf1405a86208007 0xf3c0558620816b 0x4340558170878b) (w 0xe3c04f40ab81ce 0x1f8a073c11101be 0x1b0c380828b100a 0x1a6c3c8818b0302)) (q (w 0x61c38e41118e3a 0x13c2088c1110dc2 0x1c57243cf86ce 0x44608887ca8c43) (w 0x1e1a2d5c1e50b55 0x8cc586469b947e 0x1c8e1d281068467 0x23fa267c561099d)))) (q (q (q (w 0x9440f486d895a 0x238620d8788804b 0x270247cc5331275 0x5da0dfc59b037e) (w 0x12b448348fb8a86 0xc1426687c691ff 0x4a44c5493f8b36 0x90c2ca4945843a)) (q (w 0x166c2a5857b12ef 0xfc633e83f0935f 0x112233ec0cf0e3d 0x8743bd46458c8a) (w 0x23ae53188ea936f 0x82487c21d121d 0x13544e349b9903e 0x6143c449c18aa6))) (q (q (w 0x19144164a0b9786 0x21fc2ca482d826e 0x241d783e494bf 0x196437c4a638492) (w 0x1dca533c7890eea 0x2b122e6cbf30b9a 0x2a742bd4a8389f2 0x2ab60c28b3e954f)) (q (w 0x271e4e38329098d 0x2b3620f80eb07d9 0x14aa572c4ab0fb5 0x2bae2cd824b047a) (w 0x2c3636480eb0bb9 0x15e443d884f17bd 0x12b40dd84bb0986 0xcfc4b0484f8f0a))))) (q (q (q (q (w 0x213c27684f309ea 0xa9c3da812708de 0x2a744b8823d0586 0x222410281dd0552) (w 0x5fc388484f8526 0x173c403871092c3 0x1cc4b082d90c26 0x774154884f0406)) (q (w 0xa4c4448785040a 0x9ac1a1857c900f 0x83c15d89468687 0x1574494484f83ba) (w 0x142425d81fa9113 0xc8c10f892a8a13 0x146c28c847b08fa 0x201c5ef8a410ad6))) (q (q (w 0x1e5c3d587b115de 0x184c35187b50f66 0x185c40086150d32 0x2de410282a905aa) (w 0xb0416186f50326 0x1e1425381dd0542 0x64e10886b7041e 0x28e042803b0145)) (q (w 0x1c4437a81810f51 0x2a5c3d442d58d2a 0xaec174828b0dae 0xb565b282d502f2) (w 0xb5435b8a8b0f51 0x11ee23584a085ab 0x78a23ec0d702c5 0x27d444741e38486)))) (q (q (q (w 0x1a560ee858c8a33 0x1eae16189710b25 0x2882403c1dd120d 0x201c021488f83a2) (w 0x25c44b649298f5e 0x1ebc3d981dd153a 0x2c3c2c3492b8086 0x18540a7869904aa)) (q (w 0x1e1443d82db0c26 0x144c0da8205041e 0x13d43ad82d50992 0x1ebc02181dd09da) (w 0xaec43d88dc92c3 0x134428289470552 0x13d42b287af0086 0x25864e3896091bb))) (q (q (w 0x299406484511239 0x241411e80090696 0x243444b8947004e 0x13b41b084f30a0e) (w 0x2aca44bc59b03ba 0x19c37a89010286 0x1a642c382a9056e 0x1e1443d82db0c2a)) (q (w 0x159416a8205041e 0x10c0ee84ed09ea 0x225c289491d8f5e 0x13b448e88dd12c2) (w 0x15943d7804303ba 0x24a43da892b15de 0x19dc0c948978f5a 0x83c3c2887b05b6))))))) (q (q (q (q (q (q (w 0x1ebc3ad82d5040a 0x217233bc043094e 0x1bd4532842b1636 0xb0411e878510f6) (w 0x19dc4a382a90576 0x1ec416a87b515de 0x2a744b8896d0f66 0x225c0ee87af095a)) (q (w 0x13e43d546778086 0x1ebc02181dd0cee 0x1ebc29b86778e86 0x10a29bc0430586) (w 0x2a643d4485d8576 0x21ec444857b0822 0x14dc3da867705aa 0xe5422487a68a6f))) (q (q (w 0x19dc2ce852b08ae 0x10c5328127067e 0x1e9c2a881928f4f 0x186c32186570a6e) (w 0x2a7444c84ed0c26 0x814282823d05b2 0x19dc3ad82d5038a 0x21743c282a90f5e)) (q (w 0xb0437a802103ba 0x12ac5d841938086 0x92c33b819313ee 0x14de57980208327) (w 0x19dc0c98aaf0041 0x27fc38841938086 0x173c532812705aa 0xb5415482d90c26)))) (q (q (q (w 0x19dc021822f040a 0x83c3c282110d6e 0x19dc117881b0f5e 0x271a35bc7430086) (w 0x7740e2475b8956 0x10e02187430d6e 0x144c02185590eb5 0x1ebc33b81930d6e)) (q (w 0x64e145889a8087 0x2a4c58f85671509 0x21c4325860301ee 0x191e1cd86470cf6) (w 0x192e20984170c55 0x19de309868712dd 0xb6410382090b49 0x1d0e2b0887c8d6f))) (q (q (w 0x223adc17f0cb1 0x6ec3a98b0b10da 0xb0c0ee81b914ba 0x299414e84008f4f) (w 0x89c12182671232 0x6e452e47a78f4e 0x77458a481b8f4e 0x1e9c11388930012)) (q (w 0x9b23d3c1b91036 0x98c121826304ba 0x9760ee87a7044e 0x16c1018083042d) (w 0xe9402c800884db 0xb621d2c25d0406 0xaec3c7817f0fe6 0x1c6c1548575040a))))) (q (q (q (q (w 0x6e442d86ff024e 0x8cc07282a7074a 0xdc2119c22704ba 0x97e12f820300b2) (w 0x97411982a1054a 0xabc5b0423383ba 0x1dfc13a876c84bb 0x1e4c0bf870286e3)) (q (w 0x1ef409b877a874b 0x1fce1ac84f68f4f 0x17ca40dc553172d 0xb9c44345218a42) (w 0x12240d345f384de 0x21b642b8c0690bb 0x2a6a01bc1cf006d 0x21bc58f41cf8ab2))) (q (q (w 0x21ee076886f87de 0x4a42f8487d883e 0x21a43a245f1980e 0xdf41f74889963e) (w 0x1fa44fa881a9127 0x9bc13982750dc2 0x23760cf8ace912f 0x246613980e9117d)) (q (w 0x7b248ec9710b29 0x245c27641ed81fa 0x24ae0638b8c9253 0x251e13981851491) (w 0x46c08f83391269 0x48404a811e8673 0x24d613a875c812b 0x270a4b0c1a50149)))) (q (q (q (w 0x94a4b7c0f70a86 0x61c36e42538fde 0x1c52510c7190f8e 0x29765e186db1416) (w 0x1e12545c41b0d49 0xf3a34dc7910d36 0x2fdc3e4435d86ba 0x2a5e55e8714879f)) (q (w 0x1d2254dcb370f91 0x13b204ec179013a 0x2bdc0044aaf83ba 0x280446582bb03c2) (w 0x9fc113859b04ce 0x232e58e802e83c3 0x3f4082885d092d 0x27e41358c0b041a))) (q (q (w 0x9fc2cd826507be 0x17640ba871a90bb 0x1cc59b84a30cb6 0x5e442e800906da) (w 0x3945958c0b041a 0xb2444d89f904d6 0x166c13283df08ca 0x6ec3ed485d84fe)) (q (w 0xb2413f885d1136 0x28ac4098a9890bb 0x12543d986e3179e 0x27e63e0871f0302) (w 0x8344fc81a51811 0x4a40c08a090d8a 0x29f24fcc71f08f2 0x1b143718bcf0716)))))) (q (q (q (q (q (w 0xb7c0bc81a30342 0x1c7c3d989f90e06 0x28223d9c7c1092a 0x68c362871f026e) (w 0x1ecc23582df02f2 0x21743f681e10efe 0x11ac13d871e93f3 0x1dfc381812f0fda)) (q (w 0x60438f4a0183c2 0x1ecc4fc87031402 0x21740f0877f0fda 0xbb4106881c8f67) (w 0xa160c88179050a 0x84142817905bd 0x242e069890a850b 0x27e613f886b0202))) (q (q (w 0x267a500c22b1701 0x242c133499f93f2 0x9fc2cd87fb01ca 0x242e250865b0bb2) (w 0x1c6c38c80d316b5 0x9ea485c90b04fe 0x109c3658a7d826e 0xa144cf87b31216)) (q (w 0xe7c363490b8042 0x132c0d18bcd0e42 0x242c23588d105be 0xb7e010885d087e) (w 0x9fc163889b0ef5 0xe7e0f0802105be 0x8ac13380e50b99 0x173613f81e10b36)))) (q (q (q (w 0xae40ea835109ed 0x211446985690b0a 0x111c2e6877d0a66 0x10fc1cf86ef0256) (w 0x190c32d85d90e4e 0x200432986990ca2 0x1e0423584a10caa 0x21743d9828505be)) (q (w 0xb7c38581e10042 0x27e460841d583c2 0x8416f81d5178e 0x194455041d583c2) (w 0x2eb439042858b9e 0x1c6a15cc7810e0a 0x1f1a16fc3810a22 0xd4613f823d16b6))) (q (q (w 0x9fc1a8889b0f91 0x12b442e8c1486a3 0x34c11e822b15b2 0x166c135826714f2) (w 0x1f6a1cfc27f06a2 0x106454c4447841e 0x172432887b309ef 0x304c3d684790b9e)) (q (w 0x7843bc87e10dfa 0x5e41cf80e506a2 0xb9c16382a91816 0x21122e4c27f088e) (w 0x7543e187bf179e 0x2ddc57582870f66 0x12541ff83f90202 0xb1c12585c907ce))))) (q (q (q (q (w 0x111c60582e70552 0x5e41cf827f06a2 0xc041b581ac83ab 0x17424b84f10a02) (w 0x2ba402c885d03ee 0xd4441081010012 0x5741078b2b073e 0x2d6c11581bb0b36)) (q (w 0x210a0d6c27f03aa 0x1ecc1878b3715f6 0x1dea0fbc4d106a2 0x129432d85b10536) (w 0x1bc0b48b37024e 0x1364208843b0602 0x164c0fb828716a6 0x75c45a84cf09ca))) (q (q (w 0x41c0018723005a 0x2cac16e835103c2 0x8fc1208219041e 0x6b40d38b5b0456) (w 0x5741068179073e 0x9fc0ea81bb0b36 0x2e6c0288168820f 0x21742708ae900b2)) (q (w 0x41445a864f0012 0x41c24a840307f2 0x83411f81ad034e 0x2d6c16e8b2b041e) (w 0xe7c0ea81bb02ba 0x41e13f83510b36 0xbb417482dd088d 0x84083c27f020e)))) (q (q (q (w 0x5e45218198835b 0x70e25581c283ab 0x206c1ee88cd0875 0x3b41f741e192da) (w 0xf8424941f78836 0xf7c0af8afe84ff 0x9a615f8b3b04d2 0x2c6a143c86d12f1)) (q (w 0x1064250429d853a 0xba6108851285bb 0x821a8c4d910fd 0x17640bb439f96b6) (w 0x125460043dd8c7e 0xffe2af844e87f3 0x282a21dc4950d25 0x158458b44478216))) (q (q (w 0x5ee0bd8a2a889f 0x28e2249c28112a9 0x143354485890a 0x13862ab86cc899f) (w 0x142a0c2c1851231 0x62c504450b95c6 0x17260d585ec8b27 0x223a09cc17f0271)) (q (w 0x9dc43e417f8962 0x97e14f825e8b9b 0x2d214fc24b14c5 0x67c18b40b585ea) (w 0x39e0cf80e6862f 0x1121a1c5570685 0x50418b40458aca 0xc5e2b083628283))))))))) (q (q (q (q (q (q (q (q (w 0x14b21b1c7f702e5 0x1c22290c52f0a42 0x212c16e452d9226 0x190e43488308bdb) (w 0x234a327c20516f5 0x4bc37c466b84ee 0xfe0d6803e825f 0x1c820d6cb2d17d5)) (q (w 0x41c2ce469394a6 0xfe010803f0aae 0x11e422f88590ddd 0x1b6a083c43f08ca) (w 0x9ea366c1911796 0xf7c20047238256 0x240ef889f017e 0xea429483ff0ce2))) (q (q (w 0x149c25583b707fa 0x1de21efc55b1196 0x8bc614855b94fa 0x1f6c01089a901a6) (w 0x4dc53287788f67 0x83c4d647f7824e 0x9ec0bc8c291442 0x1f8423587b30fee)) (q (w 0x1f6c3dd87c71222 0x26a4465849507be 0x92c4ad43df8042 0x164c0bc8c290d7e) (w 0x1f1c3ed89a904f6 0x21664658a3a8f67 0x11ac3d982410fed 0x1eec3e388590fc2)))) (q (q (q (w 0x844d484950fb6 0x2fc20047b387be 0x2433881df113e 0x15144dd83b707fa) (w 0x1ecc25583ff0a8e 0x56a1efc02107be 0x1d720adc17902ca 0x5aa200c6d901d2)) (q (w 0x14e0a8814d00a6 0x21a0a6c05902a1 0x2a022a2c005000e 0x1e4a2a3c17902ce) (w 0x14b438f44298852 0xdc61b887548f67 0x1d943c782750fc9 0x217613a874490b3))) (q (q (w 0x1aea434c80917b1 0x332436cb490bba 0x29bc004487d81f6 0x1bbc15b8780911f) (w 0x14c0b2489f9172 0x664265817c80a7 0x15dc1a889ae9173 0x20621a8c59b0a96)) (q (w 0x24443ca4577855e 0x2240cc46508d6 0x166c14084931042 0xabc10e87ea8927) (w 0x1432465c2990536 0x3dc38c490b89ce 0x1fbc52649138ec6 0xfc02143db87b6))))) (q (q (q (q (w 0x10cc20440a98152 0x150422980228fdf 0x102460e845c8047 0xfe41d989b30692) (w 0x244c1f643f987be 0x9b60ef826c88a7 0xa5402681e50b91 0x9f438f4541852e)) (q (w 0xc741e645c98d96 0xc0c27f8596863b 0xd6423f43cd9346 0x24660c8871488ff) (w 0x255626a83db13a5 0x1c2a019c21d0065 0x4724b6c70d055e 0xa82122c123048a))) (q (q (w 0x2fb2152c2a51256 0x21cc566492b965a 0x26be50a8170933f 0x19da1fac07307e9) (w 0x27c44904677883e 0x16b42e88607163e 0x2e743ae49f18ba6 0xa242b08b6c93f3)) (q (w 0x25de12389769413 0x21c41f783731021 0x282e2e786510ba6 0x1434288850909d9) (w 0x128c18e84a089db 0x184c32882d905ae 0xab42e885cf0b96 0x28fc4518a56863b)))) (q (q (q (w 0x26fc1f645098736 0x259a451c637029e 0x1dd21b3cad106ce 0x1be438a87890272) (w 0xea42168408937f 0x12144a14a1587be 0x1cc455876c9287 0x20dc3fd82591157)) (q (w 0x1e52510c5d90c06 0x11ec2b783811106 0x288432d8691094a 0x111c4758793084e) (w 0x220e369875701d2 0x2c7c00b80470001 0x20dc0b880ab04b2 0x1a442ec85c70c06))) (q (q (w 0x1e542998a990ada 0x1e0c2528381107a 0x3a422384270e52 0x96458f88aa8157) (w 0x3a42ec8603106e 0x1344055878e888f 0x111c32d86910ade 0x1d5c3c984271106)) (q (w 0xf12055c6d311d6 0x2ac01044478642 0x220e4fd82988157 0x192a455c23914c9) (w 0x28cc50c464b915e 0xaec12849fb89f2 0x154428c8b5284a3 0x191c51845198a7e)))))) (q (q (q (q (q (w 0x2b4c181453f8736 0x2a0c41e41f983f2 0x26ac1b28458907b 0xcc619883b30726) (w 0xe4e232846b15e1 0x26ae3f082b70df9 0x147c28d839b1519 0x288620c83ea9433)) (q (w 0x1eb43ef8a2d0f8d 0x1c744ca87ca9457 0x1c6c0c687c89463 0x1d143f887fa9467) (w 0x22ec53b86fc9473 0x299401048bb8e32 0x29360808a789487 0x2b9a529cb510dd9))) (q (q (w 0x23444294a57837a 0x18dc30e858294c7 0x187434a45838c7e 0x2a3607e8a9494ef) (w 0x1f1a05bc1af016d 0x1e41a74acd97ba 0x1d2a03cc17502e2 0x21e2567c4651476)) (q (w 0x1ab607486ad04ee 0x21e646c84190fd1 0x2ada56ccba50ecd 0x9a60ee8ab504d2) (w 0x1f8a571c2d90f21 0xac0124ae78422 0x27f40fa835c804b 0x126a015c4fb06ce)))) (q (q (q (w 0x15e21aec59b051e 0x166c0ee8a9d12e2 0x301c42b8bac8937 0x8141078ae295d3) (w 0x163e2c7891095c7 0x2a0a488cae30e9d 0x1f2a571c5a117de 0x225c16d861b177e)) (q (w 0xbf4232844f0ece 0x28ec3ee85730482 0xe042838ad71506 0x1d3c1078791040a) (w 0x24942a783cc85fb 0xf3627c8ad70fba 0x99e144855704cd 0x26b2283c54d07c9))) (q (q (w 0x62c370879107e6 0x1d3c0bc8187031a 0x153e4e8877c87e7 0x4dc38082c10ef9) (w 0x4dc3be80670256 0x2992095c1270e9e 0x1a322abc74f047a 0xb5c0ba861b06ee)) (q (w 0x3dc20c82751416 0x2d743c887670fd2 0x1d3c12182c702ba 0x1c0415487dd0fc6) (w 0x166c2ab877d0252 0xfcc24a87b1024e 0x155e09587bf0f96 0xb9c0ae8ad90f21))))) (q (q (q (q (w 0x1954400856f04de 0x13443f48419094a 0x14442868ad10702 0x249c57a4a838e9e) (w 0x144a05fc4d7017e 0x2ae400480bf138e 0x1d3c0ef84e709ca 0x1e4205fc4950b36)) (q (w 0x964137889705ce 0x3dc4e185d30b5a 0xfd40da81bb0ece 0x2a0c27d80bf03f6) (w 0x2bcc3be81290e02 0xfcc3f187dd0aae 0x1efc24a87cb0f62 0x2fe093874f0256))) (q (q (w 0x1d9c2abc28114f1 0x39407580f70dc2 0x1ec42ee86e18e9e 0x7c45944897892a) (w 0x22fc25181d306b6 0x24425283071082 0x1b842dd86510126 0x17542e7807d0716)) (q (w 0x125444b87cb0f62 0x1e440c4812b0f7e 0x1cd4108820f0d86 0x8143a787d50f42) (w 0x2fe3ee87e3017e 0x1fa4095c28f1035 0x74e20886750832 0x21d433ac3731329)))) (q (q (q (w 0x1f7405f86e103a6 0x1faa0e9c3f30fc6 0x9ec232846b1476 0x74c3d884950f7e) (w 0x1f2c3f180bf07e6 0x74e3708a30817f 0x21e205fc0bf0e39 0x2fc2ce43f38aa6)) (q (w 0x6e40dd80448dc3 0x1d3c5738be88f63 0xb3417e83cc8fd3 0xdcc25242fd8222) (w 0x173c438865107de 0xf3646c81110ba6 0xb4c273850d0fc5 0x12fc3be81370f7e))) (q (q (w 0x1cc10081ff121a 0x3dc1e689bd02ea 0x15841f988d90ece 0x1c7405f81110e9e) (w 0x265a05fc7dd0dc2 0x1d9c0e983cd86e6 0x4442b083f311b2 0x1f7405f81270e3a)) (q (w 0xc9459340bf8dc2 0x24c1e4835b03e2 0x2fa42c986110122 0x1b0c3ea87a10e6a) (w 0x24442ea85bb0422 0x5cc2e7861305b6 0x1d3c10787910e3a 0x1f405f82050222))))))) (q (q (q (q (q (q (w 0x1d3c10886c30e3a 0x2e8a0e9c7e3017e 0x12942518325001e 0x21042dd86570126) (w 0x22cc15786190c36 0x4a438082fd0fd6 0x4443ea87a10e6a 0x1e443f481d3040a)) (q (w 0x844361807d041e 0x1c7405f874f0fc6 0x1d3c0e981270a9e 0x2fe0de8a6a801f) (w 0x712007c00f0f95 0xc4c45a41118a0a 0x2a7422741d38442 0x30720f8c1dd044e))) (q (q (w 0x100c00142fd80b2 0x141414088b50b3a 0x158401f84f1042e 0x113c0dd81fb0e86) (w 0x2445b805d0106 0x1a6c09b83dc864b 0x8443c743dd8f0e 0xc94003808707e7)) (q (w 0xfc0dd88b703f6 0x297440a82dc864b 0x1e4c23084650f12 0x1584548828309d2) (w 0xbe43c280e5089e 0x3e406080c50376 0xc940ef870d0012 0x1e12278c03f0e86)))) (q (q (q (w 0xf722a7c03f11c2 0x1584278854f114a 0xbe407281f10eda 0x1b4c38680c50376) (w 0xc940ef800901f2 0xf76039803f0e86 0x1764232815b0ff5 0x1a6c09b863f1426)) (q (w 0x1b4c20f870d0f0e 0x1aca0adc00f0f0a 0x56c278807d07e6 0x91c32087930a4e) (w 0x1c341ee82010506 0x31406080f90172 0xc940ef82f90012 0x7c43b681bb0ac2))) (q (q (w 0x113c3a180e5007e 0x1acc0c181748173 0x1e3c1f7821106fa 0x1a4434385d90c6e) (w 0xa0c3c9841f0ade 0x1c34369878509a2 0xb407e8a3d099a 0x39413780b9157e)) (q (w 0x158401f8743089e 0xdcc56e40b98376 0x60c29984b70ad2 0x2b5c359879500fa) (w 0x1344075803f0422 0x2afc01684cd0f1e 0x9044bd8009047a 0x3c05c81bb0ac2))))) (q (q (q (q (w 0x2e2016c03f0f0a 0xc016415b8452 0x6ec2b0815b12f6 0xe01f870d0216) (w 0xc3c984e10f1d 0x1e14470803f0376 0x56c39f4003807e 0x5e42ee402d807e)) (q (w 0x1bc433f81610bb2 0x129c29985f10a36 0x14435987930f2a 0x2b5c548807305fa) (w 0x1c3445b821109c2 0x8fc07281df04da 0x9044bd8009047a 0x8643b681bb005a))) (q (q (w 0x1b4c546800f0172 0xfc39f81f10006 0x8ec0ae40038ac2 0x1cfc05c8003005b) (w 0x8ac05c4003807e 0x17428284ee80a3 0xffc114800904da 0x2e40dd803f0c9a)) (q (w 0x14cc59a405d916e 0x60c3c9879502ea 0x1b4c2708ad70d66 0x280c080826d0106) (w 0x25ec588870d01ca 0x1584120823d0476 0x3c05c82190376 0x129c039803f00a2)))) (q (q (q (w 0x25ea02ec8b700ba 0x1740ef822917ca 0xb405c81bb0ac2 0x1cfc05c80510006) (w 0x8ac2274003807e 0x55c0aa88ac805b 0x14c41d986ea80a3 0x177c340405d801e)) (q (w 0x14f454340b98956 0x55610e86030b62 0x222a0abc46b04b9 0x1b6a0adc46708d2) (w 0x7e41fc41838336 0x7e603e86ae8337 0x94212ec07d0d89 0x125c2ce425183ba))) (q (q (w 0x1641b681470a4a 0xafc0ee82a100ce 0x1f2420889748507 0x2a6c090871b05fb) (w 0x207c039801f034e 0xa0c0048025037a 0x1d4c11f8269095a 0x774093815f0542)) (q (w 0x94415f892f00ce 0x2adc1718179041a 0xb9a0afc82f041e 0x57e15f815f1562) (w 0x1d92128c26f16a1 0x82134c6df01da 0x3b4576415f82be 0x27dc00740ed8db6)))))) (q (q (q (q (q (w 0xafe297800e8507 0x2b12171c9f102e1 0x5da192c5110666 0x3dc09b8ba71666) (w 0x102c2cd840682ef 0x15544da8a448667 0xf76094870286db 0x82a1f9c90100cd)) (q (w 0x1fb4237858b03de 0x163416c81cd0586 0x17442e786990c26 0x2bcc0b987c10552) (w 0x2c1410880731636 0x1f5c3c983a50fca 0x1c0c0ee808b0e6e 0x2bca1d2c1270e3e))) (q (q (w 0xe9410683f98576 0x104430887cc874b 0x1e4c4a386e30242 0x2a7411f87e501a6) (w 0x8640ee82270ed2 0x7c362871f004a 0x1cc0638009010a 0x1664e88059024e)) (q (w 0x34e3c9818906c5 0x2744042885b0749 0x81410780d286c7 0xd8c36285450aea) (w 0xaa409380730fca 0x1c7c0ee80590542 0x1544448405993a2 0x18dc44989c281a7)))) (q (q (q (w 0x3dc32d86510bb2 0xe96001878c86c7 0x642205c1830da5 0x26321d1c1790746) (w 0x50c1a5441f841a 0x26ac55a83f306c2 0x9041178ad7095a 0x77415482a100ce)) (q (w 0x8443a482d887e7 0x96a167c2cf040a 0x1eb410c87631226 0xa7421d8a651846) (w 0x24140da834b0012 0x2bcc48681fb004e 0x13d42c58465059e 0x2abc55a83610fc2))) (q (q (w 0x180430d84ad11fe 0x1f6c1f981dd0d3e 0x238c0e240278042 0x712167c02103ba) (w 0x15d4064882f1606 0x9c01081dd059e 0xb640c486be804f 0xfcc01382050422)) (q (w 0x9e30d87db0042 0x292c24484ad13f5 0x1f8415484f91476 0x1afc0c488b305b2) (w 0x8410282111176 0x1f820c4c7790fb6 0x1f6c15482af15c6 0x73410e8540859f))))) (q (q (q (q (w 0x11ac51d87e086c3 0x1fdc3e3827b08ca 0x243ed87bb0452 0x25a21f9c0210372) (w 0x282c0ba837d06ee 0x13be075841b0877 0x1f1c27784930db9 0x1e341f984cf0f5a)) (q (w 0x840dc8009007e 0x133e52887de87e7 0x840dc83f3008a 0x89c30e818887e7) (w 0xa0451582630cb6 0x3f410886bf0716 0x8452887df008a 0x1f1c27786dd0fb6))) (q (q (w 0x187435b41898f5a 0x1844515834f0cb6 0x1de435f82cf0716 0x7ec10081dd010a) (w 0x11420c800b0312 0x1e743988a510fbe 0x1f1c01087ad0fa2 0x1b741f984930313)) (q (w 0x843d687c709de 0x24145ca8264859f 0x77c0c482030b36 0x1b7401082cf0502) (w 0x6263d687c709de 0x194420888c51455 0x3940ba85cf1416 0x125c5b584ad1402)))) (q (q (q (w 0x13bc36e828100f6 0x2c1c35f838b0f5a 0xb3c01087db03be 0x1ec426742cf8f8e) (w 0x1f1c0108189059e 0xe2c2ff85dc8313 0xfce0418998859f 0x1c7a011c4ab0045)) (q (w 0xecc0074347868e 0x133e2ae800e8767 0x3a278c551001d 0x8bc007422b8456) (w 0x8c6118800e845f 0x3a282c529001d 0x12ac00745258a56 0x8e611c800e8957))) (q (q (w 0x3a1dfc515077d 0xeb400743a98752 0xec61d8800e875b 0x3a1dcc3b9001d) (w 0x156400743b7876e 0x8d611a800e8a4f 0x12b2294c5151245 0x261400744ad8a2a)) (q (w 0x14be446800e8a57 0x3a29ec9bb001d 0x19c400745418bee 0x72e0e5800e8a8b) (w 0x19ba2a7c5150ea1 0x145446745518a2a 0x15764f3800e8ab3 0x3a2bac689001d)))))))) (q (q (q (q (q (q (q (w 0x269c007458d95a6 0x17c6580800e8bab 0x3a2fbc51515f5 0x2d3c00745ff963a) (w 0x19be4d4800e8c9b 0x3a338cba9001d 0x8dc00746819762 0xa628a8028846f)) (q (w 0x3a017c02f001d 0x2184007431b8636 0x73e0e7800e8d13 0x232a290c521001d) (w 0xf7c007469b8a2a 0x146628c800e87bf 0x3a0e1c1c3001d 0x266c00746c39156))) (q (q (w 0x1bae4a4800e8dc3 0x3a380ca15001d 0xb400743318662 0x2e605c800e805b) (w 0x3b20cdc19b001d 0x292c00740ed8a2a 0x34e069800e8a2b 0x3a38ecae5001d)) (q (w 0x2e1c359400f8046 0x166c12384428047 0x1cd6412877a8887 0x2d722c8c4370b21) (w 0xcb44e2474f841e 0x2252196c333062a 0x13fc4c4475184ea 0x23e22cac5970b2a)))) (q (q (q (w 0x5440b347679002 0xe6c4cf40bb8176 0x11fc2c3415192a6 0x27a0b3c533115a) (w 0x12f4367447f822e 0x1c240c0875e897b 0x1d5c1658a068efb 0x12f43be86ed0b7a)) (q (w 0x1df4376478582f2 0x1e4642486ae8efb 0x1d5a3d0c2130ec9 0xd409247b18b7a) (w 0x1efe3be80dd02f2 0x1efe3df828b0f61 0x1ec63be82c70f61 0x1d5c08987a105c9))) (q (q (w 0x1efc3d881790b7a 0xd4145811e8227 0x5e408985bd0eae 0x44c06e877c8227) (w 0x27b2089c4bd0f22 0x1a1438544bd9342 0x1bbc3b987750ee2 0x299a2dec24f0086)) (q (w 0x4bc3db4685910e 0x181432b89210946 0x15aa097c6130c36 0x2b8a3b8c27513d6) (w 0x2dc412a477d841e 0x22e43a4479184ae 0xb342ac85148f43 0x122c1c7848909f2))))) (q (q (q (q (w 0xce2245c7491346 0x58406085598516 0x25740cc806f01ae 0x5e4246848b0596) (w 0xf44b047b1800e 0x1efe109838f0606 0x149429384f9118d 0x57c377853f8a7e)) (q (w 0x280c07d80c50dea 0x1c0c1098007000a 0x3642ac46f59662 0xf8424086f70dea) (w 0x1c23280710f7e 0x84c27f8b7c8deb 0x57c29f85bc89ff 0x156450180fb05aa))) (q (q (w 0xf8424087b70f9a 0x1efc0c080d907aa 0x1423286cd0dea 0x5f427f80710426) (w 0x1e14598800702f2 0x14fe3d88a81007e 0x142439e84df1549 0xb540af85bd0832)) (q (w 0x156438980e501f6 0x1efc17f80d90902 0x19f438a86e70322 0x1e1427f80710a7e) (w 0x5f401f8b310426 0x5e400387b11502 0xb24172407188ca 0x84c38a81910516)))) (q (q (q (w 0x366540817902fa 0x84c06c89ad0d99 0x3660bc8a8102fa 0xb2c0cc821315c5) (w 0x122c06c419181b2 0xb94265819085cb 0xb245af40d981b2 0x157425587628323)) (q (w 0x2c4439817285cb 0x29cc2d4863100fe 0x3c407a862b1116 0xc0c47e876a8163) (w 0xe0405883c108e2 0xb744ce84a506a6 0x44c3ac87250ec2 0x177c1728043087e))) (q (q (w 0x12f418140b18956 0x177c29384f90396 0xe5429544818956 0x2c4328863707d6) (w 0x2e418d87691102 0xb9402185270956 0x1d7c3aa87650ec6 0xc0c1d6852a8163)) (q (w 0x15143b285df09ae 0xc143b185270956 0x199c4f740b18162 0x1d643b08b6715fa) (w 0x8441b340b98ed2 0x2b1c0ca84a28637 0x1f9a0cac7cf0d8e 0xe0456388a705d2)))))) (q (q (q (q (q (w 0x122e0ef800885d3 0x10e621c83670605 0x129225eca8b0d75 0x259c54d44df8bf6) (w 0x2b2c21c44ff8702 0x3b2284c8cd12ce 0x3b631e86570942 0x24e229fc74b0f99)) (q (w 0x24cc3ca44d989b2 0x17b43a34545913e 0x157655780208ab3 0x2a522f6c2110041) (w 0xaf41754105820a 0xfb443b856e8bf7 0x1fec09b86448deb 0x15c03081628c8b))) (q (q (w 0x1864b287ec80af 0x15162a2889f0ed9 0x11223a5c2731111 0x1e1609b892110aa) (w 0x1ec63ae86450ea9 0x15e0bc80571501 0x15ac2b7853300c1 0xc041a285508f7f)) (q (w 0x1f2e11d85d48aa3 0x27823eac5310a49 0x111c08747dd910e 0x1c6a223c353021a) (w 0x15542fc47e3841e 0x1fa6423815e8bf3 0x61c3c184cb0da9 0x22a41bf47eb831a)))) (q (q (q (w 0xbc403e838b1672 0xb1c5f047f785e6 0x1b543fb86b50ff7 0xb0457948158996) (w 0x18dc24a8bf89093 0x2d6409b86130f32 0x1e9242ac0e9155a 0x215415482af15c6)) (q (w 0x1ad410888490ede 0x1fde40a87830fee 0x119424489810f31 0x13e429885970a2a) (w 0xbd417b82f315ae 0xe2c316837e8a2b 0xb6435a861300fa 0xbcc17882050422))) (q (q (w 0x1e6424a879690ab 0xbcc178882d12de 0x4f40b2482d85ea 0x4dc0ab4861924e) (w 0x35c430879882af 0x67c311800902ae 0x1ad40eb81df037a 0x1cc03e83f50402)) (q (w 0xbcc1578855105a 0x1b5440a87830fd6 0x55e28a87a50fee 0x1ad42c9846b0f31) (w 0x19c10881270286 0x1e940ab876f15e6 0x1e143b740678a2a 0x10fc24b83df0582))))) (q (q (q (q (w 0x19c15482f505e6 0x2d743d141578f36 0x187412182110e8e 0x237c03e863f0d6a) (w 0x12543cb80f712de 0x19c15481570f32 0xbc43f588150f06 0x19e3cd859b05ea)) (q (w 0x8444bc890d0edd 0x1f431f86b50bb2 0x3dc4b788df00e6 0x1c8a0abc2f505e2) (w 0x1e5c24a879908da 0x19c379818102ae 0x211c033c7410f36 0x6040ab879705e7))) (q (q (w 0x1d3a0abc79b0de6 0xaa45714515851a 0x9d416d8747040a 0x268c02487708de7) (w 0x2b8c5f784d10552 0x2452391c4f90a1a 0xa0c3b782f505ee 0x19e435a8211121a)) (q (w 0x25bc31c807300fa 0xbcc3cb80f711be 0xbc43cd81570fd6 0x19e3a0806705ea) (w 0x17c418183e10335 0x157c25585410bbe 0x1e74033870e82af 0x235c1ef859c80cf)))) (q (q (q (w 0xbce278859c8337 0x150617a82f11441 0x1752033c0670f3d 0xb6255802d0456) (w 0x19c3ac84cf0e82 0x17c6232849e899f 0x1d02267c4cf0f39 0x1e8c36a828914f2)) (q (w 0xfac2a080e50836 0xbd4178879717f2 0x3012178c0670eb2 0x25f422e43eb855a) (w 0x177435a4541868a 0x29e40ae80e50422 0xfc3c1870f031a 0x1e743cd80670eb2))) (q (q (w 0x17643a0879f0476 0xbdc10c851f0cfe 0x5d217ac4cf05ea 0x18742ec82db0c9e) (w 0x81403988be85ef 0x240ef805b116e 0x18fc1788a3d0206 0x113c072826f05ee)) (q (w 0x1c3c0c682f50e86 0x6ec3cd803f0f06 0x1e743a080670eb2 0x1f3c0af878880cf) (w 0xa5416c876c8207 0x17442e786070c26 0x1754120867082bf 0xfc2cd87630956))))))) (q (q (q (q (q (w 0x17c02a8c2085e3 0x1fc09a817280ab 0xbd61c7851080bf 0xb5a267c3df092d) (w 0x5ca2eac1710fe2 0x8cc3bd46398ffe 0xb6412f898e8467 0x9bc309826504d6)) (q (w 0x8140b986390b9e 0x77440f81fb00e6 0x97e2b081bb0006 0x15ba132c2c315c5) (w 0x135c266426b82fe 0xc4424e8a5912fa 0xcb22b0c55f1366 0x6f4256432d84a6))) (q (q (w 0x193e40f8009156a 0x5c2338c3ab1055 0x119c29d46b592be 0x196229dc06708d2) (w 0x2394282418f831e 0x8640da84ab039e 0x16b4400825704b2 0xf7e1ef8282839f)) (q (w 0x1dea1dbc3b70a79 0x1e3c3b287e510ba 0x27ec51d45058fce 0x1c3e56687ac8dab) (w 0x81413785090af9 0x145426a89bf14ce 0x12542cd87c70f92 0x173c309807d0042)))) (q (q (q (w 0x1be43ba812913fe 0x1a023a0c6bb0e2a 0x3dc44d89f10956 0x2a40ae875f0d0a) (w 0x1c5437c87750252 0x1f1c3e485cf0c26 0xa2c5334685892a 0x83c4df475984de)) (q (w 0x1f243ac8685040a 0x173c309807d0042 0x1be43ba812913fe 0x5f435d87410e2a) (w 0x241dc852a8d0b 0x166c2558a5716d6 0x232420c89748a57 0x184436047418fbe))) (q (q (w 0x125438d8c0f151e 0x28ec5e847598d0a 0x1b14094859308ca 0x1a143bf871f0e06) (w 0x29ec386476f8eb2 0x210a3c1c205041e 0x240c268848511d2 0x25ac39047858a1a)) (q (w 0x1e0c3c284f509f2 0x1c2c37386a90cde 0x196c30e87590042 0x2a420c817d094a) (w 0x1bb23acc685092a 0x155c3aa47978aae 0x1d040728797175a 0x1254054807d0bba))))) (q (q (q (w 0xab418b45578042 0x4a418bc00301ca 0x1a9c35f86af175e 0x1d641b185570d62) (w 0x5f4252865b0bb2 0x1dbc34284190042 0x1aba2abc4950152 0x1afc4cb8875062e)) (q (w 0x1ac4354812906e6 0x155c18bcad50716 0x1254054876f0832 0x155e342802102fa) (w 0x1a4c23c893114fd 0x10445b18bd68e83 0x5f454d84a50946 0x1dbe09587e08eb3))) (q (q (w 0x1dbc23c812b0df9 0x4ae5fa84a50822 0x2d8c20883170949 0x840be84950152) (w 0x4ac2ab8685062f 0x1a142ab875902fa 0x13d44fe86be8257 0x1ac45b1819514d2)) (w 0x10441c08ad50716 0x1d6409584a10946 0x155c342817d0d42 0x257)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(1,15503646784),(7,16711999602),(10,2535548817783202240660741470543901),(16,174),(17,9150449851753615007760),(18,102816082485383),(19,1927667096901656607),(20,74357129242571347149774963),(21,9187564043224904753319),(22,1108012514208505970),(23,121510666362994),(25,37783396492986988307603485),(26,14564114486),(27,9740205157030922625030),(28,1188999232510689289),(31,1581239),(33,14362787926),(34,8486502173637977514081),(36,139104395952245),(37,309521584070553912365539541018),(39,11843327642267988451354),(40,114852565094406978030247963),(41,544759510679549847462585991314),(42,56825823015510043947835531),(43,8117481728719608438817),(44,1116995523670302840),(45,96768768655499),(46,52177188857032322765828607333389271099),(47,1288079523354763275),(48,1135043459901522009),(49,1139543212044009646),(50,986384536198848651),(51,67),(56,1139543211708145697),(59,37783211944481459865616416),(60,7890565457472423925014783756255249),(61,126453501124623),(74,65288783350142316842197135),(75,114852565094406981989965883),(77,9076843046386672410790),(78,7084342435913606955041),(81,62870636662092568835793031),(84,14362820694),(85,614076294640189571752417296415),(88,66195551632414175236710423),(89,34456821090471478885957638),(90,2028471242300489109506482273075206),(91,916182631476738772719704391764),(92,62478746290120709115673485226734583862),(93,544759510679549847462585925770),(95,1040434330005020807),(103,139104932995102),(104,16616891588724640494861850376637980693),(105,136903694426226),(108,139104395960353),(115,596734554919356978718689050764),(118,71284273369143989987072704177043333152),(129,963873132916768832),(130,1108003718115483783),(131,4503237210805494513561964932472890),(136,72846525437937515333279914),(137,12214255649),(149,1069686587642928892338123251856),(150,136349643120727),(151,53339695282435397733331475673884581920),(156,19647221500728248306376718),(160,72845861093901949281116299),(164,102265051635847),(165,119857237680263),(166,981886983751221391),(167,3383607),(168,299616249482075199291347124249),(170,1072109273214080734491128037431),(171,1085494518487900274),(173,117269494288334069109948482),(174,1040432681274704047),(175,710635617851608818881090895904),(179,4237311749011185027091816076414821594164592668),(183,299598114081900267279946555406),(187,284755831075917288663582760974),(189,10551929455767118389273),(190,10470162465),(191,472917546581196834),(193,83567246057496),(194,2398324453952106733582),(196,8486466144836327309343),(199,11806208973589243469849),(200,1139516820342177937),(201,1085473625686270105),(203,131951864848417),(204,10201727009),(205,1761394),(214,8043618171432042995739),(215,2900067),(217,1819509227992186914),(219,161630893957126),(223,8523413698177427456135),(224,26296202859679909463449614),(225,1108012512329228402),(226,1035927981665935530),(229,1139540462795399282),(231,1042419870539137251443953033238),(233,574474001590606476478321647761),(234,132504104402977),(236,163830185680906),(240,75264524642103368145567896),(241,136905708339389),(246,100615582834826),(248,127006143865007),(249,222104033484806),(251,12618009843414642122777),(252,819734300642762767),(261,3689569515315591921680),(266,139104597450845),(269,792729752825061391),(272,1040428282691068039),(273,7084391982655930638369),(274,1378164162030886930),(277,12282388594),(279,12550824050),(280,12013690994),(281,131953677688890),(282,102816619585650),(283,1017933924591100018),(284,842271545871089778),(290,972865490711134344),(296,11437814539463432650783),(297,132505983983792),(302,1116971880478400527),(303,69822365989283343435554842),(304,86446682568592477694132256),(306,139104395681968),(307,1121496924475826326),(308,1080963976328306711),(309,930967482795600556192342310946),(310,1080969475430596747),(317,3579082731495297900570),(319,1135041811104497820),(321,15503966322),(322,710653754027010928281356345376),(323,37781108803955435071840278),(334,8080525187430506422427),(335,66499000725603519577538694),(338,8043627195683057139855),(348,86447494099214436525146126),(351,1108009767241400434),(359,3579082699059637698577),(361,4503237210804313755287719671758870),(362,14362001441),(366,12987052816778924843040),(367,129754183901214),(368,132504104591520),(369,3914940843157395123115444261830678),(370,986406528108871734),(372,9298280505672418992209),(375,29319845722916825340444701),(376,1004408832191774774),(377,16711925874),(378,1085497266796888209),(379,1072108970650359255324858507286),(380,7932924208295196278922),(381,14794739153262386675778),(382,72543555424111304884043790),(387,436896997509955606),(391,136353804386393),(395,58491163880727567539459321370814578785),(397,9187564043224904753297),(398,390660774542806199975480254115423709274138),(402,1139543212715114672),(405,74357129256082150528745622),(406,596756620324610403638963257478),(407,15975290227836303171598),(408,8191340775256961974386),(409,972895731106496662),(410,16174817440),(412,66800678634040638034854036),(413,1292565532004139034),(417,75264192524140601371189414),(419,1116976276981882910),(423,117570471193471488694116358),(424,9335174024612808450264),(426,117570471175457090184601610),(427,139104395591837),(430,1121523865531023513),(432,777461104978151796384394043441),(433,13023797680638599102495),(435,1121528813870227632),(438,1139547609352470712),(440,9150449853955188408377),(454,72846377854976078946623630),(455,132505379938449),(457,8892195387989014831168),(460,1585333595798208585),(463,1040454121818611890),(464,7505328435577908255056601729613842),(465,1121502420288675873),(466,12886401088),(468,118211795902578),(470,120410819158130),(472,117112149532786),(473,120410953375858),(475,127008022618226),(476,120410684416114),(478,96768433021074),(479,981901281160478835),(481,14020088509750865256508),(482,16617236399593237087901235419493253126),(483,15054209564186896130098),(486,26599578129812475840028698),(487,131955757875289),(489,9298023790046486437952),(493,1085495068377948360),(494,9150287688076464742427),(495,15503908978),(497,11806461196059701379097),(500,6973589919925296857224),(501,11584848044704326213661),(504,1670883296013762582),(505,61057211016662830317445259),(506,11812552719),(508,106115422879919),(509,124259445063818),(511,1040455773166362759),(512,8043600154838469697559),(517,105563317084184),(519,68725718106141),(522,122408203798455938494070850),(526,1040427732398391434),(527,9187347839653445312657),(529,1328616868608802850),(532,136352327729185),(533,37783211921949166198521888),(540,72846304004942242701181104),(541,29319698144460634224582678),(542,837722861367410721),(545,134705141178534),(546,105565598990369),(547,209530010150096005081521412084636491548285924710367238),(551,1040432681274720431),(553,12618608874393092939858),(571,123314123386407213708361757),(573,12987070831177367224352),(574,66496823744058005826723980),(575,537328847096122236276697055372),(576,1139543212379824242),(578,139104395944141),(581,96218744242310),(584,117659959230487),(585,1004403333962866826),(589,1121523865530884271),(590,8523395679932774531207),(596,9076798001594171072659),(597,15504007282),(598,15436898419),(599,26296350451642499535708185),(603,26599578080260235488075790),(606,684626314170916880),(613,12953297049),(615,14967062642),(617,197919140020264),(620,1121531562649387209),(622,85221816000646),(623,1400672816332406816),(624,1121528813870047398),(630,8892393620045468917930),(631,3579060199203509887001),(632,16712130674),(635,106390084357094681826557981),(639,1121523312620601425),(641,13873000950870357991512),(642,792357796619945127609552519200),(643,9187469459386929922196),(644,75264524642105019426275472),(645,10552618591732660142232),(650,9187586566722344722607),(652,76473745564587181741637746),(654,13651113095329869389874),(656,8338874180054748971122),(657,16174817457),(658,1108019662846050418),(659,16577781874),(660,1103499570611110003),(661,74962256293716513583915122),(662,864791192133902366),(663,14899667058),(666,13872496542212319518776),(667,12617998512),(668,12550750362),(669,307044495029306098179413598280),(670,15503868018),(671,1135043460169924701),(672,549711876443429936478341513354),(673,1292580927314640918),(674,1135012671697158205),(675,8117432186925086769185),(676,9335174027361318961352),(679,69823657419017042332819571),(680,8191345281055948644467),(683,74961629050354466737561744),(684,299610809352780439751368302624),(685,69520097253536344995790879),(686,15839543483),(688,4888632709881555368296136372732039),(696,309521584070535900715809177632),(697,16980476089),(698,74357276821012142955217010),(699,37782916774043986778521632),(705,849264650346164774728439889952),(710,127008157278322),(711,9335151512111961055408),(712,75263048690874751508447377),(713,436899743470403601),(714,1139543211641471164),(719,14351864145614343323654),(720,139104395854000),(721,14499438098204019736582),(722,1747451633954258978),(723,14942159955973048975366),(724,15089733908562725388294),(725,15089887039198071160866),(726,3449143),(727,3514655),(728,3547451),(729,1860050425496748082),(731,3285257),(733,3481873),(734,65894353213216138428104759),(738,3514649),(739,3547417),(740,1116976274834137118),(741,3416349),(742,36574249186331140179812377),(743,3383583),(746,19647258430245742634549270),(747,9187577549626411516057),(748,3547423),(749,1769969632091111458),(750,1288047087694561297),(751,132506319544525),(752,37783212025555599678210098),(753,8854815499535557951528),(754,1085497268072161425),(757,10884029409635961733186),(758,16174686353),(760,1585388571379564624),(761,9150431837357253328953),(762,3186995),(763,1135039055613829235),(764,16711901399),(765,869297544232173725),(767,14698602610),(769,3547447),(770,3383611),(771,3416379),(775,8892199938322181046288),(776,436897544447148049),(782,3547457),(783,76473634974199130816659657),(784,96768768565387),(785,1085494517279613073),(786,8117414157133615939737),(787,14942313105852063088706),(788,3579060201952221806617),(789,15052993570294320398402),(790,3383631),(791,3481935),(792,3187027),(795,3383639),(796,19647110820264355939172366),(797,284755528881373903497283764246),(798,3514711),(800,135252615291046),(801,11843354666614263267366),(802,27506087995559712257204246),(803,859166961513258265664530341919),(804,3514715),(805,3189142692455342283396361881810283811928391690),(806,986406526230118514),(807,61057653761032549364220019),(811,3514721),(812,11806208973589243494429),(814,132505983885488),(817,139104395927753),(818,1085473625417654417),(820,1585320401255899168),(821,299616551934913580619228512281),(822,846779546028187787),(823,933918),(824,64987621918987124745617555),(825,11812552870),(826,29319698072384898177646614),(827,1020135437826175645975857856537),(828,3416435),(829,3449203),(830,139104395132958),(832,124259780763762),(833,9187586566722411757744),(834,67405694955175164140191840),(836,69823546729544850863652978),(837,3088737),(838,1932097572362125344),(841,138548129792015),(842,11806758476516061282336),(844,3416445),(845,777502511240898437642916806682),(849,3383667),(854,36572035410387666330664985),(858,18136064199188913963876374),(859,960738188240665845361017094161),(865,6899870498173819601010),(870,85772107784223),(874,139104396001498),(880,986391135013396594),(885,8191340775807120490610),(889,96723400707105666021908512),(890,36573843362474465589395478),(896,9076766475293241294962),(903,126458199736409),(907,139104597450813),(910,16107987058),(913,626470504152995246118808248352),(917,13909362977973501091862),(922,1080969476168712253),(925,129754184671371),(926,15503081502),(928,9297861653862831333391),(929,1040432131183337622),(930,11806479192865622130720),(931,11806461178467179749408),(932,12886081569),(933,309519768837001461512527880214),(934,8191340768109532520602),(935,75264709154589447967670447),(936,309521584070553915114050027549),(937,103366643761299),(941,11806208973589243486237),(947,127244054745456930695086105),(951,9298280541962477183100),(952,36574286156377732552253472),(958,1139543209829433519),(961,792354469454210721808793182225),(962,22655962939688363732056845090858027577013432483870),(968,11438305414780385902632),(976,1179681),(979,1080983769818849307),(981,139104060137642),(984,4422025862299828705672540457263126),(985,1116998272918429726),(991,931007081019790585770514645048),(997,135255098335346),(1002,1108000969000394866),(1006,6288161053426657768778425201737759),(1009,106114751782942),(1012,1139537714217492667),(1015,75264709069012260095205526),(1016,2629919),(1017,490943489627193378),(1018,37783211921949166131413024),(1020,136355549216857),(1021,132504104444049),(1022,29319698112935438443741216),(1024,3449209),(1025,596758433233301074223644999712),(1026,1085473625417687185),(1027,1139543212044017839),(1028,119311441690777),(1029,26599578134303431016497166),(1030,4888511378155776765862036155654170),(1031,36574286124865180886564896),(1032,12986944725439260139551),(1033,2892063),(1035,3088695),(1036,73753367191880368671907904),(1037,1121528813870317752),(1038,85771571437601),(1039,102816082608270),(1040,8228076619822955438215),(1041,1080983767806124125),(1042,1080969474154668091),(1043,11476090910),(1044,10551929453568162258961),(1047,16443203759),(1048,11437526296992653131814),(1049,11806479192865622130736),(1050,136905641001160),(1051,10551974489564368805902),(1052,2629947),(1053,309514328670813196232205615135),(1054,1139543212446777532),(1055,139104396001482),(1056,19647258394216945615552526),(1058,309521584070576447957808676896),(1059,15503966423),(1060,102816149790877),(1061,2892097),(1062,1445708812874547232),(1063,132504104689839),(1064,120407060603014),(1065,29319845736440270149648410),(1067,2580767),(1068,1117024661869609017),(1069,102814874558598),(1070,96718677800160054364004384),(1071,1040432131049119914),(1072,66196068168295132548989075),(1073,29319845722916825407553568),(1074,36574286156372784414244886),(1075,36574286084320138514333728),(1076,64987289796530653948436616),(1077,968375087236792473),(1078,10552186181286843588630),(1079,284752808613717738307371589654),(1080,3449175),(1082,26599578080260235488083990),(1085,284752808613717738307371589657),(1086,64987511238522682488291475),(1087,139103053766856),(1088,1117010367546597430),(1089,37783211921946417352228890),(1090,75263602133733207933354120),(1091,1116998272918749241),(1092,309519768837001462063827255318),(1093,14315123807345938333762),(1095,792729751483719814),(1100,129755929600175),(1101,1085473625686343855),(1102,34758831188952601950634006),(1104,106394769933687039560712224),(1105,1022573837773095336522956595222),(1107,138555177115772),(1110,14020088512500852293692),(1111,8296213655892576140887563882840074),(1112,9335052420824927109274),(1113,11806479192865622065184),(1115,1040432130981970062),(1116,12953190433),(1118,1121531563320475849),(1119,19647110820264355939139598),(1120,16712015902),(1121,981870487116439579),(1124,126456320720923),(1128,138553096110173),(1129,36574286124867380446691360),(1130,2332704912893443004169322554933270),(1131,16577650802),(1133,12550873242),(1134,65289410557456870878118033),(1139,13872496542762679066649),(1140,1135043453391888414),(1141,1116998272919207993),(1142,55616491349509745386061958),(1143,16576872534),(1144,4464580488031405129753),(1145,1441255788969918496),(1146,1116998270905163831),(1147,19647258443765338347929626),(1148,113643639274792352479641625),(1149,26297162157915291007500302),(1152,15167873163),(1153,1085497266260017296),(1155,139104396001450),(1156,96216797241383),(1157,1085495067169652907),(1158,102816149790862),(1159,34758831188952601950732314),(1163,16712130787),(1164,85772107784222),(1165,1532075),(1166,1139531664621789354),(1167,16980476124),(1168,11585073225236054728730),(1170,1085497268072218825),(1171,121510733349021),(1172,136905775481002),(1173,981886983817388059),(1174,1693481561116835896),(1178,8043600137796039745593),(1179,9150670557827942711496),(1180,136905708339416),(1181,13872496542762007986201),(1182,4612203985716957085783),(1183,1044957720237310023),(1184,12953452704),(1185,139104395944153),(1186,284752505349182113926925770781),(1189,20771215915288153484462613428554760226),(1190,9076798001593970139286),(1191,139104126894096),(1192,999919527894032538),(1193,10551929440923711389721),(1194,1121528813870358728),(1195,3288653839),(1196,309504657042854804172140847118),(1197,1085473625686147217),(1201,16926990841650492131688462),(1202,1135024762164027481),(1203,1121528813870252208),(1205,37782916796570231252451357),(1206,864793391425626142),(1208,16443203754),(1209,1292586425275514912),(1210,29319698112917294823981070),(1211,16980345017),(1212,10551803340134145040406),(1215,12765709902292852490266),(1217,139103389311181),(1219,11806461178465904492561),(1221,26296202859679909463449626),(1224,16926990841650492131721238),(1225,16711999710),(1226,29319698112917294823981078),(1227,26599578080272879938953242),(1230,1585333595798052896),(1233,139103053611165),(1234,4990044759108075033841701747089430),(1239,27808651527870649867649046),(1240,4612122915974116999197),(1242,136903762043084),(1243,1080966172868272179),(1244,12550717582),(1246,10551929453568162258970),(1247,58035302232911941988392974),(1248,9187564043226314358984),(1249,10551929453568162258958),(1252,1121530463808970968),(1253,119311374590104),(1254,871585959133831136440144814112),(1255,1711502556964552764),(1256,12550791322),(1257,136905372786904),(1258,132504909906065),(1259,121510599155912),(1260,616568496988527867829474181320),(1261,136355549880537),(1262,309521584070576447957741568032),(1263,139104932823227),(1264,11437373169657520209951),(1265,9076843046387410739414),(1266,73752592536779443454320793),(1268,129757540466892),(1271,13873572905823675023432),(1273,8523382168583801094294),(1274,136903761952921),(1276,8043618185727237677083),(1279,1288047087694594065),(1281,98416425255046),(1282,1441249191900184608),(1284,1121523313090437255),(1285,86744006622064543264923670),(1286,74357424408490929508499590),(1287,86441553801713007995387935),(1288,1085494518957662409),(1291,284744042757759830836367278102),(1292,916151799441142539984130727986),(1293,15503966391),(1294,4021768552223655608364),(1295,1085495067505336465),(1297,136904768413846),(1298,710650428004830577800832614425),(1299,118207768879242),(1300,1445724207648178236),(1302,12987052816778589241376),(1303,29319845722916825407553565),(1305,16106659873),(1306,16980475997),(1307,16980516957),(1308,309512515282083774287235506198),(1309,16980517084),(1310,968374537145409671),(1311,12618090910408166268950),(1312,309521584070535900715876286496),(1313,12550815898),(1315,139104932823228),(1316,16926990841650492131713038),(1318,8523364137141049614489),(1319,134703127953568),(1320,16711925943),(1321,767577836237504231018743455772),(1322,11584848044703789326362),(1323,74962477695182193261142151),(1325,1585320401054203919),(1326,12886147105),(1327,1139544860841803964),(1328,4612122915974116933661),(1329,5111707009129035415831350914318362),(1331,96721149956649937485103136),(1332,14020088505352482938909),(1334,124256626532491),(1335,96768768483467),(1336,102816082509963),(1337,123615100291544634567647238),(1338,1134992876326101023),(1339,15975722637174419947552),(1340,1040432681274695830),(1341,11806208973588706598929),(1342,3579082731497109848095),(1343,702630267856855070),(1344,12886179873),(1346,111829918476942290041921591),(1347,11437499272096421175334),(1348,9076847545038497456278),(1350,1107986125392388231),(1351,131953878859803),(1352,9076838540038198575238),(1353,12617969311018801094687),(1355,138553095594014),(1356,12987070831177165439005),(1357,16107307089),(1358,12550873258),(1359,981890278393331745),(1360,871585959134110364018242494496),(1361,837755298839748666),(1362,139104396050608),(1363,9187586568370605482154),(1364,15975443353523980730400),(1365,1585320401054203921),(1366,2398346975798534291481),(1369,1017933375103950986),(1370,124258371461295),(1372,8523413698176957669511),(1373,96217066512527),(1374,1135026959375114270),(1376,9187564043225106079889),(1377,75264155603627007292874816),(1379,1134986279256858705),(1380,999920078253432971),(1383,9150670547924955177053),(1384,1121528814205984944),(1386,702640713217220636),(1387,139104597450940),(1389,1085463728604979342),(1390,13909241392326823297038),(1391,74962293209700666021634215),(1392,16980484126),(1393,139104395690160),(1396,37781108803955435071840270),(1401,103366643810479),(1404,1085495068780265643),(1406,9150404784419448447030),(1410,1085463728873414798),(1411,1085463728873414795),(1412,10552181672741024563231),(1414,708148856186404516949664170001),(1420,999919524135018579),(1421,8080516174183870578843),(1423,11437499272096421175318),(1424,1004423126850265222),(1425,11843372711803125203004),(1426,128102769434758),(1430,981870484633411611),(1431,139104932995260),(1432,139104932995265),(1438,96768767647783),(1443,963872585039691799),(1445,12987052816778924785689),(1446,131951864586265),(1449,75264709168094750700929176),(1451,132505849667754),(1455,869298093920878737),(1459,122408351372412926619615298),(1460,123315045737123898500644930),(1461,124259512213643),(1463,161631497936902),(1465,1711498158918238268),(1471,2535548817784198423396313706332194),(1473,12654858277971051143182),(1474,139104395591761),(1476,129757070311563),(1477,9298140900131283918875),(1479,1004405533522993302),(1480,139104395944093),(1481,206716307021912),(1484,8043744286519219970071),(1487,66498483964537087903039633),(1488,119859653066785),(1490,113643491624268673533354039),(1491,111829881506892948957519927),(1493,105563586043937),(1494,10551803340134145040398),(1495,10551974491763392094230),(1497,1117012018962522312),(1498,138548935098401),(1499,106115422748825),(1500,869298093987963033),(1501,106115422945456),(1502,869278850386501665),(1505,105563317608481),(1506,9150566947541339070491),(1507,9150422813660022513722),(1508,106394622395774242019573792),(1510,9298275989428407902297),(1511,9150589446846235230297),(1513,121510666264714),(1514,12986944724886282772497),(1516,65289927079803932852248712),(1521,284753715345052498618726211606),(1523,118209782145162),(1527,139104395796656),(1528,309521584070576445756839034909),(1530,9297861653862831333457),(1531,1080981568514433113),(1535,1035947769452044381),(1542,869298094524981393),(1543,136355549724761),(1544,1117010367815032890),(1547,131947905425441),(1548,284755528844466903997535723542),(1552,56825306493165181198278796),(1555,9335052420824926757018),(1556,126456722890785),(1558,9335169515515353694236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2453231 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f4072826703f1 0x4a45d78bad0432 0x1aa435586bd002a 0x2b541c58ac70d62) (w 0x192c252419580ce 0x1bbc37481730266 0x11e453f84750df6 0x65425187410572)) (q (w 0x1a140be84950152 0x19c09585d90aae 0x4ae2ab8685062e 0x99c359821907d5) (w 0x26f407281f9007e 0x1a9c0948baf175a 0x29e20cac6b10d52 0x1d5446482678512))) (q (q (w 0x17744e18bad01ca 0x24e215cc07d13fe 0x1c6c46087830a12 0x1c6401084950b36) (w 0x187401082b90e16 0x196c2ec85b1032a 0x5f434285570256 0x1bb215cc4950152)) (q (w 0x270c46480e504ce 0x1b9c03e89ff0bba 0x17642d881950572 0x1a142ab812b0cb6) (w 0x5f424a80a90042 0x65658686e68257 0x1f42ee8bad168d 0x81413781e084cf)))) (q (q (q (w 0xae653d86590e36 0xae438683350e35 0x129432d861d04c2 0x1c2c365838b0836) (w 0x2a40ca82670e2a 0x4ac0d3817d092a 0x98620d84a4834f 0xae638a8bd50d95)) (q (w 0xc5e01085150f91 0x81413781e10f91 0x1f1c18b89bf14ce 0x1426054807d04c2) (w 0x81c10480d102b1 0x172c1568a7b011a 0x19c2e786130ba2 0x1e2418b87c6811b))) (q (q (w 0x1f143ba8129011a 0xe2c1c483850e5e 0x173c32886130a12 0x27242a586e4811b) (w 0x1044387847917ee 0x1b6c1c584a50946 0x194415c859b011a 0x5f409581a70b9e)) (q (w 0x1b22046c4950152 0x23437c8ad504c2 0x2a40d385cf0ca2 0x236095817d092a) (w 0x3463c4827d14cd 0x86410e87d51275 0xfc3af86ad04ee 0x2b74309839501a2))))) (q (q (q (q (w 0x1f409485cf1016 0x1dd437c886d0f9a 0x234187859b04c2 0x5f409582b901d6) (w 0x21d2068c4950152 0x1dd437c812906e6 0x27320acc0a901d6 0x2a6c0ac8bc9146e)) (q (w 0x5f405482b901a2 0x1254095808d061e 0x13e43c1878481a3 0xe2c38f866f0042) (w 0x2fc438d87210e2a 0x1c2c38f87150cde 0x18742ec819504ce 0xc3c0be80a90cb6))) (q (q (w 0x56624a812b011a 0x5640688aab0db5 0x5f424a808d061e 0x1244f7408d8256) (w 0x1264ca83870d8a 0x1afc1568a0509fd 0x199c0248b310d66 0x11945fa84730c4e)) (q (w 0x200430986510942 0x173c54d83870706 0x3ac0bd89950ba6 0x1aa435e86a70252) (w 0x1aec25e86a50d62 0x2a40be812b011a 0x291a024c067092a 0x2362cd84d503c6)))) (q (q (q (w 0x12bc16c82790b55 0x11dc15680d18eb6 0x23439887d10f1a 0x56603384651662) (w 0x8142a282d90f29 0x1f844538967143e 0xdcc0fb415982b2 0x3420bec5d310e2)) (q (w 0x1d9401f80030e6a 0x1f6c39987d308ee 0xe1c1c0804902b2 0x194454c84a10c26) (w 0x1254054817d0b9e 0x33c39040d180ce 0x2343c041598e36 0x56406887790ef6))) (q (q (w 0x19442508a9908ca 0x2b04010408d8b9e 0x1c2c4a988c901a3 0x28bc38641958152) (w 0x13d416f82050426 0xacc329869914d2 0x5ec0ac84791532 0x2a4046850b032a)) (q (w 0x2361c08049092a 0x23437f80d10df9 0x1b92046c3810092 0x1b4c53082ef146e) (w 0x1b72068c2050426 0x1b2436f80d112ce 0x1241c0808d0da2 0x75c52a86d2811b)))))) (q (q (q (q (q (w 0x34424883f5007e 0x1b2c0948979175a 0x12424a86d10d92 0x1c34598872081a3) (w 0x9bc27a818f12d6 0xb620acc1e115a2 0x814109870d055a 0x18740bd871902b2)) (q (w 0x566252865b0bb2 0x7840da82510ea9 0x13541088adb03a6 0xe44464802100e6) (w 0x2d1c0ca899502ea 0x12424a80a90e16 0x17642d880d10c06 0x5ee04684a50cb6))) (q (q (w 0x6d40dd826f14a5 0x1cc1088adb03c2 0x26540ba88c90042 0x5ec0ac86e701d6) (w 0x12424a80a901a2 0x196c2d886030bb2 0x1764285808d094a 0x125404684a50cb6)) (q (w 0x3461b1871a811b 0x69420f4159894a 0x26f409389d082f7 0x157c544809a831f) (w 0x656519878e8137 0x820d3c20d0f1d 0x149c0e141d3921a 0x1c6c0c087c88387)))) (q (q (q (w 0x1d0c01041818dfe 0x1e3c39a8aac83c3 0x167410680488427 0x1ab43f2855305c6) (w 0x1c6c5a680e90426 0x84e3bd821d0dfe 0x154c0bd812b0b39 0x99e106894084a3)) (q (w 0x2a6a13cc049034a 0x3dc1718995041a 0x9e442387af181e 0x1c6c0c082510f92) (w 0x49c10986df0ef6 0x1fba159c145027a 0x1ebc42c88ef092a 0x184c4de875b0e8e))) (q (q (w 0xfac30686050b5e 0xacc3c78735032e 0x30409382130dbe 0x4f437f871b0192) (w 0x1d940a2877b043a 0x1f6c06380c10e86 0xace0e187da8183 0x30615980c10041)) (q (w 0x1f2413b818711a5 0x1194208842f0fca 0x1c6c0c387c88567 0xacc34487da8573) (w 0x149429883e10606 0x3ec061871b0dbe 0x11744a888d70c9a 0x1282061c3b90182))))) (q (q (q (q (w 0x11742328bf701a2 0x30c3d783b90182 0xddc4e140d18eca 0x9fc2bd42ef8e36) (w 0xc743c782910a32 0x1f4c39986ff151e 0x1f24278877b08ca 0x1e3a13fc06713ea)) (q (w 0xa4613782910e8a 0x67c3f3803d024a 0x9fc613892701ae 0x1dec22e85cf0c26) (w 0xee4060895113ea 0x49430e829084ff 0x67c32d87e7007a 0x128c613892701ae))) (q (q (w 0x9fc4de82ef151e 0x1c6c4fa877b08ca 0x117406187af0f92 0x9fe1dc80c112a2) (w 0x3dc13f82cf0d81 0x11943e480d10e36 0x1ebc1dc80c108ba 0x2212068c7650186)) (q (w 0x634360878f007a 0x1f244fa80d70316 0x60415c89270dbe 0x254406881790e36) (w 0x3461dc80c108ba 0x119415c836305b9 0x132c36f427f8e36 0xee4060845d04fe)))) (q (q (q (w 0x303c3e487af0fca 0x204c16e427f8186 0x1bfc0c089790523 0x117423287c904fe) (w 0x1f943bd83b90182 0x30c3d7871b01ee 0xabc61387e684ff 0x1e3c0c685590e6a)) (q (w 0x119438d87c904fe 0x1dec1dc80c108ba 0x30e3f280c30f5e 0x14142ac8c270e69) (w 0x196c30e87650f1e 0x8da13fc7e505ba 0x34406142378e3a 0xa9a061c2370eca))) (q (q (w 0x1411c852109d2 0x3041dc84630186 0x1c7415f40c3800e 0x8c4061859b0772) (w 0x8f460680488187 0x1b7c01084cb045a 0x93c137885904ee 0xb240b240d18fca)) (q (w 0x5e40c084650f1e 0xdcc4e1849f1022 0xfbc2b685f706fa 0x16bc31e86570d0e) (w 0x3444f08601029e 0x30c06087e5181e 0x3dc3e480bd0432 0x34624a87af0e36))))))) (q (q (q (q (q (q (w 0x20dc0fb837504c1 0x16bc38d86df0746 0x1dea0fbc6570c7a 0x75c4e883c71076) (w 0x20401083f50b52 0x262c0e08205008e 0x1ccc053818d05b6 0x19e43e480c30182)) (q (w 0x27840a786130bfa 0x19c24a87af0e36 0x1b040c585dc814f 0x1e3c0fb802102f6) (w 0x278430085af014e 0x1ebc38d80f70f92 0xb9a053c565092a 0x1774360820d047a))) (q (q (w 0x17ac0db41f781ee 0x724185839706a6 0xfbc54984a1094a 0x16b4438865104b6) (w 0xc1c0fb85d30b9e 0x9bc07b82190fa6 0x8f443041f780ce 0x8c605e81790302)) (q (w 0x7de3d781f70041 0x5437f806d1841 0x56452f8a9b0fce 0x27d4116877b047a) (w 0x7dc3c782730dbe 0x15e420883370462 0x344053826f0af6 0x30c06087d30e66)))) (q (q (q (w 0x1ebc2cd80bd0432 0x19c38d87c9092a 0x1ebc27786de81a3 0x1d920fbc7c9031a) (w 0x164a068c0d10452 0x2a3c22e87c908ca 0x2dfa118c6c10e36 0xc1c16782070412)) (q (w 0x3dc03e82af1082 0x1c6c3f3878f0f92 0x5e41188c270342 0x1ccc00286c111da) (w 0x1d943bd80c10fa6 0xa1c37f423180ce 0xa1a11bc179033e 0xf443086ff0302))) (q (q (w 0x2f410c82370236 0x1c6c00280071406 0xce40d2827e846f 0x16440c087c908ca) (w 0x22c4613895108ba 0x1c6c07b82370fce 0x280c05e80c10462 0x1dec0658005000e)) (q (w 0x8a411d823d0eca 0x2d2c3e440bd8f5e 0x95c1b986010cae 0x264c3f282770b9a) (w 0x1dec3ed845d08ca 0x1d9413486df0f5e 0x30c06582190182 0x8a406880bd0f5e))))) (q (q (q (q (w 0x280c4f987da817b 0x2f40658005000e 0x17dc3f240bd8182 0x2f612080bc8197) (w 0x82068c0fb0655 0x8c6060822993a2 0x7843ed40bd817a 0x5f41bb883683c3)) (q (w 0x1e3c01f876502b2 0x1b7c0fb83cf030e 0x5f63e487af0e36 0x11742a883af0605) (w 0x215c1f541f7924e 0x264c6074237975e 0xddc0ac42398fb6 0x3dc505818d02ea))) (q (q (w 0xddc5c183ee84d3 0x3dc0ac827f86e6 0x6040d082ec82b3 0x62c360820d0516) (w 0x8e4134878f02b2 0x5f43e487af0e36 0x17c422e42398042 0xfb41f7839506e6)) (q (w 0x1d9407c81e0850f 0x2f40be823903c3 0x84e54782128473 0x101421780cb0565) (w 0x84c6138927061a 0x3445f386df0eca 0x8422e895113e6 0x8e41da87db0abe)))) (q (q (q (w 0x8c406180c1000e 0x132c3c740d18e36 0x1f243d7871b04d2 0x84e068849502fa) (w 0xc0a11cc59b09b1 0x249c23083450a0e 0x67c59242698472 0x9a40628121023e)) (q (w 0x303c053826f0afa 0x1406b82130822 0x1f6c0be859b0182 0x30c118877b043a) (w 0x303a053c0d1092a 0x8dc0ac878f04a2 0x3dc05386ff0302 0x1ebc38d877b043a))) (q (q (w 0x12540be80210f92 0x1f6c06880c30462 0x12540be80bd03c2 0x1fc44e140a781a2) (w 0x19e454240bd8e8e 0x1dec3d38a168183 0x11ec18f853a8187 0x19442b6856f0942)) (q (w 0x26542e985cf1002 0x19c20a40d182e2 0x78603385a68303 0x22ba109c0670b51) (w 0x19c17d423180ce 0xace033862684a3 0x18aa15cc0671115 0x19c2cf42bf80ce)))))) (q (q (q (q (q (w 0xbee03385a285df 0x2872185c06714e5 0x19c5b3431780ce 0xcae0338b68863b) (w 0xd5200ac0670029 0x19c1a7433780ce 0x603380008673 0xf12059c0670165)) (q (w 0x19c03c434f80ce 0xd56033894a80f3 0x59a0adc06702b5 0x19c223416780ce) (w 0xe1660b878e80cf 0x6b21c4c2930151 0x1254375415382a6 0xf1646b8700835b))) (q (q (w 0xb3a1e3c6cd1231 0x154c3a742cf8316 0x10562a9851487c3 0x13ba20fc03f0c1d) (w 0x1254198442f830e 0x73e29381ce8663 0x26f2076c3e701d9 0xfba223c0f70a86)) (q (w 0x19dc0ba863706ea 0xe0407587ed144a 0x2a421786e486eb 0x118e01f87950526) (w 0x282453c80f90915 0x11ce0108289116e 0x11de3da83630ed5 0x29e403980e502e9)))) (q (q (q (w 0x1f84144802108e6 0x129432d85d908ee 0x10443e78721092a 0x1e5421786e50ede) (w 0x1ed43f382e9082a 0xba63e78721092a 0x1b1c372817b0f29 0x62e0c58187031a)) (q (w 0x1f3c0c582e90fc1 0xbda0c5c0210e42 0x9843f0865b0376 0x3ac01f8795031a) (w 0xba41ba823285d3 0x1ed4372846304fa 0xfc3ca818d0fda 0x1b1c108805a8467))) (q (q (w 0x3e407e85dd0012 0x8ec53c42e981ca 0x84445043758e86 0x242e7805b0ca2) (w 0x63407c80fd05d2 0x6ec1ba803f0f2a 0x8411987e70fc2 0x62c03087cf0e42)) (q (w 0xbdc34840f9892a 0x13444d28ba50976 0x188c11085131642 0x166c1c08ac70422) (w 0x12543da80f700c2 0x9d43e78721031a 0x62c3f680f90ed6 0x195445181ce81fb))))) (q (q (q (q (w 0x73e252880f0ca2 0x1f3c0c6827501fa 0x3dc0c580610fda 0x1ed439080f90ed6) (w 0x3dc0e740fd892a 0x256a0e7c7b50ed6 0x8ce33281a50486 0x2eec3c042e9958e)) (q (w 0x26540e7812904de 0x132c3828a7505d2 0x1ed43b580f70f9e 0x2c2456d42e9841e) (w 0x23c434881b50bb2 0x2b1c28984d10ade 0x61c13b81cf0702 0x1e5410782e90dca))) (q (q (w 0x1f3c39087b501fa 0x12540c580610fda 0x1e52030c0f90ed6 0x2ed407cc6e50996) (w 0x1f3c3908187031a 0x8403087e681fb 0xecc22e40618fc2 0x87c17782b88317)) (q (w 0x13820e7c2570a6a 0x8e441a421f8376 0x154c4fa828f0af6 0x2b1c0ce87fc8473) (w 0x232447b419d8116 0xa5a174c78d0ef2 0x22026c295009a 0x47c09180d70076)))) (q (q (q (w 0x14a091c977033e 0x67c091800701ba 0x1d9407486df01ca 0x13c16c41238e36) (w 0x1cd45478197009f 0x85a0cbc77b0f1e 0x30a14bc1df07e6 0x12821f9c27301d2)) (q (w 0x18dc32b83ed1632 0xd3a231c6130c36 0x1294190800d08d2 0x195c087810d0942) (w 0x264402386010b8a 0x3a40c38a4904ae 0x3409a8066869f 0x5c441b84a1094a))) (q (q (w 0x17142d78657021e 0x214a006c0e9030e 0x89409a84690a2e 0x17042fa82ef04a2) (w 0x2b41e880d50b7e 0x43c08683270022 0x73c0594011830e 0x4d400b8469063e)) (q (w 0x5c441b84a1094a 0x170c2e385cf0cb6 0x239c2b782590022 0xd3c006868f0c02) (w 0x36213818701d2 0x46190808f006d 0x1c6a00bc211034d 0x29740cc83c70ff6)))))))) (q (q (q (q (q (q (q (w 0x66201bc1870216 0xfc2033c81d0996 0x129c2558ba70736 0x2b60338748811f) (w 0x3dc047837d02ed 0x223a047c4ab094e 0x8405683850422 0x841c282110442)) (q (w 0x10f43b640b3815a 0x1c60388a3a8217 0x5de390818d0f29 0x7ea0d3c4191279) (w 0xc5a0e7c4f3098a 0x25fc1cc85850682 0x181432486570d2e 0x73c0eb829b0c1a))) (q (q (w 0x87414784290a66 0xeac19983c5023e 0xf040bc80fb085a 0x8445d58bc301be) (w 0x8962358749070a 0x10a40d383b10a79 0x89416a808f1382 0x1c3400181370226)) (q (w 0x2b8c0bb82b1055e 0x30a41c280210422 0x1c1a58a9f0e92 0xaa4430810b0602) (w 0x2f0c06f82ff02f2 0x15344e441a79756 0xac618089f5044b 0x284051806b0011)))) (q (q (q (w 0x2aec5d58bc302f2 0x69c441431f8e92 0xf9443e8465024e 0xeac29982470476) (w 0x289c00483b7023e 0xffc0bb81d703be 0x37c0bc883f09e6 0x2f0c21682250852)) (q (w 0x1d2410888490216 0x2be40e742259756 0x3ec1d583330972 0x1540ff41cf885a) (w 0x47c01d82430012 0x15621680df023a 0x2aec02a80ff111d 0x8440bc8225039e))) (q (q (w 0x1563a48bc31756 0x4763a4838f063d 0x89612d88170ad1 0x2e22190c41912e5) (w 0x26dc3b2432783be 0x11942cb8a968683 0x138408085c8869f 0x1c6401081bb14f2)) (q (w 0xfc38682db04de 0x10cc40d43b1840a 0x9bc13987b30d96 0x84107870d05b6) (w 0x1c6c1d887090e32 0xec6102865b0c3a 0xe2c38d85ed0d51 0xec638a83b10946))))) (q (q (q (q (w 0xec454b8ae1069d 0x11b437382cd092a 0x125438983b1152e 0x12341b6434f8e2a) (w 0x2b8a1b6c2cd148e 0x1c3438d83b18592 0x1c2c232812e876f 0x99451d82df0552)) (q (w 0x2b8457186f30e46 0xedc38484cf0cfa 0x2b7c3208324825f 0x4bc57080210b36) (w 0xd3c24a871b019e 0x77c11d82f8819f 0x4be42f81bb02ba 0x26d44e442df8e32))) (q (q (w 0x1fd4386432586ce 0x234c37383470996 0xc9438f88e90066 0x90c1238af30e16) (w 0x2af41a7871304de 0x1c2406787210e2a 0x1aa2192c495099e 0x128c386838b0cca)) (q (w 0xd1c30e86570e8e 0xf0c03b86a10d3e 0x2bcc4b640778e3e 0x1da1b3c2a905ce) (w 0x1a0a03bc72111d2 0x1c241b380771182 0x1c6c01082df064a 0x33c55e87210e32)))) (q (q (q (w 0x166c3898715069e 0x264203bc495099e 0x25dc1b640cf81d2 0x11ac23287e71046) (w 0x1f8216fc4950f7a 0xd3e51d832597fe 0xd9e3de846b0fcd 0x77429c812704f5)) (q (w 0xb7c53e877b06db 0x1dc24a87bd0042 0xede13d807685bf 0xede1db81270451) (w 0xfdc4da802b0999 0x841e1c9d30783 0xb7c1e2c4d50b36 0xede03b83b70ab6))) (q (q (w 0x1eec4e984d50781 0xf0624a859b0042 0xd3c26a859b0785 0xf041db84650042) (w 0x1f2216fc49505be 0xb7e16f87c7078a 0x146c1fa832f0cfd 0x2a1a197c4a709ca)) (q (w 0x92c30485f30b5a 0x36c0eb83e50536 0xff40da800907f6 0x132453683ff0606) (w 0x14341978a11098e 0x1f343e785330b36 0x1dc3db813705be 0x23444248775043a)))))) (q (q (q (q (q (w 0x1d7c26784651476 0x1f1c3e48495025e 0x5bc36d40db8042 0x91c0438073012a) (w 0xc441f28a6d0402 0x100c1fe84b90982 0x21e097875f00ee 0x3ec17188f51321)) (q (w 0x1dc1d5833301ca 0x1254267821d05be 0x884197890282df 0x1dc24a84cf07fe) (w 0x16c25d8a6c865f 0x21c0b7832f0012 0x36c26b830301c6 0xb7c3e687cf0a66))) (q (q (w 0x87403b87b7026e 0x28ec46888490eea 0x4bc3af84cf08ca 0x843e387c9092a) (w 0x27fc0eb833a810f 0x275427d86bb09da 0x33e13b80ce81b7 0x36c04388090db6)) (q (w 0x21243ba8137043a 0x133c2328a3b11a2 0x1edc16f87cd00ee 0x1f2424a812f0ebe) (w 0x1e22043c0210f8e 0x12c37c82af0996 0x252019c21d0066 0x240c1c68249144e)))) (q (q (q (w 0x2b8c2d085730e76 0x1f3c27c86d5154a 0x33c36d88090066 0x133c09b821d01b6) (w 0x1d7c24a87b700ee 0x1d443c44033825e 0x212415d87cf0df2 0xcc3ba8af304ca)) (q (w 0x133c097875f010e 0x843e382df0f9a 0x221a019c7c9092a 0x14e4093863904be) (w 0x1b6a043c78903ba 0x9bc13e8887149a 0x21c3ba81370c72 0x8443c486bb00fa))) (q (q (w 0x840198205041e 0x1f343db87c70f92 0xce16f8077092a 0x394080828502e1) (w 0xcc16f8077092a 0x2e2c554865a810f 0xdd408080871542 0x6ec320844315ae)) (q (w 0x1dc24a859b0006 0x21e149803305be 0x20c404980390949 0x16d40a785bb0cae) (w 0xcdc30986190c36 0x61410e896305b6 0x1d741c5807d04ea 0x1cb43e087870d72))))) (q (q (q (q (w 0xa6a01cc1370266 0x7e410e88311212 0x18140b9807304ba 0x1daa049c5cf029e) (w 0x2b3c51d809584ea 0xb6c011859308ca 0x8e04986131166 0x8c3c3839304f5)) (q (w 0xabc59140238072 0x1b5419287e11166 0x21c25687df0f1a 0x1dc24a84cf0046) (w 0x83c108803305be 0x1fe43084023840a 0x9ec411894f0996 0x13f440481228073))) (q (q (w 0xfcc4c8891f0dbe 0x21642328367059a 0x208c3b28341002e 0xa4c267820d04f6) (w 0xcc01187bd026e 0x21e24a807705be 0x11941b38039123d 0x21c10b87bd04f6)) (q (w 0x1ef409b803305be 0xe603b84950046 0x6ec1ba826d17cd 0x8c3ed8039007e) (w 0xe610e80ce8047 0x9ea011c0230041 0x1eec36a8087864a 0x4bc049c4ad0fb6)))) (q (q (q (w 0xcc0118021099e 0x1eea067c49500ee 0x840678137025e 0x33e24a80770046) (w 0x292412b837709bd 0x100436c8bcf04ee 0xae206dc75d0f82 0xcdc212842108ea)) (q (w 0xabc4448a410856 0x9d43918b8b0a66 0x87406d84cb0f0e 0x1cb43de87c10eba) (w 0x4dc59681330f72 0x20e43a340e38526 0x2b8c3e141019242 0x48e08082a9055e))) (q (q (w 0xb2437b80150f85 0x48c3c381930996 0x1f043ae821d01b6 0x563dc872d0f7a) (w 0x36e51d80f90e09 0xd9c41182cb1771 0x119406d878f0dbe 0x3e619b815a81b7)) (q (w 0x16bc32b805f133a 0x48e23587390fb2 0x18344188b3d0535 0x1ccc07c415b8c02) (w 0x17c4ce8ae30fa6 0x56c2d786570246 0x9d408089910552 0x11ac10e803901b6))))))) (q (q (q (q (q (q (w 0x38c00a827b08da 0xb7c0118021019e 0xcc24a84cf00ee 0x1d9451d876a81b7) (w 0x36c56787e481f3 0x9ec232846b01f2 0x8406780e3002a 0x1dc16f80330046)) (q (w 0x95200ac495099e 0xb9c0fd826f036a 0x248414d82a903ae 0x8e10e86010c1a) (w 0x6ec0ed822705f1 0x29b455940cf90be 0xdb401040db895a 0x1e1c3a887c281c7))) (q (q (w 0x2344071875d0dee 0x16442482bb0586 0x33c0108af3121a 0x8401982df00ee) (w 0x133c06d8495099e 0x1b42067c021092a 0x36e3bf8bc70cd6 0xae41bb833702e9)) (q (w 0x16bc32b86690946 0xb6c0bf856a81f3 0x56e07c861b0d1e 0x1094210842b056a) (w 0xdc439188d30f02 0x1c9c06d84cb0eda 0x4d43aa877f0eee 0xb3456b40db84f6)))) (q (q (q (w 0x36c29885331716 0x36e3bf877304f6 0x11942358a3b0f01 0x9ec06d892a82df) (w 0x1dcc3bc812f02de 0x133c01080cf0ef6 0xcc16f8077092a 0xdc416d40cf802a)) (q (w 0x39432d83750c3a 0x5bc1c582cf0946 0x83c108876d0d62 0x1dec3b987790042) (w 0x5407180db840a 0x125403b82df0066 0x49c2c940e3819e 0x8440ee86b90a72))) (q (q (w 0x36c07187bd0042 0xb7c0198015019e 0x18e2071c49500ee 0x1f4093825f126a) (w 0x77435c87870a72 0x843dd8211041e 0x61610287bd0f82 0x49c12f80950c71)) (q (w 0x14e440c87e10d26 0x774567882f1476 0x83c010846b08ca 0x61407182050422) (w 0x33c019801501b6 0x8424a807705be 0x774162891c812b 0x8404a83671046))))) (q (q (q (q (w 0xcc00a80cf01b6 0x119424a807705be 0x268c2ca401581c6 0x8340104033859a) (w 0x9bc09b889c80ef 0x17ec17682a90eea 0x44c074807705d6 0xf1c36d8199007e)) (q (w 0x25638a817914ba 0x47a067c1791281 0x35c07d88090486 0x8843e4800913aa) (w 0x840bc87c714de 0x25406787491502 0x12543db8015099e 0x27a42998b7281b7))) (q (q (w 0x3f411c81cf0852 0x275457183030696 0x1f2434b80090c46 0x1f1c3028a6f0442) (w 0x33c3a480211242 0x4dc00a84cf012a 0x36c38a84950f6e 0x1f3c57187c8812b)) (q (w 0x1e2406d8095055e 0x14da04ac015019e 0x2a0404a87750582 0x1f1a04ac015019e) (w 0x2543af8021025e 0x1e8410887c8812b 0x25600a8021012a 0x2edc11682230545)))) (q (q (q (w 0x25400a800502f2 0x1b40fa809c81b7 0x2a741fb88090062 0x3fc01d811b048a) (w 0x2aec540800901ba 0x540bc87a1176e 0x2a02018c0db0042 0x5e4018866d176e)) (q (w 0x2ef2018c021002a 0x5e417580db841a 0x3fc01d824481c7 0x46e108838481ff) (w 0x25401080e30e92 0x202408f412f802a 0x2ec07e806d12ee 0xc40bc846508d6))) (q (q (w 0x3743a48495153e 0x840718a271502 0xc0a0c2c015012a 0x47c46e824713ca) (w 0x1b40c9c0c91012 0x125405d805302ca 0x3743a4803102f2 0x840718a271502)) (q (w 0xe120e7c015012a 0x12c0d383030cba 0xa3c4d1842901fa 0x3fc08f88dd0012) (w 0x374097874902f2 0x289c54f81371502 0x133c2498113043a 0x84071810b092a)))))) (q (q (q (q (q (w 0x2540e781850062 0x94c1c24185802a 0x8407181cf030a 0x6160978015012a) (w 0xeac07d80550659 0x197407f848f0012 0x1d240bc80d904a6 0x25401080e3025e)) (q (w 0x1c6c24a8bd3002a 0x3ec0c94055830a 0x2ec029816500da 0x5e424a80dd00aa) (w 0x38c3a48a810062 0xc600a80950042 0xd9401e80df0605 0xc7c04e81610a8e))) (q (q (w 0x1c03580830c42 0x2a043a4812f0062 0x25400a817901c6 0x84408e40318042) (w 0x8406d80ce80ab 0x1d2408d8020813b 0x2ee00a8095013a 0x1a8409b87b302a9)) (q (w 0x11ac10e88ad0096 0x3f408581130852 0xb34160886b0bae 0xaa4010823d0496) (w 0xc404e8a81153e 0x5424a84cf012a 0xc601882430176 0x5e40c383350dbd)))) (q (q (q (w 0x540188a5d012a 0x27401b86ca813b 0x5600a80950062 0x542af802907bd) (w 0x22e403b80ce8053 0x21604280208063 0x2a04404806d013e 0x1d2452e803b02f2)) (q (w 0x29743a480ff0062 0x1f1a04ac03102f2 0x5e407f409d9852 0x2ee018874914ba) (w 0x33e216838f0329 0x25452e87490176 0x4f422d40958062 0x2205dc015076a))) (q (q (w 0x5405d80db9592 0x2ee0188a81012a 0x135c186838f0679 0x297401e87c70f92) (w 0x8206fc0310e92 0x1d2406f838500aa 0x121c40484830062 0x2a0405d8a5d124e)) (q (w 0x202446e40558062 0x15407d80d7124e 0x2a0452e80bb090e 0x1f3a02ac0310e92) (w 0xf443440bb82ee 0x59206fc487124e 0xed443e80df047a 0x5e41a4800901ae))))) (q (q (q (q (w 0x1d245408a5d012a 0x2a0402a88510062 0xefa02ac0950062 0xc041b2836908fa) (w 0x1d240678a5c81bf 0x3241df40cf8062 0x5442340df81be 0xca404a831501c7)) (q (w 0x3fe018819481fb 0x6d444382a9121d 0xf540fe89d300a6 0xe3c10881130752) (w 0x1f2445b80e7026e 0x20c20684050e2a 0x842af80b303be 0x29740bc8015013a))) (q (q (w 0x3f402a8ba1088a 0x254004806b019e 0x39e01887491502 0x235c1d580df0605) (w 0x2f642068407007a 0x3f406780e701f6 0x297402a8179002a 0x33e01887491502)) (q (w 0x27206fc0b30f11 0x3245cf40e78062 0x35c25484090606 0x58207ec01501f6) (w 0x102408f80c90486 0x39c2af8179002a 0x652064c0d701f6 0x29404f80890422)))) (q (q (q (w 0x13aa044c1790232 0x1a1c351851b094e 0x104428784d10ad2 0x44c10e81950422) (w 0x10a405d853314f2 0x224052c0210062 0xd7c01780c90866 0xc0c222806d06d6)) (q (w 0x15404a80311346 0x12a407d8007019e 0x1e00a80e70abe 0x3fa044c43111b9) (w 0x140c05d40c989f6 0x200410885a10a1e 0x44c490860901fe 0x70c06480210e86))) (q (q (w 0x31c15484450852 0x5ac2088433024e 0x1c03680fd02c6 0xc40bc80890606) (w 0x157c25480fb019e 0x1d2406b801501ce 0x1e0188a810062 0x1f22044cb070041)) (q (w 0x20c45b40c792aa 0x8740eb80210226 0x10a4299804b1106 0x1d240c68137018e) (w 0x25400380091742 0x2ec22282af08ca 0x154017854f1346 0xc454080e7002a))))))))) (q (q (q (q (q (q (q (q (w 0x31c0598714818f 0x37c01880e7000e 0x31e0738031000e 0x58c0a685ed0141) (w 0x33c0bc80ff01ba 0x254003800900d6 0x31c01887491502 0x53423f40a180aa)) (q (w 0x2a040bc854702d6 0x46405240c78e92 0xc0c1b58749022a 0x10c44d189d7085a) (w 0x37e01884331502 0x27c041c0830041 0x5e4063802f01be 0x15422280e7019e))) (q (q (w 0x254003800900d6 0xc405087491502 0x1c041800880ab 0x20e0188749012a) (w 0x2a04035805706dd 0x275c05240578e92 0xb341ef80c900ae 0x27c08a81170232)) (q (w 0xc0c03580550106 0x2a043a484450012 0x28421684310866 0x2540188179000e) (w 0xc452e80e7019e 0x3741608160800f 0x2974540813f00ab 0x15e0188179000e)))) (q (q (q (w 0x15c004813b00a9 0x2974003809502f2 0x19c202ac0311502 0x35c46e8303045a) (w 0x24404813b01f6 0x1d2402a806b00da 0x2540188a5d1502 0x6405a4007800e)) (q (w 0x21bc54984a50632 0x262c0e0804701ee 0x278430086570c7a 0x195c1304019843a) (w 0x12da023c3810063 0xd8c130837306ee 0x15e10e825a80ab 0x1c3a035c015092d))) (q (q (w 0xc3c20883cf13a6 0xde42234083802a 0x1f041cd81370c8a 0x27e0f286b4812b) (w 0x166c0ee882f154d 0x1c32052c0210143 0x82055c7890156 0x5405487ad03e2)) (q (w 0x32627c8802818f 0x1c7a067c3811005 0x32206fc793085e 0x1c5c1f140c984fa) (w 0x203c32d85310c3a 0x9f4064838104c2 0x1702064c03f01be 0x35400980110b6e))))) (q (q (q (q (w 0x43c1f683ef015e 0x18dc23882db021a 0x234c407861d0b8e 0x14cc4d886910d0e) (w 0x9f4064806111f2 0x82008c03f01be 0x394075871906ea 0x1ac00a817d0022)) (q (w 0xe92008c083018e 0x134449f4013807e 0x18fc34883ef0ade 0x9f401081bb05ee) (w 0x1c543e687c701d6 0x20c06380130022 0x1ec4393800c8023 0x1bd422081370962))) (q (q (w 0xe6c31d8c1902a2 0x9841a98018801b 0x2c7c300865701da 0x1cb43dc875d0ee6) (w 0x15438f400d801a 0x19d431440198ed2 0xaec37687550252 0x1d94010889b058e)) (q (w 0x9bc13b88eb0e12 0x4402180190922 0x10a057c083002a 0x32600a80c7885e) (w 0x107a06ac0550ea9 0x2fc440786ed0716 0x83c1d8806115fa 0x1543b287570042)))) (q (q (q (w 0x1ac00c80c901aa 0x20c00a80110086 0x11c30d40c9815e 0x11e27c86f31006) (w 0x31e00a8011018d 0x1d5c06ac84f0041 0x32406380550eca 0x5400880430106)) (q (w 0xdcc0188600818f 0x185a018c87b163e 0x11c34a80610ece 0x11c427870c808f) (w 0x1c6c01080310e16 0x6405780c70e12 0x1ac24880430106 0x258a00cc011002a))) (q (q (w 0x11e43d821d06fa 0x184c47c86950205 0x63c2e985cf1002 0x9dc01080470eea) (w 0x6438a87cd0ebe 0x20c00880430922 0x99c0104011802a 0x660bc8a5d0332)) (q (w 0x11e26780118022 0x15d2016c59b0059 0x8d42cd84ab037e 0x1eb400a80a90dc2) (w 0x4c337842f002a 0x82009c011008e 0x4c3e3802d805a 0x12ac4d240138022)))))) (q (q (q (q (q (w 0x31e25586d4815f 0x82057c59b015d 0x1fc40c740c9831e 0x1a0444d40df8d2a) (w 0x843b184ab05e2 0x10c3b2842f0eae 0x19bc02a866f002a 0x5402180110106)) (q (w 0x188c18140e78026 0x1f429e86bb075a 0x8418285df096e 0x1f1c25580af0f92) (w 0x1f343af871504ee 0x20c023849101ce 0x5400980430022 0x1f22009c0370023))) (q (q (w 0x440098a5d03aa 0x1cc56d86a48023 0x840ba85dd0376 0x20c36f81891416) (w 0x60c36d80150dae 0x296c0ba40138022 0x1b3a023ca0b06c6 0x1b5c04180470026)) (q (w 0x60c36d86cb002a 0x82009c0110da6 0x1b2c0c480af94f2 0x540c1849101ca) (w 0x1b7c27c85730022 0x39e00980110da6 0x540c4826f015d 0x8453b86d0815f)))) (q (q (q (w 0x29042b682af0d22 0x1b8c0418533015e 0x622057c0110306 0x1840578015005a) (w 0x4c072849101ce 0x54365806b0306 0x1a32009c0110da6 0x1bcc401861b0702)) (q (w 0x84164877c805b 0x2be00880130dbe 0x1b2417081a30d49 0x129427b838b0042) (w 0x1b3c371815906c6 0x1b6c0ea86cb007e 0x5436b80af0dca 0x1b7c00980830022))) (q (q (w 0x236c5a940118022 0x166c4ef854b089a 0x82009c011002a 0x198c41e40af8d2a) (w 0x3b61ca880a81cf 0x54008821f02f9 0x1e243a5877481f7 0x39c01a806100aa)) (q (w 0x166c26a81e31272 0x3ac03580110106 0x3ec0be80150152 0x126a073c021002a) (w 0x115c29c40eb89aa 0x3ac28081dd1132 0x4c05289cb0042 0x1ac0738011002a))))) (q (q (q (q (w 0x1eb421787c68027 0x4e009878d002a 0x2964e884571569 0x4e009800f0021) (w 0x1eb43e3842f0f19 0xc2009c0150026 0x1c2c384849104e6 0x84075821f0e2a)) (q (w 0x1c4400880830e36 0xc6009870d002a 0xc601880130e31 0x1c6401880130e79) (w 0x82009ca5d0026 0x44018c28d07c2 0x39e009801502fa 0x77444d82c70119))) (q (q (w 0x8410781c5051a 0x20c03587db0f8e 0x39c009803f0022 0x288c24840138032) (w 0x66008801501ca 0x11c01080fb0d9d 0x20c36f84d50032 0x5436b86d30022)) (q (w 0x102c36d80130d96 0x6600986dd0026 0x1b3c041803102b1 0xfc00a86cb0dae) (w 0x1b6c00c80110746 0x4600986dd0026 0x207c0a281470839 0x14e2009c05913a2)))) (q (q (q (w 0x660ee8171024e 0x1aa2018c2d106c1 0x1c6c1c589670422 0x19424940838702) (w 0x44010849700cb 0x194008408d802a 0x8442ee86b080cb 0x124c072805b1416)) (q (w 0x2a4608877b06ea 0x840dd8003002a 0x106400940e78022 0x89c140839e8027) (w 0x39e07380eb8022 0x18403982af1081 0x9b456b82050406 0x1904072805b03be))) (q (q (w 0x441ba84930886 0x1dd202dc59b0376 0xc02d80e703e2 0x39e00a84970042) (w 0x2744093880d1635 0xaac35b40fb83ba 0x3d40f082ef0366 0x18742ec898702ea)) (q (w 0x129409881330cb6 0x7e4357838b0c22 0x332081c7250ec2 0x91c11d83e5089a) (w 0x42e1d7801101c2 0x1bb42d08bf100c1 0x47c090819f0132 0xc0c00480e10216))))))) (q (q (q (q (q (q (w 0x188c1108a6f13aa 0x10c00881030422 0x10ec0728035002a 0x1d5c3b280fb0eaa) (w 0x843b4875f1102 0x540738043092e 0x3044023876c8133 0x3dc02340e181ee)) (q (w 0x42e00a80fb8086 0x28b4438837307dd 0x1e4c00c83630ba6 0x125c01080130216) (w 0x39c021809901ee 0x22cc0304013802a 0x184c51d80310217 0x17442e784650c0e))) (q (q (w 0x1b144e18963059e 0x1f5c10e80f704ba 0x2182086c4190fca 0x249c06e8009053e) (w 0x5040cf8303021f 0x844311822113aa 0x8dc38187e5021a 0x8420884190f26)) (q (w 0x87407b84970022 0x39c021801301c2 0x28b2009c099002a 0x1e4c086c36304fe) (w 0x26407b801301f6 0x4e00a80e70086 0x6600c87f10d29 0x1840a786130de5)))) (q (q (q (w 0x643ba8889163e 0x1f343c488870f92 0x10c04c80f70026 0x5424b802101ce) (w 0x280c10f826c8027 0x6ec5048a79089e 0x274a00cc0110512 0x3dc21d877b0822)) (q (w 0x5402187550eda 0x39e4e987648133 0x28208ac0470069 0x7745ab4117806a) (w 0x284208815913ea 0x640218099022e 0xa00cc011002a 0x5424b802100b6))) (q (q (w 0x178c04f804e80b7 0x8e4134834d024e 0x14a413882af01ba 0x184444826f0af6) (w 0xe2407b801106a2 0x29c00a859b0f1e 0x274c3c782370dfe 0x87400a838901ee)) (q (w 0x104c20b80e70032 0x5400c83890822 0x27e01a80e68133 0xe041c58ac30d65) (w 0x3dc0238363094a 0x641c48099013e 0x8400c805b002a 0x660098015092e))))) (q (q (q (q (w 0x270c157821d02bd 0x1f43ba80610ebe 0x77448f828f0686 0x81426686bb03ae) (w 0xac18d8b5709f6 0x10d44fa83db0872 0x1f2426a89d3086e 0x4c00c87a90f12)) (q (w 0x125c00880210b36 0x8544744013802a 0x195c2b682dd0a62 0x1a5430b861b1002) (w 0x106438680eb0f66 0x6600a87110e3e 0x23a403082af0bc1 0x113c56b84f50432))) (q (q (w 0xa042218641064e 0x2a3454884a70926 0x54008859b0376 0x2b84016402b8e16) (w 0x5438884190e36 0x1841578866805b 0x1ecc384802d11d2 0x106400c870b0056)) (q (w 0x1c6c388870d0e3e 0x28ec0854019802a 0x196c10288270c3a 0x12941ed843916ae) (w 0x104421b843513ea 0x6404188c113a6 0x4c386871b0e2a 0x440108015092e)))) (q (q (q (w 0x2a40f68b8e8027 0x14e200cc011002a 0x2a0400a84970286 0xae01081dd0026) (w 0xb627184e909d9 0x278c0da84d10449 0x2ec299802d1522 0xebc2308071021e)) (q (w 0x249c0048303027a 0x188c0a0822113aa 0x63420c8385002e 0x5e400880210b36) (w 0x5416a80f7092e 0x2a040468113043a 0x4c01584450e92 0x2694208810e802f))) (q (q (w 0x4f41d78461005a 0xc4c49380090606 0x188c0a0822113aa 0x5c44387c90422) (w 0x125c046811301ee 0x5e400880210b36 0x1d24540801505aa 0xd7200bc0130852)) (q (w 0x441c284d50636 0x274c18d89f48057 0x44010802b0f92 0x5e00b80130e92) (w 0x1ecc07284191349 0xb415880cd0852 0xebc4308461047a 0x2418180d7027a)))))) (q (q (q (q (q (w 0x8844ea8313124e 0x84431181410226 0x166c24b871b00ca 0x2a0400a82d502f2) (w 0x5c00987150e92 0x10a009c0110042 0x4200bc0150032 0xae5b580198926)) (q (w 0x1f7c20c80fb0ec5 0x2dac00b802b0f1a 0x4c2568015092e 0x5e00987c70042) (w 0x20d2015c0f700ad 0x292016c57b09b6 0x20a435f4047895a 0xb42be40578ec6))) (q (q (w 0x442cd828f13ea 0x5424b80170bbe 0x4c3ed8013095a 0x304449e8780802f) (w 0x1c62016c0a90ee6 0x2f8a00bc0170026 0x4c614405b81ee 0x4e00987c7002e)) (q (w 0x5e07b80950efd 0x298a030c2330021 0xe6c3af88810762 0x54009803f0086) (w 0xb8c55189ae80cb 0x10c1cd806501ee 0x24ac00a8013007e 0x2e64171877280cb)))) (q (q (q (w 0x4ac49580650eba 0x1054107806107f2 0xfc00880150996 0x25143bd40658026) (w 0xbb413786ff0eca 0x44095820d034a 0x54009803f0086 0x20e265801080e3)) (q (w 0x1cc00f82fd0241 0x2411f864f004a 0x49c22b81471536 0x14e410687530542) (w 0x77454e83f90576 0x194035808300e2 0x1e8200fc0130022 0x7c032c17904ce))) (q (q (w 0x1aa00fc0210026 0x4c26580610092 0x7c3ed40498022 0x11c01040498092) (w 0x7e00f804900d6 0x1c8420c840f11a5 0x64438f88e904de 0x8340d2817b05da)) (q (w 0x1c5426586e70256 0x4c01f804300d6 0x44010801f002a 0x11e010801300ca) (w 0x11c15d87e315e5 0x4e00f80130042 0x7e3aa85bd0efd 0x2d2023c291141d))))) (q (q (q (q (w 0x9642528319003a 0x53c32b83ef1526 0x186c2c184750266 0x21742ac85d50c26) (w 0xbd2024c275055e 0x84455c40618422 0x2dac1dc800914ae 0x4c2cd84ab0a7a)) (q (w 0x4ac032c06b0042 0x4c007801100d6 0x5a42ef806e80e3 0x2dac22a844b0a56) (w 0x12ac29e80650d02 0x37403580210026 0x40c3b440658022 0x2a43ab87551102))) (q (q (w 0x3c032807080df 0x2564362400f8026 0x62032c77f0e3e 0x1f6c00cc21114de) (w 0x1ac00880210256 0x540c44071801e 0x256009866e811b 0x3c04a808d0f19)) (q (w 0xa5c537408d8e92 0x124c41088510692 0x1ac00880210502 0x84038808d0032) (w 0x1c607b80b08033 0x10ea024c4190091 0x5405487df0832 0x2a400980710f1a)))) (q (q (q (w 0x1ac00c800f002a 0x3c04e80130cde 0x1e32046c00f0f8e 0x1c40078411022a) (w 0x4c00a80a90032 0x4c069401580d6 0x27404680150022 0x1f1c009866f001e)) (q (w 0xc842ee400f801e 0x108c3c840158716 0x14e422a85248033 0x4c2cd822f105e) (w 0x4e01081dd00d6 0x3a013c0270f19 0x9e4010400f8026 0x46007806b0022))) (q (q (w 0x4c0088083001d 0x465c987d6801f 0x14ba009c00f1435 0xabc490406b801e) (w 0x20e3c987690fda 0x2363e6853f04f5 0xe6402f842101f1 0x5bc2e786570942)) (q (w 0x1ddc37986130c36 0x10840ad405f8e4e 0x234c15a8135084a 0x14cc235842b04f6) (w 0x1d541b8805f0f02 0x1ddc393876d0efe 0x2b3c13d405f8eea 0x28dc13d40958f9a)))))))) (q (q (q (q (w 0xcc218854e8133 0xab436d80a90df2 0x1d7c0808039011e 0x3c09b86d50132) (w 0xe404c87888073 0x4c02f8137012a 0x2a1c0e380188073 0x48c30d860105b6)) (q (w 0x9d408089910556 0x1ce43ec876b043a 0x6609b827b08d6 0x1d7c047c2af0201) (w 0x6609b80190f9e 0x1e5404ac46b04f5 0x23400c80998f12 0x4c02f81370072))) (q (q (w 0x844140815c8073 0xdec1bc88fa80bf 0x44c07b86470892 0x10a41cd813700be) (w 0xb543a48a5d088a 0xe60108039000e 0x27e3ba80e10151 0xe4035875507be)) (q (w 0x29601c80c68143 0x2563af80950ed5 0x1f3c06883df12c9 0xf7c05440b18fb2) (w 0x2c2066c0f7016b 0x9d409b80cd1472 0x29404680950132 0xe403580a1026e)))) (q (q (q (w 0xeec0628244811b 0xbfc2c6803d0a7a 0xec06281088133 0x1f2c5d98125023e) (w 0x12ac04c853d01ba 0x1c0bc852714ba 0x2343a4806b1502 0x26c01940398072)) (q (w 0x3945cc81b50dee 0x181458f8a8707d6 0x8743798613029e 0xee007875d04ea) (w 0x54c185832b02cd 0x40419183c90d32 0x219c215861501e6 0x217444482af0ee2))) (w 0x9d401d87c30a66 0x1ee439680130eba 0x1dc7c10ee6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,222846737750257574251306500102),(1,15503646784),(3,1761313),(6,163143958738434756716927394128416786034158370822496278),(7,223),(8,206724829847640),(9,1892535),(10,36573585103523594035707921),(11,5030577379782221039558510847983647),(12,5111617866868770029597560515330079),(15,74961444560395733250048058),(16,174),(17,1059735010793124028277760385050),(18,102816082485383),(19,1927667097238200351),(20,1040451375119589511),(21,93695994163116321102151711),(22,623996741244392054277911879738),(23,121510666362994),(24,777461104978174314382530895921),(25,139104395788445),(26,14564114486),(27,6509830169),(28,614091105789558050095920537631),(29,41210956502041063582311633309153886239),(31,1581239),(33,14362787926),(34,8486502173637977514081),(35,2454411750218125035474440857845791),(36,1393961288191071237026515345867653634431639574),(37,309521584070553912365539541018),(38,1414163272303001611),(39,284745856294081232413839851546),(40,114852565094406978030247963),(41,544759510679549847462585991314),(42,29319698144455136666443801),(43,86446682424454195242598431),(44,1116995523670302840),(45,284753715345052498620269723679),(46,52177188857032322765828607333389271099),(47,8892371075658985709713),(48,1085497266796880017),(49,1139543212044009646),(50,5030498138926170159213951238488078),(51,106112536551457),(53,1499250),(55,41210408780412770368950263904909656095),(56,66195551632414177451302935),(59,12953460881),(60,963203790936997240536834424849),(61,126453501124623),(65,6369300612286909530330409959120922),(66,9731956871),(67,623991301077676815057850458138),(68,132502560841867),(71,309521584070432314625576140826),(73,69521277926224600519401498),(74,76169041660421723335680026),(75,114852565094406981989965883),(77,8523395679382079324310),(78,15436611617),(79,614082944101285424735499583519),(81,62870636662092568835793031),(83,16107921555),(84,14362820694),(85,9150449851754152353856),(86,9664471073),(87,1441254689458290720),(89,1040437076837539873),(90,127006076190806),(91,916182631476738772719704391764),(92,62478746290120709115673485226734583862),(93,138551351017505),(94,299607786041985620508739362830),(95,1040434330005020807),(96,126034796857414182844719159),(97,4868318102952822942996223997763606),(99,1139543212379816050),(100,10552379831124628865055),(101,1135043461646295155),(102,8523233494260357783575),(103,596758430023418982762189094944),(106,16174817467),(108,139104395960353),(109,8191345281052122955910),(111,463042468407366596429923745823),(113,1892567),(118,63774084003459423694667790),(126,40878223535354050572792192319597207697),(127,1966113),(128,299616248522722925113529073690),(130,1108003718115483783),(131,4503237210805494513561964932472890),(134,299610809205206481662254506006),(136,72846525437937515333279914),(137,12214255649),(150,136349643120727),(156,19647221500728248306376718),(164,102265051635847),(165,119857237680263),(167,3383607),(170,1072109273214080734491128037431),(171,1085494518487900274),(172,72539128241592649791045663),(179,517249969361716922252418954640481151582236),(191,472917546581196834),(192,14942407690241203429452),(196,8486466144836327309343),(197,8191345281056015335538),(200,1139516820342177937),(202,16107700257),(203,72542633564357355266039856),(205,1761394),(206,623959260079304414858322509841),(214,986407080079573106),(215,2900067),(217,1819509227992186914),(219,161630893957126),(224,26296202859679909463449614),(226,1035927981665935530),(229,1139540462795399282),(233,12550799502),(236,163830185680906),(240,1823976541990764550),(249,222104033484806),(251,549711574027440012797687259251),(252,819734300642762767),(261,3689569515315591921680),(265,1841990940500246534),(269,792729752825061391),(272,1040428282691068039),(276,1532058),(277,12282388594),(279,12550824050),(280,1012721393541430119660534218762),(296,1805998431794724936),(302,1116971880478400527),(309,930967482795600556192342310946),(317,3579082731495297900570),(319,26599578129812475840028694),(321,15503966322),(323,7140254998575722545461342268743702),(334,8080525187430506422427),(335,66499000725603519577538694),(338,8043627195683057139855),(345,1824012830304206920),(348,1747451636638908488),(351,1837523629186318408),(361,4503237210804313755287719671758870),(362,14362001441),(366,12987052816778924843040),(369,3914940843157395123115444261830678),(370,986406528108871734),(372,569510453373507818604376440864),(375,1751918947952836614),(377,16711925874),(381,1769933346462318598),(387,436896997509955606),(389,15089702383366206349318),(395,490938543972614188),(398,14942425704640249831496),(402,1135033564565086301),(403,129757070352523),(405,15053106169082507141192),(408,986406529921056882),(410,16174817440),(411,14351814606019314769930),(412,14351832620417824284678),(416,1080966177365057587),(419,1116976276981882910),(426,2535548817784198423395765091368994),(427,139104395591837),(433,13023797680638599102495),(440,9150449853955188408377),(450,131954281029665),(455,132505379938449),(464,7505328435577908255056601729613842),(472,139104395731120),(473,120410953375858),(476,120410684416114),(478,96768433021074),(479,981901281160478835),(486,26599578129812475840028698),(489,9298023790046486437952),(494,9150287688076464742427),(500,6973589919925296857224),(501,11584848044704326213661),(505,4868318102952822983528620644098073),(519,68725718106141),(522,1121528813870129327),(527,1085473623604903952),(532,136352327729185),(533,37783211921949166198521888),(546,105565598990369),(553,12618608874393092939858),(561,6511203194343999572902320936321046),(576,1139543212379824242),(578,139104395944141),(584,117659959230487),(590,8523395679932774531207),(598,15436898419),(613,12953297049),(617,197919140020264),(622,85221816000646),(632,16712130674),(635,106390084357094681826557981),(654,13651113095329869389874),(657,16174817457),(658,1108019662846050418),(662,864791192133902366),(667,12617998512),(670,15503868018),(672,549711876443429936478341513354),(674,1135012671697158205),(676,9335174027361318961352),(679,69823657419017042332819571),(684,299610809352780439751368302624),(686,15839543483),(688,4888632709881555368296136372732039),(696,309521584070535900715809177632),(699,37782916774043986778521632),(711,9335151512111961055408),(720,139104395854000),(722,1747451633954258978),(726,3449143),(727,3514655),(728,3547451),(729,1860050425496748082),(733,3481873),(742,36574249186331140179812377),(743,3383583),(746,19647258430245742634549270),(748,3547423),(749,1769969632091111458),(750,1288047087694561297),(751,132506319544525),(753,8854815499535557951528),(754,1085497268072161425),(758,16174686353),(764,16711901399),(767,14698602610),(769,3547447),(770,3383611),(771,3416379),(776,436897544447148049),(782,3547457),(783,76473634974199130816659657),(786,8117414157133615939737),(790,3383631),(791,3481935),(792,3187027),(795,3383639),(796,19647110820264355939172366),(798,3514711),(801,11843354666614263267366),(806,986406526230118514),(811,3514721),(818,1085473625417654417),(823,933918),(825,11812552870),(828,3416435),(829,3449203),(830,139104395132958),(837,3088737),(841,138548129792015),(844,3416445),(845,777502511240898437642916806682),(849,3383667),(859,960738188240665845361017094161),(865,6899870498173819601010),(874,139104396001498),(889,96723400707105666021908512),(917,13909362977973501091862),(926,15503081502),(930,11806479192865622130720),(931,11806461178467179749408),(932,12886081569),(934,8191340768109532520602),(936,309521584070553915114050027549),(952,36574286156377732552253472),(958,1139543209829433519),(976,1179681),(981,139104060137642),(985,1116998272918429726),(991,931007081019790585770514645048),(1006,6288161053426657768778425201737759),(1009,106114751782942),(1012,1139537714217492667),(1016,2629919),(1017,490943489627193378),(1024,3449209),(1025,596758433233301074223644999712),(1026,1085473625417687185),(1027,1139543212044017839),(1028,119311441690777),(1029,26599578134303431016497166),(1031,36574286124865180886564896),(1042,1080969474154668091),(1048,11437526296992653131814),(1049,11806479192865622130736),(1053,309514328670813196232205615135),(1056,19647258394216945615552526),(1058,309521584070576447957808676896),(1059,15503966423),(1061,2892097),(1062,1445708812874547232),(1068,1117024661869609017),(1069,102814874558598),(1070,96718677800160054364004384),(1073,29319845722916825407553568),(1074,36574286156372784414244886),(1075,36574286084320138514333728),(1079,284752808613717738307371589654),(1080,3449175),(1087,139103053766856),(1088,1117010367546597430),(1091,1116998272918749241),(1092,309519768837001462063827255318),(1101,1085473625686343855),(1110,14020088512500852293692),(1112,9335052420824927109274),(1113,11806479192865622065184),(1118,1121531563320475849),(1119,19647110820264355939139598),(1121,981870487116439579),(1124,126456320720923),(1128,138553096110173),(1130,2332704912893443004169322554933270),(1131,16577650802),(1139,13872496542762679066649),(1140,1135043453391888414),(1145,1441255788969918496),(1152,15167873163),(1153,1085497266260017296),(1155,139104396001450),(1157,1085495067169652907),(1163,16712130787),(1165,1532075),(1170,1085497268072218825),(1171,121510733349021),(1172,136905775481002),(1173,981886983817388059),(1174,1693481561116835896),(1179,9150670557827942711496),(1185,139104395944153),(1190,9076798001593970139286),(1195,3288653839),(1201,16926990841650492131688462),(1208,16443203754),(1210,29319698112917294823981070),(1217,139103389311181),(1219,11806461178465904492561),(1221,26296202859679909463449626),(1224,16926990841650492131721238),(1225,16711999710),(1226,29319698112917294823981078),(1227,26599578080272879938953242),(1230,1585333595798052896),(1242,136903762043084),(1244,12550717582),(1246,10551929453568162258970),(1247,58035302232911941988392974),(1249,10551929453568162258958),(1254,871585959133831136440144814112),(1255,1711502556964552764),(1260,616568496988527867829474181320),(1261,136355549880537),(1262,309521584070576447957741568032),(1264,11437373169657520209951),(1273,8523382168583801094294),(1276,8043618185727237677083),(1286,74357424408490929508499590),(1287,86441553801713007995387935),(1292,916151799441142539984130727986),(1299,118207768879242),(1300,1445724207648178236),(1302,12987052816778589241376),(1306,16980475997),(1307,16980516957),(1309,16980517084),(1310,968374537145409671),(1311,12618090910408166268950),(1312,309521584070535900715876286496),(1313,12550815898),(1319,134703127953568),(1320,16711925943),(1326,12886147105),(1328,4612122915974116933661),(1335,96768768483467),(1336,102816082509963),(1344,12886179873),(1347,11437499272096421175334),(1351,131953878859803),(1358,12550873258),(1369,1017933375103950986),(1379,1134986279256858705),(1380,999920078253432971),(1386,702640713217220636),(1387,139104597450940),(1393,139104395690160),(1396,37781108803955435071840270),(1410,1085463728873414798),(1421,8080516174183870578843),(1423,11437499272096421175318),(1431,139104932995260),(1455,869298093920878737),(1463,161631497936902),(1474,139104395591761),(1480,139104395944093),(1488,119859653066785),(1494,10551803340134145040398),(1506,9150566947541339070491),(1510,9298275989428407902297),(1527,139104395796656),(1528,309521584070576445756839034909),(1544,1117010367815032890),(1555,9335052420824926757018),(1558,9335169515515353694236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2453231 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d7406680490169 0x31c3db87c300d6 0x1e1c3e08ba10076 0xe439687b90ee6) (w 0xee007859c8073 0x6ca024c0e30151 0x78435b89870556 0x8242f1408d85de)) (q (w 0x1f43088639084a 0xefc1ec80528133 0x157c204854f01fa 0x5aa029c00f033e) (w 0x13f40368599049a 0x1b040cf80531012 0x119423384690132 0xaac07280a904f6))) (q (q (w 0x262c36f82a9104a 0xd041f981010186 0x1f9409b876510b2 0xe43f280190072) (w 0x1f2401c80130ef6 0x6601c87bd0072 0x6600c80390329 0x262c2e885670181)) (q (w 0x1e3a029c05b141e 0xa0a00cc0390032 0x6600c8039801e 0x1b61c184750945) (w 0xc0c2c783d71161 0x3c2428ae317de 0x2674185832a8133 0x128c35586bd02e2)))) (q (q (q (w 0x20403e85cf0cae 0x2104309861b06ee 0x1622050c2af1166 0x174434c85870fe6) (w 0x28ec23284a2814b 0x2c6379861b0cae 0x128c1bf833f020d 0x10343168657060a)) (q (w 0x394309861b093a 0x3c2af88bf05b6 0x128c345856a816b 0x203c212835502fe) (w 0x134c18e86668183 0x3043b8842b0187 0x109405a82070412 0x14cc407809f0822))) (q (q (w 0x1c9c3bb80190f02 0x1f41b887550efe 0xe2c05887750716 0x1dfc3aa87750d62) (w 0x30b451d40b18026 0x2d6362825d0272 0x1bb456a884d0de5 0xab42cb84650912)) (q (w 0xca060c4f90552 0xce1c08ad5124a 0x2eb40198a350945 0x4040b682568067) (w 0xcc0fc821d04ea 0x186c2e7814f0cae 0x13e406082d90c26 0x2e444df4033816a))))) (q (q (q (q (w 0x4c01986bb00fa 0x13e448182050162 0x1a2019c019090a 0x24403685b903d2) (w 0x16ec32b8337052a 0x186430d81330c0a 0x22cc03288410c26 0x8741c58139055e)) (q (w 0x1da4362825d0fda 0xd6c25140698e6e 0x16ec32b82bf0122 0x186c21284210616) (w 0xb6c0ce80f30c32 0x2b1c13a8639117e 0x1dac39c87d90d8e 0x8c432f80b68123))) (q (q (w 0xafc15981b10c66 0x11c4259831704a2 0x161c036899d0266 0x1a6432b8173115a) (w 0x185430d85cf0d46 0xabc29988b30c26 0x5b405040918122 0x2440fc8693011e)) (q (w 0x1a600c843f00d2 0x16942d7833700f1 0x82410380310c1a 0x7640f085ee80f3) (w 0x20ec050c0f30123 0x4cc09880791112 0x1fb410e820700ca 0x1cdc3b486c504ba)))) (q (q (q (w 0xed400440658fae 0x104424e80798812 0x78402081330c22 0x3bc079855f0366) (w 0x7044b180a901ca 0x87413a82070412 0x1dac39c87d90d8e 0x249c06d40c7801e)) (q (w 0x1274204830d076a 0x336007855f081a 0x2eb407286ed00de 0x81c10480a50bba) (w 0x6439280350d5e 0x14cc05882af0026 0x79418e81b280df 0x12c40e883230356))) (q (q (w 0x1dc441d8a410856 0x14cc037821d04ea 0x19400c80c7055e 0x4c058803300d2) (w 0x23c0b6888880df 0x1bc0fc869304ea 0x2c4019806900ca 0x1a640b340658026)) (q (w 0x1a630a83c90646 0x2ba4520842b0ee2 0xabc299821d10ba 0x1f3c3af888700fa) (w 0x1943e287cd0d76 0x6421f80b10066 0x21fc51d40338026 0x2da032c4f90bca)))))) (q (q (q (q (q (w 0xacc15c865f0c62 0x15b4036899d0842 0xf9c35188010cae 0x27c30986170c36) (w 0x1ddc00c843f05b6 0x1be3bf85330eea 0xe9c004838f0145 0x402089f3076a)) (q (w 0x10fc2a282b7033e 0x609387810e4e 0x1dc421281d10185 0x1062998a410856) (w 0x84c051c32b0945 0x40b9807f06ee 0x3cc074899d0da2 0x174c32a80e501de))) (q (q (w 0x71c2b5880110ca 0x22c010820b03a2 0xad410287270eee 0x1bc04f80410f02) (w 0x1dd403287810a66 0x1ddc3bf875506e2 0x601980130032 0x2041c3830906fd)) (q (w 0x6bc32f81e1063a 0x117c1ca833f0a3e 0x1be007846508ba 0xf2c0f58387062d) (w 0x218c2c485770946 0x195c14a806d00de 0x181431686a30d32 0x186c09381330262)))) (q (q (q (w 0x22cc02786130c2a 0x162a027c2af043a 0x19ec34b81ef00de 0x1824302820b0c5e) (w 0x8740e680310c16 0x4c40998127055e 0x22240f280a080df 0x4cc098806f1076)) (q (w 0xe82037c04f043a 0x198431a8471035e 0xddc07782130946 0x5c44de807f0102) (w 0x16bc32b867b02e6 0x1bc041860d0c12 0x1fb439b87d7087e 0x2da037c769043a))) (q (q (w 0x94420c865f0c66 0x267423880b9063a 0x200432b88ad00da 0x185c30d86a30d32) (w 0x14cc3b086130c2a 0xddc18580a28107 0x2e416e40818102 0x39406680a91102)) (q (w 0x4a4376808102ea 0x195c4008299133a 0x1a7c34e85d90b62 0x7bc0f285870d42) (w 0x22cc3a281cd0416 0x1dac15785330106 0x10fc3b08725006a 0x2b242a0874c8103))))) (q (q (q (q (w 0x86c34d4083801e 0x249c04181270c72 0x39405487050136 0x2c7c4f083eb036a) (w 0x184c0a786051062 0x3c13a821d05b6 0x128c23286248137 0x20a04fc19f06ee)) (q (w 0x394206830d124e 0x2f342af809f12c6 0x267413587bf0822 0x18040a786570d0e) (w 0x82c0e881c7150e 0x87404582a90556 0x49c3ec873904ea 0x20e00781290e0a))) (q (q (w 0x71c0f281e10365 0x20c458f82950036 0x1d1c309814f0c0a 0x87409981310106) (w 0x6e3ec873904ea 0x5cc34d807f0121 0x18042fe85af0c0e 0x3cc10581c7150e)) (q (w 0x4044c882ab01de 0x1ce43ec809b0036 0x87401082110116 0x84c195401b84ea) (w 0x6ac07984250962 0x1dc421581330262 0x23c41d88891482 0x9d400d82af0a66)))) (q (q (q (w 0x1940378081043a 0x4c019808b0002 0x4a4034401b8032 0x217452087710856) (w 0x221c1578533011e 0x1f143e687cf0ebe 0xcc00080650036 0x600c843f0026)) (q (w 0x24b4266401b8ef6 0x12742af83110822 0x2c7c4f080e50152 0x840a78801037a) (w 0x2b2430986170012 0x29c0cb82db0912 0x2dbc4184033801e 0x6bc28f867f0c06))) (q (q (w 0xc2c0f086610bd2 0x2b241ca80090016 0x4c45478c270912 0x29c39981270266) (w 0x276c266400b801e 0x240de8311093a 0x3942448ac90abe 0x264401088250152)) (q (w 0xcc00581011316 0x29c1a0876510b2 0x4c00787e50032 0x102005c01b0002) (w 0x21643f3804f055e 0x1f9439987d30eca 0x6c00080190026 0x600087c90016))))))) (q (q (q (q (q (q (w 0xce407a80ed0a79 0x600080388017 0x106442285590ed5 0x49c1e689948037) (w 0x2a420c80f705a6 0x64001875701c6 0x3c00087890f26 0x289c2b080788067)) (q (w 0x196007855f1012 0x2a420c80f70219 0xc3ab80ab00ca 0x6401983450692) (w 0xce00087890f26 0xddc15c800b132d 0x28b4036847106e6 0x1c4183836305ba))) (q (q (w 0x2a420c80030eae 0xcc24081570f2a 0x1db43c587290032 0x1e3c00087890f26) (w 0x25c05d40018002 0x82005c46501b2 0x43a48a5d00be 0xce000818d0f92)) (q (w 0x7940d983590301 0x22b414a85870ada 0xabc299883303a2 0x2c51d80bb0f7e) (w 0x181c34c86130d0e 0x27842fe814f0f92 0xcc0898887043a 0x1c214844505aa)))) (q (q (q (w 0x40c687c50e5e 0xa1a005c00f0506 0x1a5c34f86370cae 0x84428784f50b0a) (w 0x3dc059873f027a 0x135c1c880030226 0x12243ca83850a66 0x10643a48465124e)) (q (w 0x3c00382d50f12 0x31401e83e88007 0x35c22e81f702ca 0x1c0bc80b3027a) (w 0xc3c4874914ba 0x400587931502 0x2ca001c00f0032 0x1e2400c853d0772))) (q (q (w 0x6001800b0002 0x42ce85630311 0xe0008763001e 0xe3c2288149053d) (w 0x168404c8ae31206 0x1de2005c94309f2 0x30417440198002 0x81410880b50f8e)) (q (w 0xc4c1824f0016 0x13ac36a8063064e 0x12b448381d709f2 0x1b545c880190002) (w 0x412001c001095a 0x2e00780450ac6 0xe00180010fb5 0x1064054800b0ec5))))) (q (q (q (q (w 0x84215884504ea 0x1f8415787df0a66 0x2c0c440338ef2 0x102005c0210f8e) (w 0x1cc43b1804f04ea 0xc9400582af0fa2 0x1f843ef87c70066 0xe00180010ef2)) (q (w 0x1e32005ca2905ad 0x28f2001c0010006 0x1d404640338456 0x13e430f8936807b) (w 0x1840104041801e 0xecc198804080bf 0xbc51d404191ae 0x19613a8762805f))) (q (q (w 0x14c430e88f315ad 0xe04516880f0cb6 0x2a420c80651006 0x1ac3e384f9005e) (w 0x1aba017c0010006 0x3d430e8725007a 0x196c25a80f701e2 0x28b4407899512ea)) (q (w 0xf620c88030702 0x43ef802f0fb5 0x118a017c0010fc2 0x106401e8069824e) (w 0xb5c02080a900e2 0x72c3e380610182 0x1ac03284f90042 0xbc00080190fbe)))) (q (q (q (w 0x43ed800f0006 0x21a017c0010fc2 0x1eec09b802f0b02 0x43e380190002) (w 0x1140198188807b 0x273a019c00f0f8e 0x8640c5852508ca 0x235c2ea8257024e)) (q (w 0x219a020c00f0766 0x524208892700ba 0x19340d6894d141a 0xecc172804101ca) (w 0x18140a782af11ae 0x1d1430a86990c26 0x1a42ea4041801e 0x10405480710832))) (q (q (w 0x1f1c01980650e8a 0xbc01e87df055e 0x3c00080030032 0xe000878d0042) (w 0xc000818d0f8d 0x264a001c0010f1a 0x3c5284019801e 0x3c1d389d8805f)) (q (w 0x13e44c189028067 0xd4c15981f2807b 0x12841cb8319003a 0x202c00883ef094a) (w 0x1abc09486108083 0x132c14586650dda 0x2fc43764045807e 0x541d8841f0ed6)))))) (q (q (q (q (q (w 0x1d9410780450922 0x5601f87691102 0x194401581c90081 0x173c40085ad10e2) (w 0x3dc4e189630ba6 0x242c1694041843a 0x8040ff8127097e 0x3dc107859d05c6)) (q (w 0x1040398159001e 0xf7417140418042 0x10643f2820f0996 0x5407b8041025a) (w 0x129200ac0a90042 0x30441b180f704fe 0x2a401f80150eaa 0x10601f875e802b))) (q (q (w 0x13414d81e70bb5 0x6dc2f382fb0266 0xfbc0d4801d0392 0x16b443880110056) (w 0x174c1ce86071002 0x270c40589630ba2 0x1992008c21d01ee 0x21bc35d86db04de)) (q (w 0x1f241be807d0b9a 0x4607b80110f9a 0x4a409684cb0df1 0x443e4820f05c6) (w 0x2a402080f70042 0xe442380150eea 0x9dc0064011801e 0x4dc20c84cb0db2)))) (q (q (q (w 0x83c1718bc51256 0x239a006c0f7007e 0x5629982770e56 0x27e413d8a370129) (w 0x7601f87650eba 0x16c020c8470151 0x3c00887bd003a 0x10420c8016808b)) (q (w 0x3c008801d008a 0x3402040458ef6 0x840228011003a 0xd5c00f400d801e) (w 0x83c0068847005a 0x4401f8021008a 0x5a006c039001e 0x10409b821d00a6))) (q (q (w 0x4401f875f0f6e 0x343ba800f001a 0x3600789930072 0x5e4176820d0f41) (w 0x29bc05380088023 0x1f24033820d0442 0x28fa00bc021001a 0x9bc31e88d50932)) (q (w 0x1c16a80110046 0x3dc09b803f0226 0x1c16a803f0226 0x1f24033820d0f7a) (w 0x3400b80210ef6 0x760bc8334802f 0x3c1418017001a 0x1b7200bc7db001b))))) (q (q (q (q (w 0x7e00688c90996 0xb1c44d402d81d2 0x1f8400a87df051a 0x83c464803d003e) (w 0x5c00684ad005a 0x106165877c807b 0x11609b800d0f75 0xa343f080150fbd)) (q (w 0x232400f88050082 0x5c0168045007a 0x106c02a402d801a 0x167446b80a9003e) (w 0x1b7200fc00f005a 0x9bc006807b0cca 0xa6c30485ad150e 0x7fc10081d7036a))) (q (q (w 0x3a42d7817300e6 0x83c10e82e30046 0x712011c01f002e 0xe54288845909ce) (w 0xb74229838108ca 0xfc3ef8419145a 0xbcc007820f001a 0x3c2ce88d70152)) (q (w 0x28b45c28324805b 0xb43dd87df008e 0x173c32885d310e2 0x167446b80a9137a) (w 0x3400f802305e6 0x7e0078017041e 0x7c01f800d0ec5 0x343e3401f8042)))) (q (q (q (w 0x5e00b801d003e 0x3600b800d0ef1 0x3438d40178e32 0xb245278ad6803b) (w 0x1b2c2488014803f 0x1c845f886e70996 0xfc385871f0832 0x211c4c980a9001a)) (q (w 0x3c00b801d003e 0x19ba00ac00d0e2a 0xfc3848015001a 0x129c2d94015801a) (w 0x128403185310ca2 0x10643be8ad708ca 0x87405482c91476 0x19f438c873d108e))) (q (q (w 0x3c006870b003a 0x9dc1c5880e803f 0x1cf438f88e9068e 0x105438340238d96) (w 0x68c3548023005b 0x7c00e80150342 0x12200ac00d002e 0x1cf438f8bf10832)) (q (w 0x1c2c00a86e7002e 0xb4006801f0e42 0x5600e800d002e 0x1c52007c00f0fd1) (w 0x8200ac00d002a 0x6f4010401d8372 0x8e1018020803f 0x82016ca710041)))))))) (q (q (q (q (q (q (w 0x2c14010403d9566 0x11658d80208083 0x82023cb5f0041 0x201c0104049838a) (w 0x14e14e8020809b 0x8202ac6c30041 0x4440104025804a 0x17605f802080b7)) (q (w 0x8202cc0590041 0x644010406182aa 0x19e3f1802080c7 0x82034c0df0041) (w 0x1c16a40118022 0x14423c804a800f 0x18437387210d42 0x1b2c15484cb00c6))) (q (q (w 0x2b401b8077008e 0x1c7a010c21d02f2 0x441378021051a 0x54006870b0e2a) (w 0xfc38480170072 0x148c339400d801a 0x3400187188023 0x10640678a2c802b)) (q (w 0xa541548b2e802f 0xc0a010c90703ae 0x15544da88bd0066 0x15c2fc80428067) (w 0x183417f85af00be 0x177c27c80210a92 0xac4ab88b28043 0x16bc2d686131386)))) (q (q (q (w 0xae30686090c0a 0x6ac3e88031009d 0x2224157802b052a 0x177c019804301ee) (w 0x12b410e80210fc2 0x1f1c3c68719049e 0x1f6c00a800d0ef2 0x24a010c00d013a)) (q (w 0x1f1c38c87bb026e 0x3404e80210ef2 0x84278803a8043 0x438d4021802a) (w 0x5a015c00d0042 0x1c8427c86f31096 0x10a00bc4190ae2 0x1c7c296801701c6))) (q (q (w 0x5e38a870d049e 0x1a42018c0d91475 0x23a4157856d00c2 0x10642f680310e42) (w 0x1c5400b80070e92 0x1c34127871f0a5a 0x3401080010e16 0x34000873d0056)) (q (w 0x601080190042 0x3400180130e11 0x1d8a001c0150002 0x6001802f0002) (w 0x600080190005 0xaec0004003845e 0x361618000800f 0x200ac2c10001))))) (q (q (q (q (w 0x51c00040179236 0xae0a280008043 0x2017c1430001 0x4ec0004031857a) (w 0xde15080008067 0x201fc2a70001 0xb4000404792e2 0xf601e8000805b)) (q (w 0x2025c9b90001 0x89c000404f953a 0x116022800080a3 0x202bc85b0001) (w 0x1eac000405f9486 0x18e06a800080c3 0x2036c55d0001 0x14dc000404d809a))) (q (q (w 0x1c6057800080df 0x2029c0530001 0xa94000407583a6 0x15602a800080ef) (w 0x2012c0250001 0x8a4000405d80ba 0x16602c800080f3 0x2007c00f0001)) (q (w 0x1a4000407b8192 0x6013800080d3 0x1e3403285330015 0x1bf415b87df0fc2) (w 0x11429187e10f1a 0x13427a8079005e 0x5c3ed84ad00da 0x1d5c4de870c8017)))) (q (q (q (w 0x9e30e85d905b2 0x1c5444380690f11 0x9c32d89cd0ebe 0x17b400685ff0086) (w 0xbc02982050a46 0xdc01f82a9024e 0x5c3ed800b0006 0x2a0401780788007)) (q (w 0xc005c7db00c6 0xb643f8807a8007 0x15fc01a878d0e32 0x10c1548047009e) (w 0x298437e4027802e 0x10443f087c70f1a 0x13c01b82410afe 0x1141028523004e))) (q (q (w 0x13402d8079005e 0x17e400b89290016 0xc3ed803b122e 0x2e028805e8007) (w 0x24012801d04c5 0x840158051009e 0xe00180170016 0xf2005c02d0079)) (q (w 0x12b4005801d9202 0x5c29180488017 0x1ec2d78000804b 0x1d8c005819b0086) (w 0xc3ed8719004a 0x21402b80548003 0x2a043a480890082 0x5c00580630002)))))) (q (q (q (q (q (w 0x2a000c7db0006 0x6000806b0006 0x7e2001c27500e1 0x1d7a005c173137a) (w 0x130c01d40258fba 0x1e2432884f6804f 0x2f42e787950de2 0xf4c4ee402d9386)) (q (w 0x211201ac7950f12 0x1bb4440875f08f2 0x175201dc7690ed6 0xd400d82751186) (w 0x10c01d80f711a2 0x1b9c237842a8037 0x1ecc389872111d2 0xac004403d8e1a))) (q (q (w 0x85a01fc0790042 0x1e40228041801e 0xfc000801700ba 0x19444e687c8808f) (w 0x85c033800b0b9e 0x17402380e30086 0x40178045007e 0xfe00b8079024e)) (q (w 0x1f943c786430005 0x86402581b50eca 0x3c006803700ee 0x1e400b8057007e) (w 0x38c000400d8002 0x164016803a801f 0x9c021802300e6 0xaa4003803d001e)))) (q (q (q (w 0x5c02b803f003a 0x36006800100f2 0x1dc007c0270095 0x5c0008057001a) (w 0x3603c803f003a 0x1d9438d80bd0f1d 0x1472013c2a90062 0x17443de80cb0cf2)) (q (w 0xdc10c871b02e6 0xa40218041004e 0xef4011807300b2 0x1402e801f0296) (w 0x49c000803f001a 0x182002c01700f2 0xb6401a400d89f2 0x9e2e786130552))) (q (q (w 0x9c01b82190049 0x173c2d68651139a 0x1d42012c00b0ba6 0x1c84373870d081e) (w 0x38c02180250e12 0x2400f802300b2 0x81429185ed001a 0xbc0158021008a)) (q (w 0x5c0028079024e 0x6c01e40098002 0x1d400382a900b2 0x38c02b800d00de) (w 0x1e400b80050012 0x137400740078002 0x2400e80070bda 0x1e002800100f2))))) (q (q (w 0x2c38480030e19 0x286433f861d0bb2 0x10c00a80370432 0x4401180590052) (w 0x1c02e801f0296 0x2400e84a7001a 0x5c0028079024e 0x1607f80038002)) (q (w 0x2a042f680330779 0xc00280630e92 0x401c801700f2 0x400c80010026) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h79 h90 h95 h97 h103 h112 h117 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u56 := (R u63 (R u55 (R u39 Z2814 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have good : Claims4 f s2453231 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1180 u95 95) u119 119),Z2211,Z3578⟩,⟨(R u39 Z318 39),(R u90 Z1423 90),Z2361,Z3848⟩,⟨Z548,(R u98 Z1739 98),(R (R Z2805 u86 86) u114 114),Z3958⟩,⟨Z781,Z2011,Z3177,Z4064⟩⟩,⟨⟨(R u65 Z117 65),(R Z1256 u26 26),Z2235,Z3632⟩,⟨Z403,(R (R Z1495 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3879⟩,⟨Z615,(R u34 Z1812 34),Z2942,(R Z3980 u79 79)⟩,⟨Z815,Z2086,Z3318,Z4097⟩⟩,⟨⟨Z194,(R u90 (R u82 Z1323 82) 90),Z2285,Z3730⟩,⟨(R u65 Z443 65),(R u90 Z1532 90),Z2630,(R Z3914 u56 56)⟩,⟨Z653,(R u39 Z1854 39),(R u90 Z2995 90),(R Z4020 u23 23)⟩,⟨(R (R Z964 u81 81) u84 84),Z2117,Z3417,Z4131⟩⟩,⟨⟨(R u65 Z238 65),Z1387,(R Z2327 u125 125),Z3774⟩,⟨(R u90 Z501 90),Z1646,(R (R Z2699 u84 84) u114 114),Z3937⟩,⟨Z718,(R u98 Z1937 98),(R u127 Z3062 127),Z4042⟩,⟨(R u117 Z1069 117),(R u98 Z2160 98),Z3495,(R Z4157 u51 51)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1199,Z2219,Z3593⟩,⟨(R (R Z352 u79 79) u103 103),Z1430,Z2365,Z3859⟩,⟨(R Z564 u79 79),(R u39 Z1753 39),Z2904,(R Z3964 u79 79)⟩,⟨Z785,(R u39 Z2018 39),(R (R Z3200 u61 61) u64 64),(R Z4070 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),(R u90 Z1264 90),Z2247,Z3639⟩,⟨(R u1 Z408 1),Z1500,(R (R Z2511 u51 51) u53 53),(R Z3897 u79 79)⟩,⟨Z621,(R u98 Z1826 98),(R Z2960 u125 125),Z3987⟩,⟨(R u18 (R u1 Z833 1) 18),Z2093,Z3327,(R Z4115 u112 112)⟩⟩,⟨⟨(R u1 Z206 1),(R u90 (R u82 Z1331 82) 90),(R (R Z2302 u47 47) u61 61),Z3739⟩,⟨(R u65 Z450 65),(R u90 Z1539 90),(R Z2642 u119 119),Z3918⟩,⟨(R Z665 u79 79),(R u117 Z1898 117),Z3003,(R Z4026 u23 23)⟩,⟨(R u18 Z972 18),(R u34 Z2128 34),Z3445,(R (R Z4137 u56 56) u112 112)⟩⟩,⟨⟨(R Z272 u2 2),Z1391,Z2331,Z3800⟩,⟨Z518,(R (R Z1655 u95 95) u128 128),(R u117 Z2745 117),Z3941⟩,⟨Z722,(R u98 Z1944 98),(R (R Z3092 u59 59) u64 64),Z4048⟩,⟨(R u18 Z1082 18),Z2185,Z3505,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1218,Z2223,Z3613⟩,⟨Z377,Z1439,(R Z2377 u112 112),Z3864⟩,⟨Z593,Z1792,(R (R Z2909 u119 119) u128 128),(R Z3970 u79 79)⟩,⟨Z790,Z2056,(R (R Z3224 u125 125) u128 128),Z4076⟩⟩,⟨⟨Z139,(R u90 Z1271 90),Z2258,Z3697⟩,⟨(R u1 Z421 1),Z1509,(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨Z630,(R u98 Z1836 98),Z2965,(R Z4005 u51 51)⟩,⟨(R u18 Z886 18),Z2100,Z3339,Z4121⟩⟩,⟨⟨(R u65 Z221 65),Z1344,Z2311,Z3758⟩,⟨Z472,Z1617,Z2647,Z3924⟩,⟨(R Z670 u79 79),(R u34 Z1911 34),(R u127 Z3045 127),(R Z4032 u23 23)⟩,⟨(R u18 Z983 18),(R u34 Z2137 34),Z3462,(R Z4141 u51 51)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1399,Z2341,Z3817⟩,⟨Z525,(R u34 (R u1 Z1663 1) 34),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3946⟩,⟨(R (R Z747 u31 31) u47 47),(R u55 (R u39 Z1961 39) 55),Z3105,Z4054⟩,⟨(R u18 Z1093 18),(R (R Z2196 u47 47) u59 59),Z3525,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,Z2229,Z3617⟩,⟨Z397,(R (R Z1471 u31 31) u61 61),Z2448,Z3874⟩,⟨Z611,(R u34 Z1800 34),(R (R Z2933 u59 59) u61 61),(R (R Z3975 u51 51) u79 79)⟩,⟨Z795,Z2070,(R Z3228 u125 125),Z4083⟩⟩,⟨⟨(R Z165 u2 2),Z1280,(R Z2270 u112 112),Z3718⟩,⟨(R u65 Z434 65),Z1520,Z2623,Z3908⟩,⟨Z643,(R u98 Z1840 98),Z2977,Z4015⟩,⟨Z960,Z2109,Z3372,Z4125⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1366 u31 31) u59 59),(R Z2323 u125 125),Z3763⟩,⟨Z489,(R (R Z1630 u31 31) u64 64),Z2681,Z3930⟩,⟨Z692,(R u34 Z1922 34),(R u127 Z3055 127),Z4036⟩,⟨(R (R Z1046 u23 23) u53 53),(R u98 Z2152 98),Z3467,Z4151⟩⟩,⟨⟨Z305,Z1411,Z2345,Z3835⟩,⟨Z541,(R u34 Z1719 34),(R u117 Z2781 117),(R Z3952 u112 112)⟩,⟨Z777,(R u55 (R u39 Z1970 39) 55),(R Z3119 u128 128),(R Z4059 u51 51)⟩,⟨Z1161,Z2203,Z3560,Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1181 u95 95) u119 119),Z2214,Z3579⟩,⟨Z329,(R u90 Z1424 90),Z2362,Z3849⟩,⟨Z554,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2897,Z3959⟩,⟨Z782,(R u39 Z2013 39),Z3196,Z4065⟩⟩,⟨⟨(R u65 Z118 65),(R Z1259 u26 26),Z2236,Z3633⟩,⟨Z404,(R (R Z1496 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3881⟩,⟨Z616,(R u34 Z1813 34),Z2946,(R Z3981 u23 23)⟩,⟨Z817,Z2088,Z3319,Z4099⟩⟩,⟨⟨(R u1 Z195 1),(R u90 (R u82 Z1325 82) 90),(R (R Z2297 u47 47) u61 61),Z3733⟩,⟨(R u65 Z446 65),(R u90 Z1533 90),Z2635,Z3915⟩,⟨Z654,(R u39 Z1867 39),Z2997,(R Z4023 u23 23)⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z2119 34),Z3432,Z4132⟩⟩,⟨⟨(R u65 Z239 65),(R Z1388 u95 95),(R Z2328 u125 125),Z3794⟩,⟨(R u90 Z504 90),Z1649,(R u117 Z2732 117),Z3938⟩,⟨Z719,(R u98 Z1938 98),(R u127 Z3063 127),(R Z4044 u51 51)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2161 98),Z3496,(R Z4162 u56 56)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1205 u23 23) u56 56),Z2220,Z3594⟩,⟨Z353,(R u90 Z1432 90),Z2374,Z3860⟩,⟨Z565,(R u39 Z1764 39),(R (R Z2906 u119 119) u128 128),(R Z3965 u79 79)⟩,⟨Z786,(R u39 Z2020 39),(R (R Z3201 u61 61) u64 64),Z4071⟩⟩,⟨⟨(R u65 Z128 65),(R u90 Z1265 90),Z2252,Z3641⟩,⟨(R u1 Z411 1),Z1502,(R u117 Z2525 117),Z3898⟩,⟨Z622,(R u98 Z1827 98),(R Z2961 u125 125),Z3995⟩,⟨(R u18 (R u1 Z836 1) 18),Z2094,Z3328,Z4116⟩⟩,⟨⟨(R u1 Z207 1),(R u90 (R u82 Z1332 82) 90),Z2303,Z3741⟩,⟨(R u65 Z452 65),Z1542,(R Z2643 u119 119),(R Z3919 u79 79)⟩,⟨(R Z666 u79 79),(R (R Z1900 u97 97) u103 103),(R u90 Z3004 90),(R (R Z4028 u23 23) u51 51)⟩,⟨(R u18 Z973 18),(R u34 Z2131 34),Z3452,(R Z4138 u112 112)⟩⟩,⟨⟨Z275,(R Z1392 u95 95),Z2332,Z3810⟩,⟨Z519,(R (R Z1656 u95 95) u128 128),(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3943 u23 23)⟩,⟨Z723,(R u98 Z1948 98),(R (R Z3093 u59 59) u64 64),Z4049⟩,⟨(R u18 Z1083 18),(R (R Z2191 u47 47) u59 59),Z3506,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1228,Z2224,Z3614⟩,⟨Z378,Z1447,(R Z2381 u112 112),Z3866⟩,⟨Z599,(R (R Z1794 u97 97) u103 103),(R (R Z2910 u119 119) u128 128),(R Z3971 u79 79)⟩,⟨Z791,(R (R Z2059 u103 103) u112 112),(R (R Z3225 u125 125) u128 128),Z4077⟩⟩,⟨⟨Z146,Z1273,Z2259,Z3703⟩,⟨(R u1 Z423 1),Z1510,(R u34 (R u18 Z2560 18) 34),Z3903⟩,⟨Z632,(R u98 Z1837 98),Z2966,(R Z4009 u56 56)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2102,Z3341,Z4122⟩⟩,⟨⟨(R u65 Z225 65),(R Z1362 u31 31),Z2313,Z3759⟩,⟨(R (R Z483 u2 2) u26 26),Z1618,(R (R Z2670 u51 51) u56 56),Z3925⟩,⟨Z671,(R u34 Z1916 34),(R u127 Z3049 127),(R Z4033 u23 23)⟩,⟨(R u18 Z984 18),(R u98 Z2145 98),Z3463,(R Z4145 u56 56)⟩⟩,⟨⟨Z300,Z1400,Z2342,Z3823⟩,⟨Z529,(R u34 (R u1 Z1666 1) 34),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3947⟩,⟨(R (R Z748 u31 31) u47 47),(R u55 (R u39 Z1964 39) 55),Z3111,Z4055⟩,⟨(R u18 Z1094 18),Z2197,Z3546,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1247,Z2230,Z3618⟩,⟨Z399,(R (R Z1473 u31 31) u61 61),Z2450,Z3875⟩,⟨Z612,(R u34 Z1803 34),(R (R Z2934 u59 59) u61 61),(R (R Z3977 u56 56) u79 79)⟩,⟨Z796,Z2076,(R u127 Z3258 127),(R Z4085 u112 112)⟩⟩,⟨⟨Z172,(R u90 (R u82 Z1316 82) 90),(R Z2271 u112 112),Z3719⟩,⟨(R u65 Z437 65),(R u90 Z1527 90),Z2624,(R Z3909 u112 112)⟩,⟨Z650,(R u98 Z1841 98),(R Z2990 u26 26),(R Z4017 u23 23)⟩,⟨Z961,(R Z2112 u97 97),Z3395,(R Z4127 u51 51)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1367 u31 31) u59 59),Z2324,Z3764⟩,⟨(R u90 Z495 90),(R (R Z1631 u31 31) u64 64),Z2690,(R Z3931 u112 112)⟩,⟨Z694,(R u34 Z1923 34),(R u127 Z3056 127),Z4039⟩,⟨Z1063,(R u98 Z2154 98),Z3488,(R (R Z4154 u51 51) u56 56)⟩⟩,⟨⟨(R u39 Z307 39),Z1412,Z2348,Z3837⟩,⟨Z542,(R u34 (R Z1729 u2 2) 34),(R u117 Z2782 117),Z3953⟩,⟨Z778,(R u55 (R u39 Z1974 39) 55),(R Z3120 u128 128),(R Z4061 u56 56)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2204,Z3572,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,Z2217,Z3589⟩,⟨Z332,Z1426,Z2363,Z3854⟩,⟨Z558,Z1746,Z2898,Z3960⟩,⟨Z783,(R u39 Z2015 39),(R (R Z3198 u61 61) u64 64),Z4068⟩⟩,⟨⟨(R u65 Z125 65),(R Z1260 u26 26),Z2240,Z3635⟩,⟨Z405,(R (R Z1497 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3895⟩,⟨Z617,(R u34 Z1814 34),Z2953,Z3983⟩,⟨Z820,Z2089,Z3321,Z4101⟩⟩,⟨⟨(R u1 Z199 1),(R u90 (R u82 Z1328 82) 90),(R (R Z2299 u47 47) u61 61),Z3735⟩,⟨(R u65 Z447 65),Z1536,Z2636,Z3916⟩,⟨Z663,(R u117 Z1886 117),(R u90 Z2998 90),(R Z4024 u23 23)⟩,⟨(R (R Z967 u81 81) u84 84),(R u34 Z2122 34),Z3437,(R Z4133 u112 112)⟩⟩,⟨⟨Z244,(R Z1389 u95 95),Z2329,Z3795⟩,⟨Z512,(R Z1653 u95 95),(R u117 Z2733 117),Z3939⟩,⟨Z720,(R u98 Z1942 98),Z3071,(R Z4046 u56 56)⟩,⟨(R u18 Z1077 18),Z2166,Z3498,(R Z4163 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1216,Z2221,Z3595⟩,⟨Z369,(R u90 Z1433 90),Z2375,Z3861⟩,⟨Z588,Z1780,(R (R Z2907 u119 119) u128 128),(R Z3966 u79 79)⟩,⟨Z787,Z2029,Z3220,(R Z4073 u51 51)⟩⟩,⟨⟨(R u65 Z129 65),(R u90 Z1267 90),Z2253,Z3680⟩,⟨(R u1 Z414 1),Z1503,(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z3900 u23 23)⟩,⟨Z625,(R u98 Z1828 98),(R Z2963 u125 125),Z3997⟩,⟨(R u18 (R u1 Z838 1) 18),Z2096,Z3333,(R Z4118 u51 51)⟩⟩,⟨⟨(R u1 Z211 1),(R u90 (R u82 Z1334 82) 90),Z2306,Z3745⟩,⟨Z455,(R u90 Z1545 90),(R Z2645 u119 119),(R Z3922 u23 23)⟩,⟨(R Z667 u79 79),Z1905,(R u90 Z3007 90),(R (R Z4030 u23 23) u56 56)⟩,⟨(R u18 Z981 18),(R u34 Z2132 34),Z3456,(R Z4139 u112 112)⟩⟩,⟨⟨Z288,(R Z1393 u95 95),Z2333,Z3813⟩,⟨Z522,(R (R Z1657 u95 95) u128 128),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3944⟩,⟨Z735,(R u98 Z1950 98),(R (R Z3094 u59 59) u64 64),Z4050⟩,⟨(R u18 Z1088 18),(R (R Z2193 u47 47) u59 59),Z3521,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1229 u84 84) u86 86),Z2226,Z3615⟩,⟨Z384,(R (R Z1469 u31 31) u61 61),(R u127 Z2420 127),Z3868⟩,⟨Z600,(R (R Z1795 u97 97) u103 103),Z2912,(R (R Z3972 u79 79) u112 112)⟩,⟨Z792,Z2064,(R (R Z3226 u125 125) u128 128),Z4078⟩⟩,⟨⟨Z159,Z1274,Z2265,Z3706⟩,⟨(R u1 Z424 1),Z1515,(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨Z633,(R u98 Z1838 98),Z2968,Z4011⟩,⟨Z917,Z2103,Z3351,Z4123⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1363 u31 31) u59 59),Z2315,Z3760⟩,⟨(R (R Z484 u2 2) u26 26),(R (R Z1628 u31 31) u64 64),Z2678,Z3926⟩,⟨Z674,(R u34 Z1917 34),(R u127 Z3050 127),Z4034⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),Z3464,Z4147⟩⟩,⟨⟨Z302,Z1401,Z2343,Z3830⟩,⟨Z530,(R u34 (R u1 Z1668 1) 34),Z2753,Z3950⟩,⟨(R (R Z749 u31 31) u47 47),(R u39 Z1965 39),Z3117,(R Z4056 u112 112)⟩,⟨Z1156,Z2198,Z3553,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1248,Z2231,Z3619⟩,⟨Z400,Z1481,Z2453,Z3876⟩,⟨Z613,(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),(R Z3978 u79 79)⟩,⟨Z797,Z2080,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R Z4091 u51 51)⟩⟩,⟨⟨Z185,(R u90 (R u82 Z1319 82) 90),(R Z2275 u112 112),Z3722⟩,⟨(R u65 Z440 65),Z1529,Z2628,Z3910⟩,⟨Z651,Z1850,(R Z2991 u26 26),(R Z4018 u23 23)⟩,⟨Z962,(R Z2114 u97 97),Z3399,(R Z4129 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z1371,(R Z2325 u125 125),Z3765⟩,⟨(R u90 Z497 90),Z1643,(R (R Z2696 u84 84) u114 114),(R Z3934 u51 51)⟩,⟨Z695,(R u98 Z1932 98),(R u127 Z3057 127),Z4040⟩,⟨(R u117 Z1064 117),(R u98 Z2157 98),Z3489,(R Z4155 u51 51)⟩⟩,⟨⟨(R u39 Z309 39),Z1413,Z2349,Z3840⟩,⟨Z546,(R u98 Z1735 98),(R u117 Z2787 117),(R Z3955 u51 51)⟩,⟨Z779,(R u55 (R u39 Z1977 39) 55),(R Z3122 u128 128),Z4062⟩,⟨(R Z1178 u119 119),Z2207,Z3574,(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1196,Z2218,Z3591⟩,⟨(R (R Z348 u79 79) u103 103),Z1427,Z2364,Z3858⟩,⟨(R Z560 u79 79),(R u39 Z1751 39),Z2901,(R (R Z3963 u23 23) u79 79)⟩,⟨Z784,(R u39 Z2016 39),(R (R Z3199 u61 61) u64 64),Z4069⟩⟩,⟨⟨(R u65 Z126 65),(R u90 Z1262 90),Z2242,Z3637⟩,⟨Z406,(R (R Z1499 u95 95) u125 125),Z2488,Z3896⟩,⟨Z618,(R u34 Z1815 34),(R Z2959 u125 125),Z3985⟩,⟨(R (R Z825 u79 79) u112 112),Z2091,Z3325,Z4114⟩⟩,⟨⟨(R u1 Z205 1),(R u90 (R u82 Z1329 82) 90),(R (R Z2300 u47 47) u61 61),Z3737⟩,⟨(R u65 Z449 65),(R u90 Z1538 90),(R Z2641 u119 119),Z3917⟩,⟨Z664,(R u117 Z1888 117),(R u90 Z3001 90),(R (R Z4025 u23 23) u112 112)⟩,⟨(R u18 Z971 18),(R u34 Z2125 34),Z3439,(R (R Z4135 u51 51) u112 112)⟩⟩,⟨⟨Z261,(R Z1390 u95 95),Z2330,Z3799⟩,⟨Z513,(R (R Z1654 u95 95) u128 128),(R u117 Z2736 117),(R Z3940 u79 79)⟩,⟨Z721,(R u98 Z1943 98),Z3087,Z4047⟩,⟨(R u18 Z1081 18),Z2170,Z3500,(R Z4164 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1217,Z2222,Z3596⟩,⟨Z372,(R u90 Z1436 90),(R Z2376 u112 112),Z3863⟩,⟨Z590,Z1782,(R Z2908 u119 119),(R Z3967 u79 79)⟩,⟨Z789,Z2053,Z3223,(R Z4075 u56 56)⟩⟩,⟨⟨(R u65 Z130 65),(R u90 Z1268 90),Z2257,Z3684⟩,⟨(R u1 Z415 1),Z1504,(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z628,(R u98 Z1829 98),(R Z2964 u125 125),(R Z3999 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2097,Z3337,(R Z4120 u56 56)⟩⟩,⟨⟨(R u1 Z213 1),Z1341,Z2307,Z3756⟩,⟨Z460,Z1606,(R Z2646 u119 119),Z3923⟩,⟨(R Z668 u79 79),(R u34 Z1906 34),(R u90 Z3010 90),(R Z4031 u23 23)⟩,⟨(R u18 Z982 18),(R u34 Z2135 34),Z3460,(R Z4140 u112 112)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1394,Z2339,Z3816⟩,⟨Z524,(R Z1658 u128 128),(R (R u117 Z2749 117) u119 119),Z3945⟩,⟨(R Z745 u31 31),Z1955,(R (R Z3096 u59 59) u64 64),Z4051⟩,⟨(R u18 Z1089 18),(R (R Z2195 u47 47) u59 59),Z3524,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1234 u84 84) u86 86),Z2228,Z3616⟩,⟨Z388,(R (R Z1470 u31 31) u61 61),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3873⟩,⟨Z606,Z1799,Z2922,(R Z3973 u79 79)⟩,⟨Z793,Z2067,(R (R Z3227 u125 125) u128 128),Z4081⟩⟩,⟨⟨(R Z164 u2 2),Z1277,Z2269,Z3716⟩,⟨(R u1 Z426 1),Z1516,Z2622,Z3907⟩,⟨Z634,(R u98 Z1839 98),Z2971,Z4013⟩,⟨(R (R Z940 u23 23) u51 51),Z2106,Z3355,(R Z4124 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1364 u31 31) u59 59),Z2317,Z3762⟩,⟨Z486,(R (R Z1629 u31 31) u64 64),Z2679,Z3929⟩,⟨Z675,(R u34 Z1918 34),(R u127 Z3051 127),Z4035⟩,⟨Z1023,(R u98 Z2151 98),Z3465,Z4149⟩⟩,⟨⟨(R u39 Z304 39),Z1404,Z2344,Z3833⟩,⟨Z531,(R u34 (R u1 Z1669 1) 34),(R (R Z2776 u53 53) u56 56),Z3951⟩,⟨(R (R Z750 u31 31) u47 47),(R u55 (R u39 Z1968 39) 55),(R Z3118 u128 128),Z4057⟩,⟨Z1158,Z2201,Z3559,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1251,Z2233,Z3620⟩,⟨Z401,Z1490,(R (R Z2456 u47 47) u64 64),Z3878⟩,⟨Z614,(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),(R Z3979 u79 79)⟩,⟨Z814,Z2083,Z3317,(R Z4095 u56 56)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u90 (R u82 Z1322 82) 90),Z2276,Z3724⟩,⟨(R u65 Z441 65),Z1530,Z2629,(R Z3912 u51 51)⟩,⟨Z652,Z1852,Z2992,(R Z4019 u23 23)⟩,⟨Z963,(R Z2115 u97 97),Z3412,Z4130⟩⟩,⟨⟨(R u65 Z237 65),Z1381,(R Z2326 u125 125),Z3773⟩,⟨Z498,Z1644,(R (R Z2697 u84 84) u114 114),(R Z3936 u56 56)⟩,⟨Z701,(R u98 Z1936 98),(R u127 Z3061 127),(R Z4041 u112 112)⟩,⟨(R u117 Z1065 117),(R u98 Z2158 98),Z3491,(R Z4156 u51 51)⟩⟩,⟨⟨(R u39 Z315 39),(R u90 Z1421 90),Z2351,Z3841⟩,⟨Z547,(R u98 Z1736 98),Z2793,(R Z3957 u56 56)⟩,⟨Z780,(R (R u39 Z1980 39) u47 47),(R Z3123 u128 128),Z4063⟩,⟨(R (R Z1179 u95 95) u119 119),Z2209,Z3575,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
